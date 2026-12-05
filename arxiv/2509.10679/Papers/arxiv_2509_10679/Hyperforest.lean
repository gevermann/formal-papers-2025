module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2509_10679.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Loose Hyperforests, Surplus Maximality, and Binomial Inequalities
Hypergraph and binomial foundations from Sections 3.1–3.2 of Keevash–Michaeli
(`arXiv:2509.10679v1`, `monomatch.tex:1572-1649, 1770-1800, 1956-1991, 2096-2131, 2195-2225`):
loose hyperforests, leaf-edges, links, merging, surplus, Lemma 3.1, Lemma 3.7, and Lemma 3.9. -/

public section
namespace Papers.arxiv_2509_10679

open SimpleGraph
open scoped BigOperators

/-! ### 1. Loose Hyperforests, Leaf-Edges, Links, Deletion, and Merging -/

section Hyperforest
variable {U E E' : Type*}

private def ambientLevi (H : MultiHypergraph U E) : SimpleGraph (U ⊕ E) where
  Adj | Sum.inl u, Sum.inr e | Sum.inr e, Sum.inl u => u ∈ H.inc e | _, _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩
private lemma exists_two_adj_of_mem_cycle {V : Type*} {G : SimpleGraph V} {x z : V}
    {c : G.Walk x x} (hc : c.IsCycle) (hz : z ∈ c.support) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ y₁ ∈ c.support ∧ y₂ ∈ c.support ∧ G.Adj z y₁ ∧ G.Adj z y₂ := by
  classical
  let c' := c.rotate z hz; have hc' : c'.IsCycle := hc.rotate hz
  exact ⟨c'.snd, c'.penultimate, hc'.snd_ne_penultimate,
    (Walk.mem_support_rotate_iff c z hz).mp (c'.getVert_mem_support 1),
    (Walk.mem_support_rotate_iff c z hz).mp (c'.getVert_mem_support (c'.length - 1)),
    c'.adj_snd hc'.not_nil, (c'.adj_penultimate hc'.not_nil).symm⟩
private lemma exists_inl_mem_cycle {H : MultiHypergraph U E} {x : U ⊕ E}
    {c : (ambientLevi H).Walk x x} (hc : c.IsCycle) :
    ∃ u : U, (Sum.inl u : U ⊕ E) ∈ c.support := by
  cases x with | inl u => exact ⟨u, c.start_mem_support⟩ | inr _ =>
    have ha := c.adj_snd hc.not_nil; rcases hs : c.snd with u | _
    · exact ⟨u, hs ▸ c.getVert_mem_support 1⟩
    · rw [hs] at ha; exact False.elim ha

/-- Loose hyperforest predicate: `H.leviGraph` is acyclic (`monomatch.tex:1580`). -/
def IsHyperforest (H : MultiHypergraph U E) : Prop := H.leviGraph.IsAcyclic
theorem isHyperforest_def (H : MultiHypergraph U E) :
    IsHyperforest H = H.leviGraph.IsAcyclic := by rw [IsHyperforest]
@[simp, grind =] theorem isHyperforest_iff {H : MultiHypergraph U E} :
    IsHyperforest H ↔ H.leviGraph.IsAcyclic := by rw [IsHyperforest]
private lemma isHyperforest_iff_ambientLevi {H : MultiHypergraph U E} :
    IsHyperforest H ↔ (ambientLevi H).IsAcyclic := by
  classical
  rw [isHyperforest_iff]
  let S : Set (U ⊕ E) := {z | match z with | Sum.inl u => u ∈ H.verts | Sum.inr e => e ∈ H.edges}
  let iso : H.leviGraph ≃g (ambientLevi H).induce S :=
    { toFun := fun | Sum.inl v => ⟨Sum.inl v.1, v.2⟩ | Sum.inr e => ⟨Sum.inr e.1, e.2⟩
      invFun := fun | ⟨Sum.inl u, hu⟩ => Sum.inl ⟨u, hu⟩ | ⟨Sum.inr e, he⟩ => Sum.inr ⟨e, he⟩
      left_inv := fun z ↦ by cases z <;> rfl, right_inv := fun ⟨z, _⟩ ↦ by cases z <;> rfl
      map_rel_iff' := @fun a b ↦ by cases a <;> cases b <;> rfl }
  refine ⟨fun hacyc _ c hc ↦ ?_, fun hacyc ↦ iso.isAcyclic_iff.mpr (hacyc.induce S)⟩
  have hsupp : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
    obtain ⟨y, _, _, _, _, ha, _⟩ := exists_two_adj_of_mem_cycle hc hz
    cases z <;> cases y <;> [exact False.elim ha; exact H.mem_verts_of_mem_inc ha;
      exact H.mem_edges_of_mem_inc ha; exact False.elim ha]
  have hmap : ∀ {a b : U ⊕ E} (w : (ambientLevi H).Walk a b) (hw : ∀ z ∈ w.support, z ∈ S),
      (w.induce S hw).map (Embedding.induce S).toHom = w := by
    intro _ _ w hw; induction w with | nil => rfl | cons _ _ ih => simp [ih]
  exact iso.isAcyclic_iff.mp hacyc (c.induce S hsupp)
    (Walk.IsCycle.of_map (f := (Embedding.induce S).toHom) (by rwa [hmap]))

/-- Monotonicity of `IsHyperforest` along an injective edge map shrinking incident sets. -/
theorem IsHyperforest.of_injective_inc_subset {H : MultiHypergraph U E}
    {H' : MultiHypergraph U E'} (hH : IsHyperforest H) (f : H'.edges → H.edges)
    (hf : Function.Injective f) (hinc : ∀ e' : H'.edges, H'.inc e'.1 ⊆ H.inc (f e').1) :
    IsHyperforest H' := by
  rw [isHyperforest_iff]; let hom : H'.leviGraph →g ambientLevi H :=
    { toFun := fun | Sum.inl v => Sum.inl v.1 | Sum.inr e' => Sum.inr (f e').1
      map_rel' := @fun a b hab ↦ by
        cases a <;> cases b <;> [exact hab; exact hinc _ hab; exact hinc _ hab; exact hab] }
  refine (isHyperforest_iff_ambientLevi.mp hH).comap hom fun a b hab ↦ ?_
  cases a <;> cases b <;> [exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hab)); cases hab;
    cases hab; exact congrArg Sum.inr (hf (Subtype.ext (Sum.inr.inj hab)))]
theorem IsHyperforest.of_isSubhypergraph {H' H : MultiHypergraph U E}
    (hsub : H'.IsSubhypergraph H) (hH : IsHyperforest H) : IsHyperforest H' :=
  hH.of_injective_inc_subset (fun e ↦ ⟨e.1, hsub.2.1 e.2⟩)
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : H.edges ↦ x.1) h)) (fun e ↦ (hsub.2.2 e.2).le)
theorem isHyperforest_of_card_edges_le_one {H : MultiHypergraph U E} (h : H.edges.card ≤ 1) :
    IsHyperforest H := by
  classical
  rw [isHyperforest_iff_ambientLevi]; intro _ c hc; obtain ⟨u, hu⟩ := exists_inl_mem_cycle hc
  obtain ⟨y₁, y₂, hne, _, _, ha₁, ha₂⟩ := exists_two_adj_of_mem_cycle hc hu
  rcases y₁ with _ | e₁; · exact False.elim ha₁
  rcases y₂ with _ | e₂; · exact False.elim ha₂
  have := Finset.one_lt_card_iff.mpr ⟨e₁, e₂, H.mem_edges_of_mem_inc ha₁,
    H.mem_edges_of_mem_inc ha₂, fun heq ↦ hne (congrArg Sum.inr heq)⟩; omega
theorem isHyperforest_empty : IsHyperforest (MultiHypergraph.empty : MultiHypergraph U E) :=
  isHyperforest_of_card_edges_le_one (by simp)
theorem isHyperforest_of_edges_eq_empty {H : MultiHypergraph U E} (h : H.edges = ∅) :
    IsHyperforest H := isHyperforest_of_card_edges_le_one (by simp [h])
theorem IsHyperforest.eq_of_mem_inc_of_ne {H : MultiHypergraph U E} (hH : IsHyperforest H)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) {u v : U} (hu₁ : u ∈ H.inc e₁) (hu₂ : u ∈ H.inc e₂)
    (hv₁ : v ∈ H.inc e₁) (hv₂ : v ∈ H.inc e₂) : u = v := by
  by_contra huv; rw [isHyperforest_iff_ambientLevi] at hH
  let p₁ := Walk.cons (G := ambientLevi H) (u := Sum.inl u) (v := Sum.inr e₁) hu₁
    (Walk.cons (v := Sum.inl v) hv₁ Walk.nil)
  let p₂ := Walk.cons (G := ambientLevi H) (u := Sum.inl u) (v := Sum.inr e₂) hu₂
    (Walk.cons (v := Sum.inl v) hv₂ Walk.nil)
  have hp₁ : p₁.IsPath := Walk.IsPath.mk' (by dsimp [p₁, Walk.support]; simp [huv])
  have hp₂ : p₂.IsPath := Walk.IsPath.mk' (by dsimp [p₂, Walk.support]; simp [huv])
  have heq : p₁ = p₂ := congrArg Subtype.val ((hH.subsingleton_path _ _).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
  exact hne (Sum.inr.inj (congrArg Walk.snd heq))
theorem IsHyperforest.card_inter_le_one [DecidableEq U] {H : MultiHypergraph U E}
    (hH : IsHyperforest H) {e₁ e₂ : E} (hne : e₁ ≠ e₂) : (H.inc e₁ ∩ H.inc e₂).card ≤ 1 :=
  Finset.card_le_one_iff.mpr @fun _ _ hu hv ↦ hH.eq_of_mem_inc_of_ne hne
    (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2
    (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

/-- Leaf-edge predicate: `≤ 1` vertex in `H.inc e` has degree `≥ 2` (`monomatch.tex:1582`). -/
def IsLeafEdge (H : MultiHypergraph U E) (e : E) : Prop := e ∈ H.edges ∧
  (@Finset.filter _ (fun u ↦ 2 ≤ H.degree u) (Classical.decPred _) (H.inc e)).card ≤ 1
theorem isLeafEdge_def (H : MultiHypergraph U E) (e : E) : IsLeafEdge H e = (e ∈ H.edges ∧
    (@Finset.filter _ (fun u ↦ 2 ≤ H.degree u) (Classical.decPred _) (H.inc e)).card ≤ 1) := by
  rw [IsLeafEdge]
@[grind =] theorem isLeafEdge_iff {H : MultiHypergraph U E} {e : E} :
    IsLeafEdge H e ↔ e ∈ H.edges ∧
      (@Finset.filter _ (fun u ↦ 2 ≤ H.degree u) (Classical.decPred _) (H.inc e)).card ≤ 1 := by
  rw [IsLeafEdge]
theorem isLeafEdge_iff_forall {H : MultiHypergraph U E} {e : E} : IsLeafEdge H e ↔ e ∈ H.edges ∧
    ∀ u₁ ∈ H.inc e, ∀ u₂ ∈ H.inc e, 2 ≤ H.degree u₁ → 2 ≤ H.degree u₂ → u₁ = u₂ := by
  rw [isLeafEdge_iff, Finset.card_le_one_iff]; have hm := fun u ↦
    @Finset.mem_filter _ (fun u ↦ 2 ≤ H.degree u) (Classical.decPred _) (H.inc e) u
  exact and_congr_right fun _ ↦ ⟨fun h u₁ hu₁ u₂ hu₂ hd₁ hd₂ ↦
    h ((hm u₁).mpr ⟨hu₁, hd₁⟩) ((hm u₂).mpr ⟨hu₂, hd₂⟩), fun h u₁ u₂ h₁ h₂ ↦
    h u₁ ((hm u₁).mp h₁).1 u₂ ((hm u₂).mp h₂).1 ((hm u₁).mp h₁).2 ((hm u₂).mp h₂).2⟩
theorem IsLeafEdge.mem_edges {H : MultiHypergraph U E} {e : E} (h : IsLeafEdge H e) :
    e ∈ H.edges := (isLeafEdge_iff.mp h).1
theorem IsLeafEdge.eq_of_two_le_degree {H : MultiHypergraph U E} {e : E} (h : IsLeafEdge H e)
    {u₁ u₂ : U} (hu₁ : u₁ ∈ H.inc e) (hu₂ : u₂ ∈ H.inc e)
    (hd₁ : 2 ≤ H.degree u₁) (hd₂ : 2 ≤ H.degree u₂) : u₁ = u₂ :=
  (isLeafEdge_iff_forall.mp h).2 u₁ hu₁ u₂ hu₂ hd₁ hd₂

/-- Link vertex $\mathrm{link}(e)$ of a non-empty edge $e$ in $H$ (`monomatch.tex:1590-1592`). -/
noncomputable def linkVert (H : MultiHypergraph U E) (e : E) (he : (H.inc e).Nonempty) : U :=
  @dite _ (∃ u ∈ H.inc e, 2 ≤ H.degree u) (Classical.dec _)
    (fun h ↦ Classical.choose h) (fun _ ↦ Classical.choose he)
theorem linkVert_def (H : MultiHypergraph U E) (e : E) (he : (H.inc e).Nonempty) :
    linkVert H e he = @dite _ (∃ u ∈ H.inc e, 2 ≤ H.degree u) (Classical.dec _)
      (fun h ↦ Classical.choose h) (fun _ ↦ Classical.choose he) := by rw [linkVert]
@[simp] theorem linkVert_mem (H : MultiHypergraph U E) (e : E) (he : (H.inc e).Nonempty) :
    linkVert H e he ∈ H.inc e := by
  rw [linkVert_def]; split_ifs with h <;>
    [exact (Classical.choose_spec h).1; exact Classical.choose_spec he]
theorem linkVert_eq_of_two_le_degree {H : MultiHypergraph U E} {e : E} (he : (H.inc e).Nonempty)
    (hleaf : IsLeafEdge H e) {u : U} (hu : u ∈ H.inc e) (hdeg : 2 ≤ H.degree u) :
    linkVert H e he = u := by
  rw [linkVert_def]; split_ifs with hex <;> [exact hleaf.eq_of_two_le_degree
    (Classical.choose_spec hex).1 hu (Classical.choose_spec hex).2 hdeg;
    exact absurd ⟨u, hu, hdeg⟩ hex]
theorem degree_eq_one_of_mem_erase_linkVert [DecidableEq U] {H : MultiHypergraph U E} {e : E}
    (he : (H.inc e).Nonempty) (hleaf : IsLeafEdge H e)
    {u : U} (hu : u ∈ (H.inc e).erase (linkVert H e he)) : H.degree u = 1 := by
  obtain ⟨hne, hu_inc⟩ := Finset.mem_erase.mp hu
  have hpos : 1 ≤ H.degree u := MultiHypergraph.degree_def H u ▸
    Finset.card_pos.mpr ⟨e, MultiHypergraph.mem_incEdges_iff.mpr ⟨hleaf.mem_edges, hu_inc⟩⟩
  by_contra hne1; exact hne (linkVert_eq_of_two_le_degree he hleaf hu_inc (by omega)).symm
theorem disjoint_erase_linkVert_of_ne [DecidableEq U] {H : MultiHypergraph U E} {e e' : E}
    (he : (H.inc e).Nonempty) (hleaf : IsLeafEdge H e) (hne : e' ≠ e) :
    Disjoint ((H.inc e).erase (linkVert H e he)) (H.inc e') := by
  rw [Finset.disjoint_left]; intro u hu hu'; have hle1 : (H.incEdges u).card ≤ 1 := by
    rw [← MultiHypergraph.degree_def, degree_eq_one_of_mem_erase_linkVert he hleaf hu]
  exact hne (Finset.card_le_one_iff.mp hle1
    (MultiHypergraph.mem_incEdges_iff.mpr ⟨H.mem_edges_of_mem_inc hu', hu'⟩)
    (MultiHypergraph.mem_incEdges_iff.mpr ⟨hleaf.mem_edges, Finset.mem_of_mem_erase hu⟩))
theorem eq_linkVert_of_mem_inter_of_ne {H : MultiHypergraph U E} {e e' : E}
    (he : (H.inc e).Nonempty) (hleaf : IsLeafEdge H e) (hne : e' ≠ e) {u : U}
    (hu' : u ∈ H.inc e') (hu : u ∈ H.inc e) : u = linkVert H e he := by
  classical
  by_contra hne_w; exact Finset.disjoint_left.mp (disjoint_erase_linkVert_of_ne he hleaf hne)
    (Finset.mem_erase.mpr ⟨hne_w, hu⟩) hu'
private lemma exists_ne_mem_inc_of_two_le_degree {H : MultiHypergraph U E} {e : E}
    (he : e ∈ H.edges) {u : U} (hu : u ∈ H.inc e) (hdeg : 2 ≤ H.degree u) :
    ∃ e' ∈ H.edges, e' ≠ e ∧ u ∈ H.inc e' := by
  classical
  obtain ⟨e', he'⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hu⟩),
      ← MultiHypergraph.degree_def]; omega : 0 < ((H.incEdges u).erase e).card)
  obtain ⟨hne, hinc⟩ := Finset.mem_erase.mp he'
  exact ⟨e', (MultiHypergraph.mem_incEdges_iff.mp hinc).1, hne,
    (MultiHypergraph.mem_incEdges_iff.mp hinc).2⟩
private lemma isLeafEdge_start_of_max_path {H : MultiHypergraph U E} (hH : IsHyperforest H)
    {e₁ e₂ : H.edges} {p : H.leviGraph.Walk (Sum.inr e₁) (Sum.inr e₂)} (hp : p.IsPath)
    (hmax : ∀ (a b : H.edges) (q : H.leviGraph.Walk (Sum.inr a) (Sum.inr b)),
      a ≠ b → q.IsPath → q.length ≤ p.length) : IsLeafEdge H e₁.1 := by
  classical
  rw [isHyperforest_iff] at hH; rw [isLeafEdge_iff_forall]; refine ⟨e₁.2, ?_⟩
  suffices huniq : ∀ u (hu : u ∈ H.inc e₁.1), 2 ≤ H.degree u →
      (Sum.inl ⟨u, H.inc_subset_verts e₁.2 hu⟩ : H.verts ⊕ H.edges) = p.snd from
    fun u₁ hu₁ u₂ hu₂ hd₁ hd₂ ↦
      congrArg Subtype.val (Sum.inl.inj ((huniq u₁ hu₁ hd₁).trans (huniq u₂ hu₂ hd₂).symm))
  intro u hu hdeg; let v : H.verts := ⟨u, H.inc_subset_verts e₁.2 hu⟩
  have hadj₁ : H.leviGraph.Adj (Sum.inr e₁) (Sum.inl v) := (H.leviGraph_adj_inr_inl e₁ v).mpr hu
  by_contra hv_ne; have hv_not : Sum.inl v ∉ p.support := fun hm ↦
    hv_ne (hH.eq_snd_of_adj_start hp hadj₁ hm)
  obtain ⟨e', he'_edges, he'_ne, hu_e'⟩ := exists_ne_mem_inc_of_two_le_degree e₁.2 hu hdeg
  let e's : H.edges := ⟨e', he'_edges⟩
  have hadj₂ : H.leviGraph.Adj (Sum.inl v) (Sum.inr e's) :=
    (H.leviGraph_adj_inl_inr v e's).mpr hu_e'
  have he'_not : Sum.inr e's ∉ p.support := fun hmem ↦ by
    let r := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
    have hqr : p.takeUntil (Sum.inr e's) hmem = r := congrArg Subtype.val
      ((hH.subsingleton_path _ _).elim ⟨_, hp.takeUntil hmem⟩ ⟨r, Walk.IsPath.mk'
        (by simp [r, show e₁ ≠ e's from fun h ↦ he'_ne (congrArg Subtype.val h).symm])⟩)
    exact hv_not (p.support_takeUntil_subset_support hmem (by rw [hqr]; simp [r]))
  let p₁ := Walk.cons hadj₁.symm p
  have hp₁ : p₁.IsPath := (Walk.cons_isPath_iff hadj₁.symm p).mpr ⟨hp, hv_not⟩
  have hle := hmax e's e₂ (Walk.cons hadj₂.symm p₁) (fun h ↦ he'_not (h ▸ p.end_mem_support))
    ((Walk.cons_isPath_iff hadj₂.symm p₁).mpr ⟨hp₁, by simp [p₁, he'_not]⟩)
  simp only [p₁, Walk.length_cons] at hle; omega

/-- Every hyperforest with `≥ 2` edges contains two distinct leaf-edges (`monomatch.tex:1587`). -/
theorem exists_ne_isLeafEdge {H : MultiHypergraph U E} (hH : IsHyperforest H)
    (hcard : 2 ≤ H.edges.card) : ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ IsLeafEdge H e₁ ∧ IsLeafEdge H e₂ := by
  classical
  by_cases hreach : ∃ a b : H.edges, a ≠ b ∧ H.leviGraph.Reachable (Sum.inr a) (Sum.inr b)
  · rcases hreach with ⟨a₀, b₀, hab₀, hr₀⟩; obtain ⟨p₀, hp₀⟩ := hr₀.exists_isPath
    let P : Set ℕ := {l | ∃ (a b : H.edges) (p : H.leviGraph.Walk (Sum.inr a) (Sum.inr b)),
      a ≠ b ∧ p.IsPath ∧ p.length = l}
    have hPbdd : BddAbove P := ⟨Fintype.card (H.verts ⊕ H.edges), by
      rintro l ⟨_, _, p, _, hp, rfl⟩
      have hlen := hp.support_nodup.length_le_card; rw [Walk.length_support] at hlen; omega⟩
    obtain ⟨a, b, p, hab, hp, hp_eq⟩ :=
      Nat.sSup_mem (⟨p₀.length, a₀, b₀, p₀, hab₀, hp₀, rfl⟩ : P.Nonempty) hPbdd
    have hmax : ∀ (a' b' : H.edges) (q : H.leviGraph.Walk (Sum.inr a') (Sum.inr b')),
        a' ≠ b' → q.IsPath → q.length ≤ p.length :=
      fun a' b' q hne hq ↦ hp_eq ▸ le_csSup hPbdd ⟨a', b', q, hne, hq, rfl⟩
    exact ⟨a.1, b.1, fun h ↦ hab (Subtype.ext h), isLeafEdge_start_of_max_path hH hp hmax,
      isLeafEdge_start_of_max_path hH hp.reverse fun a' b' q hne hq ↦ by
        rw [Walk.length_reverse]; exact hmax a' b' q hne hq⟩
  · push Not at hreach
    have hall : ∀ e ∈ H.edges, IsLeafEdge H e := fun e he ↦ isLeafEdge_iff_forall.mpr
      ⟨he, fun u hu _ _ hdeg _ ↦ False.elim <| by
        obtain ⟨e', he', hne, hue'⟩ := exists_ne_mem_inc_of_two_le_degree he hu hdeg
        let v : H.verts := ⟨u, H.inc_subset_verts he hu⟩
        exact hreach ⟨e, he⟩ ⟨e', he'⟩ (fun h ↦ hne (congrArg Subtype.val h).symm)
          (((H.leviGraph_adj_inr_inl ⟨e, he⟩ v).mpr hu).reachable.trans
            ((H.leviGraph_adj_inl_inr v ⟨e', he'⟩).mpr hue').reachable)⟩
    obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < H.edges.card)
    exact ⟨e₁, e₂, hne, hall e₁ he₁, hall e₂ he₂⟩
theorem card_filter_isLeafEdge_ge_two {H : MultiHypergraph U E} (hH : IsHyperforest H)
    (hcard : 2 ≤ H.edges.card) :
    2 ≤ (@Finset.filter _ (IsLeafEdge H) (Classical.decPred _) H.edges).card := by
  obtain ⟨e₁, e₂, hne, h₁, h₂⟩ := exists_ne_isLeafEdge hH hcard
  have hm := fun e ↦ @Finset.mem_filter _ (IsLeafEdge H) (Classical.decPred _) H.edges e
  exact Finset.one_lt_card_iff.mpr
    ⟨e₁, e₂, (hm e₁).mpr ⟨h₁.mem_edges, h₁⟩, (hm e₂).mpr ⟨h₂.mem_edges, h₂⟩, hne⟩

/-- Minimum-size leaf-edge `L_e` and a second leaf `e₂ ≠ L_e` (`monomatch.tex:2156`). -/
theorem exists_isLeafEdge_card_le {H : MultiHypergraph U E} (hH : IsHyperforest H)
    (hcard : 2 ≤ H.edges.card) : ∃ L_e : E, IsLeafEdge H L_e ∧
      (∀ e' ∈ H.edges, IsLeafEdge H e' → (H.inc L_e).card ≤ (H.inc e').card) ∧
      ∃ e₂ : E, e₂ ≠ L_e ∧ IsLeafEdge H e₂ ∧ (H.inc L_e).card ≤ (H.inc e₂).card := by
  classical
  let leaves := @Finset.filter _ (IsLeafEdge H) (Classical.decPred _) H.edges
  have hge2 : 2 ≤ leaves.card := card_filter_isLeafEdge_ge_two hH hcard
  obtain ⟨L_e, hL_mem, hL_min⟩ :=
    Finset.exists_min_image leaves (fun e ↦ (H.inc e).card) (Finset.card_pos.mp (by omega))
  have hm := fun e ↦ @Finset.mem_filter _ (IsLeafEdge H) (Classical.decPred _) H.edges e
  have hmin : ∀ e' ∈ H.edges, IsLeafEdge H e' → (H.inc L_e).card ≤ (H.inc e').card :=
    fun e' he' hl ↦ hL_min e' ((hm e').mpr ⟨he', hl⟩)
  obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hL_mem]; omega : 0 < (leaves.erase L_e).card)
  obtain ⟨hne, he₂_mem⟩ := Finset.mem_erase.mp he₂; have hl₂ := ((hm e₂).mp he₂_mem).2
  exact ⟨L_e, ((hm L_e).mp hL_mem).2, hmin, e₂, hne, hl₂, hmin e₂ hl₂.mem_edges hl₂⟩

/-- Deleting a single hyperedge `e₀` from `H` while preserving `H.verts`. -/
noncomputable def eraseEdge (H : MultiHypergraph U E) (e₀ : E) : MultiHypergraph U E :=
  ⟨H.verts, @Finset.erase _ (Classical.decEq E) H.edges e₀,
    fun e ↦ @ite _ (e = e₀) (Classical.decEq E e e₀) ∅ (H.inc e),
    fun e he ↦ by
      obtain ⟨hne, hm⟩ := (@Finset.mem_erase _ (Classical.decEq E) e e₀ H.edges).mp he
      simp [hne, H.inc_subset_verts hm],
    fun e he ↦ by
      split_ifs with h; · rfl
      exact H.inc_eq_empty_of_notMem fun hm ↦
        he ((@Finset.mem_erase _ (Classical.decEq E) e e₀ H.edges).mpr ⟨h, hm⟩)⟩
theorem eraseEdge_def (H : MultiHypergraph U E) (e₀ : E) : (eraseEdge H e₀).verts = H.verts ∧
    (eraseEdge H e₀).edges = @Finset.erase _ (Classical.decEq E) H.edges e₀ ∧
    ∀ e : E, (eraseEdge H e₀).inc e = @ite _ (e = e₀) (Classical.decEq E e e₀) ∅ (H.inc e) := by
  rw [eraseEdge]; exact ⟨rfl, rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem eraseEdge_verts (H : MultiHypergraph U E) (e₀ : E) :
    (eraseEdge H e₀).verts = H.verts := (eraseEdge_def H e₀).1
@[simp, grind =] theorem mem_eraseEdge_edges_iff {H : MultiHypergraph U E} {e₀ e : E} :
    e ∈ (eraseEdge H e₀).edges ↔ e ≠ e₀ ∧ e ∈ H.edges := by
  rw [(eraseEdge_def H e₀).2.1]; exact @Finset.mem_erase _ (Classical.decEq E) e e₀ H.edges
theorem card_eraseEdge_edges {H : MultiHypergraph U E} {e₀ : E} (he₀ : e₀ ∈ H.edges) :
    (eraseEdge H e₀).edges.card = H.edges.card - 1 :=
  (eraseEdge_def H e₀).2.1 ▸ @Finset.card_erase_of_mem _ H.edges e₀ (Classical.decEq E) he₀
@[simp, grind =] theorem eraseEdge_inc_self (H : MultiHypergraph U E) (e₀ : E) :
    (eraseEdge H e₀).inc e₀ = ∅ := by rw [(eraseEdge_def H e₀).2.2]; simp
theorem eraseEdge_inc_of_ne {H : MultiHypergraph U E} {e₀ e : E} (hne : e ≠ e₀) :
    (eraseEdge H e₀).inc e = H.inc e := by rw [(eraseEdge_def H e₀).2.2]; simp [hne]
theorem isSubhypergraph_eraseEdge (H : MultiHypergraph U E) (e₀ : E) :
    (eraseEdge H e₀).IsSubhypergraph H := ⟨by simp, fun _ he ↦ (mem_eraseEdge_edges_iff.mp he).2,
  fun _ he ↦ eraseEdge_inc_of_ne (mem_eraseEdge_edges_iff.mp he).1⟩
theorem IsHyperforest.eraseEdge {H : MultiHypergraph U E} (hH : IsHyperforest H) (e₀ : E) :
    IsHyperforest (Papers.arxiv_2509_10679.eraseEdge H e₀) :=
  hH.of_isSubhypergraph (isSubhypergraph_eraseEdge H e₀)

/-- Leaf-merging: delete `e₁` and adjoin `e₁ \ {link(e₁)}` to `e₂` (`monomatch.tex:2221`). -/
noncomputable def mergeLeafEdge (H : MultiHypergraph U E) (e₁ e₂ : E)
    (he₁ : (H.inc e₁).Nonempty) : MultiHypergraph U E :=
  ⟨H.verts, @Finset.erase _ (Classical.decEq E) H.edges e₁,
    fun e ↦ @ite _ (e = e₁) (Classical.dec _) ∅ (@ite _ (e = e₂ ∧ e₂ ∈ H.edges) (Classical.dec _)
      (@Finset.filter _ (fun u ↦ u ∈ H.inc e₂ ∨ (u ≠ linkVert H e₁ he₁ ∧ u ∈ H.inc e₁))
        (Classical.decPred _) H.verts) (H.inc e)),
    fun e he ↦ by
      obtain ⟨_, hm⟩ := (@Finset.mem_erase _ (Classical.decEq E) e e₁ H.edges).mp he; split_ifs
      · exact Finset.empty_subset _
      · exact @Finset.filter_subset _ _ (Classical.decPred _) H.verts
      · exact H.inc_subset_verts hm,
    fun e he ↦ by
      split_ifs with h₁ h₂
      · rfl
      · exact absurd ((@Finset.mem_erase _ (Classical.decEq E) e e₁ H.edges).mpr
          ⟨h₁, h₂.1 ▸ h₂.2⟩) he
      · exact H.inc_eq_empty_of_notMem fun hm ↦
          he ((@Finset.mem_erase _ (Classical.decEq E) e e₁ H.edges).mpr ⟨h₁, hm⟩)⟩
theorem mergeLeafEdge_def (H : MultiHypergraph U E) (e₁ e₂ : E) (he₁ : (H.inc e₁).Nonempty) :
    (mergeLeafEdge H e₁ e₂ he₁).verts = H.verts ∧
      (mergeLeafEdge H e₁ e₂ he₁).edges = @Finset.erase _ (Classical.decEq E) H.edges e₁ := by
  rw [mergeLeafEdge]; exact ⟨rfl, rfl⟩
@[simp, grind =] theorem mergeLeafEdge_verts (H : MultiHypergraph U E) (e₁ e₂ : E)
    (he₁ : (H.inc e₁).Nonempty) : (mergeLeafEdge H e₁ e₂ he₁).verts = H.verts :=
  (mergeLeafEdge_def H e₁ e₂ he₁).1
@[simp, grind =] theorem mem_mergeLeafEdge_edges_iff {H : MultiHypergraph U E} {e₁ e₂ e : E}
    {he₁ : (H.inc e₁).Nonempty} :
    e ∈ (mergeLeafEdge H e₁ e₂ he₁).edges ↔ e ≠ e₁ ∧ e ∈ H.edges :=
  (mergeLeafEdge_def H e₁ e₂ he₁).2 ▸ @Finset.mem_erase _ (Classical.decEq E) e e₁ H.edges
@[simp, grind =] theorem card_mergeLeafEdge_edges (H : MultiHypergraph U E) (e₁ e₂ : E)
    (he₁ : (H.inc e₁).Nonempty) : (mergeLeafEdge H e₁ e₂ he₁).edges.card = H.edges.card - 1 := by
  have ⟨_, hu₀⟩ := he₁; exact (mergeLeafEdge_def H e₁ e₂ he₁).2 ▸
    @Finset.card_erase_of_mem _ H.edges e₁ (Classical.decEq E) (H.mem_edges_of_mem_inc hu₀)
@[simp, grind =] theorem mem_mergeLeafEdge_inc_iff {H : MultiHypergraph U E} {e₁ e₂ e : E}
    {he₁ : (H.inc e₁).Nonempty} {u : U} : u ∈ (mergeLeafEdge H e₁ e₂ he₁).inc e ↔ e ≠ e₁ ∧
      (u ∈ H.inc e ∨ (e = e₂ ∧ e₂ ∈ H.edges ∧ u ≠ linkVert H e₁ he₁ ∧ u ∈ H.inc e₁)) := by
  rw [mergeLeafEdge]; dsimp only; split_ifs with h₁ h₂
  · simp [h₁]
  · rw [@Finset.mem_filter _ _ (Classical.decPred _) H.verts u]; rcases h₂ with ⟨rfl, he₂⟩
    exact ⟨fun ⟨_, h⟩ ↦ ⟨h₁, h.imp_right fun hm ↦ ⟨rfl, he₂, hm⟩⟩,
      fun ⟨_, h⟩ ↦ ⟨h.elim H.mem_verts_of_mem_inc fun hm ↦ H.mem_verts_of_mem_inc hm.2.2.2,
        h.imp_right fun hm ↦ hm.2.2⟩⟩
  · exact ⟨fun h ↦ ⟨h₁, Or.inl h⟩, fun ⟨_, h⟩ ↦ h.elim id fun hm ↦ absurd ⟨hm.1, hm.2.1⟩ h₂⟩
@[simp, grind =] theorem mergeLeafEdge_inc_first (H : MultiHypergraph U E) (e₁ e₂ : E)
    (he₁ : (H.inc e₁).Nonempty) : (mergeLeafEdge H e₁ e₂ he₁).inc e₁ = ∅ := by ext u; simp
theorem mergeLeafEdge_inc_second [DecidableEq U] {H : MultiHypergraph U E} {e₁ e₂ : E}
    (he₁ : (H.inc e₁).Nonempty) (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂) :
    (mergeLeafEdge H e₁ e₂ he₁).inc e₂ = H.inc e₂ ∪ (H.inc e₁).erase (linkVert H e₁ he₁) := by
  ext u; simp [he₂, hne.symm]
theorem mergeLeafEdge_inc_of_ne {H : MultiHypergraph U E} {e₁ e₂ e : E}
    (he₁ : (H.inc e₁).Nonempty) (hne₁ : e ≠ e₁) (hne₂ : e ≠ e₂) :
    (mergeLeafEdge H e₁ e₂ he₁).inc e = H.inc e := by ext u; simp [hne₁, hne₂]

/-- Merging `e₁` into `e₂` preserves `IsHyperforest` (`monomatch.tex:2221-2225`). -/
theorem IsHyperforest.mergeLeafEdge {H : MultiHypergraph U E} {e₁ e₂ : E} (hH : IsHyperforest H)
    (hleaf : IsLeafEdge H e₁) (he₁ : (H.inc e₁).Nonempty) :
    IsHyperforest (Papers.arxiv_2509_10679.mergeLeafEdge H e₁ e₂ he₁) := by
  classical
  let H' := Papers.arxiv_2509_10679.mergeLeafEdge H e₁ e₂ he₁
  let L' := (H.inc e₁).erase (linkVert H e₁ he₁)
  rw [isHyperforest_iff_ambientLevi] at hH ⊢; intro _ c hc
  have hnot_L : ∀ u ∈ L', (Sum.inl u : U ⊕ E) ∉ c.support := fun u hu hsupp ↦ by
    obtain ⟨y₁, y₂, hne_y, _, _, ha₁, ha₂⟩ := exists_two_adj_of_mem_cycle hc hsupp
    have hnb : ∀ z : U ⊕ E, (ambientLevi H').Adj (Sum.inl u) z → z = Sum.inr e₂ := by
      rintro (_ | e) hadj; · exact False.elim hadj
      obtain ⟨h₁, hH_inc | ⟨rfl, _⟩⟩ := mem_mergeLeafEdge_inc_iff.mp hadj
      · exact False.elim (Finset.disjoint_left.mp
          (disjoint_erase_linkVert_of_ne he₁ hleaf h₁) hu hH_inc)
      · rfl
    exact hne_y ((hnb y₁ ha₁).trans (hnb y₂ ha₂).symm)
  have hsub : ∀ d ∈ c.edges, d ∈ (ambientLevi H).edgeSet := fun d hd ↦ by
    have hadj : d ∈ (ambientLevi H').edgeSet := c.edges_subset_edgeSet hd
    induction d using Sym2.ind with | _ a b =>
    have ha := c.fst_mem_support_of_mem_edges hd
    have hb := c.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hd)
    cases a <;> cases b <;> [exact False.elim hadj;
      exact (mem_mergeLeafEdge_inc_iff.mp hadj).2.resolve_right fun h ↦
        hnot_L _ (Finset.mem_erase.mpr h.2.2) ha;
      exact (mem_mergeLeafEdge_inc_iff.mp hadj).2.resolve_right fun h ↦
        hnot_L _ (Finset.mem_erase.mpr h.2.2) hb; exact False.elim hadj]
  exact hH (c.transfer (ambientLevi H) hsub) (hc.transfer hsub)
end Hyperforest

/-! ### 2. Trace Restriction, Hypergraph Surplus, Lemma 3.1, and Half-Sum Bound -/

section Surplus
variable {U E E' EX EY : Type*}

/-- Trace restriction $\mathcal{H}[S]$ on a subset $S$ (`monomatch.tex:1617`). -/
noncomputable def restrictVerts (H : MultiHypergraph U E) (S : Finset U) : MultiHypergraph U E :=
  ⟨@Finset.filter _ (· ∈ S) (Classical.decPred _) H.verts, H.edges,
    fun e ↦ @Finset.filter _ (· ∈ S) (Classical.decPred _) (H.inc e),
    fun e he _ hu ↦ by
      obtain ⟨hu₁, hu₂⟩ := (@Finset.mem_filter _ (· ∈ S) (Classical.decPred _) (H.inc e) _).mp hu
      exact (@Finset.mem_filter _ (· ∈ S) (Classical.decPred _) H.verts _).mpr
        ⟨H.inc_subset_verts he hu₁, hu₂⟩,
    fun e he ↦ by
      rw [H.inc_eq_empty_of_notMem he]
      exact @Finset.filter_empty _ (· ∈ S) (Classical.decPred _)⟩
theorem restrictVerts_def (H : MultiHypergraph U E) (S : Finset U) :
    (restrictVerts H S).verts = @Finset.filter _ (· ∈ S) (Classical.decPred _) H.verts ∧
      (restrictVerts H S).edges = H.edges ∧ ∀ e : E, (restrictVerts H S).inc e =
        @Finset.filter _ (· ∈ S) (Classical.decPred _) (H.inc e) := by
  rw [restrictVerts]; exact ⟨rfl, rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem mem_restrictVerts_verts_iff {H : MultiHypergraph U E} {S : Finset U}
    {u : U} : u ∈ (restrictVerts H S).verts ↔ u ∈ H.verts ∧ u ∈ S :=
  (restrictVerts_def H S).1 ▸ @Finset.mem_filter _ (· ∈ S) (Classical.decPred _) H.verts u
theorem restrictVerts_verts [DecidableEq U] (H : MultiHypergraph U E) (S : Finset U) :
    (restrictVerts H S).verts = H.verts ∩ S := by ext u; simp
@[simp, grind =] theorem restrictVerts_edges (H : MultiHypergraph U E) (S : Finset U) :
    (restrictVerts H S).edges = H.edges := (restrictVerts_def H S).2.1
@[simp, grind =] theorem mem_restrictVerts_inc_iff {H : MultiHypergraph U E} {S : Finset U}
    {e : E} {u : U} : u ∈ (restrictVerts H S).inc e ↔ u ∈ H.inc e ∧ u ∈ S :=
  (restrictVerts_def H S).2.2 e ▸ @Finset.mem_filter _ (· ∈ S) (Classical.decPred _) (H.inc e) u
theorem restrictVerts_inc [DecidableEq U] (H : MultiHypergraph U E) (S : Finset U) (e : E) :
    (restrictVerts H S).inc e = H.inc e ∩ S := by ext u; simp
theorem IsHyperforest.restrictVerts {H : MultiHypergraph U E} (hH : IsHyperforest H)
    (S : Finset U) : IsHyperforest (Papers.arxiv_2509_10679.restrictVerts H S) :=
  hH.of_injective_inc_subset (fun e ↦ ⟨e.1, by simpa using e.2⟩)
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : H.edges ↦ x.1) h))
    fun _ _ hu ↦ (mem_restrictVerts_inc_iff.mp hu).1
/-- Transfer of `IsHyperforest (restrictVerts H S)` along an injective edge map. -/
theorem isHyperforest_of_injective_sub_restrictVerts [DecidableEq U] {H : MultiHypergraph U E}
    {S : Finset U} {H' : MultiHypergraph U E'} (hH : IsHyperforest (restrictVerts H S))
    (f : H'.edges → H.edges) (hf : Function.Injective f)
    (hinc : ∀ e' : H'.edges, H'.inc e'.1 ⊆ H.inc (f e').1 ∩ S) : IsHyperforest H' :=
  hH.of_injective_inc_subset (fun e' ↦ ⟨(f e').1, by simp⟩)
    (fun _ _ h ↦ hf (Subtype.ext (congrArg (fun x : (restrictVerts H S).edges ↦ x.1) h)))
    fun e' _ hu ↦ mem_restrictVerts_inc_iff.mpr (Finset.mem_inter.mp (hinc e' hu))

/-- Hypergraph surplus $\sigma_{\mathcal{X}, \mathcal{Y}}(T)$ (`monomatch.tex:1598-1602`). -/
noncomputable def hypergraphSurplus (X : MultiHypergraph U EX) (Y : MultiHypergraph U EY)
    (T : Finset U) : ℤ :=
  (∑ e ∈ X.edges, (((@Finset.filter _ (· ∈ X.inc e) (Classical.decPred _) T).card / 2 : ℕ) : ℤ)) +
    (∑ f ∈ Y.edges, ((@Finset.filter _ (· ∈ Y.inc f) (Classical.decPred _) T).card : ℤ)) - T.card
theorem hypergraphSurplus_def (X : MultiHypergraph U EX) (Y : MultiHypergraph U EY)
    (T : Finset U) : hypergraphSurplus X Y T =
      (∑ e ∈ X.edges,
        (((@Finset.filter _ (· ∈ X.inc e) (Classical.decPred _) T).card / 2 : ℕ) : ℤ)) +
        (∑ f ∈ Y.edges, ((@Finset.filter _ (· ∈ Y.inc f) (Classical.decPred _) T).card : ℤ)) -
        (T.card : ℤ) := by rw [hypergraphSurplus]
theorem hypergraphSurplus_apply [DecidableEq U] (X : MultiHypergraph U EX)
    (Y : MultiHypergraph U EY) (T : Finset U) : hypergraphSurplus X Y T =
      (∑ e ∈ X.edges, (((T ∩ X.inc e).card / 2 : ℕ) : ℤ)) +
        (∑ f ∈ Y.edges, ((T ∩ Y.inc f).card : ℤ)) - (T.card : ℤ) := by
  rw [hypergraphSurplus_def]; have hflt : ∀ S : Finset U,
      @Finset.filter _ (· ∈ S) (Classical.decPred _) T = T ∩ S :=
    fun S ↦ by ext u; simp [@Finset.mem_filter _ (· ∈ S) (Classical.decPred _) T u]
  simp_rw [hflt]
@[simp, grind =] theorem hypergraphSurplus_empty (X : MultiHypergraph U EX)
    (Y : MultiHypergraph U EY) : hypergraphSurplus X Y ∅ = 0 := by
  classical
  rw [hypergraphSurplus_apply]; simp

/-- $\sigma$-maximality of $T \subseteq U$ (`monomatch.tex:1603-1605`). -/
def IsSurplusMaximal (X : MultiHypergraph U EX) (Y : MultiHypergraph U EY)
    (T : Finset U) : Prop :=
  (∀ S : Finset U, hypergraphSurplus X Y S ≤ hypergraphSurplus X Y T) ∧
    ∀ T' : Finset U, T ⊂ T' → hypergraphSurplus X Y T' < hypergraphSurplus X Y T
theorem isSurplusMaximal_def (X : MultiHypergraph U EX) (Y : MultiHypergraph U EY)
    (T : Finset U) : IsSurplusMaximal X Y T =
      ((∀ S : Finset U, hypergraphSurplus X Y S ≤ hypergraphSurplus X Y T) ∧
        ∀ T' : Finset U, T ⊂ T' → hypergraphSurplus X Y T' < hypergraphSurplus X Y T) := by
  rw [IsSurplusMaximal]
@[simp, grind =] theorem isSurplusMaximal_iff {X : MultiHypergraph U EX}
    {Y : MultiHypergraph U EY} {T : Finset U} : IsSurplusMaximal X Y T ↔
      (∀ S : Finset U, hypergraphSurplus X Y S ≤ hypergraphSurplus X Y T) ∧
        ∀ T' : Finset U, T ⊂ T' → hypergraphSurplus X Y T' < hypergraphSurplus X Y T := by
  rw [IsSurplusMaximal]
theorem IsSurplusMaximal.le {X : MultiHypergraph U EX} {Y : MultiHypergraph U EY}
    {T : Finset U} (h : IsSurplusMaximal X Y T) (S : Finset U) :
    hypergraphSurplus X Y S ≤ hypergraphSurplus X Y T := (isSurplusMaximal_iff.mp h).1 S
theorem IsSurplusMaximal.lt_of_ssubset {X : MultiHypergraph U EX}
    {Y : MultiHypergraph U EY} {T T' : Finset U} (h : IsSurplusMaximal X Y T) (hss : T ⊂ T') :
    hypergraphSurplus X Y T' < hypergraphSurplus X Y T := (isSurplusMaximal_iff.mp h).2 T' hss
theorem IsSurplusMaximal.nonneg {X : MultiHypergraph U EX} {Y : MultiHypergraph U EY}
    {T : Finset U} (h : IsSurplusMaximal X Y T) : 0 ≤ hypergraphSurplus X Y T := by
  simpa using h.le ∅
/-- Every finite vertex set admits at least one $\sigma$-maximal subset. -/
theorem exists_isSurplusMaximal [Finite U] (X : MultiHypergraph U EX)
    (Y : MultiHypergraph U EY) : ∃ T : Finset U, IsSurplusMaximal X Y T := by
  classical
  cases nonempty_fintype U
  let sc (S : Finset U) : ℤ := (Fintype.card U + 1 : ℤ) * hypergraphSurplus X Y S + S.card
  obtain ⟨T, _, hT⟩ := Finset.exists_max_image Finset.univ sc ⟨∅, Finset.mem_univ ∅⟩
  have hTu : (T.card : ℤ) ≤ Fintype.card U := Nat.cast_le.mpr (Finset.card_le_univ T)
  refine ⟨T, isSurplusMaximal_iff.mpr ⟨fun S ↦ ?_, fun T' hs ↦ ?_⟩⟩
  · have hS := hT S (Finset.mem_univ S); have h0 : (0 : ℤ) ≤ S.card := Nat.cast_nonneg _
    change sc S ≤ sc T at hS; dsimp only [sc] at hS; nlinarith
  · have hT' := hT T' (Finset.mem_univ T')
    have hlt : (T.card : ℤ) < T'.card := Nat.cast_lt.mpr (Finset.card_lt_card hs)
    change sc T' ≤ sc T at hT'; dsimp only [sc] at hT'; nlinarith
theorem hypergraphSurplus_lt_zero_of_isSurplusMaximal_empty
    {X : MultiHypergraph U EX} {Y : MultiHypergraph U EY} (hempty : IsSurplusMaximal X Y ∅)
    {T : Finset U} (hT : T.Nonempty) : hypergraphSurplus X Y T < 0 := by
  obtain ⟨u, hu⟩ := hT
  simpa using hempty.lt_of_ssubset ⟨Finset.empty_subset T, fun h ↦ Finset.notMem_empty u (h hu)⟩
theorem eq_empty_of_isSurplusMaximal_empty {X : MultiHypergraph U EX}
    {Y : MultiHypergraph U EY} (hempty : IsSurplusMaximal X Y ∅) {T : Finset U}
    (hT : IsSurplusMaximal X Y T) : T = ∅ := by
  by_contra hne; have := hT.nonneg
  have := hypergraphSurplus_lt_zero_of_isSurplusMaximal_empty hempty
    (Finset.nonempty_iff_ne_empty.mpr hne); omega
private lemma card_insert_inter [DecidableEq U] {T S : Finset U} {z : U} (hz : z ∉ T) :
    (insert z T ∩ S).card = (T ∩ S).card + if z ∈ S then 1 else 0 := by
  split_ifs with h
  · rw [Finset.insert_inter_of_mem h,
      Finset.card_insert_of_notMem fun hm ↦ hz (Finset.mem_inter.mp hm).1]
  · rw [Finset.insert_inter_of_notMem h, add_zero]
theorem IsSurplusMaximal.inc_subset_of_mem_right {X : MultiHypergraph U EX}
    {Y : MultiHypergraph U EY} {T : Finset U} (hmax : IsSurplusMaximal X Y T) {f : EY}
    (hf : f ∈ Y.edges) : Y.inc f ⊆ T := by
  classical
  by_contra hnot; obtain ⟨y, hy_inc, hy_not⟩ := Finset.not_subset.mp hnot
  have hlt := hmax.lt_of_ssubset (Finset.ssubset_insert hy_not)
  have hX := Finset.sum_le_sum fun e (_ : e ∈ X.edges) ↦ show
      (((T ∩ X.inc e).card / 2 : ℕ) : ℤ) ≤ (((insert y T ∩ X.inc e).card / 2 : ℕ) : ℤ) from
    Nat.cast_le.mpr (Nat.div_le_div_right
      (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert y T))))
  have hY := Finset.sum_le_sum fun f' (_ : f' ∈ Y.edges) ↦ show
      ((T ∩ Y.inc f').card : ℤ) + (if f' = f then 1 else 0) ≤
        ((insert y T ∩ Y.inc f').card : ℤ) by
    rw [card_insert_inter hy_not]; split_ifs with heq hmem <;>
      [omega; exact absurd (heq ▸ hy_inc) hmem; omega; omega]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Y.edges f, ite_eq_left_iff.mpr fun h ↦
    False.elim (h hf)] at hY
  rw [hypergraphSurplus_apply, hypergraphSurplus_apply, Finset.card_insert_of_notMem hy_not,
    Nat.cast_add, Nat.cast_one] at hlt; linarith
theorem IsSurplusMaximal.inc_subset_or_even_inter [DecidableEq U]
    {X : MultiHypergraph U EX} {Y : MultiHypergraph U EY} {T : Finset U}
    (hmax : IsSurplusMaximal X Y T) {e : EX} (he : e ∈ X.edges) :
    X.inc e ⊆ T ∨ Even (T ∩ X.inc e).card := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨hnsub, hodd⟩ := hnot
  obtain ⟨x, hx_inc, hx_not⟩ := Finset.not_subset.mp hnsub
  have hlt := hmax.lt_of_ssubset (Finset.ssubset_insert hx_not)
  have hmod := Nat.odd_iff.mp hodd
  have hX := Finset.sum_le_sum fun e' (_ : e' ∈ X.edges) ↦ show
      (((T ∩ X.inc e').card / 2 : ℕ) : ℤ) + (if e' = e then 1 else 0) ≤
        (((insert x T ∩ X.inc e').card / 2 : ℕ) : ℤ) by
    rw [card_insert_inter hx_not]; split_ifs with heq hmem
    · subst heq; exact_mod_cast (by omega :
        (T ∩ X.inc e').card / 2 + 1 ≤ ((T ∩ X.inc e').card + 1) / 2)
    · exact absurd (heq ▸ hx_inc) hmem
    · simp only [add_zero, Nat.cast_le]; omega
    · simp only [add_zero, Nat.cast_le]; omega
  have hY := Finset.sum_le_sum fun f (_ : f ∈ Y.edges) ↦ show
      ((T ∩ Y.inc f).card : ℤ) ≤ ((insert x T ∩ Y.inc f).card : ℤ) from Nat.cast_le.mpr
    (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert x T)))
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' X.edges e, ite_eq_left_iff.mpr fun h ↦
    False.elim (h he)] at hX
  rw [hypergraphSurplus_apply, hypergraphSurplus_apply, Finset.card_insert_of_notMem hx_not,
    Nat.cast_add, Nat.cast_one] at hlt; linarith

private def sumSign : U ⊕ E → ℤ | Sum.inl _ => 1 | Sum.inr _ => -1
private lemma two_mul_tail_map_sumSign {H : MultiHypergraph U E} {x y : U ⊕ E}
    (p : (ambientLevi H).Walk x y) :
    2 * (p.support.tail.map sumSign).sum = sumSign y - sumSign x := by
  induction p with | nil => simp | @cons a b _ hadj q ih =>
    have htail : (Walk.cons hadj q).support.tail = b :: q.support.tail := by cases q <;> rfl
    have hopp : sumSign b = -sumSign a := by
      cases a <;> cases b <;> [exact False.elim hadj; rfl; rfl; exact False.elim hadj]
    rw [htail, List.map_cons, List.sum_cons, mul_add]; linarith
private lemma list_sum_sumSign (l : List (U ⊕ E)) : (l.map sumSign).sum =
    ((l.filterMap fun | Sum.inl u => some u | Sum.inr _ => none).length : ℤ) -
      ((l.filterMap fun | Sum.inl _ => none | Sum.inr e => some e).length : ℤ) := by
  induction l with | nil => simp | cons z _ ih => cases z <;> simp [sumSign, ih] <;> omega
theorem IsSurplusMaximal.isHyperforest_restrictVerts_compl [Fintype U] [DecidableEq U]
    {X : MultiHypergraph U EX} {Y : MultiHypergraph U EY} {T : Finset U}
    (hmax : IsSurplusMaximal X Y T) : IsHyperforest (restrictVerts X (Finset.univ \ T)) := by
  classical
  rw [isHyperforest_iff_ambientLevi]; intro z₀ c hc
  let lu := c.support.tail.filterMap fun | Sum.inl u => some u | Sum.inr _ => none
  let le := c.support.tail.filterMap fun | Sum.inl _ => none | Sum.inr e => some e
  let L : Finset U := lu.toFinset; let Ec : Finset EX := le.toFinset
  have htail : ∀ z : U ⊕ EX, z ∈ c.support.tail ↔ z ∈ c.support := by
    rcases c with _ | ⟨_, q⟩; · exact absurd Walk.Nil.nil hc.not_nil
    intro z; simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hz ↦ hz ▸ q.end_mem_support) id⟩
  have hmem_L : ∀ u, u ∈ L ↔ (Sum.inl u : U ⊕ EX) ∈ c.support := fun u ↦ by simp [L, lu, htail]
  have hmem_Ec : ∀ e, e ∈ Ec ↔ (Sum.inr e : U ⊕ EX) ∈ c.support := fun e ↦ by simp [Ec, le, htail]
  have hcard_eq : L.card = Ec.card := by
    have hnd_u : lu.Nodup := hc.support_nodup.filterMap fun a b ↦ by
      cases a <;> cases b <;> simp [eq_comm]
    have hnd_e : le.Nodup := hc.support_nodup.filterMap fun a b ↦ by
      cases a <;> cases b <;> simp [eq_comm]
    have := two_mul_tail_map_sumSign c; have := list_sum_sumSign c.support.tail
    dsimp only [L, Ec]; rw [List.toFinset_card_of_nodup hnd_u, List.toFinset_card_of_nodup hnd_e]
    dsimp only [lu, le]; omega
  obtain ⟨u₀, hu₀_s⟩ := exists_inl_mem_cycle hc; have hu₀ := (hmem_L u₀).mpr hu₀_s
  have hdisj_TL : Disjoint T L := Finset.disjoint_left.mpr fun u huT huL ↦ by
    obtain ⟨y, _, _, _, _, ha, _⟩ := exists_two_adj_of_mem_cycle hc ((hmem_L u).mp huL)
    cases y <;> [exact ha; exact (Finset.mem_sdiff.mp (mem_restrictVerts_inc_iff.mp ha).2).2 huT]
  let T0 := T ∪ L; have hlt := hmax.lt_of_ssubset ⟨Finset.subset_union_left,
    fun hs ↦ Finset.disjoint_right.mp hdisj_TL hu₀ (hs (Finset.mem_union_right T hu₀))⟩
  have hEc_two : ∀ e ∈ Ec, 2 ≤ (L ∩ X.inc e).card := fun e he ↦ by
    obtain ⟨y₁, y₂, hne, hs₁, hs₂, ha₁, ha₂⟩ := exists_two_adj_of_mem_cycle hc ((hmem_Ec e).mp he)
    rcases y₁ with u₁ | _; swap; · exact False.elim ha₁
    rcases y₂ with u₂ | _; swap; · exact False.elim ha₂
    exact Finset.one_lt_card_iff.mpr ⟨u₁, u₂,
      Finset.mem_inter.mpr ⟨(hmem_L u₁).mpr hs₁, (mem_restrictVerts_inc_iff.mp ha₁).1⟩,
      Finset.mem_inter.mpr ⟨(hmem_L u₂).mpr hs₂, (mem_restrictVerts_inc_iff.mp ha₂).1⟩,
      fun h ↦ hne (congrArg Sum.inl h)⟩
  have hX : (∑ e ∈ X.edges, (((T ∩ X.inc e).card / 2 : ℕ) : ℤ)) + (Ec.card : ℤ) ≤
      ∑ e ∈ X.edges, (((T0 ∩ X.inc e).card / 2 : ℕ) : ℤ) := by
    have hsum := Finset.sum_le_sum fun e (_ : e ∈ X.edges) ↦ show
        (((T ∩ X.inc e).card / 2 : ℕ) : ℤ) + (if e ∈ Ec then 1 else 0) ≤
          (((T0 ∩ X.inc e).card / 2 : ℕ) : ℤ) by
      have hce : (T0 ∩ X.inc e).card = (T ∩ X.inc e).card + (L ∩ X.inc e).card := by
        rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
          (hdisj_TL.mono Finset.inter_subset_left Finset.inter_subset_left)]
      split_ifs with heEc
      · have := hEc_two e heEc
        exact_mod_cast (by omega : (T ∩ X.inc e).card / 2 + 1 ≤ (T0 ∩ X.inc e).card / 2)
      · simp only [add_zero, Nat.cast_le]; omega
    have hEc_sub : Ec ⊆ X.edges := fun e he ↦ by
      have hpos : 0 < (L ∩ X.inc e).card := by have := hEc_two e he; omega
      exact X.mem_edges_of_mem_inc (Finset.mem_inter.mp (Finset.card_pos.mp hpos).choose_spec).2
    rwa [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hEc_sub] at hsum
  have hY : (∑ f ∈ Y.edges, ((T ∩ Y.inc f).card : ℤ)) ≤
      ∑ f ∈ Y.edges, ((T0 ∩ Y.inc f).card : ℤ) := Finset.sum_le_sum fun _ _ ↦ Nat.cast_le.mpr
    (Finset.card_le_card (Finset.inter_subset_inter_right Finset.subset_union_left))
  rw [hypergraphSurplus_apply, hypergraphSurplus_apply, Finset.card_union_of_disjoint hdisj_TL,
    hcard_eq, Nat.cast_add] at hlt; linarith

/-- **Lemma 3.1 (`\label{lem:sigma}`, `monomatch.tex:1609-1649`)**: $\sigma$-maximal set. -/
theorem lem_sigma_maximal [Fintype U] [DecidableEq U] {X : MultiHypergraph U EX}
    {Y : MultiHypergraph U EY} {T : Finset U} (hmax : IsSurplusMaximal X Y T) :
    (∀ f ∈ Y.edges, Y.inc f ⊆ T) ∧ (∀ e ∈ X.edges, X.inc e ⊆ T ∨ Even (T ∩ X.inc e).card) ∧
      IsHyperforest (restrictVerts X (Finset.univ \ T)) :=
  ⟨fun _ hf ↦ hmax.inc_subset_of_mem_right hf, fun _ he ↦ hmax.inc_subset_or_even_inter he,
    hmax.isHyperforest_restrictVerts_compl⟩

/-- **Hyperforest half-sum bound** (`monomatch.tex:1770-1800`): $s_{\mathcal{H}}(S) < |S|$. -/
theorem hyperforest_sum_half_lt_card [DecidableEq U] {H : MultiHypergraph U E}
    (hH : IsHyperforest H) {S : Finset U} (hS : S.Nonempty) :
    (∑ e ∈ H.edges, (S ∩ H.inc e).card / 2) < S.card := by
  classical
  induction hn : H.edges.card using Nat.strong_induction_on generalizing H S with
  | ind n ih =>
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS; rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · rw [Finset.card_eq_zero.mp hn, Finset.sum_empty]; omega
      · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hn; rw [he, Finset.sum_singleton]
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := H.inc e)); omega
    · obtain ⟨L_e, _, _, hleaf, _⟩ := exists_ne_isLeafEdge hH (hn ▸ hn2)
      let H' := eraseEdge H L_e; have hL_mem : L_e ∈ H.edges := hleaf.mem_edges
      have hsplit : H.edges = insert L_e H'.edges := by
        ext e; by_cases h : e = L_e <;> simp [h, H', hL_mem]
      let L' := if heL : (H.inc L_e).Nonempty then (H.inc L_e).erase (linkVert H L_e heL) else ∅
      have hsc : (∑ e ∈ H'.edges, (S ∩ H.inc e).card / 2) =
          ∑ e ∈ H'.edges, ((S \ L') ∩ H'.inc e).card / 2 := Finset.sum_congr rfl fun e he ↦ by
        have hd : Disjoint L' (H.inc e) := by
          dsimp only [L']; split_ifs with heL <;>
            [exact disjoint_erase_linkVert_of_ne heL hleaf (mem_eraseEdge_edges_iff.mp he).1;
             exact Finset.disjoint_empty_left _]
        congr 2; rw [eraseEdge_inc_of_ne (mem_eraseEdge_edges_iff.mp he).1]; ext u
        exact ⟨fun h ↦ by simp_all [Finset.disjoint_right.mp hd],
          fun h ↦ by simp only [Finset.mem_inter, Finset.mem_sdiff] at h ⊢; exact ⟨h.1.1, h.2⟩⟩
      rw [hsplit, Finset.sum_insert (by simp [H']), hsc]; by_cases hSd : (S \ L').Nonempty
      · have := ih (n - 1) (by omega) (hH.eraseEdge L_e) hSd (hn ▸ card_eraseEdge_edges hL_mem)
        have := Finset.card_inter_add_card_sdiff S L'
        have hle1 : (S ∩ H.inc L_e).card ≤ (S ∩ L').card + 1 := by
          dsimp only [L']; split_ifs with heL
          · refine (Finset.card_le_card fun u hu ↦ ?_).trans
              (Finset.card_insert_le (linkVert H L_e heL) _)
            obtain ⟨huS, huL⟩ := Finset.mem_inter.mp hu
            by_cases hw : u = linkVert H L_e heL <;> simp [hw, huS, huL]
          · simp [Finset.not_nonempty_iff_eq_empty.mp heL]
        dsimp only [H'] at *; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hSd; simp only [hSd, Finset.empty_inter,
          Finset.card_empty, Nat.zero_div, Finset.sum_const_zero, add_zero]
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := H.inc L_e)); omega
theorem hypergraphSurplus_lt_zero_of_isHyperforest {X : MultiHypergraph U EX}
    {Y : MultiHypergraph U EY} (hX : IsHyperforest X) (hY : ∀ f ∈ Y.edges, Y.inc f = ∅)
    {S : Finset U} (hS : S.Nonempty) : hypergraphSurplus X Y S < 0 := by
  classical
  rw [hypergraphSurplus_apply, Finset.sum_eq_zero (s := Y.edges) fun f hf ↦ by simp [hY f hf]]
  have hlt : (∑ e ∈ X.edges, (((S ∩ X.inc e).card / 2 : ℕ) : ℤ)) < (S.card : ℤ) := by
    exact_mod_cast hyperforest_sum_half_lt_card hX hS
  linarith
theorem isSurplusMaximal_empty_of_isHyperforest {X : MultiHypergraph U EX}
    {Y : MultiHypergraph U EY} (hX : IsHyperforest X) (hY : ∀ f ∈ Y.edges, Y.inc f = ∅) :
    IsSurplusMaximal X Y ∅ := by
  rw [isSurplusMaximal_iff]; refine ⟨fun S ↦ ?_, fun T' hss ↦ ?_⟩
  · by_cases hS : S.Nonempty <;> [exact hypergraphSurplus_empty X Y ▸
      (hypergraphSurplus_lt_zero_of_isHyperforest hX hY hS).le;
      rw [Finset.not_nonempty_iff_eq_empty.mp hS]]
  · exact hypergraphSurplus_empty X Y ▸ hypergraphSurplus_lt_zero_of_isHyperforest hX hY
      (Finset.nonempty_of_ne_empty hss.ne.symm)
theorem isSurplusMaximal_empty_of_isHyperforest_empty {X : MultiHypergraph U EX}
    (hX : IsHyperforest X) :
    IsSurplusMaximal X (MultiHypergraph.empty : MultiHypergraph U EY) ∅ :=
  isSurplusMaximal_empty_of_isHyperforest hX (by simp)
end Surplus

/-! ### 3. Binomial Inequalities for Dissolution and Merging -/

/-- `(eq:bin:1)` (`monomatch.tex:1966`): $\binom{a}{c}+b\binom{a}{c-1}\le\binom{a+b}{c}$. -/
theorem choose_add_ge_add_mul_choose {a b c : ℕ} (hc : 1 ≤ c) :
    a.choose c + b * a.choose (c - 1) ≤ (a + b).choose c := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩; simp only [add_tsub_cancel_right]
  induction b with | zero => simp | succ b ih =>
    have := Nat.choose_le_choose k (Nat.le_add_right a b)
    rw [show a + (b + 1) = (a + b) + 1 by omega, Nat.choose_succ_succ', Nat.succ_mul]; omega
/-- `(eq:bin:2)` (`monomatch.tex:1974`): $\binom{2x+1}{c}\le x\binom{2x+1}{c-1}$ ($c\ge 2$). -/
theorem choose_two_mul_add_one_le {x c : ℕ} (hc : 2 ≤ c) :
    (2 * x + 1).choose c ≤ x * (2 * x + 1).choose (c - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
  apply Nat.le_of_mul_le_mul_right (c := k + 2) _ (Nat.succ_pos (k + 1))
  rw [show k + 2 - 1 = k + 1 from rfl, Nat.choose_succ_right_eq (2 * x + 1) (k + 1)]
  have hf := (show 2 * x + 1 - (k + 1) ≤ x * 2 by omega).trans (Nat.mul_le_mul_left x (by omega))
  exact (Nat.mul_le_mul_left _ (hf : _ ≤ x * (k + 2))).trans_eq (by ring)
/-- **Lemma 3.7 (`\label{lem:binom:bd}`, `monomatch.tex:1956-1991`)**. -/
theorem lem_binom_bd {κ ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 * (2 * κ + 1).choose ℓ ≤ (3 * κ + 1).choose ℓ := by
  have h1 := choose_add_ge_add_mul_choose (a := 2 * κ + 1) (b := κ) (c := ℓ) (by omega)
  have h2 := choose_two_mul_add_one_le (x := κ) (c := ℓ) hℓ
  rw [show 2 * κ + 1 + κ = 3 * κ + 1 by omega] at h1; omega

/-- Auxiliary clique-count difference $\Gamma_y(\ell)$ (`monomatch.tex:2096-2098`). -/
def dissolveGamma (κ y ℓ : ℕ) : ℤ := ((y + 3 * κ + 1).choose ℓ : ℤ) -
  2 * ((y + 2 * κ + 1).choose ℓ : ℤ) + ((y + 1).choose ℓ : ℤ) + (κ : ℤ) * ((y + κ).choose (ℓ - 1))
theorem dissolveGamma_def (κ y ℓ : ℕ) : dissolveGamma κ y ℓ =
    ((y + 3 * κ + 1).choose ℓ : ℤ) - 2 * ((y + 2 * κ + 1).choose ℓ : ℤ) +
      ((y + 1).choose ℓ : ℤ) + (κ : ℤ) * ((y + κ).choose (ℓ - 1) : ℤ) := by rw [dissolveGamma]
@[simp, grind =] theorem dissolveGamma_one (κ y : ℕ) : dissolveGamma κ y 1 = 0 := by
  rw [dissolveGamma_def]; simp only [Nat.sub_self, Nat.choose_one_right, Nat.choose_zero_right]
  push_cast; ring
theorem dissolveGamma_succ_y (κ y m : ℕ) :
    dissolveGamma κ (y + 1) (m + 2) = dissolveGamma κ y (m + 2) + dissolveGamma κ y (m + 1) := by
  rw [dissolveGamma_def, dissolveGamma_def, dissolveGamma_def]
  have hp (n k : ℕ) : (n + 1).choose (k + 1) = n.choose (k + 1) + n.choose k := by
    rw [Nat.choose_succ_succ']; omega
  rw [show m + 2 - 1 = m + 1 from rfl, show m + 1 - 1 = m from rfl,
    show y + 1 + 3 * κ + 1 = (y + 3 * κ + 1) + 1 by omega,
    show y + 1 + 2 * κ + 1 = (y + 2 * κ + 1) + 1 by omega, show y + 1 + κ = (y + κ) + 1 by omega,
    hp (y + 3 * κ + 1) (m + 1), hp (y + 2 * κ + 1) (m + 1), hp (y + 1) (m + 1), hp (y + κ) m]
  push_cast; ring
/-- Non-negativity $\Gamma_y(\ell) \ge 0$ for $\ell \ge 1$ (`monomatch.tex:2101-2131`). -/
theorem dissolveGamma_nonneg {κ y ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 ≤ dissolveGamma κ y ℓ := by
  induction y generalizing ℓ with
  | zero =>
    rcases eq_or_lt_of_le hℓ with rfl | h2; · simp
    rw [dissolveGamma_def]; simp only [zero_add]
    have hbdZ : 2 * ((2 * κ + 1).choose ℓ : ℤ) ≤ ((3 * κ + 1).choose ℓ : ℤ) := by
      exact_mod_cast lem_binom_bd (κ := κ) (ℓ := ℓ) h2
    have := Nat.cast_nonneg (α := ℤ) ((1 : ℕ).choose ℓ)
    have := mul_nonneg (Nat.cast_nonneg (α := ℤ) κ) (Nat.cast_nonneg (κ.choose (ℓ - 1)))
    linarith
  | succ y ih =>
    rcases eq_or_lt_of_le hℓ with rfl | h2; · simp
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
    rw [dissolveGamma_succ_y]; exact add_nonneg (ih (by omega)) (ih (by omega))
theorem two_mul_choose_le_of_dissolveGamma {κ y ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    2 * (y + 2 * κ + 1).choose ℓ ≤
      (y + 3 * κ + 1).choose ℓ + (y + 1).choose ℓ + κ * (y + κ).choose (ℓ - 1) := by
  have h := dissolveGamma_nonneg (κ := κ) (y := y) (ℓ := ℓ) hℓ; rw [dissolveGamma_def] at h
  have hZ : 2 * ((y + 2 * κ + 1).choose ℓ : ℤ) ≤ ((y + 3 * κ + 1).choose ℓ : ℤ) +
      ((y + 1).choose ℓ : ℤ) + (κ : ℤ) * ((y + κ).choose (ℓ - 1) : ℤ) := by linarith
  exact_mod_cast hZ
/-- **Lemma 3.9 (`\label{lem:iep}`, `monomatch.tex:2195-2205`)**: binomial IEP. -/
theorem lem_choose_iep (n a b r : ℕ) :
    (n + a).choose r + (n + b).choose r ≤ (n + a + b).choose r + n.choose r := by
  induction a generalizing r with | zero => simp; omega | succ a ih =>
    cases r with | zero => simp | succ k =>
      have h1 := ih (k + 1); have h2 := Nat.choose_le_choose k (Nat.le_add_right (n + a) b)
      rw [show n + (a + 1) + b = (n + a + b) + 1 by omega,
        show n + (a + 1) = (n + a) + 1 by omega, Nat.choose_succ_succ', Nat.choose_succ_succ']
      omega
theorem lem_choose_iep_int (n a b r : ℕ) :
    ((n + a).choose r : ℤ) + ((n + b).choose r : ℤ) - (n.choose r : ℤ) ≤
      ((n + a + b).choose r : ℤ) := by
  have h : ((n + a).choose r : ℤ) + ((n + b).choose r : ℤ) ≤
    ((n + a + b).choose r : ℤ) + (n.choose r : ℤ) := by exact_mod_cast lem_choose_iep n a b r
  linarith
end Papers.arxiv_2509_10679
