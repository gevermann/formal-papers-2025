module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadian, Milad Poursoltani, Behruz
   Tayfeh-Rezaie, "On saturation numbers of complete multipartite graphs and even cycles",
   arXiv:2506.09767, https://arxiv.org/abs/2506.09767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_09767/README.md.
-/

public import Papers.arxiv_2506_09767.DischargingFamilies
public import Papers.arxiv_2506_09767.TwinReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_09767.CycleNeighbors
import Papers.arxiv_2506_09767.CyclePaths

/-!
# Mate Charge Updates, Zero-Tree Bounds, and Root Discharging Lemmas

Formalizes under standard Lean axioms the mate relation between trees in `𝒢` and null trees,
the updated charge function `gammaFinal`, the classification and lower bounds for `0`-trees and
`(α / 2)`-trees (`IsZeroTree`, `IsHalfAlphaTree`), canonical suspended degree-two `(2ℓ - 5)`-path
extraction on `0`-trees, root multiplicity bounds under `HasBoundedTwinPaths`, and Lemmas `akh1`
and `akh2`.

## Main declarations

* `Papers.arxiv_2506_09767.CoreSetup.HasMate`: mate relation between `g ∈ 𝒢` and
  `v ∈ 𝒵_g`, with uniqueness and root separation API.
* `Papers.arxiv_2506_09767.CoreSetup.gammaFinal`: updated discharging function on `D_1`-trees.
* `Papers.arxiv_2506_09767.CoreSetup.IsZeroTree`,
  `Papers.arxiv_2506_09767.CoreSetup.IsHalfAlphaTree`: predicates and case classifications for
  `0`-trees and `(α / 2)`-trees, together with charge lower bounds.
* `Papers.arxiv_2506_09767.CoreSetup.zeroTreeAnchor`,
  `Papers.arxiv_2506_09767.CoreSetup.zeroTreeSupport`,
  `Papers.arxiv_2506_09767.CoreSetup.exists_suspendedDegTwoPath_of_isZeroTree`,
  `Papers.arxiv_2506_09767.CoreSetup.pairwiseDisjoint_suspendedDegTwoPaths_of_same_root`:
  suspended `(2ℓ - 5)`-path extraction and pairwise disjointness at a common root.
* `Papers.arxiv_2506_09767.CoreSetup.pos_grayDeg_of_two_isZeroTree`,
  `Papers.arxiv_2506_09767.CoreSetup.not_isZeroTree_and_isHalfAlphaTree_of_degree_eq_three`:
  root gray-degree and degree-three exclusion lemmas.

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 4.2 (lines 1407–1416): `HasMate`, `gammaFinal`, `IsZeroTree`, `IsHalfAlphaTree`.
* Section 4.2, Lemma 4.13 (`\label{akh1}`, lines 1424–1439): `pos_grayDeg_of_two_isZeroTree`.
* Section 4.2, Lemma 4.14 (`\label{akh2}`, lines 1445–1459):
  `not_isZeroTree_and_isHalfAlphaTree_of_degree_eq_three`.

## Formalization Notes

None (the intended effective charge `0` on trees in `𝒩` from line 1416 is built directly into
`gammaFinal`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_09767

namespace CoreSetup

private lemma ne_of_mem_of_notMem {α : Type*} {s : List α} {x y : α}
    (hx : x ∈ s) (hy : y ∉ s) : x ≠ y := fun h ↦ hy (h ▸ hx)

variable {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma notMem_roots_of_mem_setD (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    v ∉ cs.roots := fun hr ↦ by
  have hrem := cs.mem_remD.mp (cs.setD_subset_remD hv)
  rcases cs.mem_roots.mp hr with hB | hD0 <;> [exact hrem.2.2.1 hB; exact hrem.2.2.2 hD0]

private lemma notMem_core_of_mem_setD (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    v ∉ cs.core :=
  (cs.mem_remD.mp (cs.setD_subset_remD hv)).1

private lemma notMem_support_of_subset_setD_of_roots (cs : CoreSetup ℓ G) {a b r : V}
    {P : G.Walk a b} (hsub : P.support.toFinset ⊆ cs.setD) (hr : r ∈ cs.roots) :
    r ∉ P.support := fun hm ↦
  cs.notMem_roots_of_mem_setD (hsub (List.mem_toFinset.mpr hm)) hr

private lemma notMem_support_of_subset_setD_of_core (cs : CoreSetup ℓ G) {a b m : V}
    {P : G.Walk a b} (hsub : P.support.toFinset ⊆ cs.setD) (hm : m ∈ cs.core) :
    m ∉ P.support := fun hmem ↦
  cs.notMem_core_of_mem_setD (hsub (List.mem_toFinset.mpr hmem)) hm

private lemma setD0_core_neighbor_of_deg_lt (cs : CoreSetup ℓ G) {r : V} (hr : r ∈ cs.roots)
    (hdeg : G.degree r < degCutoff ℓ) :
    r ∈ cs.setD0 ∧ ∃ m ∈ cs.core, cs.blackParent r = some m ∧ G.Adj r m := by
  have hrD0 : r ∈ cs.setD0 := by
    rcases cs.mem_roots.mp hr with hB | hD0
    · exact absurd (cs.mem_setB.mp hB).2 (by omega)
    · exact hD0
  exact ⟨hrD0, cs.exists_blackParent_of_mem_setD0 hrD0⟩

omit [Fintype V] [DecidableEq V] in
private lemma getVert_inj_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
  exact hp.support_nodup.getElem_inj_iff.mp heq

omit [Fintype V] [DecidableEq V] in
private lemma penultimate_ne_start_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 2 ≤ p.length) : p.penultimate ≠ u := fun h ↦ by
  have heq : p.getVert (p.length - 1) = p.getVert 0 := by simpa using h
  have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega

omit [Fintype V] [DecidableEq V] in
private lemma snd_ne_end_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 2 ≤ p.length) : p.snd ≠ v := fun h ↦ by
  have heq : p.getVert 1 = p.getVert p.length := by simpa using h
  have := getVert_inj_of_isPath hp (by omega) le_rfl heq; omega

omit [Fintype V] [DecidableEq V] in
private lemma snd_ne_penultimate_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 3 ≤ p.length) : p.snd ≠ p.penultimate := fun h ↦ by
  have heq : p.getVert 1 = p.getVert (p.length - 1) := h
  have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega

omit [Fintype V] [DecidableEq V] in
private lemma exists_mid_of_walk_length_two {G : SimpleGraph V} {u v : V} {W : G.Walk u v}
    (hlen : W.length = 2) : ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  rcases W with _ | ⟨huw, _ | ⟨hwv, _ | _⟩⟩ <;>
    [simp at hlen; simp at hlen; exact ⟨_, huw, hwv⟩; simp at hlen]

omit [Fintype V] [DecidableEq V] in
private lemma notMem_dropLast_support_of_isPath {G : SimpleGraph V} {u v : V} {W : G.Walk u v}
    (hW : W.IsPath) (hnil : ¬W.Nil) : v ∉ W.dropLast.support :=
  ((Walk.isPath_concat (W.adj_penultimate hnil)).mp
    ((W.concat_dropLast (W.adj_penultimate hnil)).symm ▸ hW)).2

omit [Fintype V] [DecidableEq V] in
private lemma tail_copy_spec {G : SimpleGraph V} {x y z : V} {P : G.Walk x z}
    (hP : P.IsPath) (hPnil : ¬P.Nil) (hsnd : P.snd = y) {Q : G.Walk y z}
    (hQeq : Q = P.tail.copy hsnd rfl) :
    Q.IsPath ∧ Q.length + 1 = P.length ∧ x ∉ Q.support := by
  subst hQeq
  refine ⟨(Walk.isPath_copy _ _ _).mpr ((P.cons_tail_eq hPnil).symm ▸ hP).of_cons, ?_, ?_⟩
  · have := P.length_tail_add_one hPnil; simp only [Walk.length_copy]; omega
  · simpa using ((Walk.cons_isPath_iff (P.adj_snd hPnil) P.tail).mp
      ((P.cons_tail_eq hPnil).symm ▸ hP)).2

omit [Fintype V] [DecidableEq V] in
private lemma dropLast_copy_reverse_spec {G : SimpleGraph V} {x y z : V} {P : G.Walk x z}
    (hP : P.IsPath) (hPnil : ¬P.Nil) (hpen : P.penultimate = y) {Q : G.Walk y x}
    (hQeq : Q = (P.dropLast.copy rfl hpen).reverse) :
    Q.IsPath ∧ Q.length + 1 = P.length ∧ z ∉ Q.support := by
  subst hQeq
  refine ⟨((Walk.isPath_copy _ _ _).mpr hP.dropLast).reverse, ?_, ?_⟩
  · have := P.length_dropLast_add_one hPnil
    simp only [Walk.length_reverse, Walk.length_copy]; omega
  · simpa only [Walk.support_reverse, List.mem_reverse, Walk.support_copy] using
      notMem_dropLast_support_of_isPath hP hPnil

/-! ### 1. Mated Trees `HasMate` and Structural Properties -/

/-- `cs.HasMate g v` holds when `g ∈ cs.familyG` and `v ∈ cs.connectedNullTrees g`. -/
def HasMate (cs : CoreSetup ℓ G) (g v : V) : Prop :=
  g ∈ cs.familyG ∧ v ∈ cs.connectedNullTrees g

theorem hasMate_def (cs : CoreSetup ℓ G) (g v : V) :
    cs.HasMate g v = (g ∈ cs.familyG ∧ v ∈ cs.connectedNullTrees g) := by rfl

@[grind =]
theorem hasMate_iff (cs : CoreSetup ℓ G) {g v : V} :
    cs.HasMate g v ↔ g ∈ cs.familyG ∧ v ∈ cs.connectedNullTrees g := by rfl

private lemma treeBeta_eq_alpha_of_isFigTwoOne (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) {g : V}
    (hg : cs.IsFigTwoOne g) : cs.treeBeta g = alphaVal ℓ := by
  have hb := cs.treeBeta_of_isLeafGrayChain (cs.isFigTwoOne_iff.mp hg)
  rw [show ℓ - 2 - (ℓ - 3) = 1 by omega, Nat.cast_one, one_mul] at hb; exact hb

theorem card_connectedNullTrees_eq_one_of_mem_familyG (cs : CoreSetup ℓ G) {g : V}
    (hg : g ∈ cs.familyG) : (cs.connectedNullTrees g).card = 1 := by
  obtain ⟨_, hfig, hne⟩ := cs.mem_familyG.mp hg
  have hle := cs.card_connectedNullTrees_add_le_subtreeGray (u := g) (A := ∅) (empty_subset _)
    (fun _ hx ↦ by simp at hx)
  rw [card_empty, add_zero, cs.subtreeGray_of_isFigTwoOne hfig] at hle
  have := Finset.card_pos.mpr hne; omega

theorem existsUnique_hasMate_of_mem_familyG (cs : CoreSetup ℓ G) {g : V}
    (hg : g ∈ cs.familyG) : ∃! v : V, cs.HasMate g v := by
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (cs.card_connectedNullTrees_eq_one_of_mem_familyG hg)
  refine ⟨v, ⟨hg, hv_eq ▸ mem_singleton_self v⟩, fun v' hv' ↦ ?_⟩
  have hm := hv'.2; rwa [hv_eq, mem_singleton] at hm

theorem eq_of_hasMate (cs : CoreSetup ℓ G) {g v₁ v₂ : V}
    (h₁ : cs.HasMate g v₁) (h₂ : cs.HasMate g v₂) : v₁ = v₂ :=
  (cs.existsUnique_hasMate_of_mem_familyG h₁.1).unique h₁ h₂

private lemma false_of_two_disjoint_gray_edges_to_figOne (cs : CoreSetup ℓ G)
    {v u₁ u₂ a₁ b₁ a₂ b₂ : V} (hv_fig : cs.IsFigOneTree v)
    (hu₁1 : u₁ ∈ cs.layerD 1) (hu₂1 : u₂ ∈ cs.layerD 1)
    (hv1 : v ∈ cs.layerD 1) (huv₁ : u₁ ≠ v) (hu₁₂ : u₁ ≠ u₂)
    (ha₁ : a₁ ∈ cs.subtreeVerts u₁) (hb₁ : b₁ ∈ cs.subtreeVerts v)
    (he₁ : s(a₁, b₁) ∈ cs.grayEdges)
    (ha₂ : a₂ ∈ cs.subtreeVerts u₂) (hb₂ : b₂ ∈ cs.subtreeVerts v)
    (he₂ : s(a₂, b₂) ∈ cs.grayEdges) : False := by
  have hsg1 := cs.subtreeGray_of_isFigOneTree hv_fig
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦
    Finset.disjoint_left.mp (cs.subtreeVerts_disjoint_of_layerD_one hu₁1 hu₂1 hu₁₂) ha₁ (h ▸ ha₂)
  have ha₁b₂ : a₁ ≠ b₂ := fun h ↦
    Finset.disjoint_left.mp (cs.subtreeVerts_disjoint_of_layerD_one hu₁1 hv1 huv₁) ha₁ (h ▸ hb₂)
  have he_ne : s(a₁, b₁) ≠ s(a₂, b₂) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨hab, _⟩ <;> [exact ha₁₂ ha; exact ha₁b₂ hab]
  by_cases hb : b₁ = b₂
  · subst b₂
    have hsub : ({s(a₁, b₁), s(a₂, b₁)} : Finset (Sym2 V)) ⊆
        cs.grayEdges.filter fun e ↦ b₁ ∈ e := fun e he ↦ by
      rcases mem_insert.mp he with rfl | he'
      · exact mem_filter.mpr ⟨he₁, Sym2.mem_mk_right _ _⟩
      · rw [mem_singleton.mp he']; exact mem_filter.mpr ⟨he₂, Sym2.mem_mk_right _ _⟩
    have hcard : 2 ≤ cs.grayDeg b₁ := by
      rw [grayDeg_apply]; simpa [card_pair he_ne] using Finset.card_le_card hsub
    have hle := Finset.single_le_sum (f := cs.grayDeg) (fun _ _ ↦ Nat.zero_le _) hb₁
    rw [← subtreeGray_def, hsg1] at hle; omega
  · have := cs.pos_grayDeg_of_mem_grayEdges he₁ (Sym2.mem_mk_right _ _)
    have := cs.pos_grayDeg_of_mem_grayEdges he₂ (Sym2.mem_mk_right _ _)
    have hsum := Finset.add_le_sum (s := cs.subtreeVerts v) (f := cs.grayDeg)
      (fun _ _ ↦ Nat.zero_le _) hb₁ hb₂ hb
    rw [← subtreeGray_def, hsg1] at hsum; omega

private lemma false_of_two_gray_to_isNullTree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v u₁ u₂ : V} (hv : cs.IsNullTree v)
    (hu₁1 : u₁ ∈ cs.layerD 1) (hu₂1 : u₂ ∈ cs.layerD 1) (huv₁ : u₁ ≠ v) (hu₁₂ : u₁ ≠ u₂)
    (hg₁ : ∃ a ∈ cs.subtreeVerts u₁, ∃ b ∈ cs.subtreeVerts v, s(a, b) ∈ cs.grayEdges)
    (hg₂ : ∃ a ∈ cs.subtreeVerts u₂, ∃ b ∈ cs.subtreeVerts v, s(a, b) ∈ cs.grayEdges) :
    False := by
  obtain ⟨a₁, ha₁, b₁, hb₁, he₁⟩ := hg₁; obtain ⟨a₂, ha₂, b₂, hb₂, he₂⟩ := hg₂
  have hv1 := (cs.isNullTree_iff.mp hv).1
  exact cs.false_of_two_disjoint_gray_edges_to_figOne
    ((cs.isNullTree_iff_isFigOneTree hℓ hG hv1).mp hv) hu₁1 hu₂1 hv1 huv₁ hu₁₂
    ha₁ hb₁ he₁ ha₂ hb₂ he₂

private lemma ne_of_isPositiveTree_of_isNullTree (cs : CoreSetup ℓ G) {a b : V}
    (ha : cs.IsPositiveTree a) (hb : cs.IsNullTree b) : a ≠ b := fun heq ↦ by
  subst b; linarith [(cs.isPositiveTree_iff.mp ha).2, (cs.isNullTree_iff.mp hb).2]

theorem connectedNullTrees_eq_empty_of_hasMate (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {g v : V} (h : cs.HasMate g v) :
    cs.connectedNullTrees v = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx
  have hgpos' := (cs.mem_familyG.mp h.1).1
  obtain ⟨hvnull', a₁, ha₁, b₁, hb₁, he₁⟩ := cs.mem_connectedNullTrees.mp h.2
  obtain ⟨hxnull', b₂, hb₂, a₂, ha₂, he₂⟩ := cs.mem_connectedNullTrees.mp hx
  rw [Sym2.eq_swap] at he₂
  exact cs.false_of_two_gray_to_isNullTree hℓ hG hvnull' (cs.isPositiveTree_iff.mp hgpos').1
    (cs.isNullTree_iff.mp hxnull').1 (cs.ne_of_isPositiveTree_of_isNullTree hgpos' hvnull')
    (cs.ne_of_isPositiveTree_of_isNullTree hgpos' hxnull') ⟨a₁, ha₁, b₁, hb₁, he₁⟩
    ⟨a₂, ha₂, b₂, hb₂, he₂⟩

theorem notMem_familyN_of_hasMate (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {g v : V} (h : cs.HasMate g v) :
    v ∉ cs.familyN := fun hvN ↦ by
  obtain ⟨_, hne⟩ := cs.mem_familyN.mp hvN
  rw [cs.connectedNullTrees_eq_empty_of_hasMate hℓ hG h] at hne; exact (not_nonempty_empty hne).elim

theorem notMem_familyG_of_hasMate (cs : CoreSetup ℓ G) {g v : V} (h : cs.HasMate g v) :
    v ∉ cs.familyG := fun hvG ↦
  cs.ne_of_isPositiveTree_of_isNullTree (cs.mem_familyG.mp hvG).1
    (cs.mem_connectedNullTrees.mp h.2).1 rfl

theorem notMem_familyF_of_hasMate (cs : CoreSetup ℓ G) {g v : V} (h : cs.HasMate g v) :
    v ∉ cs.familyF := fun hvF ↦
  cs.ne_of_isPositiveTree_of_isNullTree (cs.mem_familyF.mp hvF).1
    (cs.mem_connectedNullTrees.mp h.2).1 rfl

theorem unique_mate_left (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {g₁ g₂ v : V}
    (h₁ : cs.HasMate g₁ v) (h₂ : cs.HasMate g₂ v) : g₁ = g₂ := by
  by_contra hne
  have hg₁pos' := (cs.mem_familyG.mp h₁.1).1
  obtain ⟨hvnull', a₁, ha₁, b₁, hb₁, he₁⟩ := cs.mem_connectedNullTrees.mp h₁.2
  obtain ⟨_, a₂, ha₂, b₂, hb₂, he₂⟩ := cs.mem_connectedNullTrees.mp h₂.2
  exact cs.false_of_two_gray_to_isNullTree hℓ hG hvnull' (cs.isPositiveTree_iff.mp hg₁pos').1
    (cs.isPositiveTree_iff.mp (cs.mem_familyG.mp h₂.1).1).1
    (cs.ne_of_isPositiveTree_of_isNullTree hg₁pos' hvnull') hne
    ⟨a₁, ha₁, b₁, hb₁, he₁⟩ ⟨a₂, ha₂, b₂, hb₂, he₂⟩

private lemma exists_walk_of_two_isLeafGrayChain_gray (cs : CoreSetup ℓ G)
    {u₁ u₂ t₁ t₂ : V} {lvl₁ lvl₂ : ℕ}
    (hu₁1 : u₁ ∈ cs.layerD 1) (hu₂1 : u₂ ∈ cs.layerD 1) (hne : u₁ ≠ u₂)
    (hc₁ : cs.IsLeafGrayChain u₁ lvl₁) (hc₂ : cs.IsLeafGrayChain u₂ lvl₂)
    (ht₁ : t₁ ∈ cs.subtreeVerts u₁) (ht₂ : t₂ ∈ cs.subtreeVerts u₂)
    (hed : s(t₁, t₂) ∈ cs.grayEdges) :
    ∃ P : G.Walk u₁ u₂, P.IsPath ∧ P.length = lvl₁ + lvl₂ - 1 ∧
      P.support.toFinset = cs.subtreeVerts u₁ ∪ cs.subtreeVerts u₂ ∧
      cs.subtreeVerts u₁ ∪ cs.subtreeVerts u₂ ⊆ cs.setD ∧
      ∀ z ∈ P.support, G.degree z = 2 := by
  obtain ⟨_, w₁, hw₁L, _, hch₁, hgw₁, hrest₁⟩ := cs.isLeafGrayChain_iff.mp hc₁
  obtain ⟨_, w₂, hw₂L, _, hch₂, hgw₂, hrest₂⟩ := cs.isLeafGrayChain_iff.mp hc₂
  have hwt₁ : t₁ = w₁ := by
    by_contra h; have := hrest₁ t₁ ht₁ h
    have := cs.pos_grayDeg_of_mem_grayEdges hed (Sym2.mem_mk_left _ _); omega
  have hwt₂ : t₂ = w₂ := by
    by_contra h; have := hrest₂ t₂ ht₂ h
    have := cs.pos_grayDeg_of_mem_grayEdges hed (Sym2.mem_mk_right _ _); omega
  rw [hwt₁] at ht₁ hed; rw [hwt₂] at ht₂ hed
  obtain ⟨p₁, hp₁, hp₁len, hp₁sup⟩ := cs.exists_walk_of_isBlackChain hch₁
  obtain ⟨p₂, hp₂, hp₂len, hp₂sup⟩ := cs.exists_walk_of_isBlackChain hch₂
  have hp₁deg := cs.degree_eq_two_of_isBlackChain_grayDeg hch₁ hgw₁ hrest₁
  have hp₂deg := cs.degree_eq_two_of_isBlackChain_grayDeg hch₂ hgw₂ hrest₂
  have hadj : G.Adj w₁ w₂ := mem_edgeFinset.mp (cs.grayEdges_subset_edgeFinset hed)
  let P : G.Walk u₁ u₂ := p₁.append (Walk.cons hadj p₂.reverse)
  have hP : P.IsPath := (Walk.isPath_append p₁ (Walk.cons hadj p₂.reverse)).mpr
    ⟨hp₁, by simpa using hp₂.reverse, fun z hz₁ hz₂ ↦ by
      rw [Walk.support_cons, List.tail_cons, Walk.support_reverse] at hz₂
      exact Finset.disjoint_left.mp (cs.subtreeVerts_disjoint_of_layerD_one hu₁1 hu₂1 hne)
        (hp₁sup ▸ List.mem_toFinset.mpr hz₁) (hp₂sup ▸ List.mem_toFinset.mpr (by simpa using hz₂))⟩
  have hdu₁ := (cs.mem_layerD.mp hu₁1).2.2.2; have hdu₂ := (cs.mem_layerD.mp hu₂1).2.2.2
  have hdw₁ := (cs.mem_layerD.mp hw₁L).2.2.2; have hdw₂ := (cs.mem_layerD.mp hw₂L).2.2.2
  have hlvl₁ : 1 ≤ lvl₁ :=
    hdw₁ ▸ (cs.mem_layerD_distToRoots_of_mem_setD (cs.mem_subtreeVerts.mp ht₁).2.1).1.1
  have hlvl₂ : 1 ≤ lvl₂ :=
    hdw₂ ▸ (cs.mem_layerD_distToRoots_of_mem_setD (cs.mem_subtreeVerts.mp ht₂).2.1).1.1
  have hPlen : P.length = lvl₁ + lvl₂ - 1 := by
    simp only [P, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp₁len, hp₂len,
      hdu₁, hdu₂]; omega
  have hPsup : P.support.toFinset = cs.subtreeVerts u₁ ∪ cs.subtreeVerts u₂ := by
    ext z; simp only [P, List.mem_toFinset, Walk.mem_support_append_iff, Walk.support_cons,
      List.mem_cons, Walk.support_reverse, List.mem_reverse, mem_union]
    refine ⟨?_, ?_⟩
    · rintro (h | rfl | h) <;> [exact Or.inl (hp₁sup ▸ List.mem_toFinset.mpr h);
        exact Or.inl ht₁; exact Or.inr (hp₂sup ▸ List.mem_toFinset.mpr h)]
    · rintro (h | h) <;> [exact Or.inl (List.mem_toFinset.mp (hp₁sup ▸ h));
        exact Or.inr (Or.inr (List.mem_toFinset.mp (hp₂sup ▸ h)))]
  have hsubD : cs.subtreeVerts u₁ ∪ cs.subtreeVerts u₂ ⊆ cs.setD := fun z hz ↦ by
    rcases mem_union.mp hz with hz₁ | hz₂ <;> exact (cs.mem_subtreeVerts.mp ‹_›).2.1
  have hPdeg : ∀ z ∈ P.support, G.degree z = 2 := fun z hz ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with hz₁ | hz_eq | hz₂ <;> [exact hp₁deg z (hp₁sup ▸ List.mem_toFinset.mpr hz₁);
      exact hz_eq ▸ hp₁deg w₁ ht₁; exact hp₂deg z (hp₂sup ▸ List.mem_toFinset.mpr hz₂)]
  exact ⟨P, hP, hPlen, hPsup, hsubD, hPdeg⟩

theorem exists_deg_two_walk_of_hasMate (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {g v : V} (h : cs.HasMate g v) :
    ∃ P : G.Walk g v, P.IsPath ∧ P.length = 2 * ℓ - 6 ∧
      P.support.toFinset = cs.subtreeVerts g ∪ cs.subtreeVerts v ∧
      cs.subtreeVerts g ∪ cs.subtreeVerts v ⊆ cs.setD ∧
      ∀ z ∈ P.support, G.degree z = 2 := by
  obtain ⟨hgpos', hfig21, _⟩ := cs.mem_familyG.mp h.1
  obtain ⟨hvnull', a, ha, b, hb, hed⟩ := cs.mem_connectedNullTrees.mp h.2
  have hg1 := (cs.isPositiveTree_iff.mp hgpos').1; have hv1 := (cs.isNullTree_iff.mp hvnull').1
  obtain ⟨P, hP, hPlen, hPsup, hsubD, hPdeg⟩ := cs.exists_walk_of_two_isLeafGrayChain_gray
    hg1 hv1 (cs.ne_of_isPositiveTree_of_isNullTree hgpos' hvnull') (cs.isFigTwoOne_iff.mp hfig21)
    (cs.isFigOneTree_iff.mp ((cs.isNullTree_iff_isFigOneTree hℓ hG hv1).mp hvnull')) ha hb hed
  exact ⟨P, hP, by omega, hPsup, hsubD, hPdeg⟩

theorem rootOf_ne_of_hasMate (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {g v : V} (h : cs.HasMate g v) :
    cs.rootOf g ≠ cs.rootOf v := by
  obtain ⟨P, hP, hPlen, hPsup, hsubD, hPdeg⟩ := cs.exists_deg_two_walk_of_hasMate hℓ hG h
  have hg1 := (cs.isPositiveTree_iff.mp (cs.mem_familyG.mp h.1).1).1
  have hv1 := (cs.isNullTree_iff.mp (cs.mem_connectedNullTrees.mp h.2).1).1
  intro heq
  exact not_common_neighbor_outside_of_deg_two_path (by omega : 5 ≤ 2 * ℓ) hG P hP (by omega)
    hPdeg (cs.notMem_support_of_subset_setD_of_roots (hPsup ▸ hsubD)
      (cs.rootOf_mem_roots (by omega) hg1))
    ⟨cs.adj_rootOf (by omega) hg1, heq ▸ cs.adj_rootOf (by omega) hv1⟩

theorem three_le_degree_rootOf_of_hasMate (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {g v : V} (h : cs.HasMate g v) :
    3 ≤ G.degree (cs.rootOf g) ∨ 3 ≤ G.degree (cs.rootOf v) := by
  by_contra hlt; push Not at hlt
  have hg1 := (cs.isPositiveTree_iff.mp (cs.mem_familyG.mp h.1).1).1
  have hv1 := (cs.isNullTree_iff.mp (cs.mem_connectedNullTrees.mp h.2).1).1
  have hrg_roots := cs.rootOf_mem_roots (by omega) hg1
  have hrv_roots := cs.rootOf_mem_roots (by omega) hv1
  have hrg2 : G.degree (cs.rootOf g) = 2 := by
    have := cs.two_le_degree_of_mem_roots hℓ hrg_roots; omega
  have hrv2 : G.degree (cs.rootOf v) = 2 := by
    have := cs.two_le_degree_of_mem_roots hℓ hrv_roots; omega
  obtain ⟨P, hP, hPlen, hPsup, hsubD, hPdeg⟩ := cs.exists_deg_two_walk_of_hasMate hℓ hG h
  have hrg_not := cs.notMem_support_of_subset_setD_of_roots (hPsup ▸ hsubD) hrg_roots
  have hrv_not := cs.notMem_support_of_subset_setD_of_roots (hPsup ▸ hsubD) hrv_roots
  let Q : G.Walk (cs.rootOf g) (cs.rootOf v) :=
    Walk.cons (cs.adj_rootOf (by omega) hg1).symm (P.concat (cs.adj_rootOf (by omega) hv1))
  have hQ : Q.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hP.concat hrv_not _, by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hm | heq) <;> [exact hrg_not hm; exact cs.rootOf_ne_of_hasMate hℓ hG h heq]⟩
  have hQdeg : ∀ z ∈ Q.support, G.degree z = 2 := fun z hz ↦ by
    rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with rfl | hzP | rfl <;> [exact hrg2; exact hPdeg z hzP; exact hrv2]
  obtain ⟨z, hzQ, hz_core⟩ := cs.no_deg_two_path_outside (cs.rootOf g) (cs.rootOf v) Q hQ
    (by simp only [Q, Walk.length_cons, Walk.length_concat, hPlen]; omega) hQdeg
  rw [← CoreSetup.core_def] at hz_core
  rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
    List.mem_singleton] at hzQ
  rcases hzQ with rfl | hzP | rfl <;> [exact cs.notMem_core_of_mem_roots hrg_roots hz_core;
    exact cs.notMem_core_of_mem_setD (hsubD (hPsup ▸ List.mem_toFinset.mpr hzP)) hz_core;
    exact cs.notMem_core_of_mem_roots hrv_roots hz_core]

/-! ### 2. Updated Charge `gammaFinal` and `IsZeroTree` / `IsHalfAlphaTree` -/

/-- Updated effective charge `γ_final(T_u)` after pairing trees in `𝒢` with their unique mates
and zeroing out trees in `𝒩`. -/
noncomputable def gammaFinal (cs : CoreSetup ℓ G) (u : V) : ℝ := by
  classical exact
    if u ∈ cs.familyN then 0
    else if hG : u ∈ cs.familyG then
      if G.degree (cs.rootOf u) = 2 then alphaVal ℓ
      else if G.degree (cs.rootOf (cs.mem_familyG.mp hG).2.2.choose) = 2 then 0
      else alphaVal ℓ / 2
    else if hM : ∃ g : V, cs.HasMate g u then
      if G.degree (cs.rootOf hM.choose) = 2 then 0
      else if G.degree (cs.rootOf u) = 2 then alphaVal ℓ
      else alphaVal ℓ / 2
    else cs.gammaInit u

theorem gammaFinal_def (cs : CoreSetup ℓ G) (u : V) :
    cs.gammaFinal u =
      (by classical exact
        if u ∈ cs.familyN then 0
        else if hG : u ∈ cs.familyG then
          if G.degree (cs.rootOf u) = 2 then alphaVal ℓ
          else if G.degree (cs.rootOf (cs.mem_familyG.mp hG).2.2.choose) = 2 then 0
          else alphaVal ℓ / 2
        else if hM : ∃ g : V, cs.HasMate g u then
          if G.degree (cs.rootOf hM.choose) = 2 then 0
          else if G.degree (cs.rootOf u) = 2 then alphaVal ℓ
          else alphaVal ℓ / 2
        else cs.gammaInit u) := by rfl

theorem gammaFinal_nonneg (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) (u : V) :
    0 ≤ cs.gammaFinal u := by
  classical
  have hpos := (alphaVal_pos hℓ).le; have hinit := cs.gammaInit_nonneg hℓ u
  rw [gammaFinal_def]; split_ifs <;> linarith

theorem gammaFinal_eq_zero_of_mem_familyN (cs : CoreSetup ℓ G) {u : V} (hu : u ∈ cs.familyN) :
    cs.gammaFinal u = 0 := by
  classical rw [gammaFinal_def]; simp only [hu, ↓reduceIte]

private lemma gammaFinal_eq_gammaInit_of_notMem (cs : CoreSetup ℓ G) {u : V}
    (huN : u ∉ cs.familyN) (huG : u ∉ cs.familyG) (huM : ¬∃ g : V, cs.HasMate g u) :
    cs.gammaFinal u = cs.gammaInit u := by
  classical rw [gammaFinal_def]; simp only [huN, ↓reduceIte, huG, ↓reduceDIte, huM]

private lemma gammaFinal_of_mem_familyG (cs : CoreSetup ℓ G) {g v : V} (h : cs.HasMate g v) :
    cs.gammaFinal g =
      if G.degree (cs.rootOf g) = 2 then alphaVal ℓ
      else if G.degree (cs.rootOf v) = 2 then 0
      else alphaVal ℓ / 2 := by
  classical
  have hgN : g ∉ cs.familyN := fun hN ↦
    cs.ne_of_isPositiveTree_of_isNullTree (cs.mem_familyG.mp h.1).1 (cs.mem_familyN.mp hN).1 rfl
  have hv_eq : (cs.mem_familyG.mp h.1).2.2.choose = v :=
    cs.eq_of_hasMate ⟨h.1, (cs.mem_familyG.mp h.1).2.2.choose_spec⟩ h
  rw [gammaFinal_def]; simp only [hgN, ↓reduceIte, h.1, ↓reduceDIte]; rw [hv_eq]

private lemma gammaFinal_of_hasMate_right (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {g v : V} (h : cs.HasMate g v) :
    cs.gammaFinal v =
      if G.degree (cs.rootOf g) = 2 then 0
      else if G.degree (cs.rootOf v) = 2 then alphaVal ℓ
      else alphaVal ℓ / 2 := by
  classical
  have hvN := cs.notMem_familyN_of_hasMate hℓ hG h
  have hvG := cs.notMem_familyG_of_hasMate h
  have hex : ∃ g' : V, cs.HasMate g' v := ⟨g, h⟩
  have hg_eq := cs.unique_mate_left hℓ hG hex.choose_spec h
  rw [gammaFinal_def]; simp only [hvN, ↓reduceIte, hvG, ↓reduceDIte, hex]; rw [hg_eq]

theorem gammaFinal_add_mate_eq_treeBeta (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {g v : V} (h : cs.HasMate g v) :
    cs.gammaFinal g + cs.gammaFinal v = cs.treeBeta g := by
  rw [cs.gammaFinal_of_mem_familyG h, cs.gammaFinal_of_hasMate_right hℓ hG h,
    cs.treeBeta_eq_alpha_of_isFigTwoOne (by omega) (cs.mem_familyG.mp h.1).2.1]
  split_ifs <;> ring

theorem gammaFinal_eq_gammaInit_of_isPositiveTree_notMem_familyG (cs : CoreSetup ℓ G) {u : V}
    (hu : cs.IsPositiveTree u) (hnot : u ∉ cs.familyG) :
    cs.gammaFinal u = cs.gammaInit u :=
  cs.gammaFinal_eq_gammaInit_of_notMem
    (fun hN ↦ cs.ne_of_isPositiveTree_of_isNullTree hu (cs.mem_familyN.mp hN).1 rfl) hnot
    (fun ⟨_, hg⟩ ↦
      cs.ne_of_isPositiveTree_of_isNullTree hu (cs.mem_connectedNullTrees.mp hg.2).1 rfl)

theorem gammaFinal_eq_gammaInit_of_mem_connectedNullTrees_of_notMem_familyG (cs : CoreSetup ℓ G)
    (hℓ : 14 ≤ ℓ) (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u o : V}
    (hu : cs.IsPositiveTree u) (hnot : u ∉ cs.familyG) (ho : o ∈ cs.connectedNullTrees u) :
    cs.gammaFinal o = cs.gammaInit o := by
  have hu1 := (cs.isPositiveTree_iff.mp hu).1
  obtain ⟨honull', a, ha, b, hb, hed⟩ := cs.mem_connectedNullTrees.mp ho
  have huo := cs.ne_of_isPositiveTree_of_isNullTree hu honull'
  refine cs.gammaFinal_eq_gammaInit_of_notMem (fun hN ↦ ?_)
    (fun hG' ↦ cs.ne_of_isPositiveTree_of_isNullTree (cs.mem_familyG.mp hG').1 honull' rfl)
    (fun ⟨g, hg⟩ ↦ ?_)
  · obtain ⟨x, hx⟩ := (cs.mem_familyN.mp hN).2
    obtain ⟨hxnull', c, hc, d, hd, hed'⟩ := cs.mem_connectedNullTrees.mp hx
    rw [Sym2.eq_swap] at hed'
    exact cs.false_of_two_gray_to_isNullTree hℓ hG honull' hu1 (cs.isNullTree_iff.mp hxnull').1
      huo (cs.ne_of_isPositiveTree_of_isNullTree hu hxnull') ⟨a, ha, b, hb, hed⟩
      ⟨d, hd, c, hc, hed'⟩
  · obtain ⟨_, c, hc, d, hd, hed'⟩ := cs.mem_connectedNullTrees.mp hg.2
    exact cs.false_of_two_gray_to_isNullTree hℓ hG honull' hu1
      (cs.isPositiveTree_iff.mp (cs.mem_familyG.mp hg.1).1).1 huo
      (fun heq ↦ hnot (heq ▸ hg.1)) ⟨a, ha, b, hb, hed⟩ ⟨c, hc, d, hd, hed'⟩

theorem exists_positiveTree_or_mate_of_isNullTree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {o : V} (ho : cs.IsNullTree o)
    (hoN : o ∉ cs.familyN) (hoM : ¬∃ g : V, cs.HasMate g o) :
    ∃ u ∈ cs.layerD 1, cs.IsPositiveTree u ∧ u ∉ cs.familyG ∧ o ∈ cs.connectedNullTrees u := by
  have ho1 := (cs.isNullTree_iff.mp ho).1
  obtain ⟨_, w, hwL, _, hch, hgw1, _⟩ := cs.isLeafGrayChain_iff.mp
    (cs.isFigOneTree_iff.mp ((cs.isNullTree_iff_isFigOneTree hℓ hG ho1).mp ho))
  have hw_sub := (cs.isBlackChain_iff.mp hch).1
  have hcard_pos : 0 < (cs.grayEdges.filter fun e ↦ w ∈ e).card := by
    rw [← grayDeg_apply]; omega
  obtain ⟨e, he_flt⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨he_gray, hw_mem_e⟩ := mem_filter.mp he_flt
  obtain ⟨b, rfl⟩ : ∃ b : V, e = s(w, b) := by
    induction e using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp hw_mem_e with h | h
      · exact ⟨y, congrArg (s(·, y)) h.symm⟩
      · exact ⟨x, h.symm ▸ Sym2.eq_swap⟩
  have hwb_adj : G.Adj w b :=
    G.mem_edgeSet.mp (mem_edgeFinset.mp (cs.grayEdges_subset_edgeFinset he_gray))
  have hwD : w ∈ cs.setD := cs.mem_setD.mpr ⟨ℓ - 2, ⟨by omega, le_rfl⟩, hwL⟩
  have hw_rem := cs.mem_remD.mp (cs.setD_subset_remD hwD)
  have hdw := (cs.mem_layerD.mp hwL).2.2.2
  have hbD : b ∈ cs.setD := by
    have huniv : b ∈ cs.core ∪ cs.setA ∪ cs.setB ∪ cs.setD0 ∪ cs.setD := by
      rw [cs.univ_eq_partition hℓ hG]; exact mem_univ b
    have of_root : b ∈ cs.roots → b ∈ cs.setD := fun hbr ↦ by
      have := cs.distToRoots_le_of_reachable hbr (Walk.cons hwb_adj Walk.nil).reachable
      have hdist : G.dist w b ≤ 1 := (G.dist_le (Walk.cons hwb_adj Walk.nil)).trans_eq (by simp)
      omega
    simp only [mem_union] at huniv
    rcases huniv with (((hbM | hbA) | hbB) | hbD0) | hbD
    · exact absurd (cs.mem_setD0.mpr ⟨hw_rem.1, hw_rem.2.1, hw_rem.2.2.1, b, hbM, hwb_adj⟩)
        hw_rem.2.2.2
    · obtain ⟨_, hb1, m, hmM, hbm⟩ := cs.mem_setA.mp hbA
      exact absurd (((adj_iff_of_degree_eq_one hb1 hbm w).mp hwb_adj.symm) ▸ hmM) hw_rem.1
    · exact of_root (cs.mem_roots.mpr (Or.inl hbB))
    · exact of_root (cs.mem_roots.mpr (Or.inr hbD0))
    · exact hbD
  obtain ⟨u, hu1, hbu⟩ := mem_biUnion.mp (cs.biUnion_layerD_one_subtreeVerts.symm ▸ hbD)
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hu_ge2 : 2 ≤ G.degree u := by
    by_contra hlt
    have hd1 : G.degree u = 1 := by have := cs.one_le_degree_of_mem_setD huD; omega
    have hverts := cs.subtreeVerts_eq_singleton_of_subtreeGray_eq_zero hℓ hG huD
      ((cs.subtreeGray_eq_zero_iff hℓ hG huD).mpr hd1)
    rw [hverts, mem_singleton] at hbu; subst b
    have := ((cs.degree_eq_one_iff_of_mem_setD huD).mp hd1).2
    have := cs.pos_grayDeg_of_mem_grayEdges he_gray (Sym2.mem_mk_right _ _); omega
  have hbu_null : o ∈ cs.connectedNullTrees u :=
    cs.mem_connectedNullTrees.mpr ⟨ho, b, hbu, w, hw_sub, by rwa [Sym2.eq_swap]⟩
  have hu_pos : cs.IsPositiveTree u := cs.isPositiveTree_iff.mpr ⟨hu1, by
    by_contra hle0
    have hunull := cs.isNullTree_iff.mpr ⟨hu1,
      le_antisymm (not_lt.mp hle0) (cs.treeBeta_nonneg_of_two_le_degree hℓ hG huD hu_ge2)⟩
    exact hoN (cs.mem_familyN.mpr ⟨ho, ⟨u,
      cs.mem_connectedNullTrees.mpr ⟨hunull, w, hw_sub, b, hbu, he_gray⟩⟩⟩)⟩
  exact ⟨u, hu1, hu_pos, fun huG ↦ hoM ⟨u, huG, hbu_null⟩, hbu_null⟩

/-- Predicate for `0`-trees: `u ∈ D_1` with `deg_G(u) ≥ 2` and `gammaFinal u = 0`. -/
def IsZeroTree (cs : CoreSetup ℓ G) (u : V) : Prop :=
  u ∈ cs.layerD 1 ∧ 2 ≤ G.degree u ∧ cs.gammaFinal u = 0

theorem isZeroTree_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsZeroTree u = (u ∈ cs.layerD 1 ∧ 2 ≤ G.degree u ∧ cs.gammaFinal u = 0) := by rfl

@[grind =]
theorem isZeroTree_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsZeroTree u ↔ u ∈ cs.layerD 1 ∧ 2 ≤ G.degree u ∧ cs.gammaFinal u = 0 := by rfl

/-- Predicate for `(α / 2)`-trees: `u ∈ D_1` with `deg_G(u) ≥ 2` and `gammaFinal u = α / 2`. -/
def IsHalfAlphaTree (cs : CoreSetup ℓ G) (u : V) : Prop :=
  u ∈ cs.layerD 1 ∧ 2 ≤ G.degree u ∧ cs.gammaFinal u = alphaVal ℓ / 2

theorem isHalfAlphaTree_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsHalfAlphaTree u =
      (u ∈ cs.layerD 1 ∧ 2 ≤ G.degree u ∧ cs.gammaFinal u = alphaVal ℓ / 2) := by rfl

@[grind =]
theorem isHalfAlphaTree_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsHalfAlphaTree u ↔
      u ∈ cs.layerD 1 ∧ 2 ≤ G.degree u ∧ cs.gammaFinal u = alphaVal ℓ / 2 := by rfl

private lemma isPositiveTree_or_isNullTree_of_two_le_degree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V}
    (hu1 : u ∈ cs.layerD 1) (hu2 : 2 ≤ G.degree u) :
    cs.IsPositiveTree u ∨ cs.IsNullTree u := by
  have hnn := cs.treeBeta_nonneg_of_two_le_degree hℓ hG
    (cs.mem_setD_of_mem_layerD_one (by omega) hu1) hu2
  rcases lt_or_eq_of_le hnn with hpos | heq0
  · exact Or.inl (cs.isPositiveTree_iff.mpr ⟨hu1, hpos⟩)
  · exact Or.inr (cs.isNullTree_iff.mpr ⟨hu1, heq0.symm⟩)

private lemma gammaInit_cases_of_two_le_degree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V}
    (hu1 : u ∈ cs.layerD 1) (hu2 : 2 ≤ G.degree u) :
    (cs.gammaInit u = alphaVal ℓ / 3 ∧ 0 < cs.grayDeg (cs.rootOf u)) ∨
    cs.gammaInit u = alphaVal ℓ ∨ cs.gammaInit u = 2 * alphaVal ℓ := by
  rcases cs.isPositiveTree_or_isNullTree_of_two_le_degree hℓ hG hu1 hu2 with hp | hn
  · by_cases hg0 : 0 < cs.grayDeg (cs.rootOf u)
    · exact Or.inl ⟨cs.gammaInit_eq_alpha_div_three_of_pos_grayDeg (Or.inl hp) hg0, hg0⟩
    · have hg0' : cs.grayDeg (cs.rootOf u) = 0 := by omega
      by_cases h23 : epsVal G (cs.rootOf u) = 2 ∧ G.degree (cs.rootOf u) = 3
      · exact Or.inr (Or.inr (cs.gammaInit_eq_two_mul_alpha_of_zero_grayDeg hp hg0' h23.1 h23.2))
      · exact Or.inr (Or.inl (cs.gammaInit_eq_alpha_of_isPositiveTree hp hg0' h23))
  · by_cases hg0 : 0 < cs.grayDeg (cs.rootOf u)
    · exact Or.inl ⟨cs.gammaInit_eq_alpha_div_three_of_pos_grayDeg (Or.inr hn) hg0, hg0⟩
    · exact Or.inr (Or.inl (cs.gammaInit_eq_alpha_of_isNullTree hn (by omega)))

theorem isZeroTree_iff_cases (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} :
    cs.IsZeroTree u ↔
      u ∈ cs.familyN ∨
      (u ∈ cs.familyG ∧ ∃ v, cs.HasMate u v ∧
        3 ≤ G.degree (cs.rootOf u) ∧ G.degree (cs.rootOf v) = 2) ∨
      (∃ g, cs.HasMate g u ∧ G.degree (cs.rootOf g) = 2) := by
  have halpha := alphaVal_pos (by omega : 3 ≤ ℓ)
  constructor
  · rintro ⟨hu1, hu2, hgf⟩
    by_cases huN : u ∈ cs.familyN
    · exact Or.inl huN
    · by_cases huG : u ∈ cs.familyG
      · obtain ⟨v, hv, _⟩ := cs.existsUnique_hasMate_of_mem_familyG huG
        have hval := cs.gammaFinal_of_mem_familyG hv; rw [hgf] at hval
        split_ifs at hval with hru2 hrv2 <;> try linarith
        have := cs.two_le_degree_of_mem_roots hℓ (cs.rootOf_mem_roots (by omega) hu1)
        exact Or.inr (Or.inl ⟨huG, v, hv, by omega, hrv2⟩)
      · by_cases huM : ∃ g : V, cs.HasMate g u
        · obtain ⟨g, hg⟩ := huM
          have hval := cs.gammaFinal_of_hasMate_right hℓ hG hg; rw [hgf] at hval
          split_ifs at hval with hrg2 <;> try linarith
          exact Or.inr (Or.inr ⟨g, hg, hrg2⟩)
        · exfalso; rw [cs.gammaFinal_eq_gammaInit_of_notMem huN huG huM] at hgf
          rcases cs.gammaInit_cases_of_two_le_degree hℓ hG hu1 hu2 with ⟨h3, _⟩ | h1 | h2m <;>
            linarith
  · rintro (huN | ⟨huG, v, hv, hru3, hrv2⟩ | ⟨g, hg, hrg2⟩)
    · have hunull' := (cs.mem_familyN.mp huN).1; have hu1 := (cs.isNullTree_iff.mp hunull').1
      have := cs.degree_of_isFigOneTree ((cs.isNullTree_iff_isFigOneTree hℓ hG hu1).mp hunull')
      exact ⟨hu1, by omega, cs.gammaFinal_eq_zero_of_mem_familyN huN⟩
    · have hupos' := (cs.mem_familyG.mp huG).1
      have hval := cs.gammaFinal_of_mem_familyG hv; split_ifs at hval <;> try omega
      exact ⟨(cs.isPositiveTree_iff.mp hupos').1,
        cs.two_le_degree_of_isPositiveTree hℓ hupos', hval⟩
    · have hunull' := (cs.mem_connectedNullTrees.mp hg.2).1
      have hu1 := (cs.isNullTree_iff.mp hunull').1
      have := cs.degree_of_isFigOneTree ((cs.isNullTree_iff_isFigOneTree hℓ hG hu1).mp hunull')
      have hval := cs.gammaFinal_of_hasMate_right hℓ hG hg; split_ifs at hval
      exact ⟨hu1, by omega, hval⟩

theorem isHalfAlphaTree_iff_cases (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} :
    cs.IsHalfAlphaTree u ↔
      (u ∈ cs.familyG ∧ ∃ v, cs.HasMate u v ∧
        3 ≤ G.degree (cs.rootOf u) ∧ 3 ≤ G.degree (cs.rootOf v)) ∨
      (∃ g, cs.HasMate g u ∧ 3 ≤ G.degree (cs.rootOf g) ∧ 3 ≤ G.degree (cs.rootOf u)) := by
  have halpha := alphaVal_pos (by omega : 3 ≤ ℓ)
  constructor
  · rintro ⟨hu1, hu2, hgf⟩
    have huN : u ∉ cs.familyN := fun hN ↦ by
      rw [cs.gammaFinal_eq_zero_of_mem_familyN hN] at hgf; linarith
    by_cases huG : u ∈ cs.familyG
    · obtain ⟨v, hv, _⟩ := cs.existsUnique_hasMate_of_mem_familyG huG
      have hval := cs.gammaFinal_of_mem_familyG hv; rw [hgf] at hval
      split_ifs at hval with hru2 hrv2 <;> try linarith
      have hv1 := (cs.isNullTree_iff.mp (cs.mem_connectedNullTrees.mp hv.2).1).1
      have := cs.two_le_degree_of_mem_roots hℓ (cs.rootOf_mem_roots (by omega) hu1)
      have := cs.two_le_degree_of_mem_roots hℓ (cs.rootOf_mem_roots (by omega) hv1)
      exact Or.inl ⟨huG, v, hv, by omega, by omega⟩
    · by_cases huM : ∃ g : V, cs.HasMate g u
      · obtain ⟨g, hg⟩ := huM
        have hval := cs.gammaFinal_of_hasMate_right hℓ hG hg; rw [hgf] at hval
        split_ifs at hval with hrg2 hru2 <;> try linarith
        have hg1 := (cs.isPositiveTree_iff.mp (cs.mem_familyG.mp hg.1).1).1
        have := cs.two_le_degree_of_mem_roots hℓ (cs.rootOf_mem_roots (by omega) hg1)
        have := cs.two_le_degree_of_mem_roots hℓ (cs.rootOf_mem_roots (by omega) hu1)
        exact Or.inr ⟨g, hg, by omega, by omega⟩
      · exfalso; rw [cs.gammaFinal_eq_gammaInit_of_notMem huN huG huM] at hgf
        rcases cs.gammaInit_cases_of_two_le_degree hℓ hG hu1 hu2 with ⟨h3, _⟩ | h1 | h2m <;>
          linarith
  · rintro (⟨huG, v, hv, hru3, hrv3⟩ | ⟨g, hg, hrg3, hru3⟩)
    · have hupos' := (cs.mem_familyG.mp huG).1
      have hval := cs.gammaFinal_of_mem_familyG hv; split_ifs at hval <;> try omega
      exact ⟨(cs.isPositiveTree_iff.mp hupos').1,
        cs.two_le_degree_of_isPositiveTree hℓ hupos', hval⟩
    · have hunull' := (cs.mem_connectedNullTrees.mp hg.2).1
      have hu1 := (cs.isNullTree_iff.mp hunull').1
      have := cs.degree_of_isFigOneTree ((cs.isNullTree_iff_isFigOneTree hℓ hG hu1).mp hunull')
      have hval := cs.gammaFinal_of_hasMate_right hℓ hG hg; split_ifs at hval <;> try omega
      exact ⟨hu1, by omega, hval⟩

private lemma gammaFinal_cases_of_two_le_degree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V}
    (hu1 : u ∈ cs.layerD 1) (hu2 : 2 ≤ G.degree u) :
    cs.gammaFinal u = 0 ∨ cs.gammaFinal u = alphaVal ℓ / 2 ∨
    (cs.gammaFinal u = alphaVal ℓ / 3 ∧ 0 < cs.grayDeg (cs.rootOf u)) ∨
    cs.gammaFinal u = alphaVal ℓ ∨ cs.gammaFinal u = 2 * alphaVal ℓ := by
  by_cases huN : u ∈ cs.familyN
  · exact Or.inl (cs.gammaFinal_eq_zero_of_mem_familyN huN)
  · by_cases huG : u ∈ cs.familyG
    · obtain ⟨_, hv, _⟩ := cs.existsUnique_hasMate_of_mem_familyG huG
      have hval := cs.gammaFinal_of_mem_familyG hv; split_ifs at hval <;> tauto
    · by_cases huM : ∃ g : V, cs.HasMate g u
      · obtain ⟨g, hg⟩ := huM
        have hval := cs.gammaFinal_of_hasMate_right hℓ hG hg; split_ifs at hval <;> tauto
      · rw [cs.gammaFinal_eq_gammaInit_of_notMem huN huG huM]
        rcases cs.gammaInit_cases_of_two_le_degree hℓ hG hu1 hu2 with h3 | h1 | h2m <;> tauto

theorem alpha_div_three_le_gammaFinal_of_not_isZeroTree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V}
    (hu1 : u ∈ cs.layerD 1) (hu2 : 2 ≤ G.degree u) (hnz : ¬cs.IsZeroTree u) :
    alphaVal ℓ / 3 ≤ cs.gammaFinal u := by
  have halpha := (alphaVal_pos (by omega : 3 ≤ ℓ)).le
  rcases cs.gammaFinal_cases_of_two_le_degree hℓ hG hu1 hu2 with
      h0 | h2 | ⟨h3, _⟩ | h1 | h2m <;>
    [exact absurd ⟨hu1, hu2, h0⟩ hnz; linarith; linarith; linarith; linarith]

theorem alpha_div_two_le_gammaFinal_of_not_isZeroTree_of_grayDeg_eq_zero (cs : CoreSetup ℓ G)
    (hℓ : 14 ≤ ℓ) (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V}
    (hu1 : u ∈ cs.layerD 1) (hu2 : 2 ≤ G.degree u) (hnz : ¬cs.IsZeroTree u)
    (hg0 : cs.grayDeg (cs.rootOf u) = 0) :
    alphaVal ℓ / 2 ≤ cs.gammaFinal u := by
  have halpha := (alphaVal_pos (by omega : 3 ≤ ℓ)).le
  rcases cs.gammaFinal_cases_of_two_le_degree hℓ hG hu1 hu2 with
      h0 | h2 | ⟨_, hgpos⟩ | h1 | h2m <;>
    [exact absurd ⟨hu1, hu2, h0⟩ hnz; linarith; omega; linarith; linarith]

theorem alpha_le_gammaFinal_of_not_isZeroTree_of_not_isHalfAlphaTree_of_grayDeg_eq_zero
    (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ) (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V}
    (hu1 : u ∈ cs.layerD 1) (hu2 : 2 ≤ G.degree u) (hnz : ¬cs.IsZeroTree u)
    (hnh : ¬cs.IsHalfAlphaTree u) (hg0 : cs.grayDeg (cs.rootOf u) = 0) :
    alphaVal ℓ ≤ cs.gammaFinal u := by
  have halpha := (alphaVal_pos (by omega : 3 ≤ ℓ)).le
  rcases cs.gammaFinal_cases_of_two_le_degree hℓ hG hu1 hu2 with
      h0 | h2 | ⟨_, hgpos⟩ | h1 | h2m <;>
    [exact absurd ⟨hu1, hu2, h0⟩ hnz; exact absurd ⟨hu1, hu2, h2⟩ hnh; omega; linarith; linarith]

theorem gammaFinal_eq_alpha_of_degree_rootOf_eq_two (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V}
    (hu1 : u ∈ cs.layerD 1) (hu2 : 2 ≤ G.degree u)
    (hdeg2 : G.degree (cs.rootOf u) = 2) (hg0 : cs.grayDeg (cs.rootOf u) = 0) :
    cs.gammaFinal u = alphaVal ℓ := by
  have huN : u ∉ cs.familyN := fun hN ↦ by
    obtain ⟨hunull', o, ho⟩ := cs.mem_familyN.mp hN
    obtain ⟨honull', a, ha, b, hb, hed⟩ := cs.mem_connectedNullTrees.mp ho
    have ho1 := (cs.isNullTree_iff.mp honull').1
    obtain ⟨P, hP, hPlen, hPsup, hsubD, hPdeg⟩ := cs.exists_walk_of_two_isLeafGrayChain_gray
      hu1 ho1 (cs.ne_of_mem_connectedNullTrees hℓ hG hu1 ho).symm
      (cs.isFigOneTree_iff.mp ((cs.isNullTree_iff_isFigOneTree hℓ hG hu1).mp hunull'))
      (cs.isFigOneTree_iff.mp ((cs.isNullTree_iff_isFigOneTree hℓ hG ho1).mp honull')) ha hb hed
    have hr_roots := cs.rootOf_mem_roots (by omega) hu1
    have hr_not := cs.notMem_support_of_subset_setD_of_roots (hPsup ▸ hsubD) hr_roots
    let Q : G.Walk (cs.rootOf u) o := Walk.cons (cs.adj_rootOf (by omega) hu1).symm P
    have hQdeg : ∀ z ∈ Q.support, G.degree z = 2 := fun z hz ↦ by
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzP <;> [exact hdeg2; exact hPdeg z hzP]
    obtain ⟨z, hzQ, hz_core⟩ := cs.no_deg_two_path_outside (cs.rootOf u) o Q
      (hP.cons hr_not) (by simp only [Q, Walk.length_cons, hPlen]; omega) hQdeg
    rw [← CoreSetup.core_def] at hz_core; rw [Walk.support_cons, List.mem_cons] at hzQ
    rcases hzQ with rfl | hzP <;> [exact cs.notMem_core_of_mem_roots hr_roots hz_core;
      exact cs.notMem_core_of_mem_setD (hsubD (hPsup ▸ List.mem_toFinset.mpr hzP)) hz_core]
  by_cases huG : u ∈ cs.familyG
  · obtain ⟨_, hv, _⟩ := cs.existsUnique_hasMate_of_mem_familyG huG
    have hval := cs.gammaFinal_of_mem_familyG hv; split_ifs at hval; exact hval
  · by_cases huM : ∃ g : V, cs.HasMate g u
    · obtain ⟨g, hg⟩ := huM
      have hval := cs.gammaFinal_of_hasMate_right hℓ hG hg; split_ifs at hval
      · have := cs.three_le_degree_rootOf_of_hasMate hℓ hG hg; omega
      · exact hval
    · rw [cs.gammaFinal_eq_gammaInit_of_notMem huN huG huM]
      rcases cs.isPositiveTree_or_isNullTree_of_two_le_degree hℓ hG hu1 hu2 with hp | hn
      · exact cs.gammaInit_eq_alpha_of_isPositiveTree hp hg0 (by omega)
      · exact cs.gammaInit_eq_alpha_of_isNullTree hn hg0

/-! ### 3. Suspended Paths for `0`-Trees and Lemmas `\ref{akh1}`, `\ref{akh2}` -/

/-- Canonical opposite anchor `y ∈ M ∪ B ∪ D_0` of the suspended degree-two `(2ℓ - 5)`-path
associated with a `0`-tree `u` (`u` itself otherwise). -/
noncomputable def zeroTreeAnchor (cs : CoreSetup ℓ G) (u : V) : V := by
  classical exact
    if huN : u ∈ cs.familyN then cs.rootOf (cs.mem_familyN.mp huN).2.choose
    else if huG : u ∈ cs.familyG then
      (let v := (cs.mem_familyG.mp huG).2.2.choose
      (cs.blackParent (cs.rootOf v)).getD (cs.rootOf v))
    else if hM : ∃ g : V, cs.HasMate g u then
      (cs.blackParent (cs.rootOf hM.choose)).getD (cs.rootOf hM.choose)
    else u

theorem zeroTreeAnchor_def (cs : CoreSetup ℓ G) (u : V) :
    cs.zeroTreeAnchor u =
      (by classical exact
        if huN : u ∈ cs.familyN then cs.rootOf (cs.mem_familyN.mp huN).2.choose
        else if huG : u ∈ cs.familyG then
          (let v := (cs.mem_familyG.mp huG).2.2.choose
          (cs.blackParent (cs.rootOf v)).getD (cs.rootOf v))
        else if hM : ∃ g : V, cs.HasMate g u then
          (cs.blackParent (cs.rootOf hM.choose)).getD (cs.rootOf hM.choose)
        else u) := by rfl

/-- Canonical vertex support `S ⊆ D ∪ B ∪ D_0` of the suspended degree-two `(2ℓ - 5)`-path
associated with a `0`-tree `u` (`∅` otherwise). -/
noncomputable def zeroTreeSupport (cs : CoreSetup ℓ G) (u : V) : Finset V := by
  classical exact
    if huN : u ∈ cs.familyN then
      cs.subtreeVerts u ∪ cs.subtreeVerts (cs.mem_familyN.mp huN).2.choose
    else if huG : u ∈ cs.familyG then
      (let v := (cs.mem_familyG.mp huG).2.2.choose
      insert (cs.rootOf v) (cs.subtreeVerts u ∪ cs.subtreeVerts v))
    else if hM : ∃ g : V, cs.HasMate g u then
      (let g := hM.choose
      insert (cs.rootOf g) (cs.subtreeVerts u ∪ cs.subtreeVerts g))
    else ∅

theorem zeroTreeSupport_def (cs : CoreSetup ℓ G) (u : V) :
    cs.zeroTreeSupport u =
      (by classical exact
        if huN : u ∈ cs.familyN then
          cs.subtreeVerts u ∪ cs.subtreeVerts (cs.mem_familyN.mp huN).2.choose
        else if huG : u ∈ cs.familyG then
          (let v := (cs.mem_familyG.mp huG).2.2.choose
          insert (cs.rootOf v) (cs.subtreeVerts u ∪ cs.subtreeVerts v))
        else if hM : ∃ g : V, cs.HasMate g u then
          (let g := hM.choose
          insert (cs.rootOf g) (cs.subtreeVerts u ∪ cs.subtreeVerts g))
        else ∅) := by rfl

private lemma suspendedDegTwoPath_of_hasMate_degree_two (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    {u w m : V} (hu1 : u ∈ cs.layerD 1) (hw1 : w ∈ cs.layerD 1)
    (hne_root : cs.rootOf u ≠ cs.rootOf w) (hmM : m ∈ cs.core) (hrm : G.Adj (cs.rootOf w) m)
    (hrdeg : G.degree (cs.rootOf w) = 2) (P : G.Walk u w) (hP : P.IsPath)
    (hPlen : P.length = 2 * ℓ - 6)
    (hPsup : P.support.toFinset = cs.subtreeVerts u ∪ cs.subtreeVerts w)
    (hsubD : cs.subtreeVerts u ∪ cs.subtreeVerts w ⊆ cs.setD)
    (hPdeg : ∀ z ∈ P.support, G.degree z = 2) :
    IsSuspendedDegTwoPath ℓ G (cs.rootOf u) m
      (insert (cs.rootOf w) (cs.subtreeVerts u ∪ cs.subtreeVerts w)) := by
  have hrw_roots := cs.rootOf_mem_roots (by omega) hw1
  have hrw_not := cs.notMem_support_of_subset_setD_of_roots (hPsup ▸ hsubD) hrw_roots
  have hru_not := cs.notMem_support_of_subset_setD_of_roots (hPsup ▸ hsubD)
    (cs.rootOf_mem_roots (by omega) hu1)
  have hm_not := cs.notMem_support_of_subset_setD_of_core (hPsup ▸ hsubD) hmM
  let P' : G.Walk u (cs.rootOf w) := P.concat (cs.adj_rootOf (by omega) hw1)
  refine isSuspendedDegTwoPath_iff.mpr ⟨u, cs.rootOf w, P', hP.concat hrw_not _,
    by simp only [P', Walk.length_concat, hPlen]; omega, ?_, ?_, ?_,
    (cs.adj_rootOf (by omega) hu1).symm, hrm, ?_⟩
  · intro z hz; rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hzP | rfl <;> [exact hPdeg z hzP; exact hrdeg]
  · rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hm | heq) <;> [exact hru_not hm; exact hne_root heq]
  · rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hm | heq) <;> [exact hm_not hm; exact cs.notMem_core_of_mem_roots hrw_roots (heq ▸ hmM)]
  · ext z; simp [P', hPsup]

private lemma zeroTree_path_data_mate (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u w : V}
    (hmate : cs.HasMate u w ∨ cs.HasMate w u) (hrw2 : G.degree (cs.rootOf w) = 2)
    (hanc : cs.zeroTreeAnchor u = (cs.blackParent (cs.rootOf w)).getD (cs.rootOf w))
    (hsup : cs.zeroTreeSupport u = insert (cs.rootOf w) (cs.subtreeVerts u ∪ cs.subtreeVerts w)) :
    w ∈ cs.layerD 1 ∧ w ≠ u ∧ cs.rootOf w ≠ cs.rootOf u ∧
      (∃ a ∈ cs.subtreeVerts u, ∃ b ∈ cs.subtreeVerts w, s(a, b) ∈ cs.grayEdges) ∧
      cs.zeroTreeAnchor u ∈ cs.core ∪ cs.roots ∧ cs.zeroTreeSupport u ⊆ cs.setD ∪ cs.roots ∧
      IsSuspendedDegTwoPath ℓ G (cs.rootOf u) (cs.zeroTreeAnchor u) (cs.zeroTreeSupport u) := by
  have hwalk : u ∈ cs.layerD 1 ∧ w ∈ cs.layerD 1 ∧ w ≠ u ∧ cs.rootOf w ≠ cs.rootOf u ∧
      (∃ a ∈ cs.subtreeVerts u, ∃ b ∈ cs.subtreeVerts w, s(a, b) ∈ cs.grayEdges) ∧
      ∃ P : G.Walk u w, P.IsPath ∧ P.length = 2 * ℓ - 6 ∧
        P.support.toFinset = cs.subtreeVerts u ∪ cs.subtreeVerts w ∧
        cs.subtreeVerts u ∪ cs.subtreeVerts w ⊆ cs.setD ∧ ∀ z ∈ P.support, G.degree z = 2 := by
    rcases hmate with huw | hwu
    · have hupos := (cs.mem_familyG.mp huw.1).1
      obtain ⟨hwnull, a, ha, b, hb, hed⟩ := cs.mem_connectedNullTrees.mp huw.2
      obtain ⟨P, hP, hPlen, hPsup, hsubD, hPdeg⟩ := cs.exists_deg_two_walk_of_hasMate hℓ hG huw
      exact ⟨(cs.isPositiveTree_iff.mp hupos).1, (cs.isNullTree_iff.mp hwnull).1,
        (cs.ne_of_isPositiveTree_of_isNullTree hupos hwnull).symm,
        (cs.rootOf_ne_of_hasMate hℓ hG huw).symm, ⟨a, ha, b, hb, hed⟩,
        P, hP, hPlen, hPsup, hsubD, hPdeg⟩
    · have hwpos := (cs.mem_familyG.mp hwu.1).1
      obtain ⟨hunull, a, ha, b, hb, hed⟩ := cs.mem_connectedNullTrees.mp hwu.2
      obtain ⟨P, hP, hPlen, hPsup, hsubD, hPdeg⟩ := cs.exists_deg_two_walk_of_hasMate hℓ hG hwu
      have hrev : P.reverse.support.toFinset = P.support.toFinset := by ext z; simp
      exact ⟨(cs.isNullTree_iff.mp hunull).1, (cs.isPositiveTree_iff.mp hwpos).1,
        cs.ne_of_isPositiveTree_of_isNullTree hwpos hunull, cs.rootOf_ne_of_hasMate hℓ hG hwu,
        ⟨b, hb, a, ha, by rwa [Sym2.eq_swap]⟩, P.reverse, hP.reverse, by simp [hPlen],
        by rw [hrev, hPsup, union_comm], by rwa [union_comm],
        fun z hz ↦ hPdeg z (by simpa using hz)⟩
  obtain ⟨hu1, hw1, hwu, hne_root, hgray, P, hP, hPlen, hPsup, hsubD, hPdeg⟩ := hwalk
  have hrw_roots := cs.rootOf_mem_roots (by omega) hw1; have hcut := degCutoff_apply ℓ
  obtain ⟨_, m, hmM, hbp_m, hrm⟩ := cs.setD0_core_neighbor_of_deg_lt hrw_roots (by omega)
  have hanc_m : cs.zeroTreeAnchor u = m := by rw [hanc, hbp_m, Option.getD_some]
  refine ⟨hw1, hwu, hne_root, hgray, hanc_m ▸ mem_union_left _ hmM, ?_, ?_⟩
  · rw [hsup]; intro z hz; rcases mem_insert.mp hz with rfl | hzuv <;>
      [exact mem_union_right _ hrw_roots; exact mem_union_left _ (hsubD hzuv)]
  · rw [hanc_m, hsup]
    exact cs.suspendedDegTwoPath_of_hasMate_degree_two hℓ hu1 hw1 hne_root.symm hmM hrm hrw2
      P hP hPlen hPsup hsubD hPdeg

private lemma zeroTree_path_data (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : cs.IsZeroTree u) :
    ∃ w : V, w ∈ cs.layerD 1 ∧ w ≠ u ∧ cs.rootOf w ≠ cs.rootOf u ∧
      (∃ a ∈ cs.subtreeVerts u, ∃ b ∈ cs.subtreeVerts w, s(a, b) ∈ cs.grayEdges) ∧
      cs.zeroTreeAnchor u ∈ cs.core ∪ cs.roots ∧
      cs.zeroTreeSupport u ⊆ cs.setD ∪ cs.roots ∧
      IsSuspendedDegTwoPath ℓ G (cs.rootOf u) (cs.zeroTreeAnchor u) (cs.zeroTreeSupport u) ∧
      ((u ∈ cs.familyN ∧ cs.IsNullTree w ∧
          cs.zeroTreeSupport u = cs.subtreeVerts u ∪ cs.subtreeVerts w) ∨
       (cs.HasMate u w ∧ G.degree (cs.rootOf w) = 2 ∧
          cs.zeroTreeSupport u = insert (cs.rootOf w) (cs.subtreeVerts u ∪ cs.subtreeVerts w)) ∨
       (cs.HasMate w u ∧ G.degree (cs.rootOf w) = 2 ∧
          cs.zeroTreeSupport u =
            insert (cs.rootOf w) (cs.subtreeVerts u ∪ cs.subtreeVerts w))) := by
  classical
  rcases (cs.isZeroTree_iff_cases hℓ hG).mp hu with
      huN | ⟨huG, v, hv, _, hrv2⟩ | ⟨g, hg, hrg2⟩
  · obtain ⟨hunull', _⟩ := cs.mem_familyN.mp huN
    let o := (cs.mem_familyN.mp huN).2.choose
    have ho : o ∈ cs.connectedNullTrees u := (cs.mem_familyN.mp huN).2.choose_spec
    obtain ⟨honull', a, ha, b, hb, hed⟩ := cs.mem_connectedNullTrees.mp ho
    have hu1 := (cs.isNullTree_iff.mp hunull').1; have ho1 := (cs.isNullTree_iff.mp honull').1
    have hou := cs.ne_of_mem_connectedNullTrees hℓ hG hu1 ho
    obtain ⟨P, hP, hPlen, hPsup, hsubD, hPdeg⟩ := cs.exists_walk_of_two_isLeafGrayChain_gray
      hu1 ho1 hou.symm
      (cs.isFigOneTree_iff.mp ((cs.isNullTree_iff_isFigOneTree hℓ hG hu1).mp hunull'))
      (cs.isFigOneTree_iff.mp ((cs.isNullTree_iff_isFigOneTree hℓ hG ho1).mp honull')) ha hb hed
    have hru_not := cs.notMem_support_of_subset_setD_of_roots (hPsup ▸ hsubD)
      (cs.rootOf_mem_roots (by omega) hu1)
    have hro_not := cs.notMem_support_of_subset_setD_of_roots (hPsup ▸ hsubD)
      (cs.rootOf_mem_roots (by omega) ho1)
    have hne_root : cs.rootOf o ≠ cs.rootOf u := fun heq ↦
      not_common_neighbor_outside_of_deg_two_path (by omega : 5 ≤ 2 * ℓ) hG P hP (by omega)
        hPdeg hru_not ⟨cs.adj_rootOf (by omega) hu1, heq ▸ cs.adj_rootOf (by omega) ho1⟩
    have hanc : cs.zeroTreeAnchor u = cs.rootOf o := by
      rw [zeroTreeAnchor_def, dite_eq_left huN]
    have hsup : cs.zeroTreeSupport u = cs.subtreeVerts u ∪ cs.subtreeVerts o := by
      rw [zeroTreeSupport_def, dite_eq_left huN]
    refine ⟨o, ho1, hou, hne_root, ⟨a, ha, b, hb, hed⟩,
      hanc ▸ mem_union_right _ (cs.rootOf_mem_roots (by omega) ho1),
      hsup ▸ hsubD.trans subset_union_left, ?_, Or.inl ⟨huN, honull', hsup⟩⟩
    rw [hanc, hsup]
    exact isSuspendedDegTwoPath_iff.mpr ⟨u, o, P, hP, by omega, hPdeg, hru_not, hro_not,
      (cs.adj_rootOf (by omega) hu1).symm, cs.adj_rootOf (by omega) ho1, hPsup.symm⟩
  · have huN : u ∉ cs.familyN := fun hN ↦
      cs.ne_of_isPositiveTree_of_isNullTree (cs.mem_familyG.mp huG).1 (cs.mem_familyN.mp hN).1 rfl
    have hv_eq := cs.eq_of_hasMate ⟨huG, (cs.mem_familyG.mp huG).2.2.choose_spec⟩ hv
    have hanc : cs.zeroTreeAnchor u = (cs.blackParent (cs.rootOf v)).getD (cs.rootOf v) := by
      rw [zeroTreeAnchor_def, dite_eq_right huN, dite_eq_left huG, hv_eq]
    have hsup : cs.zeroTreeSupport u =
        insert (cs.rootOf v) (cs.subtreeVerts u ∪ cs.subtreeVerts v) := by
      rw [zeroTreeSupport_def, dite_eq_right huN, dite_eq_left huG, hv_eq]
    obtain ⟨hv1, hvu, hne_root, hgray, hanc_m, hsub_m, hS_m⟩ :=
      cs.zeroTree_path_data_mate hℓ hG (Or.inl hv) hrv2 hanc hsup
    exact ⟨v, hv1, hvu, hne_root, hgray, hanc_m, hsub_m, hS_m, Or.inr (Or.inl ⟨hv, hrv2, hsup⟩)⟩
  · have huN := cs.notMem_familyN_of_hasMate hℓ hG hg; have huG := cs.notMem_familyG_of_hasMate hg
    have hexM : ∃ g' : V, cs.HasMate g' u := ⟨g, hg⟩
    have hg_eq := cs.unique_mate_left hℓ hG hexM.choose_spec hg
    have hanc : cs.zeroTreeAnchor u = (cs.blackParent (cs.rootOf g)).getD (cs.rootOf g) := by
      rw [zeroTreeAnchor_def, dite_eq_right huN, dite_eq_right huG, dite_eq_left hexM, hg_eq]
    have hsup : cs.zeroTreeSupport u =
        insert (cs.rootOf g) (cs.subtreeVerts u ∪ cs.subtreeVerts g) := by
      rw [zeroTreeSupport_def, dite_eq_right huN, dite_eq_right huG, dite_eq_left hexM, hg_eq]
    obtain ⟨hg1, hgu, hne_root, hgray, hanc_m, hsub_m, hS_m⟩ :=
      cs.zeroTree_path_data_mate hℓ hG (Or.inr hg) hrg2 hanc hsup
    exact ⟨g, hg1, hgu, hne_root, hgray, hanc_m, hsub_m, hS_m, Or.inr (Or.inr ⟨hg, hrg2, hsup⟩)⟩

theorem zeroTreeAnchor_mem_core_union_roots (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : cs.IsZeroTree u) :
    cs.zeroTreeAnchor u ∈ cs.core ∪ cs.roots :=
  (cs.zeroTree_path_data hℓ hG hu).choose_spec.2.2.2.2.1

theorem zeroTreeSupport_subset_setD_union_roots (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : cs.IsZeroTree u) :
    cs.zeroTreeSupport u ⊆ cs.setD ∪ cs.roots :=
  (cs.zeroTree_path_data hℓ hG hu).choose_spec.2.2.2.2.2.1

theorem isSuspendedDegTwoPath_zeroTreeSupport (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : cs.IsZeroTree u) :
    IsSuspendedDegTwoPath ℓ G (cs.rootOf u) (cs.zeroTreeAnchor u) (cs.zeroTreeSupport u) :=
  (cs.zeroTree_path_data hℓ hG hu).choose_spec.2.2.2.2.2.2.1

theorem exists_suspendedDegTwoPath_of_isZeroTree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : cs.IsZeroTree u) :
    ∃ y ∈ cs.core ∪ cs.roots, ∃ S : Finset V,
      IsSuspendedDegTwoPath ℓ G (cs.rootOf u) y S ∧ S ⊆ cs.setD ∪ cs.roots :=
  ⟨cs.zeroTreeAnchor u, cs.zeroTreeAnchor_mem_core_union_roots hℓ hG hu,
    cs.zeroTreeSupport u, cs.isSuspendedDegTwoPath_zeroTreeSupport hℓ hG hu,
    cs.zeroTreeSupport_subset_setD_union_roots hℓ hG hu⟩

private lemma zeroTree_partner_ne (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u₁ u₂ w : V}
    (hu₁1 : u₁ ∈ cs.layerD 1) (hu₂1 : u₂ ∈ cs.layerD 1) (hne : u₁ ≠ u₂) (hw₁_ne : w ≠ u₁)
    (hgray₁ : ∃ a ∈ cs.subtreeVerts u₁, ∃ b ∈ cs.subtreeVerts w, s(a, b) ∈ cs.grayEdges)
    (hgray₂ : ∃ a ∈ cs.subtreeVerts u₂, ∃ b ∈ cs.subtreeVerts w, s(a, b) ∈ cs.grayEdges)
    (hcase₁ : (u₁ ∈ cs.familyN ∧ cs.IsNullTree w) ∨ cs.HasMate u₁ w ∨ cs.HasMate w u₁)
    (hcase₂ : (u₂ ∈ cs.familyN ∧ cs.IsNullTree w) ∨ cs.HasMate u₂ w ∨ cs.HasMate w u₂) : False := by
  have null_case : cs.IsNullTree w → False := fun hwnull ↦ by
    rcases hcase₂ with ⟨_, _⟩ | _ | hm₂
    · exact cs.false_of_two_gray_to_isNullTree hℓ hG hwnull hu₁1 hu₂1 hw₁_ne.symm hne hgray₁ hgray₂
    · exact cs.false_of_two_gray_to_isNullTree hℓ hG hwnull hu₁1 hu₂1 hw₁_ne.symm hne hgray₁ hgray₂
    · exact cs.ne_of_isPositiveTree_of_isNullTree (cs.mem_familyG.mp hm₂.1).1 hwnull rfl
  rcases hcase₁ with ⟨_, hwnull⟩ | hm₁ | hm₁
  · exact null_case hwnull
  · exact null_case (cs.mem_connectedNullTrees.mp hm₁.2).1
  · have hwpos := (cs.mem_familyG.mp hm₁.1).1
    rcases hcase₂ with ⟨_, hwnull⟩ | hm₂ | hm₂
    · exact cs.ne_of_isPositiveTree_of_isNullTree hwpos hwnull rfl
    · exact cs.ne_of_isPositiveTree_of_isNullTree hwpos (cs.mem_connectedNullTrees.mp hm₂.2).1 rfl
    · exact hne (cs.eq_of_hasMate hm₁ hm₂)

private lemma mem_zeroTreeSupport_cases (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    {u w z : V} (hw1 : w ∈ cs.layerD 1) (hz : z ∈ cs.zeroTreeSupport u)
    (hcase : (u ∈ cs.familyN ∧ cs.IsNullTree w ∧
        cs.zeroTreeSupport u = cs.subtreeVerts u ∪ cs.subtreeVerts w) ∨
      (cs.HasMate u w ∧ G.degree (cs.rootOf w) = 2 ∧
        cs.zeroTreeSupport u = insert (cs.rootOf w) (cs.subtreeVerts u ∪ cs.subtreeVerts w)) ∨
      (cs.HasMate w u ∧ G.degree (cs.rootOf w) = 2 ∧
        cs.zeroTreeSupport u = insert (cs.rootOf w) (cs.subtreeVerts u ∪ cs.subtreeVerts w))) :
    z ∈ cs.subtreeVerts u ∪ cs.subtreeVerts w ∨
      (z ∉ cs.setD ∧ z = cs.rootOf w ∧ G.degree z = 2) := by
  have hrnot : cs.rootOf w ∉ cs.setD := fun hD ↦
    cs.notMem_roots_of_mem_setD hD (cs.rootOf_mem_roots (by omega) hw1)
  rcases hcase with ⟨_, _, hsup⟩ | ⟨_, hdeg, hsup⟩ | ⟨_, hdeg, hsup⟩
  · left; rwa [← hsup]
  all_goals
    rcases mem_insert.mp (hsup ▸ hz) with rfl | hzuv <;>
      [exact Or.inr ⟨hrnot, rfl, hdeg⟩; exact Or.inl hzuv]

theorem pairwiseDisjoint_zeroTreeSupport_of_same_root (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u₁ u₂ : V}
    (hu₁ : cs.IsZeroTree u₁) (hu₂ : cs.IsZeroTree u₂)
    (hroot : cs.rootOf u₁ = cs.rootOf u₂) (hne : u₁ ≠ u₂) :
    Disjoint (cs.zeroTreeSupport u₁) (cs.zeroTreeSupport u₂) := by
  obtain ⟨w₁, hw₁1, hw₁_ne, hrw₁, hgray₁, _, _, _, hcase₁⟩ := cs.zeroTree_path_data hℓ hG hu₁
  obtain ⟨w₂, hw₂1, _, hrw₂, hgray₂, _, _, _, hcase₂⟩ := cs.zeroTree_path_data hℓ hG hu₂
  have hw_ne : w₁ ≠ w₂ := by
    rintro rfl; refine cs.zeroTree_partner_ne hℓ hG hu₁.1 hu₂.1 hne hw₁_ne hgray₁ hgray₂ ?_ ?_ <;>
      [rcases hcase₁ with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩;
       rcases hcase₂ with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩] <;> tauto
  rw [Finset.disjoint_left]; intro z hz₁ hz₂
  have hz_setD : ∀ {a b : V}, z ∈ cs.subtreeVerts a ∪ cs.subtreeVerts b → z ∈ cs.setD := fun h ↦ by
    rcases mem_union.mp h with ha | hb <;> exact (cs.mem_subtreeVerts.mp ‹_›).2.1
  rcases cs.mem_zeroTreeSupport_cases hℓ hw₁1 hz₁ hcase₁ with h1 | ⟨hzD, rfl, hzdeg⟩
  · rcases cs.mem_zeroTreeSupport_cases hℓ hw₂1 hz₂ hcase₂ with h2 | ⟨hzD, _, _⟩
    · rcases mem_union.mp h1 with hz_u₁ | hz_w₁ <;> rcases mem_union.mp h2 with hz_u₂ | hz_w₂
      · exact hne (cs.eq_of_mem_subtreeVerts_layerD_one hu₁.1 hu₂.1 hz_u₁ hz_u₂)
      · exact hrw₂ (by rw [← cs.eq_of_mem_subtreeVerts_layerD_one hu₁.1 hw₂1 hz_u₁ hz_w₂, hroot])
      · exact hrw₁ (by rw [cs.eq_of_mem_subtreeVerts_layerD_one hw₁1 hu₂.1 hz_w₁ hz_u₂, hroot])
      · exact hw_ne (cs.eq_of_mem_subtreeVerts_layerD_one hw₁1 hw₂1 hz_w₁ hz_w₂)
    · exact hzD (hz_setD h1)
  · rcases cs.mem_zeroTreeSupport_cases hℓ hw₂1 hz₂ hcase₂ with h2 | ⟨_, hr₂_eq, _⟩
    · exact hzD (hz_setD h2)
    · have hz_roots := cs.rootOf_mem_roots (by omega) hw₁1; have hcut := degCutoff_apply ℓ
      obtain ⟨_, m, hmM, _, hzm⟩ := cs.setD0_core_neighbor_of_deg_lt hz_roots (by omega)
      have hm_ne : ∀ {w}, w ∈ cs.layerD 1 → m ≠ w := fun hw h ↦
        cs.notMem_core_of_mem_setD (cs.mem_setD_of_mem_layerD_one (by omega) hw) (h ▸ hmM)
      exact hw_ne ((adj_iff_of_degree_eq_two hzdeg hzm (cs.adj_rootOf (by omega) hw₁1).symm
        (hm_ne hw₁1) w₂).mp (hr₂_eq ▸ (cs.adj_rootOf (by omega) hw₂1).symm)
        |>.resolve_left (hm_ne hw₂1).symm).symm

theorem pairwiseDisjoint_suspendedDegTwoPaths_of_same_root (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {x : V} {Z : Finset V}
    (hZ : ∀ u ∈ Z, cs.IsZeroTree u ∧ cs.rootOf u = x) :
    (Z : Set V).PairwiseDisjoint cs.zeroTreeSupport ∧
      ∀ u ∈ Z, cs.zeroTreeAnchor u ∈ cs.core ∪ cs.roots ∧
        cs.zeroTreeSupport u ⊆ cs.setD ∪ cs.roots ∧
        IsSuspendedDegTwoPath ℓ G x (cs.zeroTreeAnchor u) (cs.zeroTreeSupport u) := by
  refine ⟨fun u₁ hu₁ u₂ hu₂ hne ↦ cs.pairwiseDisjoint_zeroTreeSupport_of_same_root hℓ hG
    (hZ u₁ hu₁).1 (hZ u₂ hu₂).1 ((hZ u₁ hu₁).2.trans (hZ u₂ hu₂).2.symm) hne, fun u hu ↦ ?_⟩
  obtain ⟨hu_zero, hru⟩ := hZ u hu
  exact ⟨cs.zeroTreeAnchor_mem_core_union_roots hℓ hG hu_zero,
    cs.zeroTreeSupport_subset_setD_union_roots hℓ hG hu_zero,
    hru ▸ cs.isSuspendedDegTwoPath_zeroTreeSupport hℓ hG hu_zero⟩

omit [DecidableEq V] in
private lemma adj_anchor_of_two_disjoint_deg_two_paths (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {x a₁ b₁ y₁ a₂ b₂ : V}
    (p₁ : G.Walk a₁ b₁) (hp₁ : p₁.IsPath) (hp₁len : p₁.length = 2 * ℓ - 5)
    (hp₁deg : ∀ z ∈ p₁.support, G.degree z = 2)
    (hx₁ : x ∉ p₁.support) (hy₁ : y₁ ∉ p₁.support) (hxa₁ : G.Adj x a₁) (hb₁y₁ : G.Adj b₁ y₁)
    (p₂ : G.Walk a₂ b₂) (hp₂ : p₂.IsPath) (hp₂len : 2 * ℓ - 6 ≤ p₂.length)
    (hp₂deg : ∀ z ∈ p₂.support, G.degree z = 2)
    (hdisj : List.Disjoint p₁.support p₂.support) (hxa₂ : G.Adj x a₂) :
    G.Adj x y₁ := by
  obtain ⟨_, R, _, hRlen, _⟩ := exists_path_of_disjoint_deg_two_paths (by omega : 5 ≤ 2 * ℓ) hG
    p₁ hp₁ rfl hp₁deg p₂ hp₂ rfl hp₂deg hdisj (by omega) hxa₁.symm hxa₂.symm
  obtain ⟨m, hxm, hmb₁⟩ := exists_mid_of_walk_length_two (by omega : R.length = 2)
  have hp₁nil : ¬p₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hpen_mem : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
  have hb₁_iff := adj_iff_of_degree_eq_two (hp₁deg b₁ p₁.end_mem_support)
    hb₁y₁ (p₁.adj_penultimate hp₁nil).symm (fun heq ↦ hy₁ (heq ▸ hpen_mem))
  rcases (hb₁_iff m).mp hmb₁.symm with rfl | rfl
  · exact hxm
  · exact False.elim (hx₁ ((internal_deg_two_mem_support hp₁ hpen_mem
      (penultimate_ne_start_of_isPath hp₁ (by omega))
      (p₁.adj_penultimate hp₁nil).ne (hp₁deg _ hpen_mem)).1 x hxm.symm))

private lemma akh1_oriented (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ) {x y a₁ b₁ a₂ b₂ : V}
    (hxD0 : x ∈ cs.setD0) (hyM : y ∈ cs.core) (hbp_x : cs.blackParent x = some y)
    (p₁ : G.Walk a₁ b₁) (hp₁ : p₁.IsPath) (hp₁len : p₁.length = 2 * ℓ - 5)
    (hp₁deg : ∀ z ∈ p₁.support, G.degree z = 2) (hb₁y : G.Adj b₁ y) (hyp₁ : y ∉ p₁.support)
    (p₂ : G.Walk a₂ b₂) (hp₂ : p₂.IsPath) (hp₂len : p₂.length = 2 * ℓ - 5)
    (hp₂deg : ∀ z ∈ p₂.support, G.degree z = 2) (hxp₂ : x ∉ p₂.support) (hxa₂ : G.Adj x a₂)
    (hyp₂ : y ∉ p₂.support) (hdisj : List.Disjoint p₁.support p₂.support)
    (P : G.Walk a₁ a₂) (hP : P.IsPath) (hPlen : P.length = 2 * ℓ - 1) (hPsnd : P.snd = p₁.snd) :
    0 < cs.grayDeg x := by
  have hp₁nil : ¬p₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hp₂nil : ¬p₂.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hPnil : ¬P.Nil := fun h ↦ hdisj p₁.start_mem_support (h.eq ▸ p₂.start_mem_support)
  obtain ⟨Q₁, hQ₁eq⟩ := deg_two_path_first_step_forced p₁ hp₁ hp₁nil
    (fun z hz _ ↦ hp₁deg z hz) P hP hPnil hPsnd
    (fun z hz _ heq ↦ hdisj hz (heq ▸ p₂.start_mem_support))
  have hQ₁ : Q₁.IsPath := (hQ₁eq ▸ hP).of_append_right
  have hQ₁len : Q₁.length = 4 := by
    have := congrArg Walk.length hQ₁eq; rw [Walk.length_append, hp₁len, hPlen] at this; omega
  have hQ₁nil : ¬Q₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hpen_mem : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
  have hpen_not_Q₁ : p₁.penultimate ∉ Q₁.support := fun hm ↦
    (hQ₁eq ▸ hP).ne_of_mem_support_of_append (p₁.adj_penultimate hp₁nil).ne hpen_mem hm rfl
  have hb₁_iff := adj_iff_of_degree_eq_two (hp₁deg b₁ p₁.end_mem_support)
    hb₁y (p₁.adj_penultimate hp₁nil).symm (fun heq ↦ hyp₁ (heq ▸ hpen_mem))
  have hQ₁snd : Q₁.snd = y := ((hb₁_iff Q₁.snd).mp (Q₁.adj_snd hQ₁nil)).resolve_right fun heq ↦
    hpen_not_Q₁ (heq ▸ Q₁.getVert_mem_support 1)
  let Q₃₀ : G.Walk y a₂ := Q₁.tail.copy hQ₁snd rfl
  obtain ⟨hQ₃₀, hQ₃₀len, _⟩ := tail_copy_spec hQ₁ hQ₁nil hQ₁snd (Q := Q₃₀) rfl
  let Q₃ : G.Walk a₂ y := Q₃₀.reverse; have hQ₃ : Q₃.IsPath := hQ₃₀.reverse
  have hQ₃len : Q₃.length = 3 := by simp only [Q₃, Walk.length_reverse]; omega
  have hQ₃nil : ¬Q₃.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have ha₂_iff := adj_iff_of_degree_eq_two (hp₂deg a₂ p₂.start_mem_support)
    hxa₂.symm (p₂.adj_snd hp₂nil) (fun heq ↦ hxp₂ (heq ▸ p₂.getVert_mem_support 1))
  have hQ₃snd : Q₃.snd = x := by
    rcases (ha₂_iff Q₃.snd).mp (Q₃.adj_snd hQ₃nil) with hx | hp₂s
    · exact hx
    · obtain ⟨R', hR'⟩ := deg_two_path_first_step_forced p₂ hp₂ hp₂nil
        (fun z hz _ ↦ hp₂deg z hz) Q₃ hQ₃ hQ₃nil hp₂s (fun z hz _ heq ↦ hyp₂ (heq ▸ hz))
      have := congrArg Walk.length hR'; rw [Walk.length_append, hQ₃len, hp₂len] at this; omega
  let Q₄ : G.Walk x y := Q₃.tail.copy hQ₃snd rfl
  obtain ⟨_, hQ₄len, _⟩ := tail_copy_spec hQ₃ hQ₃nil hQ₃snd (Q := Q₄) rfl
  obtain ⟨w, hxw, hwy⟩ := exists_mid_of_walk_length_two (by omega : Q₄.length = 2)
  refine cs.pos_grayDeg_of_mem_grayEdges
    (cs.mem_grayEdges.mpr ⟨mem_edgeFinset.mpr hxw, fun hb ↦ ?_⟩) (Sym2.mem_mk_left x w)
  obtain ⟨u, v, hbp, he⟩ := cs.mem_blackEdges.mp hb
  rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [← hu, ← hv] at hbp; exact hwy.ne (Option.some.inj (hbp.symm.trans hbp_x))
  · rw [← hv, ← hu] at hbp
    by_cases hwD0 : w ∈ cs.setD0
    · obtain ⟨m, hmM, hm_eq, _⟩ := cs.exists_blackParent_of_mem_setD0 hwD0
      cases Option.some.inj (hm_eq.symm.trans hbp); exact (cs.mem_setD0.mp hxD0).1 hmM
    · by_cases hwD : w ∈ cs.setD
      · have hrem := cs.mem_remD.mp (cs.setD_subset_remD hwD)
        exact hrem.2.2.2 (cs.mem_setD0.mpr ⟨hrem.1, hrem.2.1, hrem.2.2.1, y, hyM, hwy⟩)
      · rw [cs.blackParent_eq_none_iff.mpr ⟨hwD0, hwD⟩] at hbp; simp at hbp

/-- If two distinct `0`-trees have the same root `x ∈ B ∪ D_0`, then `0 < g(x)`. -/
theorem pos_grayDeg_of_two_isZeroTree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {x u₁ u₂ : V} (hx : x ∈ cs.roots)
    (hu₁ : cs.IsZeroTree u₁) (hu₂ : cs.IsZeroTree u₂)
    (hru₁ : cs.rootOf u₁ = x) (hru₂ : cs.rootOf u₂ = x) (hne : u₁ ≠ u₂) :
    0 < cs.grayDeg x := by
  have hy₁_mem := cs.zeroTreeAnchor_mem_core_union_roots hℓ hG hu₁
  have hy₂_mem := cs.zeroTreeAnchor_mem_core_union_roots hℓ hG hu₂
  have hdisjS := cs.pairwiseDisjoint_zeroTreeSupport_of_same_root hℓ hG hu₁ hu₂
    (hru₁.trans hru₂.symm) hne
  obtain ⟨a₁, b₁, p₁, hp₁, hp₁len, hp₁deg, hxp₁, hy₁p₁, hxa₁, hb₁y₁, hS₁_eq⟩ :=
    isSuspendedDegTwoPath_iff.mp (hru₁ ▸ cs.isSuspendedDegTwoPath_zeroTreeSupport hℓ hG hu₁)
  obtain ⟨a₂, b₂, p₂, hp₂, hp₂len, hp₂deg, hxp₂, hy₂p₂, hxa₂, hb₂y₂, hS₂_eq⟩ :=
    isSuspendedDegTwoPath_iff.mp (hru₂ ▸ cs.isSuspendedDegTwoPath_zeroTreeSupport hℓ hG hu₂)
  have hdisj : List.Disjoint p₁.support p₂.support := fun z hz₁ hz₂ ↦
    Finset.disjoint_left.mp hdisjS (hS₁_eq ▸ List.mem_toFinset.mpr hz₁)
      (hS₂_eq ▸ List.mem_toFinset.mpr hz₂)
  have hxy₁ := adj_anchor_of_two_disjoint_deg_two_paths hℓ hG p₁ hp₁ hp₁len hp₁deg hxp₁ hy₁p₁
    hxa₁ hb₁y₁ p₂ hp₂ (by omega) hp₂deg hdisj hxa₂
  have hxy₂ := adj_anchor_of_two_disjoint_deg_two_paths hℓ hG p₂ hp₂ hp₂len hp₂deg hxp₂ hy₂p₂
    hxa₂ hb₂y₂ p₁ hp₁ (by omega) hp₁deg hdisj.symm hxa₁
  by_cases hbp₁ : cs.blackParent x = some (cs.zeroTreeAnchor u₁)
  · by_cases hbp₂ : cs.blackParent x = some (cs.zeroTreeAnchor u₂)
    · have hy_eq := Option.some.inj (hbp₁.symm.trans hbp₂)
      have hxD0 : x ∈ cs.setD0 := (cs.mem_roots.mp hx).elim (fun hB ↦ by
        rw [cs.blackParent_eq_none_of_mem_core_or_setB (Or.inr hB)] at hbp₁; simp at hbp₁) id
      obtain ⟨m, hmM, hbp_m, _⟩ := cs.exists_blackParent_of_mem_setD0 hxD0
      have hym := Option.some.inj (hbp₁.symm.trans hbp_m)
      have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ hdisj p₁.start_mem_support (heq ▸ p₂.start_mem_support)
      have hnadj : ¬G.Adj a₁ a₂ := fun hadj ↦ by
        let W : G.Walk b₁ b₂ := p₁.reverse.append (Walk.cons hadj p₂)
        have hW : W.IsPath := (Walk.isPath_append _ _).mpr ⟨hp₁.reverse, by simpa using hp₂,
          fun z hz₁ hz₂ ↦ by
            rw [Walk.support_cons, List.tail_cons] at hz₂
            exact hdisj (by simpa using hz₁) hz₂⟩
        have hWdeg : ∀ z ∈ W.support, G.degree z = 2 := fun z hz ↦ by
          rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
            Walk.support_cons, List.mem_cons] at hz
          rcases hz with hz₁ | rfl | hz₂ <;>
            [exact hp₁deg z hz₁; exact hp₁deg z p₁.start_mem_support; exact hp₂deg z hz₂]
        have hlt := length_lt_of_deg_two_path (by omega : 5 ≤ 2 * ℓ) hG W hW hWdeg
        simp [W, hp₁len, hp₂len] at hlt; omega
      obtain ⟨P, hP, hPlen⟩ := ((isSaturated_cycleGraph_iff (by omega : 3 ≤ 2 * ℓ)).mp hG).2
        ha₁₂ hnadj
      have hp₁nil : ¬p₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
      have hp₂nil : ¬p₂.Nil := fun h ↦ by have := h.length_eq_zero; omega
      have hPnil : ¬P.Nil := fun h ↦ ha₁₂ h.eq
      have ha₁_iff := adj_iff_of_degree_eq_two (hp₁deg a₁ p₁.start_mem_support)
        hxa₁.symm (p₁.adj_snd hp₁nil) (fun heq ↦ hxp₁ (heq ▸ p₁.getVert_mem_support 1))
      have ha₂_iff := adj_iff_of_degree_eq_two (hp₂deg a₂ p₂.start_mem_support)
        hxa₂.symm (p₂.adj_snd hp₂nil) (fun heq ↦ hxp₂ (heq ▸ p₂.getVert_mem_support 1))
      rcases (ha₁_iff P.snd).mp (P.adj_snd hPnil) with hsnd_x | hsnd_p₁
      · have hpen_ne_x : P.penultimate ≠ x := fun heq ↦
          snd_ne_penultimate_of_isPath hP (by omega) (hsnd_x.trans heq.symm)
        exact cs.akh1_oriented hℓ hxD0 (hym ▸ hmM) (hy_eq ▸ hbp₂)
          p₂ hp₂ hp₂len hp₂deg (hy_eq ▸ hb₂y₂) (hy_eq ▸ hy₂p₂)
          p₁ hp₁ hp₁len hp₁deg hxp₁ hxa₁ hy₁p₁ hdisj.symm P.reverse hP.reverse
          (by simp [hPlen]) (by simpa using
            ((ha₂_iff P.penultimate).mp (P.adj_penultimate hPnil).symm).resolve_left hpen_ne_x)
      · exact cs.akh1_oriented hℓ hxD0 (hym ▸ hmM) hbp₁ p₁ hp₁ hp₁len hp₁deg hb₁y₁ hy₁p₁
          p₂ hp₂ hp₂len hp₂deg hxp₂ hxa₂ (hy_eq ▸ hy₂p₂) hdisj P hP hPlen hsnd_p₁
    · exact cs.pos_grayDeg_of_mem_grayEdges
        (cs.grayEdge_of_mem_roots_of_mem_core_union_roots hx hy₂_mem hxy₂ hbp₂)
        (Sym2.mem_mk_left _ _)
  · exact cs.pos_grayDeg_of_mem_grayEdges
      (cs.grayEdge_of_mem_roots_of_mem_core_union_roots hx hy₁_mem hxy₁ hbp₁)
      (Sym2.mem_mk_left _ _)

theorem card_isZeroTree_le_one_of_grayDeg_eq_zero (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {x : V} (hx : x ∈ cs.roots)
    (hg0 : cs.grayDeg x = 0) {Z : Finset V}
    (hZ : ∀ u ∈ Z, cs.IsZeroTree u ∧ cs.rootOf u = x) : Z.card ≤ 1 := by
  by_contra hgt
  obtain ⟨u₁, hu₁Z, u₂, hu₂Z, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Z.card)
  have := cs.pos_grayDeg_of_two_isZeroTree hℓ hG hx
    (hZ u₁ hu₁Z).1 (hZ u₂ hu₂Z).1 (hZ u₁ hu₁Z).2 (hZ u₂ hu₂Z).2 hne
  omega

theorem card_isZeroTree_le_three_mul_grayDeg_of_mem_setB_of_pos_grayDeg (cs : CoreSetup ℓ G)
    (hℓ : 14 ≤ ℓ) (hG : IsSaturated (cycleGraph (2 * ℓ)) G) (hbound : HasBoundedTwinPaths ℓ G)
    {x : V} (hxB : x ∈ cs.setB) (hgpos : 0 < cs.grayDeg x) {Z : Finset V}
    (hZ : ∀ u ∈ Z, cs.IsZeroTree u ∧ cs.rootOf u = x) :
    Z.card ≤ 3 * cs.grayDeg x := by
  by_cases hcard : Z.card ≤ 1
  · omega
  · obtain ⟨hdisjZ, hpathZ⟩ := cs.pairwiseDisjoint_suspendedDegTwoPaths_of_same_root hℓ hG hZ
    have h1 := exists_distinct_anchors_of_hasBoundedTwinPaths hbound hdisjZ x cs.zeroTreeAnchor
      (fun u hu ↦ (hpathZ u hu).2.2)
    have hgray : ∀ y ∈ Z.image cs.zeroTreeAnchor, s(x, y) ∈ cs.grayEdges := fun y hy ↦ by
      obtain ⟨u, huZ, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨u', hu'Z, hne⟩ := Finset.exists_mem_ne (by omega : 1 < Z.card) u
      obtain ⟨a₁, b₁, p₁, hp₁, hp₁len, hp₁deg, hxp₁, hy₁p₁, hxa₁, hb₁y₁, hS₁⟩ :=
        isSuspendedDegTwoPath_iff.mp (hpathZ u huZ).2.2
      obtain ⟨a₂, b₂, p₂, hp₂, hp₂len, hp₂deg, hxp₂, _, hxa₂, _, hS₂⟩ :=
        isSuspendedDegTwoPath_iff.mp (hpathZ u' hu'Z).2.2
      have hdisj_p : List.Disjoint p₁.support p₂.support := fun z hz₁ hz₂ ↦
        Finset.disjoint_left.mp (hdisjZ huZ hu'Z hne.symm)
          (hS₁ ▸ List.mem_toFinset.mpr hz₁) (hS₂ ▸ List.mem_toFinset.mpr hz₂)
      have hadj := adj_anchor_of_two_disjoint_deg_two_paths hℓ hG p₁ hp₁ hp₁len hp₁deg hxp₁ hy₁p₁
        hxa₁ hb₁y₁ p₂ hp₂ (by omega) hp₂deg hdisj_p hxa₂
      refine cs.grayEdge_of_mem_roots_of_mem_core_union_roots (cs.mem_roots.mpr (Or.inl hxB))
        (hpathZ u huZ).1 hadj ?_
      rw [cs.blackParent_eq_none_of_mem_core_or_setB (Or.inr hxB)]; simp
    exact h1.trans (Nat.mul_le_mul_left 3 (cs.card_le_grayDeg_of_forall_mem_grayEdges hgray))

private lemma halfAlpha_mate_walk (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u₂ : V} (hu₂ : cs.IsHalfAlphaTree u₂) :
    ∃ m₂ : V, m₂ ∈ cs.layerD 1 ∧ (cs.HasMate u₂ m₂ ∨ cs.HasMate m₂ u₂) ∧
      3 ≤ G.degree (cs.rootOf m₂) ∧
      ∃ q : G.Walk u₂ m₂, q.IsPath ∧ q.length = 2 * ℓ - 6 ∧
        q.support.toFinset = cs.subtreeVerts u₂ ∪ cs.subtreeVerts m₂ ∧
        cs.subtreeVerts u₂ ∪ cs.subtreeVerts m₂ ⊆ cs.setD ∧
        ∀ v ∈ q.support, G.degree v = 2 := by
  rcases (cs.isHalfAlphaTree_iff_cases hℓ hG).mp hu₂ with
      ⟨_, v, hv, _, hrv3⟩ | ⟨g, hg, hrg3, _⟩
  · obtain ⟨q, hq, hqlen, hqsup, hsubD, hqdeg⟩ := cs.exists_deg_two_walk_of_hasMate hℓ hG hv
    exact ⟨v, (cs.isNullTree_iff.mp (cs.mem_connectedNullTrees.mp hv.2).1).1, Or.inl hv,
      hrv3, q, hq, hqlen, hqsup, hsubD, hqdeg⟩
  · obtain ⟨q₀, hq₀, hq₀len, hq₀sup, hsubD, hq₀deg⟩ := cs.exists_deg_two_walk_of_hasMate hℓ hG hg
    have hrev : q₀.reverse.support.toFinset = q₀.support.toFinset := by ext z; simp
    exact ⟨g, (cs.isPositiveTree_iff.mp (cs.mem_familyG.mp hg.1).1).1, Or.inr hg,
      hrg3, q₀.reverse, hq₀.reverse, by simp [hq₀len], by rw [hrev, hq₀sup, union_comm],
      by rwa [union_comm], fun z hz ↦ hq₀deg z (by simpa using hz)⟩

omit [Fintype V] [DecidableEq V] in
private lemma akh2_branch_u2 [Fintype V] (hℓ : 14 ≤ ℓ)
    {x y z a₁ b₁ c d u₂ m₂ : V} (p₁ : G.Walk a₁ b₁)
    (hc_mem : c ∈ p₁.support) (hz_not_p₁ : z ∉ p₁.support) (hyz_ne : y ≠ z)
    (hc_iff : ∀ w, G.Adj c w ↔ w = b₁ ∨ w = d) (hb₁_iff : ∀ w, G.Adj b₁ w ↔ w = y ∨ w = c)
    (hd_int : ∀ w, G.Adj d w → w ∈ p₁.support)
    (q : G.Walk u₂ m₂) (hq : q.IsPath) (hqlen : q.length = 2 * ℓ - 6)
    (hqdeg : ∀ v ∈ q.support, G.degree v = 2) (hxq : x ∉ q.support) (hzq : z ∉ q.support)
    (hxu₂ : G.Adj x u₂) (hm₂z : G.Adj m₂ z) (hc_not_q : ∀ v ∈ q.support, v ≠ m₂ → c ≠ v)
    (P₁ : G.Walk x c) (hP₁ : P₁.IsPath) (hP₁len : P₁.length = 2 * ℓ - 2)
    (hP₁u₂ : P₁.snd = u₂) : False := by
  have hP₁nil : ¬P₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
  let P₁' : G.Walk u₂ c := P₁.tail.copy hP₁u₂ rfl
  obtain ⟨hP₁', hP₁'len, hx_not_P₁'⟩ := tail_copy_spec hP₁ hP₁nil hP₁u₂ (Q := P₁') rfl
  obtain ⟨R, hR⟩ := deg_two_chain_forced q hq hxq hxu₂ (fun v hv _ ↦ hqdeg v hv)
    P₁' hP₁' hx_not_P₁' hc_not_q
  have hRlen : R.length = 3 := by
    have := congrArg Walk.length hR; rw [Walk.length_append, hqlen] at this; omega
  have hRnil : ¬R.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hqnil : ¬q.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hqpen_mem := q.getVert_mem_support (q.length - 1)
  have hqpen_not_R : q.penultimate ∉ R.support.tail := fun hm ↦
    ((Walk.isPath_append q R).mp (hR ▸ hP₁')).2.2 hqpen_mem hm
  have hm₂_iff := adj_iff_of_degree_eq_two (hqdeg m₂ q.end_mem_support)
    hm₂z (q.adj_penultimate hqnil).symm (fun heq ↦ hzq (heq ▸ hqpen_mem))
  have hRsnd : R.snd = z := ((hm₂_iff R.snd).mp (R.adj_snd hRnil)).resolve_right fun heq ↦
    hqpen_not_R (heq ▸ R.getVert_mem_tail_support hRnil one_ne_zero)
  let R₁ : G.Walk z c := R.tail.copy hRsnd rfl
  obtain ⟨_, hR₁len, _⟩ := tail_copy_spec ((hR ▸ hP₁').of_append_right) hRnil hRsnd (Q := R₁) rfl
  obtain ⟨w, hzw, hwc⟩ := exists_mid_of_walk_length_two (by omega : R₁.length = 2)
  rcases (hc_iff w).mp hwc.symm with rfl | rfl
  · rcases (hb₁_iff z).mp hzw.symm with rfl | rfl <;> [exact hyz_ne rfl; exact hz_not_p₁ hc_mem]
  · exact hz_not_p₁ (hd_int z hzw.symm)

omit [Fintype V] [DecidableEq V] in
private lemma akh2_branch_y [Fintype V] (hℓ : 14 ≤ ℓ) {x y a₁ b₁ c d : V}
    (p₁ : G.Walk a₁ b₁) (p_dl : G.Walk a₁ c) (hp_dl : p_dl.IsPath)
    (hp_dl_len : p_dl.length = 2 * ℓ - 6) (hp₁deg : ∀ v ∈ p₁.support, G.degree v = 2)
    (hp_dl_sup : ∀ v ∈ p_dl.support, v ∈ p₁.support) (hyp₁ : y ∉ p₁.support)
    (hd_mem : d ∈ p₁.support) (hd_adj_c : G.Adj d c)
    (hc_iff : ∀ w, G.Adj c w ↔ w = b₁ ∨ w = d) (hb₁_iff : ∀ w, G.Adj b₁ w ↔ w = y ∨ w = c)
    (hd_eq_pen : p_dl.penultimate = d) (P₁ : G.Walk x c) (hP₁ : P₁.IsPath)
    (hP₁len : P₁.length = 2 * ℓ - 2) (ha₁_not_P₁ : a₁ ∉ P₁.support) (hP₁y : P₁.snd = y) :
    False := by
  have hP₁nil : ¬P₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
  let P₂ : G.Walk y c := P₁.tail.copy hP₁y rfl
  obtain ⟨hP₂, hP₂len, _⟩ := tail_copy_spec hP₁ hP₁nil hP₁y (Q := P₂) rfl
  have hP₂nil : ¬P₂.Nil := fun h ↦ by have := h.length_eq_zero; omega
  rcases (hc_iff P₂.penultimate).mp (P₂.adj_penultimate hP₂nil).symm with hpen | hpen
  · let P₃ : G.Walk b₁ y := (P₂.dropLast.copy rfl hpen).reverse
    obtain ⟨hP₃, hP₃len, hc_not_P₃⟩ := dropLast_copy_reverse_spec hP₂ hP₂nil hpen (Q := P₃) rfl
    have hP₃nil : ¬P₃.Nil := fun h ↦ by have := h.length_eq_zero; omega
    have hP₃snd : P₃.snd = y := ((hb₁_iff P₃.snd).mp (P₃.adj_snd hP₃nil)).resolve_right
      fun heq ↦ hc_not_P₃ (heq ▸ P₃.getVert_mem_support 1)
    exact snd_ne_end_of_isPath hP₃ (by omega) hP₃snd
  · let P₃ : G.Walk d y := (P₂.dropLast.copy rfl hpen).reverse
    obtain ⟨hP₃, hP₃len, hc_not_P₃⟩ := dropLast_copy_reverse_spec hP₂ hP₂nil hpen (Q := P₃) rfl
    have hP₃nil : ¬P₃.Nil := fun h ↦ by have := h.length_eq_zero; omega
    have ha₁_not_P₃ : a₁ ∉ P₃.support := fun hm ↦ by
      simp only [P₃, Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hm
      rw [P₂.support_dropLast hP₂nil] at hm
      exact ha₁_not_P₁ (mem_support_of_mem_tail_support hP₁nil
        (by simpa [P₂] using List.dropLast_subset _ hm))
    have hp_dl_nil : ¬p_dl.Nil := fun h ↦ by have := h.length_eq_zero; omega
    let p_rem : G.Walk d a₁ := (p_dl.dropLast.copy rfl hd_eq_pen).reverse
    obtain ⟨hp_rem, hp_rem_len, hc_not_rem⟩ :=
      dropLast_copy_reverse_spec hp_dl hp_dl_nil hd_eq_pen (Q := p_rem) rfl
    have hp_rem_nil : ¬p_rem.Nil := fun h ↦ by have := h.length_eq_zero; omega
    have hp_rem_sup : ∀ v ∈ p_rem.support, v ∈ p₁.support := fun v hv ↦ by
      simp only [p_rem, Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hv
      rw [p_dl.support_dropLast hp_dl_nil] at hv; exact hp_dl_sup v (List.dropLast_subset _ hv)
    have hd_iff := adj_iff_of_degree_eq_two (hp₁deg d hd_mem) hd_adj_c
      (p_rem.adj_snd hp_rem_nil) (fun heq ↦ hc_not_rem (heq ▸ p_rem.getVert_mem_support 1))
    have hP₃snd : P₃.snd = p_rem.snd := ((hd_iff P₃.snd).mp (P₃.adj_snd hP₃nil)).resolve_left
      fun heq ↦ hc_not_P₃ (heq ▸ P₃.getVert_mem_support 1)
    obtain ⟨R', hR'⟩ := deg_two_path_first_step_forced p_rem hp_rem hp_rem_nil
      (fun v hv _ ↦ hp₁deg v (hp_rem_sup v hv)) P₃ hP₃ hP₃nil hP₃snd
      (fun v hv _ heq ↦ hyp₁ (heq ▸ hp_rem_sup v hv))
    exact ha₁_not_P₃
      (hR' ▸ Walk.support_subset_support_append_left p_rem R' p_rem.end_mem_support)

/-- No vertex of degree `3` is simultaneously the root of a `0`-tree and an `(α / 2)`-tree. -/
theorem not_isZeroTree_and_isHalfAlphaTree_of_degree_eq_three (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {x u₁ u₂ : V} (hx : G.degree x = 3)
    (hu₁ : cs.IsZeroTree u₁) (hu₂ : cs.IsHalfAlphaTree u₂)
    (hru₁ : cs.rootOf u₁ = x) (hru₂ : cs.rootOf u₂ = x) : False := by
  have hx_roots : x ∈ cs.roots := hru₁ ▸ cs.rootOf_mem_roots (by omega) hu₁.1
  have hcut := degCutoff_apply ℓ
  obtain ⟨_, m₀, hm₀M, _, hxm₀⟩ := cs.setD0_core_neighbor_of_deg_lt hx_roots (by omega)
  obtain ⟨w₁, hw₁1, hw₁_ne, hrw₁, hgray₁, hy_mem, _, hS₁, hcase₁⟩ :=
    cs.zeroTree_path_data hℓ hG hu₁
  obtain ⟨m₂, hm₂1, hm₂_mate, _, q, hq, hqlen, hqsup, hqsubD, hqdeg⟩ :=
    cs.halfAlpha_mate_walk hℓ hG hu₂
  have hz_roots := cs.rootOf_mem_roots (by omega) hm₂1
  have hxz_ne : x ≠ cs.rootOf m₂ := hru₂ ▸ hm₂_mate.elim
    (cs.rootOf_ne_of_hasMate hℓ hG) (fun hm ↦ (cs.rootOf_ne_of_hasMate hℓ hG hm).symm)
  have hu₁₂_ne : u₁ ≠ u₂ := fun heq ↦ by
    have := alphaVal_pos (by omega : 3 ≤ ℓ)
    linarith [hu₁.2.2, hu₂.2.2, congrArg cs.gammaFinal heq]
  have hdisj_S₁_q :
      Disjoint (cs.zeroTreeSupport u₁) (cs.subtreeVerts u₂ ∪ cs.subtreeVerts m₂) := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    rcases cs.mem_zeroTreeSupport_cases hℓ hw₁1 hv₁ hcase₁ with h_uv₁ | ⟨hv_notD, _, _⟩
    · rcases mem_union.mp h_uv₁ with hvu₁ | hvw₁ <;> rcases mem_union.mp hv₂ with hvu₂ | hvm₂
      · exact hu₁₂_ne (cs.eq_of_mem_subtreeVerts_layerD_one hu₁.1 hu₂.1 hvu₁ hvu₂)
      · exact hxz_ne (by rw [← hru₁, cs.eq_of_mem_subtreeVerts_layerD_one hu₁.1 hm₂1 hvu₁ hvm₂])
      · exact hrw₁ (by
          rw [cs.eq_of_mem_subtreeVerts_layerD_one hw₁1 hu₂.1 hvw₁ hvu₂, hru₂, ← hru₁])
      · have hw₁_eq := cs.eq_of_mem_subtreeVerts_layerD_one hw₁1 hm₂1 hvw₁ hvm₂; subst hw₁_eq
        refine cs.zeroTree_partner_ne hℓ hG hu₁.1 hu₂.1 hu₁₂_ne hw₁_ne hgray₁ ?_ ?_
          (Or.inr hm₂_mate)
        · rcases hm₂_mate with hm | hm <;>
            obtain ⟨_, a, ha, b, hb, hed⟩ := cs.mem_connectedNullTrees.mp hm.2 <;>
            [exact ⟨a, ha, b, hb, hed⟩; exact ⟨b, hb, a, ha, by rwa [Sym2.eq_swap]⟩]
        · rcases hcase₁ with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> tauto
    · exact hv_notD (hqsubD hv₂)
  rw [hru₁] at hS₁
  obtain ⟨a₁, b₁, p₁, hp₁, hp₁len, hp₁deg, hxp₁, hyp₁, hxa₁, hb₁y, hS₁_eq⟩ :=
    isSuspendedDegTwoPath_iff.mp hS₁
  have hdisj : List.Disjoint p₁.support q.support := fun v hv₁ hv₂ ↦
    Finset.disjoint_left.mp hdisj_S₁_q (hS₁_eq ▸ List.mem_toFinset.mpr hv₁)
      (hqsup ▸ List.mem_toFinset.mpr hv₂)
  have hxu₂ : G.Adj x u₂ := hru₂ ▸ (cs.adj_rootOf (by omega) hu₂.1).symm
  have hxy := adj_anchor_of_two_disjoint_deg_two_paths hℓ hG p₁ hp₁ hp₁len hp₁deg
    hxp₁ hyp₁ hxa₁ hb₁y q hq (by omega) hqdeg hdisj hxu₂
  have hxq := cs.notMem_support_of_subset_setD_of_roots (hqsup ▸ hqsubD) hx_roots
  have hzq := cs.notMem_support_of_subset_setD_of_roots (hqsup ▸ hqsubD) hz_roots
  have hz_not_p₁ : cs.rootOf m₂ ∉ p₁.support := fun hm ↦ by have := hp₁deg _ hm; omega
  have ha₁u₂ : a₁ ≠ u₂ := fun heq ↦ hdisj p₁.start_mem_support (heq ▸ q.start_mem_support)
  have ha₁y : a₁ ≠ cs.zeroTreeAnchor u₁ := fun heq ↦ hyp₁ (heq ▸ p₁.start_mem_support)
  have hu₂y : u₂ ≠ cs.zeroTreeAnchor u₁ := fun heq ↦ by
    have hu₂D := cs.mem_setD_of_mem_layerD_one (by omega) hu₂.1; rw [heq] at hu₂D
    rcases mem_union.mp hy_mem with hyM | hyR <;>
      [exact cs.notMem_core_of_mem_setD hu₂D hyM; exact cs.notMem_roots_of_mem_setD hu₂D hyR]
  have hx_iff : ∀ w : V, G.Adj x w ↔ w = a₁ ∨ w = u₂ ∨ w = cs.zeroTreeAnchor u₁ := fun w ↦ by
    have hsub : ({a₁, u₂, cs.zeroTreeAnchor u₁} : Finset V) ⊆ G.neighborFinset x := fun v hv ↦ by
      rw [mem_neighborFinset]
      rcases mem_insert.mp hv with rfl | hv' <;> [exact hxa₁;
        rcases mem_insert.mp hv' with rfl | h'' <;>
          [exact hxu₂; exact mem_singleton.mp h'' ▸ hxy]]
    have hcard3 : ({a₁, u₂, cs.zeroTreeAnchor u₁} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [ha₁u₂, ha₁y]), card_pair hu₂y]
    rw [← mem_neighborFinset, ← eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hx, hcard3]), mem_insert, mem_insert, mem_singleton]
  have hy_eq_m₀ : cs.zeroTreeAnchor u₁ = m₀ := by
    have ha₁_not_M : a₁ ∉ cs.core := by
      have hm : a₁ ∈ cs.zeroTreeSupport u₁ := hS₁_eq ▸ List.mem_toFinset.mpr p₁.start_mem_support
      rcases mem_union.mp (cs.zeroTreeSupport_subset_setD_union_roots hℓ hG hu₁ hm) with
        hD | hR <;> [exact cs.notMem_core_of_mem_setD hD; exact cs.notMem_core_of_mem_roots hR]
    have hu₂_not_M := cs.notMem_core_of_mem_setD (cs.mem_setD_of_mem_layerD_one (by omega) hu₂.1)
    rcases (hx_iff m₀).mp hxm₀ with rfl | rfl | heq <;>
      [exact absurd hm₀M ha₁_not_M; exact absurd hm₀M hu₂_not_M; exact heq.symm]
  have hyz_ne : cs.zeroTreeAnchor u₁ ≠ cs.rootOf m₂ := fun heq ↦
    cs.notMem_core_of_mem_roots hz_roots (heq ▸ hy_eq_m₀ ▸ hm₀M)
  have hp₁nil : ¬p₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hp_dl := hp₁.dropLast; have hc_adj_b₁ := p₁.adj_penultimate hp₁nil
  have hp_dl_len : p₁.dropLast.length = 2 * ℓ - 6 := by
    have := p₁.length_dropLast_add_one hp₁nil; omega
  have hp_dl_nil : ¬p₁.dropLast.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hd_adj_c := p₁.dropLast.adj_penultimate hp_dl_nil
  have hc_mem : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
  have hc_ne_a₁ := penultimate_ne_start_of_isPath hp₁ (by omega)
  have hp_dl_sup : ∀ v ∈ p₁.dropLast.support, v ∈ p₁.support := fun v hv ↦ by
    rw [p₁.support_dropLast hp₁nil] at hv; exact List.dropLast_subset _ hv
  have hd_mem_dl := p₁.dropLast.getVert_mem_support (p₁.dropLast.length - 1)
  have hd_mem := hp_dl_sup _ hd_mem_dl
  have hd_ne_b₁ := ne_of_mem_of_notMem hd_mem_dl (notMem_dropLast_support_of_isPath hp₁ hp₁nil)
  have hd_int := internal_deg_two_mem_support hp₁ hd_mem
    (penultimate_ne_start_of_isPath hp_dl (by omega)) hd_ne_b₁ (hp₁deg _ hd_mem)
  have hc_iff := adj_iff_of_degree_eq_two (hp₁deg _ hc_mem) hc_adj_b₁ hd_adj_c.symm
    (fun heq ↦ hd_ne_b₁ heq.symm)
  have hb₁_iff := adj_iff_of_degree_eq_two (hp₁deg b₁ p₁.end_mem_support)
    hb₁y hc_adj_b₁.symm (fun heq ↦ hyp₁ (heq ▸ hc_mem))
  have ha₁_iff := adj_iff_of_degree_eq_two (hp₁deg a₁ p₁.start_mem_support)
    hxa₁.symm (p₁.adj_snd hp₁nil) (fun heq ↦ hxp₁ (heq ▸ p₁.getVert_mem_support 1))
  have hnadj_ac : ¬G.Adj a₁ p₁.penultimate := fun hadj ↦ by
    rcases (ha₁_iff p₁.penultimate).mp hadj with rfl | hcs <;>
      [exact hxp₁ hc_mem; exact snd_ne_penultimate_of_isPath hp₁ (by omega) hcs.symm]
  obtain ⟨P, hP, hPlen⟩ := ((isSaturated_cycleGraph_iff (by omega : 3 ≤ 2 * ℓ)).mp hG).2
    hc_ne_a₁.symm hnadj_ac
  have hPnil : ¬P.Nil := fun h ↦ hc_ne_a₁ h.eq.symm
  have hPsnd : P.snd = x :=
    ((ha₁_iff P.snd).mp (P.adj_snd hPnil)).elim id fun hps ↦ by
      obtain ⟨R, hR⟩ := deg_two_path_first_step_forced p₁.dropLast hp_dl hp_dl_nil
        (fun v hv _ ↦ hp₁deg v (hp_dl_sup v hv)) P hP hPnil
        (hps.trans (p₁.snd_dropLast_eq_snd (by omega)).symm) (fun v _ hvc heq ↦ hvc heq.symm)
      have hRnil : R.Nil := Walk.isPath_iff_nil.mp ((hR ▸ hP).of_append_right)
      have := congrArg Walk.length hR
      rw [Walk.length_append, hPlen, hp_dl_len, hRnil.length_eq_zero, add_zero] at this; omega
  let P₁ : G.Walk x p₁.penultimate := P.tail.copy hPsnd rfl
  obtain ⟨hP₁, hP₁len', ha₁_not_P₁⟩ := tail_copy_spec hP hPnil hPsnd (Q := P₁) rfl
  have hP₁len : P₁.length = 2 * ℓ - 2 := by omega
  have hP₁nil : ¬P₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hP₁snd : P₁.snd = u₂ ∨ P₁.snd = cs.zeroTreeAnchor u₁ :=
    (hx_iff P₁.snd).mp (P₁.adj_snd hP₁nil) |>.elim
      (fun ha₁ ↦ False.elim (ne_of_mem_of_notMem (P₁.getVert_mem_support 1) ha₁_not_P₁ ha₁)) id
  rcases hP₁snd with hP₁u₂ | hP₁y
  · exact akh2_branch_u2 hℓ p₁ hc_mem hz_not_p₁ hyz_ne hc_iff hb₁_iff hd_int.1
      q hq hqlen hqdeg hxq hzq hxu₂ (cs.adj_rootOf (by omega) hm₂1)
      (fun v hv _ heq ↦ hdisj hc_mem (heq ▸ hv)) P₁ hP₁ hP₁len hP₁u₂
  · exact akh2_branch_y hℓ p₁ p₁.dropLast hp_dl hp_dl_len hp₁deg hp_dl_sup hyp₁ hd_mem
      hd_adj_c hc_iff hb₁_iff rfl P₁ hP₁ hP₁len ha₁_not_P₁ hP₁y

end CoreSetup

end Papers.arxiv_2506_09767
