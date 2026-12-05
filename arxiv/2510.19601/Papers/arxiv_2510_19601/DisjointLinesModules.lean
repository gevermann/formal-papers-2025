module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martín Matamala, "A characterization of
   graphs of diameter two with fewer lines than vertices", arXiv:2510.19601 (v1),
   https://arxiv.org/abs/2510.19601v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19601.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Disjoint-Lines Case Part 1: Equivalence Classes, Modules, and `\mathcal{A}_3`, `\mathcal{A}_2'`

Formalizes part 1 of the case `d_2(x) ≥ 2` and `\mathcal{L}_1^x ∩ \mathcal{L}_2^x = ∅` from
`arXiv:2510.19601v1` (`main.tex:191-284`, Claims 7–11), plus sharp Claim 9 (`desline_sharp_adj`,
`desline_sharp`, `desline_adj_pair`, `desline_not_adj_pair`) avoiding `|L(G)| < |V|` so Claims
10–13 remain non-circular. Literal Claim 9 follows after Claims 12–13 in
`DisjointLinesClassification.lean`.

## Source correspondence

* `\label{cl:atwounionathreenonempty}` (lines 194–205): `claim_seven_adjLines_ncard_lt`
* Claim 8 (lines 207–216): `adjLineClass`, `claim_eight_isIndepSet_and_isModule`
* Sharp Claim 9 (lines 218–226): `desline_sharp_adj`, `desline_sharp`, `desline_adj_pair`,
  `desline_not_adj_pair` (literal `\label{cl:desline}` in `DisjointLinesClassification.lean`)
* Partition of `N(x)` (lines 228–243): `partA1`, `partA2`, `partA3`, `partA2Prime`,
  `partA2DoublePrime`, `partA2_union_partA3_nonempty`
* `\label{cl:athree}` (lines 248–264): `familyA3Unit`, `familyA3`, `claim_ten_familyA3`
* `\label{cl:linetwoprime}` (lines 266–284): `familyA2PrimePair`, `familyA2Prime`,
  `claim_eleven_familyA2Prime`
-/

public section

namespace Papers.arxiv_2510_19601

open SimpleGraph

variable {V : Type*}

-- ## Claim 7

private lemma not_mem_graphLine_of_secondNeighbors {G : SimpleGraph V} (hG : G.diam = 2)
    {x b₁ b₂ : V} (hb₁ : b₁ ∈ secondNeighbors G x) (hb₂ : b₂ ∈ secondNeighbors G x)
    (hne : b₁ ≠ b₂) : x ∉ graphLine G b₁ b₂ := by
  rw [mem_graphLine_iff_edist]
  have h1 := mem_secondNeighbors_iff.mp hb₁; have h2 := mem_secondNeighbors_iff.mp hb₂
  have hd₁ := edist_eq_two_of_ne_of_not_adj hG h1.1.symm h1.2
  have hd₂ := edist_eq_two_of_ne_of_not_adj hG h2.1.symm h2.2
  have hle : G.edist b₁ b₂ ≤ 2 := (ediam_eq_two_props hG).2.2.1 b₁ b₂
  have h1le : (1 : ℕ∞) ≤ G.edist b₁ b₂ := Order.one_le_iff_pos.mpr (edist_pos_of_ne hne)
  rintro (⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩)
  · rw [edist_comm (u := b₁), hd₁, hd₂] at hs; exact absurd (hs ▸ hle) (by decide)
  · rw [hd₁, hd₂] at hs; exact absurd (hs ▸ add_le_add_right h1le 2) (by decide)
  · rw [edist_comm (u := b₁) (v := x), edist_comm (u := b₂) (v := x), hd₁, hd₂] at hs
    exact absurd (hs ▸ add_le_add_left h1le 2) (by decide)

/-- **Claim 7**: If `d_2(x) ≥ 2`, `|L(G)| < |V|`,
and `\mathcal{L}_1^x ∩ \mathcal{L}_2^x = ∅`, then `|\mathcal{L}_1^x| < d(x)`. -/
theorem claim_seven_adjLines_ncard_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} (hG : G.diam = 2) (hlines : (lineSet G).ncard < Fintype.card V)
    (h2 : 2 ≤ secondDegree G x) (hdisj : Disjoint (adjLines G x) (nonAdjLines G x)) :
    (adjLines G x).ncard < G.degree x := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hne⟩ := (Set.one_lt_ncard_iff (secondNeighbors G x).toFinite).mp
    (by rw [← secondDegree_def]; omega)
  have hsub : adjLines G x ∪ nonAdjLines G x ⊂ lineSet G := (Set.ssubset_iff_of_subset
    (Set.union_subset (adjLines_subset_lineSet G x) (nonAdjLines_subset_lineSet G x))).mpr
      ⟨graphLine G b₁ b₂, graphLine_mem_lineSet hne, fun hm ↦
        not_mem_graphLine_of_secondNeighbors hG hb₁ hb₂ hne
          (mem_of_mem_adjLines_union_nonAdjLines hG hm)⟩
  have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
  have hcard := card_eq_degree_add_secondDegree_add_one G x
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ncard_nonAdjLines_eq hG x] at hlt
  omega

-- ## Equivalence Classes and Claim 8

/-- Equivalence class `[u] = \{v ∈ N(x) | \overline{xu} = \overline{xv}\}` of `u` in `N(x)`. -/
def adjLineClass (G : SimpleGraph V) (x u : V) : Set V :=
  {v ∈ G.neighborSet x | graphLine G x u = graphLine G x v}

theorem adjLineClass_def (G : SimpleGraph V) (x u : V) :
    adjLineClass G x u = {v ∈ G.neighborSet x | graphLine G x u = graphLine G x v} := by rfl

@[simp] theorem mem_adjLineClass_iff {G : SimpleGraph V} {x u v : V} :
    v ∈ adjLineClass G x u ↔ G.Adj x v ∧ graphLine G x u = graphLine G x v := by rfl

theorem mem_adjLineClass_self {G : SimpleGraph V} {x u : V} (hu : u ∈ G.neighborSet x) :
    u ∈ adjLineClass G x u := ⟨hu, rfl⟩

theorem adjLineClass_subset_neighborSet (G : SimpleGraph V) (x u : V) :
    adjLineClass G x u ⊆ G.neighborSet x := fun _ hv ↦ hv.1

theorem adjLineClass_eq_of_mem {G : SimpleGraph V} {x u v : V}
    (hv : v ∈ adjLineClass G x u) : adjLineClass G x v = adjLineClass G x u := by
  ext w; simp only [mem_adjLineClass_iff]
  exact ⟨fun hw ↦ ⟨hw.1, hv.2.trans hw.2⟩, fun hw ↦ ⟨hw.1, hv.2.symm.trans hw.2⟩⟩

theorem adjLineClass_disjoint_or_eq (G : SimpleGraph V) (x u v : V) :
    Disjoint (adjLineClass G x u) (adjLineClass G x v) ∨
      adjLineClass G x u = adjLineClass G x v := by
  by_cases h : (adjLineClass G x u ∩ adjLineClass G x v).Nonempty
  · obtain ⟨_, hwu, hwv⟩ := h
    exact Or.inr ((adjLineClass_eq_of_mem hwu).symm.trans (adjLineClass_eq_of_mem hwv))
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

theorem adjLineClass_disjoint_of_notMem {G : SimpleGraph V} {x u v : V}
    (hv : v ∈ G.neighborSet x) (hnot : v ∉ adjLineClass G x u) :
    Disjoint (adjLineClass G x u) (adjLineClass G x v) :=
  (adjLineClass_disjoint_or_eq G x u v).resolve_right fun heq ↦
    hnot (heq ▸ mem_adjLineClass_self hv)

private lemma mem_graphLine_neighbor_iff_not_adj {G : SimpleGraph V} (hG : G.diam = 2)
    {x v w : V} (hv : v ∈ G.neighborSet x) (hw : w ∈ G.neighborSet x) :
    w ∈ graphLine G x v ↔ ¬ G.Adj v w := by
  rw [graphLine_eq_of_adj hG hv]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
    mem_neighborSet]
  exact ⟨by rintro (((rfl | rfl) | ⟨_, h⟩) | ⟨_, h⟩) <;>
      first | exact absurd hw G.irrefl | exact G.irrefl | exact h | exact absurd hw h,
    fun h ↦ Or.inl (Or.inr ⟨hw, h⟩)⟩

private lemma mem_graphLine_secondNeighbor_iff_adj {G : SimpleGraph V} (hG : G.diam = 2)
    {x v z : V} (hv : v ∈ G.neighborSet x) (hz : z ∈ secondNeighbors G x) :
    z ∈ graphLine G x v ↔ G.Adj v z := by
  obtain ⟨hzne, hznadj⟩ := mem_secondNeighbors_iff.mp hz
  rw [graphLine_eq_of_adj hG hv]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
    mem_neighborSet]
  exact ⟨by rintro (((rfl | rfl) | ⟨h, _⟩) | ⟨h, _⟩) <;>
      first | exact absurd rfl hzne | exact absurd hv hznadj | exact absurd h hznadj | exact h,
    fun h ↦ Or.inr ⟨h, hznadj⟩⟩

/-- **Claim 8**: For each `u ∈ N(x)`, `[u]` is an independent set and a module of `G`. -/
theorem claim_eight_isIndepSet_and_isModule {G : SimpleGraph V} (hG : G.diam = 2)
    {x u : V} (hu : u ∈ G.neighborSet x) :
    G.IsIndepSet (adjLineClass G x u) ∧ G.IsModule (adjLineClass G x u) := by
  have hadj_u : ∀ {v z : V}, v ∈ adjLineClass G x u → (G.Adj z v ↔ G.Adj z u) := by
    intro v z hv
    by_cases hzx : z = x
    · subst z; exact ⟨fun _ ↦ hu, fun _ ↦ hv.1⟩
    by_cases hxz : G.Adj x z
    · have h1 := mem_graphLine_neighbor_iff_not_adj hG hv.1 hxz
      rw [← hv.2, mem_graphLine_neighbor_iff_not_adj hG hu hxz] at h1
      simpa [G.adj_comm] using (not_iff_not.mp h1).symm
    · have hzn := mem_secondNeighbors_iff.mpr ⟨hzx, hxz⟩
      have h1 := mem_graphLine_secondNeighbor_iff_adj hG hv.1 hzn
      rw [← hv.2, mem_graphLine_secondNeighbor_iff_adj hG hu hzn] at h1
      simpa [G.adj_comm] using h1.symm
  refine ⟨fun v hv w hw _ ↦ (mem_graphLine_neighbor_iff_not_adj hG hv.1 hw.1).mp
      (hv.2.symm.trans hw.2 ▸ mem_graphLine_right hw.1.reachable), ?_⟩
  rw [isModule_iff]; intro z _ v w hv hw; exact (hadj_u hv).trans (hadj_u hw).symm

-- ## Sharp Claim 9

private lemma adjLineClass_subset_graphLine_of_adj_left {G : SimpleGraph V} (hG : G.diam = 2)
    {x u v w : V} (hv : v ∈ adjLineClass G x u) (hadj : G.Adj v w) :
    adjLineClass G x u ⊆ graphLine G v w := by
  rw [← adjLineClass_eq_of_mem hv]
  obtain ⟨hindep, hmod⟩ := claim_eight_isIndepSet_and_isModule hG hv.1
  have hv_self := mem_adjLineClass_self hv.1
  have hw_not : w ∉ adjLineClass G x v := fun hw ↦ hindep hv_self hw (G.ne_of_adj hadj) hadj
  intro s hs; by_cases hsv : s = v
  · exact hsv.symm ▸ mem_graphLine_left hadj.reachable
  · rw [graphLine_eq_of_adj hG hadj]
    exact Or.inr ⟨(hmod.adj_iff hw_not hv_self hs).mp hadj.symm, hindep hv_self hs (Ne.symm hsv)⟩

private lemma subset_or_disjoint_of_adj_pair {G : SimpleGraph V} {M L : Set V} {u v w : V}
    (hmod : G.IsModule M) (hu : u ∈ M) (hv : v ∉ M) (hw : w ∉ M) (P : Prop → Prop → Prop)
    (hiff : ∀ s ∈ M, s ∈ L ↔ P (G.Adj v s) (G.Adj w s)) : M ⊆ L ∨ Disjoint M L := by
  have hc : ∀ s ∈ M, P (G.Adj v u) (G.Adj w u) ↔ P (G.Adj v s) (G.Adj w s) := fun s hs ↦ by
    rw [hmod.adj_iff hv hu hs, hmod.adj_iff hw hu hs]
  by_cases huL : u ∈ L
  · exact Or.inl fun s hs ↦ (hiff s hs).mpr ((hc s hs).mp ((hiff u hu).mp huL))
  · exact Or.inr (Set.disjoint_left.mpr fun s hs hsL ↦
      huL ((hiff u hu).mpr ((hc s hs).mpr ((hiff s hs).mp hsL))))

/-- Adjacent case of sharp Claim 9: if `G.Adj v w`, then for every `u ∈ N(x)`, either
`[u] ⊆ \overline{vw}` or `[u] ∩ \overline{vw} = ∅`. -/
theorem desline_sharp_adj {G : SimpleGraph V} (hG : G.diam = 2) {x v w u : V}
    (hu : u ∈ G.neighborSet x) (hadj : G.Adj v w) :
    adjLineClass G x u ⊆ graphLine G v w ∨ Disjoint (adjLineClass G x u) (graphLine G v w) := by
  by_cases hv : v ∈ adjLineClass G x u
  · exact Or.inl (adjLineClass_subset_graphLine_of_adj_left hG hv hadj)
  by_cases hw : w ∈ adjLineClass G x u
  · rw [graphLine_comm]; exact Or.inl (adjLineClass_subset_graphLine_of_adj_left hG hw hadj.symm)
  refine subset_or_disjoint_of_adj_pair (claim_eight_isIndepSet_and_isModule hG hu).2
    (mem_adjLineClass_self hu) hv hw (fun a b ↦ (a ∧ ¬ b) ∨ (b ∧ ¬ a)) fun s hs ↦ ?_
  rw [graphLine_eq_of_adj hG hadj]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
    mem_neighborSet]
  have hsv : s ≠ v := fun h ↦ hv (h ▸ hs); have hsw : s ≠ w := fun h ↦ hw (h ▸ hs); tauto

/-- Sharp Claim 9 (without `|L(G)| < |V|`): if `u ∈ N(x) \ {v, w}` and either
`Disjoint [u] {v, w}` or `G.Adj v w`, then `[u] ⊆ \overline{vw}` or `[u] ∩ \overline{vw} = ∅`. -/
theorem desline_sharp {G : SimpleGraph V} (hG : G.diam = 2) {x v w u : V}
    (hu : u ∈ G.neighborSet x \ {v, w})
    (hcond : Disjoint (adjLineClass G x u) {v, w} ∨ G.Adj v w) :
    adjLineClass G x u ⊆ graphLine G v w ∨ Disjoint (adjLineClass G x u) (graphLine G v w) := by
  rcases hcond with hdisj | hadj
  · by_cases hadj : G.Adj v w
    · exact desline_sharp_adj hG hu.1 hadj
    by_cases hvw : v = w
    · subst w; exact Or.inl fun s _ ↦ (mem_graphLine_iff_edist).mpr
        (Or.inr (Or.inr ⟨(ediam_eq_two_props hG).1 v s, by simp⟩))
    have hv : v ∉ adjLineClass G x u := fun h ↦ Set.disjoint_left.mp hdisj h (Or.inl rfl)
    have hw : w ∉ adjLineClass G x u := fun h ↦ Set.disjoint_left.mp hdisj h (Or.inr rfl)
    refine subset_or_disjoint_of_adj_pair (claim_eight_isIndepSet_and_isModule hG hu.1).2
      (mem_adjLineClass_self hu.1) hv hw (fun a b ↦ a ∧ b) fun s hs ↦ ?_
    rw [graphLine_eq_of_not_adj hG hvw hadj]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff,
      mem_neighborSet]
    have hsv : s ≠ v := fun h ↦ hv (h ▸ hs); have hsw : s ≠ w := fun h ↦ hw (h ▸ hs); tauto
  · exact desline_sharp_adj hG hu.1 hadj

/-- Second statement of Claim 9 for adjacent `v, w ∈ N(x)`: `[v] ∪ [w] ⊆ \overline{vw}`. -/
theorem desline_adj_pair {G : SimpleGraph V} (hG : G.diam = 2) {x v w : V}
    (hv : v ∈ G.neighborSet x) (hw : w ∈ G.neighborSet x) (hadj : G.Adj v w) :
    adjLineClass G x v ∪ adjLineClass G x w ⊆ graphLine G v w :=
  Set.union_subset (adjLineClass_subset_graphLine_of_adj_left hG (mem_adjLineClass_self hv) hadj)
    (graphLine_comm G v w ▸
      adjLineClass_subset_graphLine_of_adj_left hG (mem_adjLineClass_self hw) hadj.symm)

/-- Second statement of Claim 9 for distinct non-adjacent `v, w ∈ N(x)`:
`([v] ∪ [w]) ∩ \overline{vw} = \{v, w\}`. -/
theorem desline_not_adj_pair {G : SimpleGraph V} (hG : G.diam = 2) {x v w : V}
    (hv : v ∈ G.neighborSet x) (hw : w ∈ G.neighborSet x) (hne : v ≠ w)
    (hnadj : ¬ G.Adj v w) :
    (adjLineClass G x v ∪ adjLineClass G x w) ∩ graphLine G v w = {v, w} := by
  have hiv := (claim_eight_isIndepSet_and_isModule hG hv).1
  have hiw := (claim_eight_isIndepSet_and_isModule hG hw).1
  rw [graphLine_eq_of_not_adj hG hne hnadj]; ext z
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_neighborSet]
  refine ⟨fun ⟨hz, h⟩ ↦ h.elim id fun ⟨hvz, hwz⟩ ↦ hz.elim
      (fun h ↦ absurd hvz (hiv (mem_adjLineClass_self hv) h (G.ne_of_adj hvz)))
      (fun h ↦ absurd hwz (hiw (mem_adjLineClass_self hw) h (G.ne_of_adj hwz))), by
    rintro (rfl | rfl) <;> [exact ⟨Or.inl (mem_adjLineClass_self hv), Or.inl (Or.inl rfl)⟩;
      exact ⟨Or.inr (mem_adjLineClass_self hw), Or.inl (Or.inr rfl)⟩]⟩

private lemma adjLineClass_subset_of_notMem_pair_inter {G : SimpleGraph V} (hG : G.diam = 2)
    {x u v w a : V} (hu : u ∈ G.neighborSet x) (hv : v ∉ adjLineClass G x u)
    (hw : w ∉ adjLineClass G x u) (ha : a ∈ adjLineClass G x u) (haL : a ∈ graphLine G v w) :
    adjLineClass G x u ⊆ graphLine G v w :=
  have hdisj : Disjoint (adjLineClass G x u) {v, w} :=
    Set.disjoint_insert_right.mpr ⟨hv, Set.disjoint_singleton_right.mpr hw⟩
  (desline_sharp hG ⟨hu, fun hm ↦ Set.disjoint_left.mp hdisj (mem_adjLineClass_self hu) hm⟩
    (Or.inl hdisj)).resolve_right fun hd ↦ Set.disjoint_left.mp hd ha haL

-- ## Partition of N(x)

/-- `A_1 = \{u ∈ N(x) | |[u]| = 1\}`. -/
noncomputable def partA1 (G : SimpleGraph V) (x : V) : Set V :=
  {u ∈ G.neighborSet x | (adjLineClass G x u).ncard = 1}

theorem partA1_def (G : SimpleGraph V) (x : V) :
    partA1 G x = {u ∈ G.neighborSet x | (adjLineClass G x u).ncard = 1} := by rfl

@[simp] theorem mem_partA1_iff {G : SimpleGraph V} {x u : V} :
    u ∈ partA1 G x ↔ G.Adj x u ∧ (adjLineClass G x u).ncard = 1 := by rfl

/-- `A_2 = \{u ∈ N(x) | |[u]| = 2\}`. -/
noncomputable def partA2 (G : SimpleGraph V) (x : V) : Set V :=
  {u ∈ G.neighborSet x | (adjLineClass G x u).ncard = 2}

theorem partA2_def (G : SimpleGraph V) (x : V) :
    partA2 G x = {u ∈ G.neighborSet x | (adjLineClass G x u).ncard = 2} := by rfl

@[simp] theorem mem_partA2_iff {G : SimpleGraph V} {x u : V} :
    u ∈ partA2 G x ↔ G.Adj x u ∧ (adjLineClass G x u).ncard = 2 := by rfl

/-- `A_3 = \{u ∈ N(x) | |[u]| ≥ 3\}`. -/
noncomputable def partA3 (G : SimpleGraph V) (x : V) : Set V :=
  {u ∈ G.neighborSet x | 3 ≤ (adjLineClass G x u).ncard}

theorem partA3_def (G : SimpleGraph V) (x : V) :
    partA3 G x = {u ∈ G.neighborSet x | 3 ≤ (adjLineClass G x u).ncard} := by rfl

@[simp] theorem mem_partA3_iff {G : SimpleGraph V} {x u : V} :
    u ∈ partA3 G x ↔ G.Adj x u ∧ 3 ≤ (adjLineClass G x u).ncard := by rfl

/-- `A_2' = \{u ∈ A_2 | ∃ v ∈ N(x) \setminus [u], uv ∉ E\}`. -/
noncomputable def partA2Prime (G : SimpleGraph V) (x : V) : Set V :=
  {u ∈ partA2 G x | ∃ v ∈ G.neighborSet x \ adjLineClass G x u, ¬ G.Adj u v}

theorem partA2Prime_def (G : SimpleGraph V) (x : V) :
    partA2Prime G x =
      {u ∈ partA2 G x | ∃ v ∈ G.neighborSet x \ adjLineClass G x u, ¬ G.Adj u v} := by rfl

@[simp] theorem mem_partA2Prime_iff {G : SimpleGraph V} {x u : V} :
    u ∈ partA2Prime G x ↔ G.Adj x u ∧ (adjLineClass G x u).ncard = 2 ∧
      ∃ v, G.Adj x v ∧ graphLine G x u ≠ graphLine G x v ∧ ¬ G.Adj u v := by
  rw [partA2Prime_def]; simp only [Set.mem_ofPred_eq, mem_partA2_iff, Set.mem_sdiff,
    mem_neighborSet, mem_adjLineClass_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, v, ⟨hv, hn⟩, hn'⟩ ↦ ⟨h1, h2, v, hv, fun h ↦ hn ⟨hv, h⟩, hn'⟩,
    fun ⟨h1, h2, v, hv, hne, hn'⟩ ↦ ⟨⟨h1, h2⟩, v, ⟨hv, fun h ↦ hne h.2⟩, hn'⟩⟩

/-- `A_2'' = A_2 \setminus A_2'`. -/
noncomputable def partA2DoublePrime (G : SimpleGraph V) (x : V) : Set V :=
  partA2 G x \ partA2Prime G x

theorem partA2DoublePrime_def (G : SimpleGraph V) (x : V) :
    partA2DoublePrime G x = partA2 G x \ partA2Prime G x := by rfl

@[simp] theorem mem_partA2DoublePrime_iff {G : SimpleGraph V} {x u : V} :
    u ∈ partA2DoublePrime G x ↔ G.Adj x u ∧ (adjLineClass G x u).ncard = 2 ∧
      ∀ v, G.Adj x v → graphLine G x u ≠ graphLine G x v → G.Adj u v := by
  rw [partA2DoublePrime_def]; simp only [Set.mem_sdiff, mem_partA2_iff, mem_partA2Prime_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨h1, h2, fun v hv hne ↦ by_contra fun hn' ↦
      hn ⟨h1, h2, v, hv, hne, hn'⟩⟩,
    fun ⟨h1, h2, ha⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨_, _, v, hv, hne, hn'⟩ ↦ hn' (ha v hv hne)⟩⟩

theorem partA1_disjoint_partA2 (G : SimpleGraph V) (x : V) : Disjoint (partA1 G x) (partA2 G x) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by have := h1.2; have := h2.2; omega

theorem partA1_disjoint_partA3 (G : SimpleGraph V) (x : V) : Disjoint (partA1 G x) (partA3 G x) :=
  Set.disjoint_left.mpr fun _ h1 h3 ↦ by have := h1.2; have := h3.2; omega

theorem partA2_disjoint_partA3 (G : SimpleGraph V) (x : V) : Disjoint (partA2 G x) (partA3 G x) :=
  Set.disjoint_left.mpr fun _ h2 h3 ↦ by have := h2.2; have := h3.2; omega

theorem partA2Prime_disjoint_partA2DoublePrime (G : SimpleGraph V) (x : V) :
    Disjoint (partA2Prime G x) (partA2DoublePrime G x) := disjoint_sdiff_self_right

theorem partA1_subset_neighborSet (G : SimpleGraph V) (x : V) :
    partA1 G x ⊆ G.neighborSet x := fun _ hu ↦ hu.1

theorem partA2_subset_neighborSet (G : SimpleGraph V) (x : V) :
    partA2 G x ⊆ G.neighborSet x := fun _ hu ↦ hu.1

theorem partA3_subset_neighborSet (G : SimpleGraph V) (x : V) :
    partA3 G x ⊆ G.neighborSet x := fun _ hu ↦ hu.1

theorem partA2Prime_subset_partA2 (G : SimpleGraph V) (x : V) :
    partA2Prime G x ⊆ partA2 G x := fun _ hu ↦ hu.1

theorem partA2DoublePrime_subset_partA2 (G : SimpleGraph V) (x : V) :
    partA2DoublePrime G x ⊆ partA2 G x := Set.sdiff_subset

theorem partA2Prime_union_partA2DoublePrime (G : SimpleGraph V) (x : V) :
    partA2Prime G x ∪ partA2DoublePrime G x = partA2 G x :=
  Set.union_sdiff_cancel (partA2Prime_subset_partA2 G x)

theorem partA1_union_partA2_union_partA3 [Finite V] (G : SimpleGraph V) (x : V) :
    partA1 G x ∪ partA2 G x ∪ partA3 G x = G.neighborSet x := by
  ext u; simp only [Set.mem_union, mem_partA1_iff, mem_partA2_iff, mem_partA3_iff, mem_neighborSet]
  refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun hxu ↦ ?_⟩
  have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, mem_adjLineClass_self hxu⟩
  by_cases h1 : (adjLineClass G x u).ncard = 1
  · exact Or.inl (Or.inl ⟨hxu, h1⟩)
  · by_cases h2 : (adjLineClass G x u).ncard = 2 <;>
      [exact Or.inl (Or.inr ⟨hxu, h2⟩); exact Or.inr ⟨hxu, by omega⟩]

theorem adjLineClass_subset_partA1 {G : SimpleGraph V} {x u : V} (hu : u ∈ partA1 G x) :
    adjLineClass G x u ⊆ partA1 G x := fun _ hv ↦ ⟨hv.1, adjLineClass_eq_of_mem hv ▸ hu.2⟩

theorem adjLineClass_subset_partA2 {G : SimpleGraph V} {x u : V} (hu : u ∈ partA2 G x) :
    adjLineClass G x u ⊆ partA2 G x := fun _ hv ↦ ⟨hv.1, adjLineClass_eq_of_mem hv ▸ hu.2⟩

theorem adjLineClass_subset_partA3 {G : SimpleGraph V} {x u : V} (hu : u ∈ partA3 G x) :
    adjLineClass G x u ⊆ partA3 G x := fun _ hv ↦ ⟨hv.1, adjLineClass_eq_of_mem hv ▸ hu.2⟩

theorem adjLineClass_subset_partA2Prime {G : SimpleGraph V} (hG : G.diam = 2)
    {x u : V} (hu : u ∈ partA2Prime G x) : adjLineClass G x u ⊆ partA2Prime G x := by
  intro s hs; obtain ⟨hsu, v, ⟨hvn, hvnot⟩, hnuv⟩ := hu
  have hmod := (claim_eight_isIndepSet_and_isModule hG hsu.1).2
  refine ⟨adjLineClass_subset_partA2 hsu hs, v, (adjLineClass_eq_of_mem hs).symm ▸ ⟨hvn, hvnot⟩,
    fun hsv ↦ hnuv ((hmod.adj_iff_left hvnot (mem_adjLineClass_self hsu.1) hs).mpr hsv)⟩

theorem adjLineClass_subset_partA2DoublePrime {G : SimpleGraph V} (hG : G.diam = 2)
    {x u : V} (hu : u ∈ partA2DoublePrime G x) :
    adjLineClass G x u ⊆ partA2DoublePrime G x := fun _ hs ↦
  ⟨adjLineClass_subset_partA2 hu.1 hs, fun hs_prime ↦ hu.2 (adjLineClass_subset_partA2Prime hG
    hs_prime ((adjLineClass_eq_of_mem hs).symm ▸ mem_adjLineClass_self hu.1.1))⟩

/-- From `|\mathcal{L}_1^x| < d(x)`, the union `A_2 ∪ A_3` is nonempty. -/
theorem partA2_union_partA3_nonempty_of_ncard_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V} (hlt : (adjLines G x).ncard < G.degree x) :
    (partA2 G x ∪ partA3 G x).Nonempty := by
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hpart1 : G.neighborSet x ⊆ partA1 G x := fun u hu ↦ by
    rcases (partA1_union_partA2_union_partA3 G x).symm.subset hu with (h1 | h2) | h3
    exacts [h1, absurd (Or.inl h2) (hempty ▸ Set.notMem_empty u),
      absurd (Or.inr h3) (hempty ▸ Set.notMem_empty u)]
  have hinj : Set.InjOn (graphLine G x) (G.neighborSet x) := fun u hu v hv heq ↦ by
    by_contra huv
    have hnc : ({u, v} : Set V).ncard ≤ (adjLineClass G x u).ncard := Set.ncard_le_ncard
      (by rintro z (rfl | rfl); exacts [mem_adjLineClass_self hu, ⟨hv, heq⟩]) (Set.toFinite _)
    rw [Set.ncard_pair huv, (hpart1 hu).2] at hnc; omega
  have himg : adjLines G x = graphLine G x '' G.neighborSet x := by
    ext L; simp only [mem_adjLines_iff, Set.mem_image, mem_neighborSet, eq_comm]
  have hdeg : (G.neighborSet x).ncard = G.degree x := by
    classical
    have hs : G.neighborSet x = (G.neighborFinset x : Set V) := by ext y; simp
    rw [congrArg Set.ncard hs, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
  rw [himg, hinj.ncard_image, hdeg] at hlt; omega

/-- From Claim 7 (`claim_seven_adjLines_ncard_lt`), `A_2 ∪ A_3` is nonempty. -/
theorem partA2_union_partA3_nonempty [Fintype V] {G : SimpleGraph V} {x : V}
    (hG : G.diam = 2) (hlines : (lineSet G).ncard < Fintype.card V) (h2 : 2 ≤ secondDegree G x)
    (hdisj : Disjoint (adjLines G x) (nonAdjLines G x)) : (partA2 G x ∪ partA3 G x).Nonempty := by
  classical
  exact partA2_union_partA3_nonempty_of_ncard_lt (claim_seven_adjLines_ncard_lt hG hlines h2 hdisj)

-- ## Claim 10 (\mathcal{A}_3)

/-- `\mathcal{A}_u = \{\overline{u'u''} | u', u'' ∈ [u], u' ≠ u''\}`. -/
def familyA3Unit (G : SimpleGraph V) (x u : V) : Set (Set V) :=
  {L : Set V | ∃ u' ∈ adjLineClass G x u, ∃ u'' ∈ adjLineClass G x u,
    u' ≠ u'' ∧ L = graphLine G u' u''}

theorem familyA3Unit_def (G : SimpleGraph V) (x u : V) :
    familyA3Unit G x u = {L : Set V | ∃ u' ∈ adjLineClass G x u, ∃ u'' ∈ adjLineClass G x u,
      u' ≠ u'' ∧ L = graphLine G u' u''} := by rfl

@[simp]
theorem mem_familyA3Unit_iff {G : SimpleGraph V} {x u : V} {L : Set V} :
    L ∈ familyA3Unit G x u ↔
      ∃ u', (G.Adj x u' ∧ graphLine G x u = graphLine G x u') ∧
        ∃ u'', (G.Adj x u'' ∧ graphLine G x u = graphLine G x u'') ∧
          u' ≠ u'' ∧ L = graphLine G u' u'' := by rfl

/-- `\mathcal{A}_3 = ⋃ u ∈ A_3, \mathcal{A}_u`. -/
noncomputable def familyA3 (G : SimpleGraph V) (x : V) : Set (Set V) :=
  ⋃ u ∈ partA3 G x, familyA3Unit G x u

theorem familyA3_def (G : SimpleGraph V) (x : V) :
    familyA3 G x = ⋃ u ∈ partA3 G x, familyA3Unit G x u := by rfl

private lemma mem_familyA3_aux {G : SimpleGraph V} {x : V} {L : Set V} :
    L ∈ familyA3 G x ↔ ∃ u ∈ partA3 G x, L ∈ familyA3Unit G x u := by
  simp only [familyA3_def, Set.mem_iUnion, exists_prop]

@[simp]
theorem mem_familyA3_iff {G : SimpleGraph V} {x : V} {L : Set V} :
    L ∈ familyA3 G x ↔
      ∃ u, (G.Adj x u ∧ 3 ≤ (adjLineClass G x u).ncard) ∧
        ∃ u', (G.Adj x u' ∧ graphLine G x u = graphLine G x u') ∧
          ∃ u'', (G.Adj x u'' ∧ graphLine G x u = graphLine G x u'') ∧
            u' ≠ u'' ∧ L = graphLine G u' u'' := by
  rw [mem_familyA3_aux]; rfl

theorem familyA3_subset_lineSet (G : SimpleGraph V) (x : V) : familyA3 G x ⊆ lineSet G := by
  intro L hL; obtain ⟨_, _, u', _, u'', _, hne, rfl⟩ := mem_familyA3_aux.mp hL
  exact graphLine_mem_lineSet hne

private lemma ncard_ge_three_sub_contradiction {G : SimpleGraph V} (hG : G.diam = 2)
    {x u u' u'' : V} (hu : u ∈ partA3 G x) (hu' : u' ∈ adjLineClass G x u)
    (hu'' : u'' ∈ adjLineClass G x u) (hne : u' ≠ u'')
    (hsub : adjLineClass G x u ⊆ graphLine G u' u'') : False := by
  have heq : adjLineClass G x u = {u', u''} := (Set.inter_eq_left.mpr hsub).symm.trans
    ((Set.inter_comm _ _).trans (indepSet_inter_graphLine_eq hG
      (claim_eight_isIndepSet_and_isModule hG hu.1).1 hu' hu'' hne))
  have hle : (adjLineClass G x u).ncard ≤ 2 := heq ▸ (Set.ncard_pair hne).le
  have h3 := hu.2; omega

theorem familyA3_disjoint_adjLines_union_nonAdjLines {G : SimpleGraph V} (hG : G.diam = 2)
    (x : V) : Disjoint (familyA3 G x) (adjLines G x ∪ nonAdjLines G x) := by
  rw [Set.disjoint_left]; intro L hL1 hL2
  obtain ⟨u, hu, u', hu', u'', hu'', hne, rfl⟩ := mem_familyA3_aux.mp hL1
  simp only [Set.mem_union, mem_adjLines_iff, mem_nonAdjLines_iff] at hL2
  have hu'L : u' ∈ graphLine G u' u'' := mem_graphLine_left ((ediam_eq_two_props hG).1 u' u'')
  rcases hL2 with ⟨a, ha, hLa⟩ | ⟨b, hb, hLb⟩
  · rcases desline_sharp_adj hG hu.1 ha with hsub | hdisj
    · exact ncard_ge_three_sub_contradiction hG hu hu' hu'' hne (hLa ▸ hsub)
    · exact Set.disjoint_left.mp hdisj hu' (hLa ▸ hu'L)
  · exact ncard_ge_three_sub_contradiction hG hu hu' hu'' hne <| hLb ▸
      adjLineClass_subset_of_notMem_pair_inter hG hu.1 (fun h ↦ G.irrefl h.1)
        (fun h ↦ (mem_secondNeighbors_iff.mp hb).2 h.1) hu' (hLb ▸ hu'L)

private lemma ncard_biUnion_eq_sum {α β : Type*} [Finite β] (I : Finset α) (f : α → Set β)
    (hdisj : (I : Set α).PairwiseDisjoint f) : (⋃ a ∈ I, f a).ncard = ∑ a ∈ I, (f a).ncard := by
  have : Fintype β := Fintype.ofFinite β; classical
  rw [Set.ncard_eq_toFinset_card' _, show (⋃ a ∈ I, f a).toFinset = I.biUnion fun a ↦
      (f a).toFinset by ext b; simp, Finset.card_biUnion fun a ha b hb hab ↦
    Finset.disjoint_left.mpr fun x ha' hb' ↦ Set.disjoint_left.mp (hdisj ha hb hab)
      (Set.mem_toFinset.mp ha') (Set.mem_toFinset.mp hb')]
  exact Finset.sum_congr rfl fun a _ ↦ (Set.ncard_eq_toFinset_card' _).symm

private noncomputable def adjClasses [Fintype V] (G : SimpleGraph V) (x : V) (A : Set V) :
    Finset (Set V) := by classical exact ((fun u ↦ adjLineClass G x u) '' A).toFinset

private lemma mem_adjClasses [Fintype V] {G : SimpleGraph V} {x : V} {A C : Set V} :
    C ∈ adjClasses G x A ↔ ∃ u ∈ A, adjLineClass G x u = C := by
  classical simp only [adjClasses, Set.mem_toFinset, Set.mem_image]

private lemma adjClasses_disjoint_of_ne [Fintype V] {G : SimpleGraph V} {x : V} {A B C₁ C₂ : Set V}
    (h1 : C₁ ∈ adjClasses G x A) (h2 : C₂ ∈ adjClasses G x B) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  obtain ⟨u₁, _, rfl⟩ := mem_adjClasses.mp h1; obtain ⟨u₂, _, rfl⟩ := mem_adjClasses.mp h2
  exact (adjLineClass_disjoint_or_eq G x u₁ u₂).resolve_right hne

private lemma ncard_eq_sum_adjClasses [Fintype V] {G : SimpleGraph V} {x : V} {A : Set V}
    (hsub : A ⊆ G.neighborSet x) (hclosed : ∀ u ∈ A, adjLineClass G x u ⊆ A) :
    A.ncard = ∑ C ∈ adjClasses G x A, C.ncard := by
  have hA : A = ⋃ C ∈ adjClasses G x A, id C := by
    ext v; simp only [Set.mem_iUnion, exists_prop, mem_adjClasses, id_eq]
    exact ⟨fun hv ↦ ⟨_, ⟨v, hv, rfl⟩, mem_adjLineClass_self (hsub hv)⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hv⟩ ↦ hclosed u hu hv⟩
  conv_lhs => rw [hA]
  exact ncard_biUnion_eq_sum (adjClasses G x A) id fun _ h₁ _ h₂ ↦ adjClasses_disjoint_of_ne h₁ h₂

private def classPairLines (G : SimpleGraph V) (C : Set V) : Set (Set V) :=
  {L : Set V | ∃ u' ∈ C, ∃ u'' ∈ C, u' ≠ u'' ∧ L = graphLine G u' u''}

private lemma ncard_le_classPairLines [Finite V] {G : SimpleGraph V} (hG : G.diam = 2)
    {x u : V} (hu : u ∈ partA3 G x) :
    (adjLineClass G x u).ncard ≤ (classPairLines G (adjLineClass G x u)).ncard := by
  have : Fintype V := Fintype.ofFinite V; classical
  let S := (adjLineClass G x u).toFinset
  let g : Set V → Finset V := fun L ↦ (L ∩ adjLineClass G x u).toFinset
  have hsurj : ((S.powersetCard 2 : Finset (Finset V)) : Set (Finset V)) ⊆
      g '' classPairLines G (adjLineClass G x u) := fun A hA ↦ by
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA.2
    have ha : a ∈ adjLineClass G x u := Set.mem_toFinset.mp (hA.1 (by simp))
    have hb : b ∈ adjLineClass G x u := Set.mem_toFinset.mp (hA.1 (by simp))
    refine ⟨graphLine G a b, ⟨a, ha, b, hb, hab, rfl⟩, ?_⟩
    ext z; simpa [g] using Set.ext_iff.mp
      (indepSet_inter_graphLine_eq hG (claim_eight_isIndepSet_and_isModule hG hu.1).1 ha hb hab) z
  have hle : (S.powersetCard 2).card ≤ (classPairLines G (adjLineClass G x u)).ncard :=
    (Set.ncard_coe_finset _).symm ▸
      (Set.ncard_le_ncard hsurj (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  rw [Finset.card_powersetCard, Nat.choose_two_right] at hle
  have hC : (adjLineClass G x u).ncard = S.card := Set.ncard_eq_toFinset_card' _
  have := hu.2; have : S.card * 2 ≤ S.card * (S.card - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Cardinality bound of Claim 10: `|A_3| ≤ |\mathcal{A}_3|`. -/
theorem partA3_ncard_le_familyA3 [Finite V] {G : SimpleGraph V} (hG : G.diam = 2) (x : V) :
    (partA3 G x).ncard ≤ (familyA3 G x).ncard := by
  have : Fintype V := Fintype.ofFinite V
  let 𝒞₃ := adjClasses G x (partA3 G x)
  have hF3 : familyA3 G x = ⋃ C ∈ 𝒞₃, classPairLines G C := by
    ext L; simp only [mem_familyA3_aux, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨u, hu, hL⟩ ↦ ⟨_, mem_adjClasses.mpr ⟨u, hu, rfl⟩, hL⟩,
      fun ⟨_, hC, hL⟩ ↦ by obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp hC; exact ⟨u, hu, hL⟩⟩
  have hdisj : (𝒞₃ : Set (Set V)).PairwiseDisjoint (classPairLines G) := fun C₁ h₁ C₂ h₂ hne ↦
    Set.disjoint_left.mpr fun L hL₁ hL₂ ↦ by
      obtain ⟨u₂, hu₂, rfl⟩ := mem_adjClasses.mp h₂
      obtain ⟨_, hu', _, hu'', _, rfl⟩ := hL₁; obtain ⟨v', hv', v'', hv'', hne'', heq⟩ := hL₂
      have h12 := adjClasses_disjoint_of_ne h₁ h₂ hne
      exact ncard_ge_three_sub_contradiction hG hu₂ hv' hv'' hne'' <| heq.symm ▸
        adjLineClass_subset_of_notMem_pair_inter hG hu₂.1 (fun h ↦ Set.disjoint_left.mp h12 hu' h)
          (fun h ↦ Set.disjoint_left.mp h12 hu'' h) hv'
          (heq ▸ mem_graphLine_left ((ediam_eq_two_props hG).1 v' v''))
  rw [ncard_eq_sum_adjClasses (partA3_subset_neighborSet G x) fun _ ↦ adjLineClass_subset_partA3,
    hF3, ncard_biUnion_eq_sum 𝒞₃ (classPairLines G) hdisj]
  exact Finset.sum_le_sum fun C hC ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp hC; exact ncard_le_classPairLines hG hu

/-- **Claim 10**: `\mathcal{A}_3 ⊆ L(G)` is disjoint from
`\mathcal{L}_1^x ∪ \mathcal{L}_2^x` and satisfies `|A_3| ≤ |\mathcal{A}_3|`. -/
theorem claim_ten_familyA3 {G : SimpleGraph V} (hG : G.diam = 2) (x : V) :
    familyA3 G x ⊆ lineSet G ∧
    Disjoint (familyA3 G x) (adjLines G x ∪ nonAdjLines G x) ∧
    (∀ [Fintype V], (partA3 G x).ncard ≤ (familyA3 G x).ncard) :=
  ⟨familyA3_subset_lineSet G x, familyA3_disjoint_adjLines_union_nonAdjLines hG x,
    partA3_ncard_le_familyA3 hG x⟩

-- ## Claim 11 (\mathcal{A}_2')

/-- `\mathcal{A}_{u,v} = \{\overline{st} | s ∈ [u], t ∈ [v]\}`. -/
def familyA2PrimePair (G : SimpleGraph V) (x u v : V) : Set (Set V) :=
  {L : Set V | ∃ s ∈ adjLineClass G x u, ∃ t ∈ adjLineClass G x v, L = graphLine G s t}

theorem familyA2PrimePair_def (G : SimpleGraph V) (x u v : V) :
    familyA2PrimePair G x u v = {L : Set V | ∃ s ∈ adjLineClass G x u,
      ∃ t ∈ adjLineClass G x v, L = graphLine G s t} := by rfl

@[simp]
theorem mem_familyA2PrimePair_iff {G : SimpleGraph V} {x u v : V} {L : Set V} :
    L ∈ familyA2PrimePair G x u v ↔
      ∃ s, (G.Adj x s ∧ graphLine G x u = graphLine G x s) ∧
        ∃ t, (G.Adj x t ∧ graphLine G x v = graphLine G x t) ∧ L = graphLine G s t := by rfl

/-- `\mathcal{A}_2' = ⋃_{u ∈ A_2'} ⋃_{v ∈ N(x) \setminus [u], uv ∉ E} \mathcal{A}_{u,v}`. -/
noncomputable def familyA2Prime (G : SimpleGraph V) (x : V) : Set (Set V) :=
  ⋃ u ∈ partA2Prime G x,
    ⋃ v ∈ {v ∈ G.neighborSet x \ adjLineClass G x u | ¬ G.Adj u v},
      familyA2PrimePair G x u v

theorem familyA2Prime_def (G : SimpleGraph V) (x : V) :
    familyA2Prime G x = ⋃ u ∈ partA2Prime G x,
      ⋃ v ∈ {v ∈ G.neighborSet x \ adjLineClass G x u | ¬ G.Adj u v},
        familyA2PrimePair G x u v := by rfl

private lemma mem_familyA2Prime_aux {G : SimpleGraph V} {x : V} {L : Set V} :
    L ∈ familyA2Prime G x ↔
      ∃ u ∈ partA2Prime G x, ∃ v ∈ G.neighborSet x \ adjLineClass G x u,
        ¬ G.Adj u v ∧ L ∈ familyA2PrimePair G x u v := by
  simp only [familyA2Prime_def, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨u, hu, v, hv, hLp⟩ ↦ ⟨u, hu, v, hv.1, hv.2, hLp⟩,
    fun ⟨u, hu, v, hv, hnuv, hLp⟩ ↦ ⟨u, hu, v, ⟨hv, hnuv⟩, hLp⟩⟩

@[simp]
theorem mem_familyA2Prime_iff {G : SimpleGraph V} {x : V} {L : Set V} :
    L ∈ familyA2Prime G x ↔
      ∃ u, (G.Adj x u ∧ (adjLineClass G x u).ncard = 2 ∧
        ∃ v₀, G.Adj x v₀ ∧ graphLine G x u ≠ graphLine G x v₀ ∧ ¬ G.Adj u v₀) ∧
        ∃ v, G.Adj x v ∧ graphLine G x u ≠ graphLine G x v ∧ ¬ G.Adj u v ∧
          ∃ s, (G.Adj x s ∧ graphLine G x u = graphLine G x s) ∧
            ∃ t, (G.Adj x t ∧ graphLine G x v = graphLine G x t) ∧
              L = graphLine G s t := by
  rw [mem_familyA2Prime_aux]; constructor
  · rintro ⟨u, hu, v, hv, hnuv, s, hs, t, ht, rfl⟩
    exact ⟨u, mem_partA2Prime_iff.mp hu, v, hv.1, fun h ↦ hv.2 ⟨hv.1, h⟩, hnuv, s, hs, t, ht, rfl⟩
  · rintro ⟨u, hu, v, hv, hne, hnuv, s, hs, t, ht, rfl⟩
    exact ⟨u, mem_partA2Prime_iff.mpr hu, v, ⟨hv, fun h ↦ hne h.2⟩, hnuv, s, hs, t, ht, rfl⟩

private lemma not_adj_of_classes {G : SimpleGraph V} (hG : G.diam = 2)
    {x u v s t : V} (hu : u ∈ G.neighborSet x) (hv : v ∈ G.neighborSet x)
    (hv_not : v ∉ adjLineClass G x u) (hnuv : ¬ G.Adj u v)
    (hs : s ∈ adjLineClass G x u) (ht : t ∈ adjLineClass G x v) : ¬ G.Adj s t :=
  let hdisj := adjLineClass_disjoint_of_notMem hv hv_not
  fun hst ↦ hnuv (((claim_eight_isIndepSet_and_isModule hG hu).2.adj_iff hv_not
    (mem_adjLineClass_self hu) hs).mpr (((claim_eight_isIndepSet_and_isModule hG hv).2.adj_iff
      (fun h ↦ Set.disjoint_left.mp hdisj hs h) (mem_adjLineClass_self hv) ht).mpr hst).symm).symm

theorem familyA2Prime_subset_lineSet (G : SimpleGraph V) (x : V) :
    familyA2Prime G x ⊆ lineSet G := by
  intro L hL; obtain ⟨_, _, _, hv, _, s, hs, t, ht, rfl⟩ := mem_familyA2Prime_aux.mp hL
  exact graphLine_mem_lineSet fun h ↦
    Set.disjoint_left.mp (adjLineClass_disjoint_of_notMem hv.1 hv.2) hs (h ▸ ht)

private lemma familyA2Prime_inter_class {G : SimpleGraph V} (hG : G.diam = 2)
    {x u v s t : V} (hu : u ∈ G.neighborSet x) (hv : v ∈ G.neighborSet x)
    (hv_not : v ∉ adjLineClass G x u) (hnuv : ¬ G.Adj u v)
    (hs : s ∈ adjLineClass G x u) (ht : t ∈ adjLineClass G x v) :
    adjLineClass G x u ∩ graphLine G s t = {s} := by
  have hdisj := adjLineClass_disjoint_of_notMem hv hv_not
  have hpair := desline_not_adj_pair hG hs.1 ht.1
    (fun h ↦ Set.disjoint_left.mp hdisj hs (h ▸ ht))
    (not_adj_of_classes hG hu hv hv_not hnuv hs ht)
  rw [adjLineClass_eq_of_mem hs, adjLineClass_eq_of_mem ht] at hpair
  ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hzu, hzL⟩ ↦ (hpair ▸ ⟨Or.inl hzu, hzL⟩ : z ∈ ({s, t} : Set V)).elim id
      fun h ↦ absurd (h ▸ ht) (Set.disjoint_left.mp hdisj hzu),
    fun h ↦ h.symm ▸ ⟨hs, mem_graphLine_left ((ediam_eq_two_props hG).1 s t)⟩⟩

private lemma singleton_inter_ncard_two_contradiction {G : SimpleGraph V}
    {x u s : V} {L' : Set V} (hu : u ∈ partA2Prime G x)
    (hinter : adjLineClass G x u ∩ L' = {s})
    (hor : adjLineClass G x u ⊆ L' ∨ Disjoint (adjLineClass G x u) L') : False := by
  rcases hor with hsub | hdisj
  · have h2 := hu.1.2
    rw [show adjLineClass G x u = {s} from hinter ▸ Set.left_eq_inter.mpr hsub,
      Set.ncard_singleton] at h2; omega
  · exact Set.disjoint_left.mp hdisj (hinter ▸ Set.mem_singleton s).1
      (hinter ▸ Set.mem_singleton s).2

theorem familyA2Prime_disjoint {G : SimpleGraph V} (hG : G.diam = 2) (x : V) :
    Disjoint (familyA2Prime G x) (adjLines G x ∪ nonAdjLines G x ∪ familyA3 G x) := by
  rw [Set.disjoint_left]; intro L hL1 hL2
  obtain ⟨u, hu, v, hv, hnuv, s, hs, t, ht, rfl⟩ := mem_familyA2Prime_aux.mp hL1
  have hinter := familyA2Prime_inter_class hG hu.1.1 hv.1 hv.2 hnuv hs ht
  have hsL : s ∈ graphLine G s t := mem_graphLine_left ((ediam_eq_two_props hG).1 s t)
  simp only [Set.mem_union, mem_adjLines_iff, mem_nonAdjLines_iff, mem_familyA3_aux] at hL2
  rcases hL2 with (⟨a, ha, hLa⟩ | ⟨b, hb, hLb⟩) | ⟨w, hw, w₁, hw₁, w₂, hw₂, _, hLw⟩
  · exact singleton_inter_ncard_two_contradiction hu hinter (hLa ▸ desline_sharp_adj hG hu.1.1 ha)
  · exact singleton_inter_ncard_two_contradiction hu hinter <| Or.inl <| hLb ▸
      adjLineClass_subset_of_notMem_pair_inter hG hu.1.1 (fun h ↦ G.irrefl h.1)
        (fun h ↦ (mem_secondNeighbors_iff.mp hb).2 h.1) hs (hLb ▸ hsL)
  · have h12 := (adjLineClass_disjoint_or_eq G x u w).resolve_right fun heq ↦ by
      have h2 := hu.1.2; have h3 := hw.2; rw [heq] at h2; omega
    exact singleton_inter_ncard_two_contradiction hu hinter <| Or.inl <| hLw ▸
      adjLineClass_subset_of_notMem_pair_inter hG hu.1.1 (fun h ↦ Set.disjoint_left.mp h12 h hw₁)
        (fun h ↦ Set.disjoint_left.mp h12 h hw₂) hs (hLw ▸ hsL)

private def pairBlock (G : SimpleGraph V) : Sym2 (Set V) → Set (Set V) :=
  Sym2.lift ⟨fun C D ↦ {L : Set V | ∃ s ∈ C, ∃ t ∈ D, L = graphLine G s t}, fun C D ↦ by
    ext L; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, h.trans (graphLine_comm G a b)⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, h.trans (graphLine_comm G a b)⟩⟩⟩

private lemma pairBlock_mk (G : SimpleGraph V) (C D : Set V) :
    pairBlock G s(C, D) = {L : Set V | ∃ s ∈ C, ∃ t ∈ D, L = graphLine G s t} := by rfl

private lemma pairBlock_disjoint_of_classes [Fintype V] {G : SimpleGraph V} (hG : G.diam = 2)
    {x : V} {C D C' D' : Set V}
    (hC : C ∈ adjClasses G x (partA2Prime G x)) (hD : D ∈ adjClasses G x (G.neighborSet x))
    (hC' : C' ∈ adjClasses G x (G.neighborSet x)) (hD' : D' ∈ adjClasses G x (G.neighborSet x))
    (hCD_ne : C ≠ D) (hCD_nadj : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b)
    (hC'D'_ne : C' ≠ D') (hC'D'_nadj : ∀ a ∈ C', ∀ b ∈ D', ¬ G.Adj a b)
    (hp_ne : s(C, D) ≠ s(C', D')) :
    Disjoint (pairBlock G s(C, D)) (pairBlock G s(C', D')) := by
  by_cases hC_in : C ≠ C' ∧ C ≠ D'
  · obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp hC; obtain ⟨v, hv, rfl⟩ := mem_adjClasses.mp hD
    rw [Set.disjoint_left]; rintro L ⟨s, hs, t, ht, rfl⟩ ⟨s', hs', t', ht', heqL⟩
    have h1 := adjClasses_disjoint_of_ne (mem_adjClasses.mpr ⟨u, hu.1.1, rfl⟩) hC' hC_in.1
    have h2 := adjClasses_disjoint_of_ne (mem_adjClasses.mpr ⟨u, hu.1.1, rfl⟩) hD' hC_in.2
    have hinter := familyA2Prime_inter_class hG hu.1.1 hv
      (fun h ↦ hCD_ne (adjLineClass_eq_of_mem h).symm)
      (hCD_nadj u (mem_adjLineClass_self hu.1.1) v (mem_adjLineClass_self hv)) hs ht
    exact singleton_inter_ncard_two_contradiction hu hinter <| Or.inl <| heqL ▸
      adjLineClass_subset_of_notMem_pair_inter hG hu.1.1
        (fun h ↦ Set.disjoint_left.mp h1 h hs') (fun h ↦ Set.disjoint_left.mp h2 h ht')
        hs (heqL ▸ mem_graphLine_left ((ediam_eq_two_props hG).1 s t))
  · push Not at hC_in
    have hC_all : C ∈ adjClasses G x (G.neighborSet x) :=
      let ⟨u, hu, heq⟩ := mem_adjClasses.mp hC; mem_adjClasses.mpr ⟨u, hu.1.1, heq⟩
    have hsame : ∀ {E : Set V}, E ∈ adjClasses G x (G.neighborSet x) → D ≠ E → C ≠ E →
        (∀ a ∈ C, ∀ b ∈ E, ¬ G.Adj a b) →
        Disjoint (pairBlock G s(C, D)) (pairBlock G s(C, E)) := fun hE hDE hCE hCE_nadj ↦ by
      rw [Set.disjoint_left]; rintro L ⟨s, hs, t, ht, rfl⟩ ⟨s', _, t', ht', heqL⟩
      have hne : s ≠ t := fun h ↦
        Set.disjoint_left.mp (adjClasses_disjoint_of_ne hC_all hD hCD_ne) hs (h ▸ ht)
      have ht'_mem := heqL ▸ mem_graphLine_right ((ediam_eq_two_props hG).1 s' t')
      rw [graphLine_eq_of_not_adj hG hne (hCD_nadj s hs t ht)] at ht'_mem
      rcases ht'_mem with (rfl | rfl) | ⟨hst', _⟩
      · exact Set.disjoint_left.mp (adjClasses_disjoint_of_ne hC_all hE hCE) hs ht'
      · exact Set.disjoint_left.mp (adjClasses_disjoint_of_ne hD hE hDE) ht ht'
      · exact hCE_nadj s hs t' ht' hst'
    by_cases hCC' : C = C'
    · subst C'; exact hsame hD' (fun h ↦ hp_ne (by rw [h])) hC'D'_ne hC'D'_nadj
    · have hCD' := hC_in hCC'; subst D'; rw [Sym2.eq_swap (a := C')] at hp_ne ⊢
      exact hsame hC' (fun h ↦ hp_ne (by rw [h])) hC'D'_ne.symm
        fun a ha b hb hadj ↦ hC'D'_nadj b hb a ha hadj.symm

private lemma pairBlock_ncard_eq [Fintype V] {G : SimpleGraph V} (hG : G.diam = 2) {x : V}
    {C D : Set V} (hC : C ∈ adjClasses G x (G.neighborSet x))
    (hD : D ∈ adjClasses G x (G.neighborSet x)) (hne : C ≠ D)
    (hnadj : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) : (pairBlock G s(C, D)).ncard = C.ncard * D.ncard := by
  obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp hC; obtain ⟨v, hv, rfl⟩ := mem_adjClasses.mp hD
  have hv_not : v ∉ adjLineClass G x u := fun h ↦ hne (adjLineClass_eq_of_mem h).symm
  have hu_not : u ∉ adjLineClass G x v := fun h ↦ hne (adjLineClass_eq_of_mem h)
  have hnuv : ¬ G.Adj u v := hnadj u (mem_adjLineClass_self hu) v (mem_adjLineClass_self hv)
  have hinj : Set.InjOn (fun st : V × V ↦ graphLine G st.1 st.2)
      (adjLineClass G x u ×ˢ adjLineClass G x v) := by
    rintro ⟨s₁, t₁⟩ ⟨hs₁, ht₁⟩ ⟨s₂, t₂⟩ ⟨hs₂, ht₂⟩ heq; dsimp only at heq
    exact Prod.ext
      (Set.singleton_eq_singleton_iff.mp <| (familyA2Prime_inter_class hG hu hv hv_not hnuv
        hs₁ ht₁).symm.trans <| heq ▸ familyA2Prime_inter_class hG hu hv hv_not hnuv hs₂ ht₂)
      (Set.singleton_eq_singleton_iff.mp <| (familyA2Prime_inter_class hG hv hu hu_not
        (fun h ↦ hnuv h.symm) ht₁ hs₁).symm.trans <| by
          rw [graphLine_comm, heq, graphLine_comm]
          exact familyA2Prime_inter_class hG hv hu hu_not (fun h ↦ hnuv h.symm) ht₂ hs₂)
  rw [show pairBlock G s(adjLineClass G x u, adjLineClass G x v) =
      (fun st : V × V ↦ graphLine G st.1 st.2) '' (adjLineClass G x u ×ˢ adjLineClass G x v) by
    ext L; simp only [pairBlock_mk, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨s, hs, t, ht, h⟩ ↦ ⟨s, t, ⟨hs, ht⟩, h.symm⟩,
      fun ⟨s, t, ⟨hs, ht⟩, h⟩ ↦ ⟨s, hs, t, ht, h.symm⟩⟩, hinj.ncard_image, Set.ncard_prod]

/-- Cardinality bound of Claim 11: `|A_2'| ≤ |\mathcal{A}_2'|`. -/
theorem partA2Prime_ncard_le_familyA2Prime [Finite V] {G : SimpleGraph V} (hG : G.diam = 2)
    (x : V) : (partA2Prime G x).ncard ≤ (familyA2Prime G x).ncard := by
  have : Fintype V := Fintype.ofFinite V; classical
  let 𝒞_all := adjClasses G x (G.neighborSet x)
  let 𝒞₂' := adjClasses G x (partA2Prime G x)
  have hA2'_card : (partA2Prime G x).ncard = ∑ _C ∈ 𝒞₂', 2 := by
    rw [ncard_eq_sum_adjClasses (partA2_subset_neighborSet G x |>.trans'
        (partA2Prime_subset_partA2 G x)) fun _ ↦ adjLineClass_subset_partA2Prime hG]
    exact Finset.sum_congr rfl fun C hC ↦ let ⟨_, hu, heq⟩ := mem_adjClasses.mp hC; heq ▸ hu.1.2
  let P : Finset (Sym2 (Set V)) :=
    ((𝒞_all ×ˢ 𝒞_all).filter fun p ↦ p.1 ≠ p.2 ∧ (p.1 ∈ 𝒞₂' ∨ p.2 ∈ 𝒞₂') ∧
      ∀ a ∈ p.1, ∀ b ∈ p.2, ¬ G.Adj a b).image fun p ↦ s(p.1, p.2)
  have hP_mem : ∀ {C D : Set V}, s(C, D) ∈ P →
      C ∈ 𝒞_all ∧ D ∈ 𝒞_all ∧ C ≠ D ∧ (C ∈ 𝒞₂' ∨ D ∈ 𝒞₂') ∧
        ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b := fun {C D} hmem ↦ by
    simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists] at hmem
    obtain ⟨C', D', ⟨⟨hC', hD'⟩, hne, h2', hn⟩, heq⟩ := hmem
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hC', hD', hne, h2', hn⟩,
      ⟨hD', hC', hne.symm, h2'.symm, fun a ha b hb hadj ↦ hn b hb a ha hadj.symm⟩]
  have hdisj_P : (P : Set (Sym2 (Set V))).PairwiseDisjoint (pairBlock G) := by
    intro p₁ hp₁ p₂ hp₂ hpne
    induction p₁ using Sym2.ind with | _ C D =>
    induction p₂ using Sym2.ind with | _ C' D' =>
    obtain ⟨hC, hD, hCD_ne, hCD_2', hCD_nadj⟩ := hP_mem hp₁
    obtain ⟨hC', hD', hC'D'_ne, _, hC'D'_nadj⟩ := hP_mem hp₂
    rcases hCD_2' with hC2' | hD2'
    · exact pairBlock_disjoint_of_classes hG hC2' hD hC' hD'
        hCD_ne hCD_nadj hC'D'_ne hC'D'_nadj hpne
    · rw [Sym2.eq_swap] at hpne ⊢
      exact pairBlock_disjoint_of_classes hG hD2' hC hC' hD' hCD_ne.symm
        (fun a ha b hb hadj ↦ hCD_nadj b hb a ha hadj.symm) hC'D'_ne hC'D'_nadj hpne
  have hP_sub : ⋃ p ∈ P, pairBlock G p ⊆ familyA2Prime G x := by
    intro L hL; simp only [Set.mem_iUnion, exists_prop] at hL; obtain ⟨p, hp, hLp⟩ := hL
    induction p using Sym2.ind with | _ C D =>
    obtain ⟨hC, hD, hCD_ne, hCD_2', hCD_nadj⟩ := hP_mem hp
    rw [pairBlock_mk] at hLp; obtain ⟨s, hs, t, ht, rfl⟩ := hLp; rw [mem_familyA2Prime_aux]
    rcases hCD_2' with hC2' | hD2'
    · obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp hC2'; obtain ⟨v, hv, rfl⟩ := mem_adjClasses.mp hD
      exact ⟨u, hu, v, ⟨hv, fun hm ↦ hCD_ne (adjLineClass_eq_of_mem hm).symm⟩,
        hCD_nadj u (mem_adjLineClass_self hu.1.1) v (mem_adjLineClass_self hv), s, hs, t, ht, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp hD2'; obtain ⟨v, hv, rfl⟩ := mem_adjClasses.mp hC
      exact ⟨u, hu, v, ⟨hv, fun hm ↦ hCD_ne (adjLineClass_eq_of_mem hm)⟩,
        fun hadj ↦ hCD_nadj v (mem_adjLineClass_self hv) u (mem_adjLineClass_self hu.1.1)
          hadj.symm, t, ht, s, hs, graphLine_comm G s t⟩
  have hcard_ge : ∀ {E : Set V}, E ∈ 𝒞_all → (if E ∈ 𝒞₂' then 2 else 1) ≤ E.ncard := fun hE ↦ by
    split_ifs with hE2
    · obtain ⟨_, hw₀, rfl⟩ := mem_adjClasses.mp hE2; exact hw₀.1.2.ge
    · obtain ⟨w, hw, rfl⟩ := mem_adjClasses.mp hE
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, mem_adjLineClass_self hw⟩
  have hP_block_card : ∀ p ∈ P,
      (∑ C ∈ 𝒞₂', if C ∈ p then 2 else 0) ≤ (pairBlock G p).ncard := by
    intro p hp; induction p using Sym2.ind with | _ C D =>
    obtain ⟨hC, hD, hCD_ne, _, hCD_nadj⟩ := hP_mem hp
    calc (∑ E ∈ 𝒞₂', if E ∈ s(C, D) then 2 else 0)
        ≤ ∑ E ∈ 𝒞₂', ((if E = C then 2 else 0) + (if E = D then 2 else 0)) :=
          Finset.sum_le_sum fun E _ ↦ by
            by_cases h1 : E = C <;> by_cases h2 : E = D <;> simp [Sym2.mem_iff, h1, h2]
      _ = (if C ∈ 𝒞₂' then 2 else 0) + (if D ∈ 𝒞₂' then 2 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      _ ≤ (if C ∈ 𝒞₂' then 2 else 1) * (if D ∈ 𝒞₂' then 2 else 1) := by
          by_cases h1 : C ∈ 𝒞₂' <;> by_cases h2 : D ∈ 𝒞₂' <;> simp [h1, h2]
      _ ≤ C.ncard * D.ncard := Nat.mul_le_mul (hcard_ge hC) (hcard_ge hD)
      _ = (pairBlock G s(C, D)).ncard := (pairBlock_ncard_eq hG hC hD hCD_ne hCD_nadj).symm
  have hC_in_P : ∀ C ∈ 𝒞₂', ∃ p ∈ P, C ∈ p := fun C hC ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp hC; obtain ⟨hu2, v, ⟨hv, hvnot⟩, hnuv⟩ := hu
    exact ⟨s(adjLineClass G x u, adjLineClass G x v), Finset.mem_image.mpr
      ⟨(adjLineClass G x u, adjLineClass G x v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_adjClasses.mpr ⟨u, hu2.1, rfl⟩, mem_adjClasses.mpr ⟨v, hv, rfl⟩⟩,
        fun (heq : adjLineClass G x u = adjLineClass G x v) ↦
          hvnot (heq ▸ mem_adjLineClass_self hv), Or.inl hC,
        fun a ha b hb ↦ not_adj_of_classes hG hu2.1 hv hvnot hnuv ha hb⟩, rfl⟩,
      Sym2.mem_mk_left _ _⟩
  calc (partA2Prime G x).ncard = ∑ _C ∈ 𝒞₂', 2 := hA2'_card
    _ ≤ ∑ C ∈ 𝒞₂', ∑ p ∈ P, (if C ∈ p then 2 else 0) := Finset.sum_le_sum fun C hC ↦ by
      have ⟨_, hp, hCp⟩ := hC_in_P C hC; simpa [hCp] using Finset.single_le_sum
        (f := fun p' ↦ if C ∈ p' then 2 else 0) (fun _ _ ↦ Nat.zero_le _) hp
    _ = ∑ p ∈ P, ∑ C ∈ 𝒞₂', (if C ∈ p then 2 else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ P, (pairBlock G p).ncard := Finset.sum_le_sum hP_block_card
    _ = (⋃ p ∈ P, pairBlock G p).ncard := (ncard_biUnion_eq_sum P (pairBlock G) hdisj_P).symm
    _ ≤ (familyA2Prime G x).ncard := Set.ncard_le_ncard hP_sub (Set.toFinite _)

/-- **Claim 11**: `\mathcal{A}_2' ⊆ L(G)` is disjoint from
`\mathcal{L}_1^x ∪ \mathcal{L}_2^x ∪ \mathcal{A}_3` and satisfies `|A_2'| ≤ |\mathcal{A}_2'|`. -/
theorem claim_eleven_familyA2Prime {G : SimpleGraph V} (hG : G.diam = 2) (x : V) :
    familyA2Prime G x ⊆ lineSet G ∧
    Disjoint (familyA2Prime G x) (adjLines G x ∪ nonAdjLines G x ∪ familyA3 G x) ∧
    (∀ [Fintype V], (partA2Prime G x).ncard ≤ (familyA2Prime G x).ncard) :=
  ⟨familyA2Prime_subset_lineSet G x, familyA2Prime_disjoint hG x,
    partA2Prime_ncard_le_familyA2Prime hG x⟩

end Papers.arxiv_2510_19601
