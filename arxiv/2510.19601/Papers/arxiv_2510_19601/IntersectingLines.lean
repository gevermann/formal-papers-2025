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

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Intersecting Local Line Families for arXiv:2510.19601

Formalization of the intersecting-lines branch (`d_2(x) ≥ 2` and `\mathcal{L}_1^x ∩`
`\mathcal{L}_2^x` nonempty) in the characterization of diameter-two graphs with fewer lines than
vertices (`main.tex`, lines 134–190), under standard Lean axioms.

## Main declarations and source correspondence

* Line 137: `neighborSet_inter_secondNeighbors_eq_singleton`
* Claim 3 (line 139): `claim_three_ab_not_mem_nonAdjLines`
* Lines 141–155: `secondDegree_le_degree_of_inter`, `degree_le_secondDegree_add_one_of_inter`
* Claim 4 (lines 157–162): `claim_four_secondNeighbors_inter_empty`, `graphLine_eq_univ_of_inter`,
  `mem_graphLine_of_mem_secondNeighbors_sdiff`
* Claim 5 (lines 165–176): `claim_five_intersecting_eq_two`
* Claim 6 (lines 179–187): `claim_six_intersecting_ge_three`
* Branch summary: `intersectingLines_case`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_19601

open SimpleGraph

section BasicInter

variable {V : Type*} {G : SimpleGraph V}

private lemma n2_ne {x b : V} (hb : b ∈ secondNeighbors G x) : b ≠ x :=
  (mem_secondNeighbors_iff.mp hb).1

private lemma n2_nadj {x b : V} (hb : b ∈ secondNeighbors G x) : ¬ G.Adj x b :=
  (mem_secondNeighbors_iff.mp hb).2

private lemma mem_n2 {x b : V} (hne : b ≠ x) (hn : ¬ G.Adj x b) : b ∈ secondNeighbors G x :=
  mem_secondNeighbors_iff.mpr ⟨hne, hn⟩

private lemma n2_symm {x b : V} (hb : b ∈ secondNeighbors G x) : x ∈ secondNeighbors G b :=
  mem_n2 (n2_ne hb).symm (fun h ↦ n2_nadj hb h.symm)

private lemma n1_ne_n2 {x u v : V} (hu : u ∈ G.neighborSet x) (hv : v ∈ secondNeighbors G x) :
    u ≠ v := fun h ↦ n2_nadj hv (by rwa [← h])

private lemma ncard_sdiff_singleton [Finite V] {s : Set V} {v : V} (hv : v ∈ s) :
    (s \ {v}).ncard = s.ncard - 1 := by
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hv) (Set.toFinite _), Set.ncard_singleton]

private lemma exists_ne_of_ncard_eq_two {s : Set V} {v : V} (hs : s.ncard = 2) (hv : v ∈ s) :
    ∃ w ∈ s, w ≠ v ∧ s = {v, w} := by
  obtain ⟨u₁, u₂, hu12, hpair⟩ := Set.ncard_eq_two.mp hs
  rcases (hpair ▸ hv : v ∈ ({u₁, u₂} : Set V)) with rfl | rfl
  exacts [⟨u₂, hpair ▸ Set.mem_insert_of_mem _ rfl, hu12.symm, hpair⟩,
    ⟨u₁, hpair ▸ Set.mem_insert _ _, hu12, hpair.trans (Set.pair_comm _ _)⟩]

private lemma adj_b_of_mem_n2 {x b u : V}
    (hempty : secondNeighbors G x ∩ secondNeighbors G b = ∅)
    (hu : u ∈ secondNeighbors G x) (hub : u ≠ b) : G.Adj b u := by
  by_contra h; exact (Set.eq_empty_iff_forall_notMem.mp hempty u) ⟨hu, mem_n2 hub h⟩

private lemma not_mem_graphLine_of_adj (hG : G.diam = 2) {x y z : V} (hxy : G.Adj x y)
    (hzx : z ≠ x) (hzy : z ≠ y) (h1 : G.Adj x z → G.Adj y z) (h2 : G.Adj y z → G.Adj x z) :
    z ∉ graphLine G x y := by
  rw [graphLine_eq_of_adj hG hxy]; rintro (((h | h) | ⟨hxz, hnyz⟩) | ⟨hyz, hnxz⟩)
  exacts [hzx h, hzy h, hnyz (h1 hxz), hnxz (h2 hyz)]

private lemma not_mem_graphLine_of_not_adj (hG : G.diam = 2) {x y z : V} (hne : x ≠ y)
    (hnxy : ¬ G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (hnot : ¬ (G.Adj x z ∧ G.Adj y z)) :
    z ∉ graphLine G x y := by
  rw [graphLine_eq_of_not_adj hG hne hnxy]; rintro ((h | h) | ⟨hxz, hyz⟩)
  exacts [hzx h, hzy h, hnot ⟨hxz, hyz⟩]

private lemma not_mem_graphLine_of_nonadj_both (hG : G.diam = 2) {u v z : V} (huv : u ≠ v)
    (hzu : z ≠ u) (hzv : z ≠ v) (hnu : ¬ G.Adj u z) (hnv : ¬ G.Adj v z) :
    z ∉ graphLine G u v := by
  by_cases hadj : G.Adj u v
  · exact not_mem_graphLine_of_adj hG hadj hzu hzv (fun h ↦ absurd h hnu) (fun h ↦ absurd h hnv)
  · exact not_mem_graphLine_of_not_adj hG huv hadj hzu hzv (fun ⟨h, _⟩ ↦ hnu h)

private lemma exists_common_neighbor_of_not_adj (hG : G.diam = 2) {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  have hr := (ediam_eq_two_props hG).1 u v
  obtain ⟨p, _hp, hlen⟩ := hr.exists_path_of_dist
  rw [show G.dist u v = 2 from Nat.cast_injective (by
    rw [hr.coe_dist_eq_edist, edist_eq_two_of_ne_of_not_adj hG hne hnadj]; rfl)] at hlen
  cases p with | nil => simp at hlen | cons h1 p1 => cases p1 with
    | nil => simp at hlen | cons h2 p2 => cases p2 with
      | nil => exact ⟨_, h1, h2⟩ | cons _ _ => simp at hlen

private lemma secondDegree_ge_three_of_triple [Finite V] {z p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hp : p ∈ secondNeighbors G z)
    (hq : q ∈ secondNeighbors G z) (hr : r ∈ secondNeighbors G z) :
    3 ≤ secondDegree G z := by
  have hc : ({p, q, r} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by rintro (rfl | rfl); exacts [hpq rfl, hpr rfl])
      (Set.toFinite _), Set.ncard_pair hqr]
  rw [secondDegree_def, ← hc]
  exact Set.ncard_le_ncard (by rintro w (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)

/-- In a graph of diameter two, if `a ∈ N(x)` and `b ∈ N^2(x)` satisfy
`\overline{xa} = \overline{xb}`, then `N(a) ∩ N^2(x) = \{b\}` and `a` is adjacent to `b`. -/
theorem neighborSet_inter_secondNeighbors_eq_singleton (hG : G.diam = 2) {x a b : V}
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    G.neighborSet a ∩ secondNeighbors G x = {b} ∧ G.Adj a b := by
  have hline_b := secondNeighbors_inter_graphLine_eq hG hb
  have hb_mem : b ∈ graphLine G x a := heq ▸ mem_graphLine_right ((ediam_eq_two_props hG).1 x b)
  have hab : G.Adj a b := by
    rw [graphLine_eq_of_adj hG ha] at hb_mem
    rcases hb_mem with ((rfl | rfl) | ⟨hxb, _⟩) | ⟨hab, _⟩
    exacts [absurd rfl (n2_ne hb), absurd ha (n2_nadj hb), absurd hxb (n2_nadj hb), hab]
  refine ⟨?_, hab⟩; ext z
  simp only [Set.mem_inter_iff, mem_neighborSet, mem_secondNeighbors_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨haz, hzx, hnxz⟩ ↦ hline_b.subset
      ⟨heq ▸ (by rw [graphLine_eq_of_adj hG ha]; exact Or.inr ⟨haz, hnxz⟩), mem_n2 hzx hnxz⟩,
    by rintro rfl; exact ⟨hab, n2_ne hb, n2_nadj hb⟩⟩

private lemma mem_neighborSet_b_iff_not_mem_a (hG : G.diam = 2) {x a b u : V}
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) (hu : u ∈ G.neighborSet x) (hua : u ≠ a) :
    u ∈ G.neighborSet b ↔ u ∉ G.neighborSet a := by
  have hux : u ≠ x := (G.ne_of_adj hu).symm
  constructor
  · intro hbu hau
    exact not_mem_graphLine_of_adj hG ha hux hua (fun _ ↦ hau) (fun _ ↦ hu) (heq ▸ by
      rw [graphLine_eq_of_not_adj hG (n2_ne hb).symm (n2_nadj hb)]; exact Or.inr ⟨hu, hbu⟩)
  · intro hnua
    have hu_a : u ∈ graphLine G x a := by
      rw [graphLine_eq_of_adj hG ha]; exact Or.inl (Or.inr ⟨hu, hnua⟩)
    rw [heq, graphLine_eq_of_not_adj hG (n2_ne hb).symm (n2_nadj hb)] at hu_a
    rcases hu_a with (hux' | hub') | ⟨_, hbu⟩
    exacts [absurd hux' hux, absurd hub' (n1_ne_n2 hu hb), hbu]

private lemma neighborSet_inter_secondNeighbors_b_eq (hG : G.diam = 2) {x a b : V}
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    G.neighborSet x ∩ secondNeighbors G b = G.neighborSet x ∩ G.neighborSet a := by
  have hab := (neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq).2
  ext u; simp only [Set.mem_inter_iff, mem_neighborSet, mem_secondNeighbors_iff]
  refine ⟨fun ⟨hxu, _, hnub⟩ ↦ ⟨hxu, by_contra fun hnua ↦ hnub ((mem_neighborSet_b_iff_not_mem_a
      hG ha hb heq hxu (fun h ↦ hnub (h ▸ hab.symm))).mpr hnua)⟩,
    fun ⟨hxu, hau⟩ ↦ ⟨hxu, n1_ne_n2 hxu hb, fun hbu ↦
      (mem_neighborSet_b_iff_not_mem_a hG ha hb heq hxu (G.ne_of_adj hau).symm).mp hbu hau⟩⟩

/-- In a finite graph of diameter two, if `x` maximizes `d_2`, `d_2(x) ≥ 2`, `a ∈ N(x)`, and
`b ∈ N^2(x)` satisfy `\overline{xa} = \overline{xb}`, then `\overline{ab} ∉ \mathcal{L}_2^x`. -/
theorem claim_three_ab_not_mem_nonAdjLines [Finite V] (hG : G.diam = 2) {x a b : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (h2 : 2 ≤ secondDegree G x) (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    graphLine G a b ∉ nonAdjLines G x := by
  obtain ⟨hNa_inter, hab⟩ := neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq
  rintro hmem; rw [mem_nonAdjLines_iff] at hmem; rcases hmem with ⟨c, hc, hline_eq⟩
  have hcb : c = b := (Set.mem_singleton_iff.mp
    (secondNeighbors_inter_graphLine_eq hG hc |>.subset
      ⟨hline_eq ▸ mem_graphLine_right ((ediam_eq_two_props hG).1 a b), hb⟩)).symm
  subst c
  obtain ⟨b', hb'⟩ := Set.nonempty_of_ncard_ne_zero (s := secondNeighbors G x \ {b})
    (by rw [ncard_sdiff_singleton hb, ← secondDegree_def]; omega)
  have hnab' : ¬ G.Adj a b' := fun hadj ↦ hb'.2 (hNa_inter.subset ⟨hadj, hb'.1⟩)
  obtain ⟨a', haa', ha'b'⟩ := exists_common_neighbor_of_not_adj hG (n1_ne_n2 ha hb'.1) hnab'
  have ha'x : a' ∈ G.neighborSet x := by_contra fun hnx ↦ hb'.2
    (secondNeighbors_inter_graphLine_eq hG hb |>.subset
      ⟨by rw [← hline_eq, graphLine_eq_of_adj hG hab]
          have h_eq := hNa_inter.subset ⟨haa', mem_n2 (fun h ↦ n2_nadj hb'.1 (h ▸ ha'b')) hnx⟩
          exact Or.inr ⟨h_eq ▸ ha'b', hnab'⟩, hb'.1⟩)
  have ha'_nb : ¬ G.Adj b a' := fun hba' ↦
    (mem_neighborSet_b_iff_not_mem_a hG ha hb heq ha'x (G.ne_of_adj haa').symm).mp hba' haa'
  have hsub : insert x (insert a' (secondNeighbors G x \ {b})) ⊆ secondNeighbors G b := by
    rintro z (rfl | rfl | ⟨hz2, hz_ne⟩)
    · exact n2_symm hb
    · exact mem_n2 (n1_ne_n2 ha'x hb) ha'_nb
    · refine mem_n2 hz_ne fun hbz ↦ hz_ne (secondNeighbors_inter_graphLine_eq hG hb |>.subset
        ⟨by rw [← hline_eq, graphLine_eq_of_adj hG hab]
            exact Or.inr ⟨hbz, fun haz ↦ hz_ne (hNa_inter.subset ⟨haz, hz2⟩)⟩, hz2⟩)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem
      (by rintro (h | h); exacts [G.ne_of_adj ha'x h, n2_ne h.1 rfl] :
        x ∉ insert a' (secondNeighbors G x \ {b})) (Set.toFinite _),
    Set.ncard_insert_of_notMem
      (fun h : a' ∈ secondNeighbors G x \ {b} ↦ n2_nadj h.1 ha'x) (Set.toFinite _),
    ncard_sdiff_singleton hb, ← secondDegree_def, ← secondDegree_def (G := G) b] at hle
  have := hx_max b; omega

end BasicInter

section DegreeAndClaimFour

variable {V : Type*} {G : SimpleGraph V}

private lemma ncard_neighborSet_eq_degree [Fintype V] [DecidableRel G.Adj] (x : V) :
    (G.neighborSet x).ncard = G.degree x :=
  (congrArg Set.ncard (show G.neighborSet x = (G.neighborFinset x : Set V) by ext; simp)).trans
    (by rw [Set.ncard_coe_finset, G.card_neighborFinset_eq_degree])

private lemma ncard_insert_union_disj [Finite V] {v : V} {A B S : Set V}
    (hS : S = insert v (A ∪ B)) (hv : v ∉ A ∪ B) (hdisj : Disjoint A B) :
    S.ncard = 1 + A.ncard + B.ncard := by
  rw [hS, Set.ncard_insert_of_notMem hv (Set.toFinite _),
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]; omega

private lemma secondDegree_add_secondDegree_eq [Finite V] (hG : G.diam = 2) {x a b : V}
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    secondDegree G a + secondDegree G b + 1 =
      secondDegree G x + (G.neighborSet x).ncard +
        (secondNeighbors G x ∩ secondNeighbors G b).ncard ∧
      secondDegree G b = 1 + (G.neighborSet x ∩ G.neighborSet a).ncard +
        (secondNeighbors G x ∩ secondNeighbors G b).ncard := by
  obtain ⟨hNa_inter, hab⟩ := neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq
  have ha_eq : secondDegree G a = (secondDegree G x - 1) +
      (G.neighborSet x ∩ secondNeighbors G a).ncard := by
    have hpart : secondNeighbors G a =
        (secondNeighbors G x \ {b}) ∪ (G.neighborSet x ∩ secondNeighbors G a) := by
      ext u; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff,
        mem_secondNeighbors_iff, mem_neighborSet]
      refine ⟨fun ⟨hua, hnau⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hxu : G.Adj x u; · exact Or.inr ⟨hxu, hua, hnau⟩
        exact Or.inl ⟨⟨fun h ↦ hnau (h ▸ ha.symm), hxu⟩, fun h ↦ hnau (h ▸ hab)⟩
      · rcases h with ⟨⟨hux, hxu⟩, hub⟩ | ⟨_, hu2⟩
        exacts [⟨fun h ↦ hxu (h ▸ ha), fun hau ↦ hub (hNa_inter.subset ⟨hau, mem_n2 hux hxu⟩)⟩,
          hu2]
    conv_lhs => rw [secondDegree_def, hpart]
    rw [Set.ncard_union_eq
        (by exact Set.disjoint_left.mpr fun _ ⟨hu2, _⟩ ⟨hxu, _⟩ ↦ n2_nadj hu2 hxu)
        (Set.toFinite _) (Set.toFinite _),
      ncard_sdiff_singleton hb, ← secondDegree_def]
  have hx_eq : (G.neighborSet x).ncard = 1 + (G.neighborSet x ∩ G.neighborSet a).ncard +
      (G.neighborSet x ∩ secondNeighbors G a).ncard := by
    refine ncard_insert_union_disj (v := a) ?_
      (by rintro (⟨_, h⟩ | ⟨_, h⟩); exacts [G.loopless.irrefl a h, n2_ne h rfl])
      (Set.disjoint_left.mpr fun _ ⟨_, hau⟩ ⟨_, hu2⟩ ↦ n2_nadj hu2 hau)
    ext u; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_inter_iff, mem_neighborSet,
      mem_secondNeighbors_iff]
    refine ⟨fun hxu ↦ ?_, by rintro (rfl | ⟨hxu, _⟩ | ⟨hxu, _⟩) <;> assumption⟩
    by_cases hua : u = a; · exact Or.inl hua
    by_cases hau : G.Adj a u
    exacts [Or.inr (Or.inl ⟨hxu, hau⟩), Or.inr (Or.inr ⟨hxu, hua, hau⟩)]
  have hb_eq : secondDegree G b = 1 + (G.neighborSet x ∩ G.neighborSet a).ncard +
      (secondNeighbors G x ∩ secondNeighbors G b).ncard := by
    rw [secondDegree_def]
    refine ncard_insert_union_disj (v := x) ?_
      (by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [G.loopless.irrefl x h, n2_ne h rfl])
      (Set.disjoint_left.mpr fun _ ⟨hxu, _⟩ ⟨hu2, _⟩ ↦ n2_nadj hu2 hxu)
    rw [← neighborSet_inter_secondNeighbors_b_eq hG ha hb heq]
    ext u; refine ⟨fun hu ↦ ?_, by rintro (rfl | ⟨_, hu⟩ | ⟨_, hu⟩); exacts [n2_symm hb, hu, hu]⟩
    by_cases hux : u = x; · exact Or.inl hux
    by_cases hxu : G.Adj x u
    exacts [Or.inr (Or.inl ⟨hxu, hu⟩), Or.inr (Or.inr ⟨mem_n2 hux hxu, hu⟩)]
  refine ⟨by have : 0 < secondDegree G x := secondDegree_def G x ▸
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨b, hb⟩; omega, hb_eq⟩

private lemma claim_six_AB_cards [Finite V] {x a b c : V} (ha : a ∈ G.neighborSet x)
    (hb : b ∈ secondNeighbors G x) (hc : c ∈ G.neighborSet x) (hca : c ≠ a)
    (hNx_ncard : (G.neighborSet x).ncard = secondDegree G x + 1) :
    Nat.card {u : V // u ∈ G.neighborSet x \ {a, c}} = secondDegree G x - 1 ∧
      Nat.card {v : V // v ∈ secondNeighbors G x \ {b}} = secondDegree G x - 1 := by
  refine ⟨?_, ?_⟩ <;> rw [Nat.card_coe_set_eq]
  · rw [Set.ncard_sdiff (by rintro z (rfl | rfl) <;> assumption) (Set.toFinite _),
      Set.ncard_pair hca.symm, hNx_ncard]; omega
  · rw [ncard_sdiff_singleton hb, ← secondDegree_def]

/-- Under `G.diam = 2`, `x` maximizing `d_2`, and `\overline{xa} = \overline{xb}`,
we have `d(x) ≤ d_2(x) + 1`. -/
theorem degree_le_secondDegree_add_one_of_inter [Fintype V] (hG : G.diam = 2) [DecidableRel G.Adj]
    {x a b : V} (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    G.degree x ≤ secondDegree G x + 1 := by
  have hid := (secondDegree_add_secondDegree_eq hG ha hb heq).1
  rw [ncard_neighborSet_eq_degree] at hid; have := hx_max a; have := hx_max b; omega

private def interLineFamily (G : SimpleGraph V) (a b x : V) : Set (Set V) :=
  (fun d ↦ graphLine G a d) '' (secondNeighbors G x \ {b})

private lemma interLineFamily_ncard [Finite V] (hG : G.diam = 2) {x a b : V}
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    (interLineFamily G a b x).ncard = secondDegree G x - 1 := by
  have hNa_inter := (neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq).1
  have hinj : Set.InjOn (fun d ↦ graphLine G a d) (secondNeighbors G x \ {b}) := by
    intro d₁ hd₁ d₂ hd₂ heqd; dsimp only at heqd
    have hd₁_mem : d₁ ∈ graphLine G a d₂ :=
      heqd ▸ mem_graphLine_right ((ediam_eq_two_props hG).1 a d₁)
    rw [graphLine_eq_of_not_adj hG (n1_ne_n2 ha hd₂.1)
      (fun h ↦ hd₂.2 (hNa_inter.subset ⟨h, hd₂.1⟩))] at hd₁_mem
    rcases hd₁_mem with (h1 | h2) | ⟨ha1, _⟩
    exacts [absurd h1 (n1_ne_n2 ha hd₁.1).symm, h2, absurd (hNa_inter.subset ⟨ha1, hd₁.1⟩) hd₁.2]
  rw [interLineFamily, Set.InjOn.ncard_image hinj, ncard_sdiff_singleton hb, secondDegree_def]

private lemma not_mem_of_mem_interLineFamily (hG : G.diam = 2) {x a b : V}
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) {L : Set V} (hL : L ∈ interLineFamily G a b x) :
    x ∉ L ∧ a ∈ L := by
  have hNa_inter := (neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq).1
  rcases hL with ⟨d, hd, rfl⟩; dsimp only
  exact ⟨not_mem_graphLine_of_not_adj hG (n1_ne_n2 ha hd.1)
      (fun h ↦ hd.2 (hNa_inter.subset ⟨h, hd.1⟩)) (G.ne_of_adj ha) (n2_ne hd.1).symm
      (fun ⟨_, hdx⟩ ↦ n2_nadj hd.1 hdx.symm),
    mem_graphLine_left ((ediam_eq_two_props hG).1 a d)⟩

private lemma union_lines_subset_and_ncard [Finite V] (hG : G.diam = 2) {x a b : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (h2 : 2 ≤ secondDegree G x) (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    (nonAdjLines G x ∪ interLineFamily G a b x ∪ {graphLine G a b}) ⊆ lineSet G ∧
      (nonAdjLines G x ∪ interLineFamily G a b x ∪ {graphLine G a b}).ncard =
        2 * secondDegree G x := by
  have hab := (neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq).2
  have hsub : (nonAdjLines G x ∪ interLineFamily G a b x ∪ {graphLine G a b}) ⊆ lineSet G := by
    rintro L ((hL | ⟨d, hd, rfl⟩) | rfl)
    exacts [nonAdjLines_subset_lineSet G x hL, graphLine_mem_lineSet (n1_ne_n2 ha hd.1),
      graphLine_mem_lineSet (G.ne_of_adj hab)]
  have hdisj1 : Disjoint (nonAdjLines G x) (interLineFamily G a b x) :=
    Set.disjoint_left.mpr fun _ hL1 hL2 ↦ (not_mem_of_mem_interLineFamily hG ha hb heq hL2).1
      (mem_of_mem_adjLines_union_nonAdjLines hG (Or.inr hL1))
  have hdisj2 : Disjoint (nonAdjLines G x ∪ interLineFamily G a b x) {graphLine G a b} := by
    rw [Set.disjoint_singleton_right]; rintro (h | h)
    · exact claim_three_ab_not_mem_nonAdjLines hG hx_max h2 ha hb heq h
    · exact (not_mem_of_mem_interLineFamily hG ha hb heq h).1 (by
        rw [graphLine_eq_of_adj hG hab]
        exact Or.inl (Or.inr ⟨ha.symm, fun h ↦ n2_nadj hb h.symm⟩))
  refine ⟨hsub, ?_⟩
  rw [Set.ncard_union_eq hdisj2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisj1 (Set.toFinite _) (Set.toFinite _),
    ncard_nonAdjLines_eq hG x, interLineFamily_ncard hG ha hb heq, Set.ncard_singleton]; omega

/-- Under `G.diam = 2`, `(lineSet G).ncard < Fintype.card V`, `x` maximizing `d_2`,
`d_2(x) ≥ 2`, and `\overline{xa} = \overline{xb}`, we have `d_2(x) ≤ d(x)`. -/
theorem secondDegree_le_degree_of_inter [Fintype V] (hG : G.diam = 2)
    (hlines : (lineSet G).ncard < Fintype.card V) [DecidableRel G.Adj] {x a b : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (h2 : 2 ≤ secondDegree G x) (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    secondDegree G x ≤ G.degree x := by
  obtain ⟨hsub, hcard⟩ := union_lines_subset_and_ncard hG hx_max h2 ha hb heq
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hv := card_eq_degree_add_secondDegree_add_one G x; omega

/-- Under `G.diam = 2`, `|L(G)| < |V|`, `x` maximizing `d_2`, `d_2(x) ≥ 2`, and
`\overline{xa} = \overline{xb}`, we have `N^2(x) ∩ N^2(b) = ∅`. -/
theorem claim_four_secondNeighbors_inter_empty [Fintype V] (hG : G.diam = 2)
    (hlines : (lineSet G).ncard < Fintype.card V) {x a b : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (h2 : 2 ≤ secondDegree G x) (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    secondNeighbors G x ∩ secondNeighbors G b = ∅ := by
  classical
  have hid := (secondDegree_add_secondDegree_eq hG ha hb heq).1
  rw [ncard_neighborSet_eq_degree] at hid; have := hx_max a; have := hx_max b
  by_contra hne; obtain ⟨b', hb'⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨b', hb'⟩
  obtain ⟨hsub, hcard⟩ := union_lines_subset_and_ncard hG hx_max h2 ha hb heq
  have := card_eq_degree_add_secondDegree_add_one G x
  have hNa_inter := (neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq).1
  have hx_not := not_mem_graphLine_of_not_adj hG (n2_ne hb'.2).symm (n2_nadj hb'.2)
    (n2_ne hb).symm (n2_ne hb'.1).symm fun ⟨hbx, _⟩ ↦ n2_nadj hb hbx.symm
  have ha_not := not_mem_graphLine_of_not_adj hG (n2_ne hb'.2).symm (n2_nadj hb'.2)
    (n1_ne_n2 ha hb) (n1_ne_n2 ha hb'.1) fun ⟨_, hb'a⟩ ↦ n2_ne hb'.2
      (hNa_inter.subset ⟨hb'a.symm, hb'.1⟩)
  rcases (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]; omega) (Set.toFinite _) ▸
      graphLine_mem_lineSet (n2_ne hb'.2).symm) with (h1 | h2') | h3
  exacts [hx_not (mem_of_mem_adjLines_union_nonAdjLines hG (Or.inr h1)),
    ha_not (not_mem_of_mem_interLineFamily hG ha hb heq h2').2,
    ha_not ((Set.mem_singleton_iff.mp h3) ▸ mem_graphLine_left ((ediam_eq_two_props hG).1 a b))]

/-- Under Claim 4's hypotheses, `\overline{ab}` is universal (`Set.univ`). -/
theorem graphLine_eq_univ_of_inter [Fintype V] (hG : G.diam = 2)
    (hlines : (lineSet G).ncard < Fintype.card V) {x a b : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (h2 : 2 ≤ secondDegree G x) (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    graphLine G a b = Set.univ := by
  obtain ⟨hNa_inter, hab⟩ := neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq
  have hempty := claim_four_secondNeighbors_inter_empty hG hlines hx_max h2 ha hb heq
  rw [Set.eq_univ_iff_forall]; intro u; rw [graphLine_eq_of_adj hG hab]
  by_cases hux : u = x; · subst u; exact Or.inl (Or.inr ⟨ha.symm, fun h ↦ n2_nadj hb h.symm⟩)
  by_cases hua : u = a; · subst u; exact Or.inl (Or.inl (Or.inl rfl))
  by_cases hub : u = b; · subst u; exact Or.inl (Or.inl (Or.inr rfl))
  by_cases hxu : G.Adj x u
  · by_cases hau : G.Adj a u
    exacts [Or.inl (Or.inr ⟨hau, fun hbu ↦
        (mem_neighborSet_b_iff_not_mem_a hG ha hb heq hxu hua).mp hbu hau⟩),
      Or.inr ⟨(mem_neighborSet_b_iff_not_mem_a hG ha hb heq hxu hua).mpr hau, hau⟩]
  · have hu2 : u ∈ secondNeighbors G x := mem_n2 hux hxu
    exact Or.inr ⟨adj_b_of_mem_n2 hempty hu2 hub, fun hau ↦ hub (hNa_inter.subset ⟨hau, hu2⟩)⟩

/-- Under Claim 4's hypotheses, every `d ∈ N^2(x) \ {b}` satisfies `b ∈ \overline{ad}`. -/
theorem mem_graphLine_of_mem_secondNeighbors_sdiff [Fintype V] (hG : G.diam = 2)
    (hlines : (lineSet G).ncard < Fintype.card V) {x a b : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (h2 : 2 ≤ secondDegree G x) (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) :
    ∀ d ∈ secondNeighbors G x \ {b}, b ∈ graphLine G a d := fun d hd ↦ by
  obtain ⟨hNa_inter, hab⟩ := neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq
  have hempty := claim_four_secondNeighbors_inter_empty hG hlines hx_max h2 ha hb heq
  rw [graphLine_eq_of_not_adj hG (n1_ne_n2 ha hd.1) (fun h ↦ hd.2 (hNa_inter.subset ⟨h, hd.1⟩))]
  exact Or.inr ⟨hab, (adj_b_of_mem_n2 hempty hd.1 hd.2).symm⟩

end DegreeAndClaimFour

section IsoAndClaimFive

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma iso_of_injective_of_card_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    (f : W → V) (hf_inj : Function.Injective f) (hcard : Fintype.card V = Fintype.card W)
    (hadj : ∀ i j : W, G.Adj (f i) (f j) ↔ H.Adj i j) :
    Nonempty (G ≃g H) := by
  let e : W ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard.symm⟩)
  refine ⟨⟨e.symm, fun {u v} ↦ ?_⟩⟩
  have h := (hadj (e.symm u) (e.symm v)).symm
  rwa [show f (e.symm u) = u from e.apply_symm_apply u,
    show f (e.symm v) = v from e.apply_symm_apply v] at h

private lemma iso_matchedCompleteGraph_of_vecs {p : ℕ} (u v : Fin p → V)
    (hcard : Fintype.card V = Fintype.card (Fin p × Fin 2))
    (hu_clique : ∀ i j, i ≠ j → G.Adj (u i) (u j))
    (hv_clique : ∀ i j, i ≠ j → G.Adj (v i) (v j))
    (huv_adj : ∀ i j, G.Adj (u i) (v j) ↔ i = j) (huv_ne : ∀ i j, u i ≠ v j) :
    Nonempty (G ≃g matchedCompleteGraph p) := by
  let g : Fin p × Fin 2 → V := fun x ↦ if x.2 = 0 then u x.1 else v x.1
  have hinj : Function.Injective g := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h; fin_cases k <;> fin_cases l <;> dsimp [g] at h
    · exact congrArg (·, (0 : Fin 2))
        (by_contra fun hij ↦ G.loopless.irrefl _ (h ▸ hu_clique i j hij))
    · exact absurd h (huv_ne i j)
    · exact absurd h.symm (huv_ne j i)
    · exact congrArg (·, (1 : Fin 2))
        (by_contra fun hij ↦ G.loopless.irrefl _ (h ▸ hv_clique i j hij))
  refine iso_of_injective_of_card_eq g hinj hcard ?_
  rintro ⟨i, k⟩ ⟨j, l⟩; fin_cases k <;> fin_cases l
  · simpa [g, boxProd_adj] using
      ⟨fun hadj hij ↦ G.loopless.irrefl _ (hij ▸ hadj), hu_clique i j⟩
  · simpa [g, boxProd_adj] using huv_adj i j
  · simpa [g, boxProd_adj, eq_comm] using (G.adj_comm _ _).trans (huv_adj j i)
  · simpa [g, boxProd_adj] using
      ⟨fun hadj hij ↦ G.loopless.irrefl _ (hij ▸ hadj), hv_clique i j⟩

private lemma iso_k122DoublePrime_of_basis (hcard : Fintype.card V = 5) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h24 : G.Adj v₂ v₄)
    (h43 : G.Adj v₄ v₃) (h30 : G.Adj v₃ v₀) (h13 : G.Adj v₁ v₃)
    (hn02 : ¬ G.Adj v₀ v₂) (hn04 : ¬ G.Adj v₀ v₄)
    (hn14 : ¬ G.Adj v₁ v₄) (hn23 : ¬ G.Adj v₂ v₃) :
    Nonempty (G ≃g k122DoublePrimeGraph) := by
  let f : Fin 5 → V := fun | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have hlt_adj : ∀ i j : Fin 5, i < j → (G.Adj (f i) (f j) ↔ k122DoublePrimeGraph.Adj i j) := by
    intro i j hlt; fin_cases i <;> fin_cases j <;> (try exact absurd hlt (by decide)) <;>
      simp [f, h01, h12, h24, h43.symm, h30.symm, h13, hn02, hn04, hn14, hn23]
  have hlt_ne : ∀ i j : Fin 5, i < j → f i ≠ f j := by
    intro i j hlt h; fin_cases i <;> fin_cases j <;>
      (try exact absurd hlt (by decide)) <;> dsimp [f] at h
    exacts [G.ne_of_adj h01 h, hn23 (h ▸ h30.symm), G.ne_of_adj h30.symm h,
      hn14 (h ▸ h01).symm, G.ne_of_adj h12 h, G.ne_of_adj h13 h, hn04 (h ▸ h01),
      hn02 (h ▸ h30.symm), G.ne_of_adj h24 h, G.ne_of_adj h43.symm h]
  refine iso_of_injective_of_card_eq f ?_ (by simp [hcard]) ?_
  · intro i j hij; rcases lt_trichotomy i j with hlt | rfl | hgt
    exacts [absurd hij (hlt_ne i j hlt), rfl, absurd hij.symm (hlt_ne j i hgt)]
  · intro i j; rcases lt_trichotomy i j with hlt | rfl | hgt
    exacts [hlt_adj i j hlt, by simp,
      (G.adj_comm _ _).trans ((hlt_adj j i hgt).trans (k122DoublePrimeGraph.adj_comm _ _))]

private lemma claim_five_deg_three (hG : G.diam = 2)
    (hlines : (lineSet G).ncard < Fintype.card V) {x a b b' a₁ a₂ : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) (hd2 : secondDegree G x = 2)
    (hcard : Fintype.card V = 6) (hN2 : secondNeighbors G x = {b, b'}) (hb'_ne : b' ≠ b)
    (ha₁_mem : a₁ ∈ G.neighborSet x) (ha₂_mem : a₂ ∈ G.neighborSet x)
    (ha₁_ne : a₁ ≠ a) (ha₂_ne : a₂ ≠ a) (ha₁₂ : a₁ ≠ a₂)
    (hb'u : ∀ u ∈ G.neighborSet x \ {a}, G.Adj b' u)
    (hba₁ : G.Adj b a₁) (hnba₂ : ¬ G.Adj b a₂) :
    Nonempty (G ≃g matchedCompleteGraph 3) := by
  obtain ⟨hNa_inter, hab⟩ := neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq
  have hb'_mem : b' ∈ secondNeighbors G x := hN2.symm ▸ Or.inr rfl
  have hempty := claim_four_secondNeighbors_inter_empty hG hlines hx_max (by omega) ha hb heq
  have hbb' : G.Adj b b' := adj_b_of_mem_n2 hempty hb'_mem hb'_ne
  have hnab' : ¬ G.Adj a b' := fun h ↦ hb'_ne (hNa_inter.subset ⟨h, hb'_mem⟩)
  have hnaa₁ : ¬ G.Adj a a₁ :=
    (mem_neighborSet_b_iff_not_mem_a hG ha hb heq ha₁_mem ha₁_ne).mp hba₁
  have haa₂ : G.Adj a a₂ := by_contra fun h ↦
    hnba₂ ((mem_neighborSet_b_iff_not_mem_a hG ha hb heq ha₂_mem ha₂_ne).mpr h)
  have hba'₁ := hb'u a₁ ⟨ha₁_mem, ha₁_ne⟩; have hba'₂ := hb'u a₂ ⟨ha₂_mem, ha₂_ne⟩
  by_cases ha₁a₂ : G.Adj a₁ a₂
  · exfalso
    obtain ⟨hsub4, hcard4⟩ := union_lines_subset_and_ncard hG hx_max (by omega) ha hb heq
    rw [hd2] at hcard4
    let S4 := nonAdjLines G x ∪ interLineFamily G a b x ∪ {graphLine G a b}
    have hab_univ := graphLine_eq_univ_of_inter hG hlines hx_max (by omega) ha hb heq
    have hb'_n_a12 := not_mem_graphLine_of_adj hG ha₁a₂ (G.ne_of_adj hba'₁)
      (G.ne_of_adj hba'₂) (fun _ ↦ hba'₂.symm) (fun _ ↦ hba'₁.symm)
    have hS4_not : ∀ {u v}, x ∉ graphLine G u v → graphLine G a b' ≠ graphLine G u v →
        graphLine G u v ∉ S4 := by
      rintro u v hnx hne ((h | ⟨d, hd, hdeq⟩) | h)
      · exact hnx (mem_of_mem_adjLines_union_nonAdjLines hG (Or.inr h))
      · rcases hN2.subset hd.1 with rfl | rfl; exacts [absurd rfl hd.2, hne hdeq]
      · exact hnx ((Set.mem_singleton_iff.mp h) ▸ (by rw [hab_univ]; trivial))
    have hL1_not := hS4_not (not_mem_graphLine_of_adj hG ha₁a₂ (G.ne_of_adj ha₁_mem)
      (G.ne_of_adj ha₂_mem) (fun _ ↦ ha₂_mem.symm) (fun _ ↦ ha₁_mem.symm)) fun h ↦
      hb'_n_a12 (h ▸ mem_graphLine_right ((ediam_eq_two_props hG).1 a b'))
    have hL2_not := hS4_not (not_mem_graphLine_of_adj hG haa₂ (G.ne_of_adj ha)
      (G.ne_of_adj ha₂_mem) (fun _ ↦ ha₂_mem.symm) (fun _ ↦ ha.symm)) fun h ↦
      not_mem_graphLine_of_not_adj hG (n1_ne_n2 ha hb'_mem) hnab' ha₁_ne
        (G.ne_of_adj hba'₁.symm) (fun ⟨k, _⟩ ↦ hnaa₁ k) <|
        h ▸ (by rw [graphLine_eq_of_adj hG haa₂]; exact Or.inr ⟨ha₁a₂.symm, hnaa₁⟩)
    have hL12_ne : graphLine G a₁ a₂ ≠ graphLine G a a₂ := fun h ↦ hb'_n_a12 <| h ▸ by
      rw [graphLine_eq_of_adj hG haa₂]; exact Or.inr ⟨hba'₂.symm, hnab'⟩
    have hcard6 := Set.ncard_le_ncard (show insert (graphLine G a₁ a₂)
        (insert (graphLine G a a₂) S4) ⊆ lineSet G by
      rintro L (rfl | rfl | hL)
      exacts [graphLine_mem_lineSet ha₁₂, graphLine_mem_lineSet ha₂_ne.symm, hsub4 hL])
      (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by rintro (h | h); exacts [hL12_ne h, hL1_not h])
      (Set.toFinite _), Set.ncard_insert_of_notMem hL2_not (Set.toFinite _), hcard4] at hcard6
    omega
  · refine iso_matchedCompleteGraph_of_vecs ![x, a, a₂] ![a₁, b, b'] (by simp [hcard]) ?_ ?_ ?_ ?_
    · intro i j hij; fin_cases i <;> fin_cases j <;> dsimp
      exacts [absurd rfl hij, ha, ha₂_mem, ha.symm, absurd rfl hij, haa₂,
        ha₂_mem.symm, haa₂.symm, absurd rfl hij]
    · intro i j hij; fin_cases i <;> fin_cases j <;> dsimp
      exacts [absurd rfl hij, hba₁.symm, hba'₁.symm, hba₁, absurd rfl hij, hbb',
        hba'₁, hbb'.symm, absurd rfl hij]
    · intro i j; fin_cases i <;> fin_cases j <;> dsimp
      exacts [⟨fun _ ↦ rfl, fun _ ↦ ha₁_mem⟩, ⟨fun h ↦ absurd h (n2_nadj hb), by rintro ⟨⟩⟩,
        ⟨fun h ↦ absurd h (n2_nadj hb'_mem), by rintro ⟨⟩⟩,
        ⟨fun h ↦ absurd h hnaa₁, by rintro ⟨⟩⟩, ⟨fun _ ↦ rfl, fun _ ↦ hab⟩,
        ⟨fun h ↦ absurd h hnab', by rintro ⟨⟩⟩, ⟨fun h ↦ absurd h.symm ha₁a₂, by rintro ⟨⟩⟩,
        ⟨fun h ↦ absurd h.symm hnba₂, by rintro ⟨⟩⟩, ⟨fun _ ↦ rfl, fun _ ↦ hba'₂.symm⟩]
    · intro i j; fin_cases i <;> fin_cases j <;> dsimp
      exacts [G.ne_of_adj ha₁_mem, (n2_ne hb).symm, (n2_ne hb'_mem).symm,
        ha₁_ne.symm, G.ne_of_adj hab, n1_ne_n2 ha hb'_mem,
        ha₁₂.symm, n1_ne_n2 ha₂_mem hb, n1_ne_n2 ha₂_mem hb'_mem]

/-- Under `G.diam = 2`, `|L(G)| < |V|`, `x` maximizing `d_2`, `\overline{xa} = \overline{xb}`,
and `d_2(x) = 2`, `G` is isomorphic to `K_{1,2,2}''` or `M_6`. -/
theorem claim_five_intersecting_eq_two (hG : G.diam = 2)
    (hlines : (lineSet G).ncard < Fintype.card V) {x a b : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) (hd2 : secondDegree G x = 2) :
    Nonempty (G ≃g k122DoublePrimeGraph) ∨ Nonempty (G ≃g matchedCompleteGraph 3) := by
  classical
  have h2 : 2 ≤ secondDegree G x := by omega
  obtain ⟨hNa_inter, hab⟩ := neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq
  obtain ⟨b', hb'_mem, hb'_ne, hN2_b⟩ :=
    exists_ne_of_ncard_eq_two (by rw [← secondDegree_def, hd2]) hb
  have hnab' : ¬ G.Adj a b' := fun h ↦ hb'_ne (hNa_inter.subset ⟨h, hb'_mem⟩)
  have hb'u : ∀ u ∈ G.neighborSet x \ {a}, G.Adj b' u := fun u hu ↦ by_contra fun hnb'u ↦ by
    have := hx_max b'
    have := secondDegree_ge_three_of_triple (G.ne_of_adj ha) (G.ne_of_adj hu.1)
      (fun h ↦ hu.2 h.symm) (n2_symm hb'_mem)
      (mem_n2 (n1_ne_n2 ha hb'_mem) (fun h ↦ hnab' h.symm))
      (mem_n2 (n1_ne_n2 hu.1 hb'_mem) hnb'u)
    omega
  have := degree_le_secondDegree_add_one_of_inter hG hx_max ha hb heq
  have := secondDegree_le_degree_of_inter hG hlines hx_max h2 ha hb heq
  have := card_eq_degree_add_secondDegree_add_one G x
  rcases (by omega : G.degree x = 2 ∨ G.degree x = 3) with hdeg2 | hdeg3
  · left
    obtain ⟨a', ha'_mem, ha'_ne, _⟩ :=
      exists_ne_of_ncard_eq_two (by rw [ncard_neighborSet_eq_degree (G := G) x, hdeg2]) ha
    have hbb' := adj_b_of_mem_n2
      (claim_four_secondNeighbors_inter_empty hG hlines hx_max h2 ha hb heq) hb'_mem hb'_ne
    have hb'a' := hb'u a' ⟨ha'_mem, ha'_ne⟩
    by_cases haa' : G.Adj a a'
    · exact iso_k122DoublePrime_of_basis (by omega) ha hab hbb' hb'a' ha'_mem.symm haa'
        (n2_nadj hb) (n2_nadj hb'_mem) hnab'
        (fun h ↦ (mem_neighborSet_b_iff_not_mem_a hG ha hb heq ha'_mem ha'_ne).mp h haa')
    · exact iso_k122DoublePrime_of_basis (by omega) hbb'.symm hab.symm ha.symm ha'_mem hb'a'.symm
        ((mem_neighborSet_b_iff_not_mem_a hG ha hb heq ha'_mem ha'_ne).mpr haa')
        (fun h ↦ hnab' h.symm) (fun h ↦ n2_nadj hb'_mem h.symm)
        (fun h ↦ n2_nadj hb h.symm) haa'
  · right
    obtain ⟨a₁, a₂, ha12, hN1_sdiff_eq⟩ := (Set.ncard_eq_two (s := G.neighborSet x \ {a})).mp
      (by rw [ncard_sdiff_singleton ha, ncard_neighborSet_eq_degree (G := G) x, hdeg3])
    have ha₁_in : a₁ ∈ G.neighborSet x \ {a} := hN1_sdiff_eq.symm.subset (Or.inl rfl)
    have ha₂_in : a₂ ∈ G.neighborSet x \ {a} := hN1_sdiff_eq.symm.subset (Or.inr rfl)
    by_cases hba₁ : G.Adj b a₁ <;> by_cases hba₂ : G.Adj b a₂
    · have hna₁ := (mem_neighborSet_b_iff_not_mem_a hG ha hb heq ha₁_in.1 ha₁_in.2).mp hba₁
      have hna₂ := (mem_neighborSet_b_iff_not_mem_a hG ha hb heq ha₂_in.1 ha₂_in.2).mp hba₂
      have := hx_max a
      have := secondDegree_ge_three_of_triple
        (n1_ne_n2 ha₁_in.1 hb'_mem).symm (n1_ne_n2 ha₂_in.1 hb'_mem).symm ha12
        (mem_n2 (n1_ne_n2 ha hb'_mem).symm hnab') (mem_n2 ha₁_in.2 hna₁) (mem_n2 ha₂_in.2 hna₂)
      omega
    · exact claim_five_deg_three hG hlines hx_max ha hb heq hd2 (by omega) hN2_b hb'_ne
        ha₁_in.1 ha₂_in.1 ha₁_in.2 ha₂_in.2 ha12 hb'u hba₁ hba₂
    · exact claim_five_deg_three hG hlines hx_max ha hb heq hd2 (by omega) hN2_b hb'_ne
        ha₂_in.1 ha₁_in.1 ha₂_in.2 ha₁_in.2 ha12.symm hb'u hba₂ hba₁
    · have := hx_max b
      have := secondDegree_ge_three_of_triple (G.ne_of_adj ha₁_in.1) (G.ne_of_adj ha₂_in.1)
        ha12 (n2_symm hb) (mem_n2 (n1_ne_n2 ha₁_in.1 hb) hba₁)
        (mem_n2 (n1_ne_n2 ha₂_in.1 hb) hba₂)
      omega

end IsoAndClaimFive

section ClaimSix

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma claim_six_structure (hG : G.diam = 2)
    (hlines : (lineSet G).ncard < Fintype.card V) {x a b : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) (h3 : 3 ≤ secondDegree G x) :
    ∃ c ∈ G.neighborSet x, c ≠ a ∧
      (G.neighborSet x).ncard = secondDegree G x + 1 ∧
      G.neighborSet x \ G.neighborSet a = {a, c} ∧
      G.neighborSet b ∩ G.neighborSet x = {a, c} ∧
      (∀ a' ∈ G.neighborSet x \ {a, c}, ∃ b' ∈ secondNeighbors G x \ {b},
        graphLine G x a' = graphLine G x b') ∧
      graphLine G x c ∈ nonAdjLines G x ∪ {graphLine G a b} := by
  classical
  have h2 : 2 ≤ secondDegree G x := by omega
  obtain ⟨hNa_inter, hab⟩ := neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq
  have hempty := claim_four_secondNeighbors_inter_empty hG hlines hx_max h2 ha hb heq
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (s := secondNeighbors G x \ {b})
    (by rw [ncard_sdiff_singleton hb, ← secondDegree_def]; omega)
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (s := (secondNeighbors G x \ {b}) \ {u})
    (by rw [ncard_sdiff_singleton hu, ncard_sdiff_singleton hb, ← secondDegree_def]; omega)
  have huv : u ≠ v := fun h ↦ hv.2 h.symm
  have hn_x_uv := not_mem_graphLine_of_nonadj_both hG huv (n2_ne hu.1).symm (n2_ne hv.1.1).symm
    (fun h ↦ n2_nadj hu.1 h.symm) (fun h ↦ n2_nadj hv.1.1 h.symm)
  have hn_a_uv := not_mem_graphLine_of_nonadj_both hG huv (n1_ne_n2 ha hu.1) (n1_ne_n2 ha hv.1.1)
    (fun h ↦ hu.2 (hNa_inter.subset ⟨h.symm, hu.1⟩))
    (fun h ↦ hv.1.2 (hNa_inter.subset ⟨h.symm, hv.1.1⟩))
  let Sbase := nonAdjLines G x ∪ interLineFamily G a b x ∪ {graphLine G a b}
  obtain ⟨hsub_base, hcard_base⟩ := union_lines_subset_and_ncard hG hx_max h2 ha hb heq
  have huv_not_mem : graphLine G u v ∉ Sbase := by
    rintro ((h | h) | h)
    · exact hn_x_uv (mem_of_mem_adjLines_union_nonAdjLines hG (Or.inr h))
    · exact hn_a_uv (not_mem_of_mem_interLineFamily hG ha hb heq h).2
    · exact hn_x_uv ((Set.mem_singleton_iff.mp h) ▸
        (by rw [graphLine_eq_univ_of_inter hG hlines hx_max h2 ha hb heq]; trivial))
  let Sfull := insert (graphLine G u v) Sbase
  have hsub_full : Sfull ⊆ lineSet G := by
    rintro L (rfl | hL); exacts [graphLine_mem_lineSet huv, hsub_base hL]
  have hcard_full : Sfull.ncard = 2 * secondDegree G x + 1 := by
    rw [Set.ncard_insert_of_notMem huv_not_mem (Set.toFinite _), hcard_base]
  have hcardV := card_eq_degree_add_secondDegree_add_one G x
  have hNx_ncard : (G.neighborSet x).ncard = secondDegree G x + 1 := by
    have := Set.ncard_le_ncard hsub_full (Set.toFinite _)
    have := degree_le_secondDegree_add_one_of_inter hG hx_max ha hb heq
    rw [ncard_neighborSet_eq_degree]; omega
  have heq_lineSet : Sfull = lineSet G := Set.eq_of_subset_of_ncard_le hsub_full (by
    rw [hcard_full]; rw [← ncard_neighborSet_eq_degree, hNx_ncard] at hcardV; omega)
    (Set.toFinite _)
  obtain ⟨hid, hbe⟩ := secondDegree_add_secondDegree_eq hG ha hb heq
  rw [hempty, Set.ncard_empty] at hid hbe
  have := hx_max b; have := hx_max a
  have hsdiff_a : (G.neighborSet x \ G.neighborSet a).ncard = 2 := by
    rw [show G.neighborSet x \ G.neighborSet a =
        G.neighborSet x \ (G.neighborSet x ∩ G.neighborSet a) by ext z; simp,
      Set.ncard_sdiff Set.inter_subset_left (Set.toFinite _), hNx_ncard]; omega
  obtain ⟨c, hc_in, hca, hNxa_pair⟩ :=
    exists_ne_of_ncard_eq_two hsdiff_a ⟨ha, G.loopless.irrefl a⟩
  have hNbx_pair : G.neighborSet b ∩ G.neighborSet x = {a, c} := by
    ext w; refine ⟨fun ⟨hbw, hxw⟩ ↦ ?_, by rintro (rfl | rfl); exacts [⟨hab.symm, ha⟩,
      ⟨(mem_neighborSet_b_iff_not_mem_a hG ha hb heq hc_in.1 hca).mpr hc_in.2, hc_in.1⟩]⟩
    by_cases hwa : w = a; · exact Or.inl hwa
    exact hNxa_pair.subset ⟨hxw, (mem_neighborSet_b_iff_not_mem_a hG ha hb heq hxw hwa).mp hbw⟩
  have hconn := (ediam_eq_two_props hG).1
  have line_in_n2_or_ab : ∀ w ∈ G.neighborSet x,
      graphLine G x w ∈ nonAdjLines G x ∪ {graphLine G a b} := fun w hw ↦ by
    have hx_mem : x ∈ graphLine G x w := mem_graphLine_left (hconn x w)
    rcases (heq_lineSet ▸ graphLine_mem_lineSet (G.ne_of_adj hw) :
        graphLine G x w ∈ Sfull) with h_uv | ((h1 | h2') | h3')
    exacts [absurd (h_uv ▸ hx_mem) hn_x_uv, Or.inl h1,
      absurd hx_mem (not_mem_of_mem_interLineFamily hG ha hb heq h2').1, Or.inr h3']
  refine ⟨c, hc_in.1, hca, hNx_ncard, hNxa_pair, hNbx_pair, fun a' ha' ↦ ?_,
    line_in_n2_or_ab c hc_in.1⟩
  have ha'a : a' ∈ G.neighborSet a := by by_contra h; exact ha'.2 (hNxa_pair.subset ⟨ha'.1, h⟩)
  have hna'b : ¬ G.Adj a' b := fun h ↦ ha'.2 (hNbx_pair.subset ⟨h.symm, ha'.1⟩)
  rcases line_in_n2_or_ab a' ha'.1 with h_n2 | h_ab
  · obtain ⟨b', hb', hline⟩ := mem_nonAdjLines_iff.mp h_n2
    exact ⟨b', ⟨hb', fun h ↦ not_mem_graphLine_of_adj hG ha'.1 (n2_ne hb)
      (n1_ne_n2 ha'.1 hb).symm (fun k ↦ absurd k (n2_nadj hb)) (fun k ↦ absurd k hna'b)
      (hline ▸ h ▸ mem_graphLine_right (hconn x b'))⟩, hline⟩
  · exact absurd ((Set.mem_singleton_iff.mp h_ab) ▸ mem_graphLine_left (hconn a b))
      (not_mem_graphLine_of_adj hG ha'.1 (G.ne_of_adj ha).symm
        (fun h ↦ ha'.2 (Or.inl h.symm)) (fun _ ↦ ha'a.symm) (fun _ ↦ ha))

private lemma claim_six_c_universal (hG : G.diam = 2)
    (hlines : (lineSet G).ncard < Fintype.card V) {x a b c : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) (h3 : 3 ≤ secondDegree G x)
    (hc : c ∈ G.neighborSet x) (hca : c ≠ a)
    (hNx_ncard : (G.neighborSet x).ncard = secondDegree G x + 1)
    (hNbx : G.neighborSet b ∩ G.neighborSet x = {a, c})
    (hmap : ∀ a' ∈ G.neighborSet x \ {a, c}, ∃ b' ∈ secondNeighbors G x \ {b},
      graphLine G x a' = graphLine G x b')
    (hc_line : graphLine G x c ∈ nonAdjLines G x ∪ {graphLine G a b}) :
    graphLine G x c = Set.univ ∧ G.neighborSet x ∩ G.neighborSet c = ∅ ∧
      secondNeighbors G x ⊆ G.neighborSet c := by
  classical
  have h2 : 2 ≤ secondDegree G x := by omega
  have hNa_inter := (neighborSet_inter_secondNeighbors_eq_singleton hG ha hb heq).1
  have hc_univ : graphLine G x c = Set.univ := by
    rcases hc_line with h_n2 | h_ab
    · exfalso; obtain ⟨d, hd, hline_cd⟩ := mem_nonAdjLines_iff.mp h_n2
      have hdb : d = b := (secondNeighbors_inter_graphLine_eq hG hd |>.subset ⟨hline_cd ▸ (by
        rw [graphLine_eq_of_adj hG hc]
        exact Or.inr ⟨(hNbx.symm.subset (Or.inr rfl)).1.symm, n2_nadj hb⟩), hb⟩).symm
      subst d
      have hNc_inter := (neighborSet_inter_secondNeighbors_eq_singleton hG hc hb hline_cd).1
      let A₀ := {u : V // u ∈ G.neighborSet x \ {a, c}}
      let B₀ := {v : V // v ∈ secondNeighbors G x \ {b}}
      let f : A₀ → B₀ := fun a' ↦
        ⟨Classical.choose (hmap a'.1 a'.2), (Classical.choose_spec (hmap a'.1 a'.2)).1⟩
      have hf_eq : ∀ a' : A₀, graphLine G x a'.1 = graphLine G x (f a').1 :=
        fun a' ↦ (Classical.choose_spec (hmap a'.1 a'.2)).2
      have hf_inter : ∀ a' : A₀, G.neighborSet a'.1 ∩ secondNeighbors G x = {(f a').1} := fun a' ↦
        (neighborSet_inter_secondNeighbors_eq_singleton hG a'.2.1 (f a').2.1 (hf_eq a')).1
      have hf_surj : Function.Surjective f := fun b' ↦ by
        obtain ⟨w, hxw, hwb'⟩ :=
          exists_common_neighbor_of_not_adj hG (n2_ne b'.2.1).symm (n2_nadj b'.2.1)
        have hw_mem : w ∈ G.neighborSet x \ {a, c} := ⟨hxw, by
          rintro (rfl | rfl)
          exacts [b'.2.2 (hNa_inter.subset ⟨hwb', b'.2.1⟩),
            b'.2.2 (hNc_inter.subset ⟨hwb', b'.2.1⟩)]⟩
        exact ⟨⟨w, hw_mem⟩, Subtype.ext ((hf_inter ⟨w, hw_mem⟩).subset ⟨hwb', b'.2.1⟩).symm⟩
      obtain ⟨hcardA, hcardB⟩ := claim_six_AB_cards ha hb hc hca hNx_ncard
      have hf_inj : Function.Injective f := ((Fintype.bijective_iff_surjective_and_card f).mpr
        ⟨hf_surj, by simp only [← Nat.card_eq_fintype_card]; exact hcardA.trans hcardB.symm⟩).1
      obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp
        (by rw [← Nat.card_eq_fintype_card, hcardA]; omega : 0 < Fintype.card A₀)
      obtain ⟨c₀, hc₀_mem, hc₀_ne, _, _, hNb₀x, _, _⟩ :=
        claim_six_structure hG hlines hx_max a₀.2.1 (f a₀).2.1 (hf_eq a₀) h3
      have hbc₀ : G.Adj (f a₀).1 c₀ := (hNb₀x.symm.subset (Or.inr rfl)).1
      have hc₀_in_A : c₀ ∈ G.neighborSet x \ {a, c} := ⟨hc₀_mem, by
        rintro (rfl | rfl)
        exacts [(f a₀).2.2 (hNa_inter.subset ⟨hbc₀.symm, (f a₀).2.1⟩),
          (f a₀).2.2 (hNc_inter.subset ⟨hbc₀.symm, (f a₀).2.1⟩)]⟩
      exact hc₀_ne (congrArg Subtype.val (hf_inj
        (Subtype.ext ((hf_inter ⟨c₀, hc₀_in_A⟩).subset ⟨hbc₀.symm, (f a₀).2.1⟩).symm)))
    · exact (Set.mem_singleton_iff.mp h_ab) ▸
        graphLine_eq_univ_of_inter hG hlines hx_max h2 ha hb heq
  refine ⟨hc_univ, Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hxu, hcu⟩ ↦
      not_mem_graphLine_of_adj hG hc (G.ne_of_adj hxu).symm
        (fun h ↦ G.loopless.irrefl c (h ▸ hcu)) (fun _ ↦ hcu) (fun _ ↦ hxu)
        (hc_univ ▸ Set.mem_univ u),
    fun u hu ↦ ?_⟩
  have hu_line : u ∈ graphLine G x c := hc_univ ▸ Set.mem_univ u
  rw [graphLine_eq_of_adj hG hc] at hu_line
  rcases hu_line with ((rfl | rfl) | ⟨hxu, _⟩) | ⟨hcu, _⟩
  exacts [absurd rfl (n2_ne hu), absurd hc (n2_nadj hu), absurd hxu (n2_nadj hu), hcu]

/-- Under `G.diam = 2`, `|L(G)| < |V|`, `x` maximizing `d_2`, `\overline{xa} = \overline{xb}`,
and `3 ≤ d_2(x)`, `G` is isomorphic to `M_{2(d_2(x)+1)}`. -/
theorem claim_six_intersecting_ge_three (hG : G.diam = 2)
    (hlines : (lineSet G).ncard < Fintype.card V) {x a b : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (ha : a ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (heq : graphLine G x a = graphLine G x b) (h3 : 3 ≤ secondDegree G x) :
    Nonempty (G ≃g matchedCompleteGraph (secondDegree G x + 1)) := by
  classical
  have h2 : 2 ≤ secondDegree G x := by omega
  have hempty_b := claim_four_secondNeighbors_inter_empty hG hlines hx_max h2 ha hb heq
  obtain ⟨c, hc, hca, hNx_ncard, hNxa, hNbx, hmap, hc_line⟩ :=
    claim_six_structure hG hlines hx_max ha hb heq h3
  obtain ⟨_, hNxc_empty, hN2_sub_c⟩ := claim_six_c_universal hG hlines hx_max ha hb heq h3 hc hca
    hNx_ncard hNbx hmap hc_line
  let A₀ := {u : V // u ∈ G.neighborSet x \ {a, c}}
  let B₀ := {v : V // v ∈ secondNeighbors G x \ {b}}
  let f : A₀ → B₀ := fun a' ↦
    ⟨Classical.choose (hmap a'.1 a'.2), (Classical.choose_spec (hmap a'.1 a'.2)).1⟩
  have hf_all : ∀ a' : A₀, G.neighborSet x \ G.neighborSet a'.1 = {a'.1, c} ∧
      G.neighborSet (f a').1 ∩ G.neighborSet x = {a'.1, c} ∧
      secondNeighbors G x ∩ secondNeighbors G (f a').1 = ∅ := by
    intro a'; have heq' := (Classical.choose_spec (hmap a'.1 a'.2)).2
    have hem := claim_four_secondNeighbors_inter_empty hG hlines hx_max h2 a'.2.1 (f a').2.1 heq'
    obtain ⟨c', _, _, _, hNxa', hNb'x, _, _⟩ :=
      claim_six_structure hG hlines hx_max a'.2.1 (f a').2.1 heq' h3
    rcases hNb'x.subset ⟨(hN2_sub_c (f a').2.1).symm, hc⟩ with h | h
    · exact absurd h (fun h' ↦ a'.2.2 (Or.inr h'.symm))
    · subst c'; exact ⟨hNxa', hNb'x, hem⟩
  have hf_inj : Function.Injective f := fun a₁ a₂ heqf ↦ by
    have ha₂_in := (hf_all a₂).2.1.symm.subset (Or.inl rfl)
    rcases (hf_all a₁).2.1.subset (heqf ▸ ha₂_in) with h | h
    exacts [Subtype.ext h.symm, absurd h (fun h' ↦ a₂.2.2 (Or.inr h'))]
  obtain ⟨hcardA, hcardB⟩ := claim_six_AB_cards ha hb hc hca hNx_ncard
  let eAB : A₀ ≃ B₀ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by simp only [← Nat.card_eq_fintype_card]; exact hcardA.trans hcardB.symm⟩)
  let K₀ : Set V := insert x (G.neighborSet x \ {c})
  let K₁ : Set V := insert c (secondNeighbors G x)
  have hK₀_clique : ∀ u ∈ K₀, ∀ v ∈ K₀, u ≠ v → G.Adj u v := by
    rintro u (rfl | ⟨hux, huc⟩) v (rfl | ⟨hvx, hvc⟩) huv
    exacts [absurd rfl huv, hvx, hux.symm, by_contra fun h ↦ by
      have hsub : G.neighborSet x \ G.neighborSet u = {u, c} := if hua : u = a then hua ▸ hNxa
        else (hf_all ⟨u, hux, by rintro (rfl | rfl) <;> contradiction⟩).1
      rcases hsub.subset ⟨hvx, h⟩ with rfl | rfl; exacts [huv rfl, hvc rfl]]
  have hK₁_clique : ∀ u ∈ K₁, ∀ v ∈ K₁, u ≠ v → G.Adj u v := by
    rintro u (rfl | hu2) v (rfl | hv2) huv
    exacts [absurd rfl huv, hN2_sub_c hv2, (hN2_sub_c hu2).symm, by
      by_cases hub : u = b
      · subst u; exact adj_b_of_mem_n2 hempty_b hv2 huv.symm
      · let a' := eAB.symm ⟨u, hu2, hub⟩
        have ha'_eq : (f a').1 = u := congrArg Subtype.val (eAB.apply_symm_apply ⟨u, hu2, hub⟩)
        exact ha'_eq ▸ adj_b_of_mem_n2 (hf_all a').2.2 hv2 (ha'_eq ▸ huv.symm)]
  have hK₀₁_disj : Disjoint K₀ K₁ := by
    rw [Set.disjoint_left]; rintro u (rfl | ⟨hux, huc⟩) (rfl | hu2)
    exacts [G.ne_of_adj hc rfl, n2_ne hu2 rfl, huc rfl, n2_nadj hu2 hux]
  let p := secondDegree G x + 1
  have hK₀_card : Fintype.card {u : V // u ∈ K₀} = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem
      (fun h : x ∈ G.neighborSet x \ {c} ↦ G.loopless.irrefl x h.1) (Set.toFinite _),
      ncard_sdiff_singleton hc, hNx_ncard]; omega
  have hV_card : Fintype.card V = Fintype.card (Fin p × Fin 2) := by
    have := card_eq_degree_add_secondDegree_add_one G x
    rw [← ncard_neighborSet_eq_degree, hNx_ncard] at this
    simp [Fintype.card_prod, p]; omega
  let eK₀ : Fin p ≃ {u : V // u ∈ K₀} := (Fintype.equivFinOfCardEq hK₀_card).symm
  let mVal : V → V := fun u ↦ if u = x then c else if u = a then b
    else if hu : u ∈ G.neighborSet x \ {a, c} then (f ⟨u, hu⟩).1 else b
  have hm_pair : ∀ v ∈ G.neighborSet x \ {c},
      mVal v ∈ secondNeighbors G x ∧ G.neighborSet (mVal v) ∩ G.neighborSet x = {v, c} := by
    rintro v ⟨hvx, hvc⟩; dsimp [mVal]
    split_ifs with h1 h2' h3'
    · exact absurd h1 (G.ne_of_adj hvx).symm
    · subst h2'; exact ⟨hb, hNbx⟩
    · exact ⟨(f ⟨v, h3'⟩).2.1, (hf_all ⟨v, h3'⟩).2.1⟩
    · exact absurd ⟨hvx, by rintro (rfl | rfl) <;> contradiction⟩ h3'
  have hm_mem : ∀ u ∈ K₀, mVal u ∈ K₁ := by
    rintro u (rfl | hu); exacts [by simp [mVal, K₁], Or.inr (hm_pair u hu).1]
  have hm_adj : ∀ u ∈ K₀, ∀ v ∈ K₀, G.Adj u (mVal v) ↔ u = v := by
    intro u hu v hv; rcases hv with hvx | hv
    · rw [hvx, show mVal x = c by simp [mVal]]
      rcases hu with hux | ⟨hux, _⟩
      · rw [hux]; exact ⟨fun _ ↦ rfl, fun _ ↦ hc⟩
      · exact ⟨fun h ↦ absurd ⟨hux, h.symm⟩ (Set.eq_empty_iff_forall_notMem.mp hNxc_empty u),
          fun h ↦ absurd h (G.ne_of_adj hux).symm⟩
    · obtain ⟨hmv2, hNmv⟩ := hm_pair v hv
      rcases hu with hux | ⟨hux, huc⟩
      · rw [hux]; exact ⟨fun h ↦ absurd h (n2_nadj hmv2),
          fun h ↦ absurd h.symm (G.ne_of_adj hv.1).symm⟩
      · refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (hNmv.symm.subset (Or.inl rfl)).1.symm⟩
        rcases hNmv.subset ⟨h.symm, hux⟩ with rfl | rfl; exacts [rfl, absurd rfl huc]
  have hm_inj : ∀ u ∈ K₀, ∀ v ∈ K₀, mVal u = mVal v → u = v := fun u hu v hv heqm ↦
    (hm_adj u hu v hv).mp (heqm ▸ (hm_adj u hu u hu).mpr rfl)
  refine iso_matchedCompleteGraph_of_vecs (fun i ↦ (eK₀ i).1) (fun i ↦ mVal (eK₀ i).1) hV_card
    (fun i j hij ↦ hK₀_clique _ (eK₀ i).2 _ (eK₀ j).2 fun h ↦ hij (eK₀.injective (Subtype.ext h)))
    (fun i j hij ↦ hK₁_clique _ (hm_mem _ (eK₀ i).2) _ (hm_mem _ (eK₀ j).2)
      fun h ↦ hij (eK₀.injective (Subtype.ext (hm_inj _ (eK₀ i).2 _ (eK₀ j).2 h))))
    (fun i j ↦ (hm_adj _ (eK₀ i).2 _ (eK₀ j).2).trans
      ⟨fun h ↦ eK₀.injective (Subtype.ext h), fun h ↦ congrArg (fun t ↦ (eK₀ t).1) h⟩)
    (fun i j h ↦ Set.disjoint_left.mp hK₀₁_disj (eK₀ i).2 (h ▸ hm_mem _ (eK₀ j).2))

end ClaimSix

section MainIntersecting

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Combined classification of the intersecting-lines branch (`d_2(x) ≥ 2` and
`\mathcal{L}_1^x ∩ \mathcal{L}_2^x` nonempty): `G` is isomorphic to `K_{1,2,2}''`, `M_6`, or
`M_{2(d_2(x)+1)}` with `3 ≤ d_2(x)`. -/
theorem intersectingLines_case (hG : G.diam = 2)
    (hlines : (lineSet G).ncard < Fintype.card V) {x : V}
    (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (h2 : 2 ≤ secondDegree G x) (hinter : (adjLines G x ∩ nonAdjLines G x).Nonempty) :
    Nonempty (G ≃g k122DoublePrimeGraph) ∨
      Nonempty (G ≃g matchedCompleteGraph 3) ∨
      (3 ≤ secondDegree G x ∧ Nonempty (G ≃g matchedCompleteGraph (secondDegree G x + 1))) := by
  obtain ⟨L, hL1, hL2⟩ := hinter
  rw [mem_adjLines_iff] at hL1; rw [mem_nonAdjLines_iff] at hL2
  rcases hL1 with ⟨a, ha, rfl⟩; rcases hL2 with ⟨b, hb, heq⟩
  rcases eq_or_lt_of_le h2 with hd2 | h3
  · rcases claim_five_intersecting_eq_two hG hlines hx_max ha hb heq hd2.symm with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  · exact Or.inr (Or.inr ⟨h3, claim_six_intersecting_ge_three hG hlines hx_max ha hb heq h3⟩)

end MainIntersecting

end Papers.arxiv_2510_19601
