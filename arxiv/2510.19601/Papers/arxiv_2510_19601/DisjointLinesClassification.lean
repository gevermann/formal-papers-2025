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

public import Papers.arxiv_2510_19601.DisjointLinesModules
public import Papers.arxiv_2510_19601.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Disjoint-Lines Case Part 2: Classification and Literal Claim 9

Formalizes part 2 of the disjoint-lines case (`d_2(x) ≥ 2` and
`\mathcal{L}_1^x ∩ \mathcal{L}_2^x = ∅`) from `arXiv:2510.19601v1` (`main.tex:218-221`,
`288-346`), proving `N(x) = A_2''`, the classification into `K_{2,3}` or `K_{1,2,2}'`,
literal Claim 9 deduced non-circularly from Claims 12–13, and
membership in `\mathcal{F}` under standard Lean axioms.

## Main declarations

* `familyA2DoublePrime`, `familyA2TriplePrime`
* `claim_twelve_neighborSet_eq_partA2DoublePrime`
* `claim_thirteen_disjoint_classification`
* `claim_nine_desline`
* `disjointLines_case`

## Source correspondence

* `main.tex` (`arXiv:2510.19601v1`):
  - Claim 12 (lines 288–327): `familyA2DoublePrime`, `familyA2TriplePrime`,
    `claim_twelve_neighborSet_eq_partA2DoublePrime`
  - Claim 13 (lines 329–345): `claim_thirteen_disjoint_classification`
  - `\label{cl:desline}` (lines 218–221): `claim_nine_desline`
  - Disjoint-lines branch of `\label{t:main}`: `disjointLines_case`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_19601

open SimpleGraph

variable {V : Type*}

-- ## Line families \mathcal{A}_2'' and \mathcal{A}_2'''

/-- The line family `\mathcal{A}_2'' = \{\overline{uv} | u, v ∈ A_2'', u ∉ [v]\}`. -/
noncomputable def familyA2DoublePrime (G : SimpleGraph V) (x : V) : Set (Set V) :=
  {L : Set V | ∃ u ∈ partA2DoublePrime G x, ∃ v ∈ partA2DoublePrime G x,
    u ∉ adjLineClass G x v ∧ L = graphLine G u v}

/-- Definitional unfolding of `familyA2DoublePrime`. -/
theorem familyA2DoublePrime_def (G : SimpleGraph V) (x : V) :
    familyA2DoublePrime G x = {L : Set V | ∃ u ∈ partA2DoublePrime G x,
      ∃ v ∈ partA2DoublePrime G x, u ∉ adjLineClass G x v ∧ L = graphLine G u v} := by rfl

private lemma mem_familyA2DoublePrime_aux {G : SimpleGraph V} {x : V} {L : Set V} :
    L ∈ familyA2DoublePrime G x ↔ ∃ u ∈ partA2DoublePrime G x,
      ∃ v ∈ partA2DoublePrime G x, u ∉ adjLineClass G x v ∧ L = graphLine G u v := by rfl

@[simp]
theorem mem_familyA2DoublePrime_iff {G : SimpleGraph V} {x : V} {L : Set V} :
    L ∈ familyA2DoublePrime G x ↔
      ∃ u, (G.Adj x u ∧ (adjLineClass G x u).ncard = 2 ∧
        ∀ w, G.Adj x w → graphLine G x u ≠ graphLine G x w → G.Adj u w) ∧
        ∃ v, (G.Adj x v ∧ (adjLineClass G x v).ncard = 2 ∧
          ∀ w, G.Adj x w → graphLine G x v ≠ graphLine G x w → G.Adj v w) ∧
          ¬ (G.Adj x u ∧ graphLine G x v = graphLine G x u) ∧ L = graphLine G u v := by
  rw [mem_familyA2DoublePrime_aux]; simp only [mem_partA2DoublePrime_iff, mem_adjLineClass_iff]

/-- Every line in `familyA2DoublePrime G x` belongs to `lineSet G`. -/
theorem familyA2DoublePrime_subset_lineSet (G : SimpleGraph V) (x : V) :
    familyA2DoublePrime G x ⊆ lineSet G := by
  rintro L ⟨u, _, v, hv, huv, rfl⟩; exact graphLine_mem_lineSet fun h ↦ by
    subst h; exact huv (mem_adjLineClass_self (mem_partA2DoublePrime_iff.mp hv).1)

/-- The line family `\mathcal{A}_2''' = \{\overline{uw} | w ∈ N(x) \setminus A_2'',
u ∈ A_2''\}`. -/
noncomputable def familyA2TriplePrime (G : SimpleGraph V) (x : V) : Set (Set V) :=
  {L : Set V | ∃ w ∈ G.neighborSet x \ partA2DoublePrime G x,
    ∃ u ∈ partA2DoublePrime G x, L = graphLine G u w}

/-- Definitional unfolding of `familyA2TriplePrime`. -/
theorem familyA2TriplePrime_def (G : SimpleGraph V) (x : V) :
    familyA2TriplePrime G x = {L : Set V | ∃ w ∈ G.neighborSet x \ partA2DoublePrime G x,
      ∃ u ∈ partA2DoublePrime G x, L = graphLine G u w} := by rfl

private lemma mem_familyA2TriplePrime_aux {G : SimpleGraph V} {x : V} {L : Set V} :
    L ∈ familyA2TriplePrime G x ↔ ∃ w ∈ G.neighborSet x \ partA2DoublePrime G x,
      ∃ u ∈ partA2DoublePrime G x, L = graphLine G u w := by rfl

@[simp]
theorem mem_familyA2TriplePrime_iff {G : SimpleGraph V} {x : V} {L : Set V} :
    L ∈ familyA2TriplePrime G x ↔
      ∃ w, (G.Adj x w ∧ ¬ (G.Adj x w ∧ (adjLineClass G x w).ncard = 2 ∧
        ∀ z, G.Adj x z → graphLine G x w ≠ graphLine G x z → G.Adj w z)) ∧
        ∃ u, (G.Adj x u ∧ (adjLineClass G x u).ncard = 2 ∧
          ∀ z, G.Adj x z → graphLine G x u ≠ graphLine G x z → G.Adj u z) ∧
          L = graphLine G u w := by
  rw [mem_familyA2TriplePrime_aux]
  simp only [Set.mem_sdiff, mem_neighborSet, mem_partA2DoublePrime_iff]

/-- Every line in `familyA2TriplePrime G x` belongs to `lineSet G`. -/
theorem familyA2TriplePrime_subset_lineSet (G : SimpleGraph V) (x : V) :
    familyA2TriplePrime G x ⊆ lineSet G := by
  rintro L ⟨w, hw, u, hu, rfl⟩; exact graphLine_mem_lineSet fun h ↦ hw.2 (h ▸ hu)

-- ## Private line-incidence and counting helpers

private lemma not_mem_graphLine_of_adj_common {G : SimpleGraph V} (hG : G.diam = 2)
    {u v z : V} (huv : G.Adj u v) (huz : G.Adj u z) (hvz : G.Adj v z) : z ∉ graphLine G u v := by
  rw [graphLine_eq_of_adj hG huv]
  rintro (((rfl | rfl) | ⟨_, h⟩) | ⟨_, h⟩); exacts [G.irrefl huz, G.irrefl hvz, h hvz, h huz]

private lemma not_mem_graphLine_of_not_adj_not_common {G : SimpleGraph V} (hG : G.diam = 2)
    {u v z : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hzu : z ≠ u) (hzv : z ≠ v)
    (hn : ¬ (G.Adj u z ∧ G.Adj v z)) : z ∉ graphLine G u v := by
  rw [graphLine_eq_of_not_adj hG hne hnadj]
  rintro ((rfl | rfl) | ⟨h1, h2⟩); exacts [hzu rfl, hzv rfl, hn ⟨h1, h2⟩]

private lemma not_mem_graphLine_of_secondNeighbors {G : SimpleGraph V} (hG : G.diam = 2)
    {x b₁ b₂ : V} (hb₁ : b₁ ∈ secondNeighbors G x) (hb₂ : b₂ ∈ secondNeighbors G x)
    (hne : b₁ ≠ b₂) : x ∉ graphLine G b₁ b₂ := by
  obtain ⟨h1ne, h1na⟩ := mem_secondNeighbors_iff.mp hb₁
  obtain ⟨h2ne, h2na⟩ := mem_secondNeighbors_iff.mp hb₂
  by_cases hadj : G.Adj b₁ b₂
  · rw [graphLine_eq_of_adj hG hadj]; rintro (((rfl | rfl) | ⟨h, _⟩) | ⟨h, _⟩)
    exacts [h1ne rfl, h2ne rfl, h1na h.symm, h2na h.symm]
  · exact not_mem_graphLine_of_not_adj_not_common hG hne hadj h1ne.symm h2ne.symm (h1na ·.1.symm)

private lemma mem_graphLine_neighbor_iff_not_adj {G : SimpleGraph V} (hG : G.diam = 2)
    {x v w : V} (hv : v ∈ G.neighborSet x) (hw : w ∈ G.neighborSet x) :
    w ∈ graphLine G x v ↔ ¬ G.Adj v w := by
  rw [graphLine_eq_of_adj hG hv]
  exact ⟨by rintro (((rfl | rfl) | ⟨_, h⟩) | ⟨_, h⟩) <;>
    first | exact absurd hw G.irrefl | exact G.irrefl | exact h | exact absurd hw h,
    fun h ↦ .inl (.inr ⟨hw, h⟩)⟩

private lemma adj_of_partA2DoublePrime {G : SimpleGraph V} {x u w : V}
    (hu : u ∈ partA2DoublePrime G x) (hw : w ∈ G.neighborSet x)
    (hnot : w ∉ adjLineClass G x u) : G.Adj u w :=
  (mem_partA2DoublePrime_iff.mp hu).2.2 w hw fun heq ↦ hnot (mem_adjLineClass_iff.mpr ⟨hw, heq⟩)

private lemma adj_of_partA2DoublePrime_symm {G : SimpleGraph V} {x u v : V}
    (hu : u ∈ partA2DoublePrime G x) (hv : v ∈ G.neighborSet x)
    (huv : u ∉ adjLineClass G x v) : G.Adj u v :=
  adj_of_partA2DoublePrime hu hv fun h ↦
    huv (adjLineClass_eq_of_mem h ▸ mem_adjLineClass_self (mem_partA2DoublePrime_iff.mp hu).1)

private lemma pair_of_partA2DoublePrime {G : SimpleGraph V} (hG : G.diam = 2)
    {x u : V} (hu : u ∈ partA2DoublePrime G x) :
    ∃ v, u ≠ v ∧ v ∈ partA2DoublePrime G x ∧ v ∈ adjLineClass G x u ∧
      adjLineClass G x u = {u, v} ∧ ¬ G.Adj u v := by
  have hux := (mem_partA2DoublePrime_iff.mp hu).1
  obtain ⟨v₁, v₂, h12, hcl⟩ := Set.ncard_eq_two.mp (mem_partA2DoublePrime_iff.mp hu).2.1
  obtain ⟨v, huv, hcl_eq⟩ : ∃ v, u ≠ v ∧ adjLineClass G x u = {u, v} := by
    rcases (hcl ▸ mem_adjLineClass_self hux : u ∈ ({v₁, v₂} : Set V)) with rfl | rfl
    exacts [⟨v₂, h12, hcl⟩, ⟨v₁, h12.symm, by rw [hcl, Set.pair_comm]⟩]
  have hv_cl : v ∈ adjLineClass G x u := hcl_eq ▸ .inr rfl
  exact ⟨v, huv, adjLineClass_subset_partA2DoublePrime hG hu hv_cl, hv_cl, hcl_eq,
    (claim_eight_isIndepSet_and_isModule hG hux).1 (mem_adjLineClass_self hux) hv_cl huv⟩

private noncomputable def adjClasses [Fintype V] (G : SimpleGraph V) (x : V) (A : Set V) :
    Finset (Set V) := by classical exact ((fun u ↦ adjLineClass G x u) '' A).toFinset

private lemma mem_adjClasses [Fintype V] {G : SimpleGraph V} {x : V} {A C : Set V} :
    C ∈ adjClasses G x A ↔ ∃ u ∈ A, adjLineClass G x u = C := by
  classical simp only [adjClasses, Set.mem_toFinset, Set.mem_image]

private lemma adjClasses_card_eq_zero_iff [Fintype V] {G : SimpleGraph V} {x : V} {A : Set V} :
    (adjClasses G x A).card = 0 ↔ A = ∅ := by
  simp [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_adjClasses,
    Set.eq_empty_iff_forall_notMem]

private lemma ncard_eq_const_mul_adjClasses [Fintype V] {G : SimpleGraph V} {x : V} {A : Set V}
    (k : ℕ) (hsub : A ⊆ G.neighborSet x) (hclosed : ∀ u ∈ A, adjLineClass G x u ⊆ A)
    (hcard : ∀ u ∈ A, (adjLineClass G x u).ncard = k) :
    A.ncard = k * (adjClasses G x A).card := by
  classical
  have hA : A.toFinset = (adjClasses G x A).biUnion fun C ↦ C.toFinset := by
    ext v; simp only [Set.mem_toFinset, Finset.mem_biUnion, mem_adjClasses]
    exact ⟨fun hv ↦ ⟨_, ⟨v, hv, rfl⟩, mem_adjLineClass_self (hsub hv)⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hv⟩ ↦ hclosed u hu hv⟩
  rw [Set.ncard_eq_toFinset_card' A, hA, Finset.card_biUnion fun _ h₁ _ h₂ hne ↦
      Finset.disjoint_left.mpr fun z ha hb ↦ by
        obtain ⟨u₁, _, rfl⟩ := mem_adjClasses.mp h₁; obtain ⟨u₂, _, rfl⟩ := mem_adjClasses.mp h₂
        exact Set.disjoint_left.mp ((adjLineClass_disjoint_or_eq G x u₁ u₂).resolve_right hne)
          (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb),
    Finset.sum_congr rfl (g := fun _ ↦ k) fun C hC ↦ by
      obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp hC
      exact (Set.ncard_eq_toFinset_card' _).symm.trans (hcard u hu),
    Finset.sum_const, smul_eq_mul, mul_comm]

private lemma adjClasses_union_card [Fintype V] {G : SimpleGraph V} {x : V} {A B : Set V}
    (hA : ∀ u ∈ A, adjLineClass G x u ⊆ A) (hBsub : B ⊆ G.neighborSet x) (hdisj : Disjoint A B) :
    (adjClasses G x (A ∪ B)).card = (adjClasses G x A).card + (adjClasses G x B).card := by
  classical
  rw [show adjClasses G x (A ∪ B) = adjClasses G x A ∪ adjClasses G x B from Finset.ext fun C ↦ by
      simp only [Finset.mem_union, mem_adjClasses, Set.mem_union]
      exact ⟨by rintro ⟨u, h | h, rfl⟩; exacts [.inl ⟨u, h, rfl⟩, .inr ⟨u, h, rfl⟩],
        by rintro (⟨u, h, rfl⟩ | ⟨u, h, rfl⟩); exacts [⟨u, .inl h, rfl⟩, ⟨u, .inr h, rfl⟩]⟩,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun C hCA hCB ↦ by
      obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp hCA; obtain ⟨v, hv, heq⟩ := mem_adjClasses.mp hCB
      exact Set.disjoint_left.mp hdisj (hA u hu (heq ▸ mem_adjLineClass_self (hBsub hv))) hv)]

private lemma neighborSet_ncard_eq_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : (G.neighborSet x).ncard = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (by ext; simp)

private lemma adjLines_ncard_eq_adjClasses [Fintype V] (G : SimpleGraph V) (x : V) :
    (adjLines G x).ncard = (adjClasses G x (G.neighborSet x)).card := by
  classical
  let φ : Set V → Set V := fun L ↦ {v ∈ G.neighborSet x | L = graphLine G x v}
  rw [← Set.ncard_coe_finset, ← show φ '' adjLines G x =
      (adjClasses G x (G.neighborSet x) : Set (Set V)) from Set.ext fun C ↦ by
    simp only [Set.mem_image, mem_adjLines_iff, Finset.mem_coe, mem_adjClasses]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, Set.ext fun _ ↦ mem_adjLineClass_iff⟩,
      by rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, Set.ext fun _ ↦ mem_adjLineClass_iff.symm⟩⟩]
  exact (Set.InjOn.ncard_image fun _ h₁ _ _ h ↦ by
    obtain ⟨u₁, hu₁, rfl⟩ := mem_adjLines_iff.mp h₁; exact (h.subset ⟨hu₁, rfl⟩).2.symm).symm

private lemma adjLines_ncard_decomp [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.diam = 2) (x : V) :
    (adjLines G x).ncard = (adjClasses G x (partA1 G x)).card +
      (adjClasses G x (partA2Prime G x)).card + (adjClasses G x (partA2DoublePrime G x)).card +
      (adjClasses G x (partA3 G x)).card ∧
    G.degree x = (adjClasses G x (partA1 G x)).card + 2 * (adjClasses G x (partA2Prime G x)).card +
      2 * (adjClasses G x (partA2DoublePrime G x)).card + (partA3 G x).ncard ∧
    (partA2Prime G x).ncard = 2 * (adjClasses G x (partA2Prime G x)).card ∧
    (partA2DoublePrime G x).ncard = 2 * (adjClasses G x (partA2DoublePrime G x)).card := by
  have hsub2' := (partA2Prime_subset_partA2 G x).trans (partA2_subset_neighborSet G x)
  have hsub2'' := (partA2DoublePrime_subset_partA2 G x).trans (partA2_subset_neighborSet G x)
  have hA1 := (ncard_eq_const_mul_adjClasses 1 (partA1_subset_neighborSet G x)
    (fun _ ↦ adjLineClass_subset_partA1) fun _ hu ↦ (mem_partA1_iff.mp hu).2).trans (one_mul _)
  have hA2' := ncard_eq_const_mul_adjClasses 2 hsub2' (fun _ ↦ adjLineClass_subset_partA2Prime hG)
    fun _ hu ↦ (mem_partA2Prime_iff.mp hu).2.1
  have hA2'' := ncard_eq_const_mul_adjClasses 2 hsub2''
    (fun _ ↦ adjLineClass_subset_partA2DoublePrime hG)
    fun _ hu ↦ (mem_partA2DoublePrime_iff.mp hu).2.1
  have hd12_3 : Disjoint (partA1 G x ∪ partA2 G x) (partA3 G x) :=
    (partA1_disjoint_partA3 G x).union_left (partA2_disjoint_partA3 G x)
  have hLcard := adjLines_ncard_eq_adjClasses G x
  rw [← partA1_union_partA2_union_partA3 G x,
    adjClasses_union_card (A := partA1 G x ∪ partA2 G x) (fun _ h ↦ h.elim
        (fun h₁ ↦ (adjLineClass_subset_partA1 h₁).trans Set.subset_union_left)
        (fun h₂ ↦ (adjLineClass_subset_partA2 h₂).trans Set.subset_union_right))
      (partA3_subset_neighborSet G x) hd12_3,
    adjClasses_union_card (fun _ ↦ adjLineClass_subset_partA1)
      (partA2_subset_neighborSet G x) (partA1_disjoint_partA2 G x),
    ← partA2Prime_union_partA2DoublePrime,
    adjClasses_union_card (fun _ ↦ adjLineClass_subset_partA2Prime hG) hsub2''
      (partA2Prime_disjoint_partA2DoublePrime G x)] at hLcard
  refine ⟨by rw [hLcard]; omega, ?_, hA2', hA2''⟩
  rw [← neighborSet_ncard_eq_degree, ← partA1_union_partA2_union_partA3 G x,
    Set.ncard_union_eq hd12_3, Set.ncard_union_eq (partA1_disjoint_partA2 G x),
    ← partA2Prime_union_partA2DoublePrime,
    Set.ncard_union_eq (partA2Prime_disjoint_partA2DoublePrime G x), hA1, hA2', hA2'']; omega

private lemma base_families_subset_and_ncard [Finite V] {G : SimpleGraph V} (hG : G.diam = 2)
    {x : V} (hdisj : Disjoint (adjLines G x) (nonAdjLines G x)) :
    (adjLines G x ∪ nonAdjLines G x ∪ familyA3 G x ∪ familyA2Prime G x) ⊆ lineSet G ∧
    (adjLines G x ∪ nonAdjLines G x ∪ familyA3 G x ∪ familyA2Prime G x).ncard =
      (adjLines G x).ncard + secondDegree G x + (familyA3 G x).ncard +
        (familyA2Prime G x).ncard ∧
    (partA3 G x).ncard ≤ (familyA3 G x).ncard ∧
    (partA2Prime G x).ncard ≤ (familyA2Prime G x).ncard := by
  let _ := Fintype.ofFinite V
  obtain ⟨_, h3_disj, h3_le⟩ := claim_ten_familyA3 hG x
  obtain ⟨_, h2p_disj, h2p_le⟩ := claim_eleven_familyA2Prime hG x
  refine ⟨Set.union_subset (Set.union_subset (Set.union_subset (adjLines_subset_lineSet G x)
      (nonAdjLines_subset_lineSet G x)) (familyA3_subset_lineSet G x))
      (familyA2Prime_subset_lineSet G x), ?_, h3_le, h2p_le⟩
  rw [Set.ncard_union_eq h2p_disj.symm, Set.ncard_union_eq h3_disj.symm,
    Set.ncard_union_eq hdisj, ncard_nonAdjLines_eq hG x]

private lemma partA2DoublePrime_nonempty [Fintype V] {G : SimpleGraph V}
    (hG : G.diam = 2) (hlines : (lineSet G).ncard < Fintype.card V) {x : V}
    (h2 : 2 ≤ secondDegree G x) (hdisj : Disjoint (adjLines G x) (nonAdjLines G x)) :
    (partA2DoublePrime G x).Nonempty := by
  classical
  obtain ⟨_, _, _, _⟩ := adjLines_ncard_decomp hG x
  obtain ⟨hU_sub, hU_nc, _, _⟩ := base_families_subset_and_ncard hG hdisj
  have hU := hU_nc ▸ Set.ncard_le_ncard hU_sub (Set.toFinite _)
  have hcard := card_eq_degree_add_secondDegree_add_one G x
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have : (adjClasses G x (partA2DoublePrime G x)).card = 0 := adjClasses_card_eq_zero_iff.mpr hemp
  exact (partA2_union_partA3_nonempty hG hlines h2 hdisj).ne_empty (by
    rw [← partA2Prime_union_partA2DoublePrime, hemp,
      adjClasses_card_eq_zero_iff.mp (by omega : (adjClasses G x (partA2Prime G x)).card = 0),
      adjClasses_card_eq_zero_iff.mp (by omega : (adjClasses G x (partA3 G x)).card = 0)]
    simp only [Set.empty_union])

-- ## Properties of \mathcal{A}_2'' and \mathcal{A}_2'''

private lemma graphLine_eq_of_classes {G : SimpleGraph V} (hG : G.diam = 2) {x u v u' v' : V}
    (hu : u ∈ G.neighborSet x) (hv : v ∈ G.neighborSet x) (huv : G.Adj u v)
    (hu' : u' ∈ adjLineClass G x u) (hv' : v' ∈ adjLineClass G x v) :
    graphLine G u' v' = graphLine G u v := by
  have hmod_u := (claim_eight_isIndepSet_and_isModule hG hu).2
  have hmod_v := (claim_eight_isIndepSet_and_isModule hG hv).2
  have hv_not_u : v ∉ adjLineClass G x u := fun h ↦
    (claim_eight_isIndepSet_and_isModule hG hu).1 (mem_adjLineClass_self hu) h (G.ne_of_adj huv) huv
  have hu'_not_v : u' ∉ adjLineClass G x v := fun h ↦ hv_not_u
    ((adjLineClass_eq_of_mem hu').symm.trans (adjLineClass_eq_of_mem h) ▸ mem_adjLineClass_self hv)
  have hu'v' : G.Adj u' v' := (hmod_v.adj_iff hu'_not_v (mem_adjLineClass_self hv) hv').mp
    ((hmod_u.adj_iff_left hv_not_u (mem_adjLineClass_self hu) hu').mp huv)
  ext z; by_cases hz : z ∈ adjLineClass G x u ∪ adjLineClass G x v
  · have hL2 := desline_adj_pair hG
      (mem_adjLineClass_iff.mp hu').1 (mem_adjLineClass_iff.mp hv').1 hu'v'
    rw [adjLineClass_eq_of_mem hu', adjLineClass_eq_of_mem hv'] at hL2
    exact ⟨fun _ ↦ desline_adj_pair hG hu hv huv hz, fun _ ↦ hL2 hz⟩
  · rw [graphLine_eq_of_adj hG huv, graphLine_eq_of_adj hG hu'v']
    have hne : ∀ a ∈ adjLineClass G x u ∪ adjLineClass G x v, z ≠ a := fun a ha h ↦ hz (h ▸ ha)
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
      mem_neighborSet, eq_false (hne u (.inl (mem_adjLineClass_self hu))),
      eq_false (hne v (.inr (mem_adjLineClass_self hv))), eq_false (hne u' (.inl hu')),
      eq_false (hne v' (.inr hv')), false_or]
    have h1 := hmod_u.adj_iff (fun h ↦ hz (.inl h)) (mem_adjLineClass_self hu) hu'
    have h2 := hmod_v.adj_iff (fun h ↦ hz (.inr h)) (mem_adjLineClass_self hv) hv'
    simp only [G.adj_comm z] at h1 h2; rw [h1, h2]

private lemma familyA2DoublePrime_inter_neighborSet {G : SimpleGraph V} (hG : G.diam = 2)
    {x u v : V} (hu : u ∈ partA2DoublePrime G x) (hv : v ∈ partA2DoublePrime G x)
    (huv_not : u ∉ adjLineClass G x v) :
    graphLine G u v ∩ G.neighborSet x = adjLineClass G x u ∪ adjLineClass G x v := by
  have huv := adj_of_partA2DoublePrime_symm hu (mem_partA2DoublePrime_iff.mp hv).1 huv_not
  ext z; simp only [Set.mem_inter_iff, Set.mem_union, mem_neighborSet]
  refine ⟨fun ⟨hzL, hxz⟩ ↦ by_contra fun hz_not ↦ not_mem_graphLine_of_adj_common hG huv
      (adj_of_partA2DoublePrime hu hxz fun h ↦ hz_not (.inl h))
      (adj_of_partA2DoublePrime hv hxz fun h ↦ hz_not (.inr h)) hzL,
    fun hz ↦ ⟨desline_adj_pair hG (mem_partA2DoublePrime_iff.mp hu).1
      (mem_partA2DoublePrime_iff.mp hv).1 huv hz,
      hz.elim (fun h ↦ (mem_adjLineClass_iff.mp h).1) (fun h ↦ (mem_adjLineClass_iff.mp h).1)⟩⟩

private lemma x_not_mem_familyA2DoublePrime {G : SimpleGraph V} (hG : G.diam = 2)
    {x : V} {L : Set V} (hL : L ∈ familyA2DoublePrime G x) : x ∉ L := by
  obtain ⟨u, hu, v, hv, huv_not, rfl⟩ := mem_familyA2DoublePrime_aux.mp hL
  exact not_mem_graphLine_of_adj_common hG
    (adj_of_partA2DoublePrime_symm hu (mem_partA2DoublePrime_iff.mp hv).1 huv_not)
    (mem_partA2DoublePrime_iff.mp hu).1.symm (mem_partA2DoublePrime_iff.mp hv).1.symm

private lemma familyA2DoublePrime_disjoint {G : SimpleGraph V} (hG : G.diam = 2) (x : V) :
    Disjoint (familyA2DoublePrime G x)
      (adjLines G x ∪ nonAdjLines G x ∪ familyA3 G x ∪ familyA2Prime G x) := by
  rw [Set.disjoint_left]; intro L hL1 hL2; rcases hL2 with ((h12 | h3) | h2p)
  · exact x_not_mem_familyA2DoublePrime hG hL1 (mem_of_mem_adjLines_union_nonAdjLines hG h12)
  all_goals
    obtain ⟨u, hu, v, hv, huv_not, hLuv⟩ := mem_familyA2DoublePrime_aux.mp hL1
    have hz2dp : ∀ {z}, z ∈ graphLine G u v → z ∈ G.neighborSet x →
        z ∈ partA2DoublePrime G x := fun hz hzx ↦
      ((familyA2DoublePrime_inter_neighborSet hG hu hv huv_not).subset ⟨hz, hzx⟩).elim
        (adjLineClass_subset_partA2DoublePrime hG hu ·)
        (adjLineClass_subset_partA2DoublePrime hG hv ·)
  · obtain ⟨w, hw, w₁, hw₁, w₂, _, _, hLeq⟩ := mem_familyA3_iff.mp h3
    exact Set.disjoint_left.mp
      ((partA2_disjoint_partA3 G x).mono_left (partA2DoublePrime_subset_partA2 G x))
      (hz2dp (hLuv ▸ hLeq ▸ mem_graphLine_left ((ediam_eq_two_props hG).1 w₁ w₂)) hw₁.1)
      (adjLineClass_subset_partA3 (mem_partA3_iff.mpr hw) (mem_adjLineClass_iff.mpr hw₁))
  · obtain ⟨a₀, ha₀, _, _, _, _, s, hs, t, _, hLeq⟩ := mem_familyA2Prime_iff.mp h2p
    exact Set.disjoint_left.mp (partA2Prime_disjoint_partA2DoublePrime G x)
      (adjLineClass_subset_partA2Prime hG (mem_partA2Prime_iff.mpr ha₀)
        (mem_adjLineClass_iff.mpr hs))
      (hz2dp (hLuv ▸ hLeq ▸ mem_graphLine_left ((ediam_eq_two_props hG).1 s t)) hs.1)

private lemma familyA2DoublePrime_ncard_eq [Fintype V] {G : SimpleGraph V} (hG : G.diam = 2)
    (x : V) :
    (familyA2DoublePrime G x).ncard =
      Nat.choose (adjClasses G x (partA2DoublePrime G x)).card 2 := by
  classical
  let 𝒞 := adjClasses G x (partA2DoublePrime G x)
  let g : Set V → Finset (Set V) := fun L ↦ 𝒞.filter fun C ↦ C ⊆ L
  have hg_img : ∀ {u v : V}, u ∈ partA2DoublePrime G x → v ∈ partA2DoublePrime G x →
      u ∉ adjLineClass G x v → g (graphLine G u v) = {adjLineClass G x u, adjLineClass G x v} :=
    fun {u v} hu hv huv ↦ Finset.ext fun C ↦ by
      have hi := familyA2DoublePrime_inter_neighborSet hG hu hv huv
      simp only [g, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hC, hCL⟩ ↦ ?_, fun h ↦ h.elim
        (fun h ↦ h ▸ ⟨mem_adjClasses.mpr ⟨u, hu, rfl⟩, fun _ hw ↦ (hi.symm.subset (.inl hw)).1⟩)
        (fun h ↦ h ▸ ⟨mem_adjClasses.mpr ⟨v, hv, rfl⟩, fun _ hw ↦ (hi.symm.subset (.inr hw)).1⟩)⟩
      obtain ⟨w, hw, rfl⟩ := mem_adjClasses.mp hC; have hwx := (mem_partA2DoublePrime_iff.mp hw).1
      exact (hi.subset ⟨hCL (mem_adjLineClass_self hwx), hwx⟩).imp
        adjLineClass_eq_of_mem adjLineClass_eq_of_mem
  have hbij : Set.BijOn g (familyA2DoublePrime G x) (𝒞.powersetCard 2 : Set (Finset (Set V))) := by
    refine ⟨fun L hL ↦ ?_, fun L₁ hL₁ L₂ hL₂ heq ↦ ?_, fun S hS ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_familyA2DoublePrime_aux.mp hL
      rw [hg_img hu hv huv, Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset_iff.mpr ⟨mem_adjClasses.mpr ⟨u, hu, rfl⟩,
          Finset.singleton_subset_iff.mpr (mem_adjClasses.mpr ⟨v, hv, rfl⟩)⟩,
        Finset.card_pair fun h ↦
          huv (h ▸ mem_adjLineClass_self (mem_partA2DoublePrime_iff.mp hu).1)⟩
    · obtain ⟨u₁, hu₁, v₁, hv₁, huv₁, rfl⟩ := mem_familyA2DoublePrime_aux.mp hL₁
      obtain ⟨u₂, hu₂, v₂, hv₂, huv₂, rfl⟩ := mem_familyA2DoublePrime_aux.mp hL₂
      rw [hg_img hu₁ hv₁ huv₁, hg_img hu₂ hv₂ huv₂] at heq
      have hx : ∀ {z}, z ∈ partA2DoublePrime G x → G.Adj x z :=
        fun h ↦ (mem_partA2DoublePrime_iff.mp h).1
      have hadj₂ := adj_of_partA2DoublePrime_symm hu₂ (hx hv₂) huv₂
      have hm : ∀ C ∈ ({adjLineClass G x u₁, adjLineClass G x v₁} : Finset _),
          C = adjLineClass G x u₂ ∨ C = adjLineClass G x v₂ := fun C hC ↦ by simpa [heq] using hC
      rcases hm (adjLineClass G x u₁) (by simp) with h1 | h1 <;>
      rcases hm (adjLineClass G x v₁) (by simp) with h2 | h2 <;> first
      | exact absurd (h1.trans h2.symm) fun h ↦ huv₁ (h ▸ mem_adjLineClass_self (hx hu₁))
      | exact graphLine_eq_of_classes hG (hx hu₂) (hx hv₂) hadj₂
          (h1 ▸ mem_adjLineClass_self (hx hu₁)) (h2 ▸ mem_adjLineClass_self (hx hv₁))
      | (rw [graphLine_comm G u₁ v₁]; exact graphLine_eq_of_classes hG (hx hu₂) (hx hv₂) hadj₂
          (h2 ▸ mem_adjLineClass_self (hx hv₁)) (h1 ▸ mem_adjLineClass_self (hx hu₁)))
    · rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      obtain ⟨C, D, hCD, rfl⟩ := Finset.card_eq_two.mp hS.2
      obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp (hS.1 (Finset.mem_insert_self C {D}))
      obtain ⟨v, hv, rfl⟩ := mem_adjClasses.mp
        (hS.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self D)))
      exact ⟨graphLine G u v, ⟨u, hu, v, hv, fun h ↦ hCD (adjLineClass_eq_of_mem h), rfl⟩,
        hg_img hu hv fun h ↦ hCD (adjLineClass_eq_of_mem h)⟩
  rw [hbij.ncard_eq, Set.ncard_coe_finset, Finset.card_powersetCard]

private lemma familyA2TriplePrime_inter_partA2DoublePrime {G : SimpleGraph V} (hG : G.diam = 2)
    {x w u : V} (hw : w ∈ G.neighborSet x \ partA2DoublePrime G x)
    (hu : u ∈ partA2DoublePrime G x) :
    graphLine G u w ∩ partA2DoublePrime G x = adjLineClass G x u := by
  have huw := adj_of_partA2DoublePrime hu hw.1 fun h ↦
    hw.2 (adjLineClass_subset_partA2DoublePrime hG hu h)
  ext z; refine ⟨fun ⟨hzL, hz2''⟩ ↦ by_contra fun hzn ↦ not_mem_graphLine_of_adj_common hG huw
      (adj_of_partA2DoublePrime hu (mem_partA2DoublePrime_iff.mp hz2'').1 hzn)
      (adj_of_partA2DoublePrime hz2'' hw.1 fun h ↦
        hw.2 (adjLineClass_subset_partA2DoublePrime hG hz2'' h)).symm hzL,
    fun hzu ↦ ⟨desline_adj_pair hG (mem_partA2DoublePrime_iff.mp hu).1 hw.1 huw (.inl hzu),
      adjLineClass_subset_partA2DoublePrime hG hu hzu⟩⟩

private lemma x_not_mem_familyA2TriplePrime {G : SimpleGraph V} (hG : G.diam = 2)
    {x : V} {L : Set V} (hL : L ∈ familyA2TriplePrime G x) : x ∉ L := by
  obtain ⟨w, hw, u, hu, rfl⟩ := mem_familyA2TriplePrime_aux.mp hL
  exact not_mem_graphLine_of_adj_common hG (adj_of_partA2DoublePrime hu hw.1 fun h ↦
    hw.2 (adjLineClass_subset_partA2DoublePrime hG hu h)) (mem_partA2DoublePrime_iff.mp hu).1.symm
    (G.adj_symm hw.1)

private lemma familyA2TriplePrime_disjoint {G : SimpleGraph V} (hG : G.diam = 2) (x : V) :
    Disjoint (familyA2TriplePrime G x) (adjLines G x ∪ nonAdjLines G x ∪
      familyA3 G x ∪ familyA2Prime G x ∪ familyA2DoublePrime G x) := by
  rw [Set.disjoint_left]; intro L hL1 hL2
  obtain ⟨w, hw, u, hu, rfl⟩ := mem_familyA2TriplePrime_aux.mp hL1
  have huw := adj_of_partA2DoublePrime hu hw.1 fun h ↦
    hw.2 (adjLineClass_subset_partA2DoublePrime hG hu h)
  rcases hL2 with (((h12 | h3) | h2p) | h2dp)
  · exact x_not_mem_familyA2TriplePrime hG ⟨w, hw, u, hu, rfl⟩
      (mem_of_mem_adjLines_union_nonAdjLines hG h12)
  · obtain ⟨s, hs, s₁, hs₁, s₂, hs₂, hsne, hLs⟩ := mem_familyA3_iff.mp h3
    have hs₁_in : s₁ ∈ adjLineClass G x s := mem_adjLineClass_iff.mpr hs₁
    have hinter := indepSet_inter_graphLine_eq hG (claim_eight_isIndepSet_and_isModule hG hs.1).1
      hs₁_in (mem_adjLineClass_iff.mpr hs₂) hsne
    rw [← hLs, Set.inter_comm] at hinter
    rcases desline_sharp_adj hG hs.1 huw with hsub | hdisj
    · have := ((Set.inter_eq_left.mpr hsub).symm.trans hinter) ▸ (Set.ncard_pair hsne).le
      have := hs.2; omega
    · exact Set.disjoint_left.mp hdisj hs₁_in
        (hLs ▸ mem_graphLine_left ((ediam_eq_two_props hG).1 s₁ s₂))
  · obtain ⟨a₀, ha₀, b₀, hb₀, hne_ab, hnab, s, hs, t, ht, hLp⟩ := mem_familyA2Prime_iff.mp h2p
    have hs_in : s ∈ adjLineClass G x a₀ := mem_adjLineClass_iff.mpr hs
    have ht_in : t ∈ adjLineClass G x b₀ := mem_adjLineClass_iff.mpr ht
    have hdisj_ab := adjLineClass_disjoint_of_notMem hb₀
      fun h ↦ hne_ab (mem_adjLineClass_iff.mp h).2
    have hnst : ¬ G.Adj s t := fun hst ↦ hnab <|
      ((claim_eight_isIndepSet_and_isModule hG ha₀.1).2.adj_iff_left
        (fun h ↦ hne_ab (mem_adjLineClass_iff.mp h).2) (mem_adjLineClass_self ha₀.1) hs_in).mpr
        (((claim_eight_isIndepSet_and_isModule hG hb₀).2.adj_iff
          (Set.disjoint_left.mp hdisj_ab hs_in ·) (mem_adjLineClass_self hb₀) ht_in).mpr hst)
    have hpair := desline_not_adj_pair hG hs.1 ht.1
      (fun h ↦ Set.disjoint_left.mp hdisj_ab hs_in (h ▸ ht_in)) hnst
    rw [adjLineClass_eq_of_mem hs_in, adjLineClass_eq_of_mem ht_in, ← hLp] at hpair
    rcases desline_sharp_adj hG ha₀.1 huw with hsub | hdisj
    · have hle := Set.ncard_le_ncard (show adjLineClass G x a₀ ⊆ {s} from fun z hz ↦
        (hpair.subset ⟨.inl hz, hsub hz⟩).elim id fun h ↦ absurd ht_in
          (h ▸ Set.disjoint_left.mp hdisj_ab hz)) (Set.toFinite _)
      rw [ha₀.2.1, Set.ncard_singleton] at hle; omega
    · exact Set.disjoint_left.mp hdisj hs_in
        (hLp ▸ mem_graphLine_left ((ediam_eq_two_props hG).1 s t))
  · obtain ⟨u', hu', v', hv', huv_not, hL2dp⟩ := mem_familyA2DoublePrime_aux.mp h2dp
    rcases (familyA2DoublePrime_inter_neighborSet hG hu' hv' huv_not).subset
        ⟨hL2dp ▸ mem_graphLine_right huw.reachable, hw.1⟩ with h | h
    exacts [hw.2 (adjLineClass_subset_partA2DoublePrime hG hu' h),
      hw.2 (adjLineClass_subset_partA2DoublePrime hG hv' h)]

private lemma familyA2TriplePrime_ncard_ge [Fintype V] {G : SimpleGraph V} (hG : G.diam = 2)
    {x : V} (hw_ne : (G.neighborSet x \ partA2DoublePrime G x).Nonempty) :
    (adjClasses G x (partA2DoublePrime G x)).card ≤ (familyA2TriplePrime G x).ncard := by
  classical
  obtain ⟨w₀, hw₀⟩ := hw_ne; rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard (fun C hC ↦ ?_) (Set.toFinite _)).trans
    (Set.ncard_image_le (f := fun L ↦ L ∩ partA2DoublePrime G x) (Set.toFinite _))
  obtain ⟨u, hu, rfl⟩ := mem_adjClasses.mp hC
  exact ⟨graphLine G u w₀, ⟨w₀, hw₀, u, hu, rfl⟩,
    familyA2TriplePrime_inter_partA2DoublePrime hG hw₀ hu⟩

private lemma graphLine_eq_univ_of_pair {G : SimpleGraph V} (hG : G.diam = 2) {x u v : V}
    (hu : u ∈ partA2DoublePrime G x) (hv : v ∈ partA2DoublePrime G x)
    (huv : u ≠ v) (hv_cl : v ∈ adjLineClass G x u) (hcl : adjLineClass G x u = {u, v})
    (huv_nadj : ¬ G.Adj u v) (h_adj_b : ∀ b ∈ secondNeighbors G x, G.Adj u b ∧ G.Adj v b) :
    graphLine G u v = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ (graphLine_eq_of_not_adj hG huv huv_nadj).symm.subset ?_
  by_cases hyx : y = x
  · exact .inr ⟨hyx ▸ (mem_partA2DoublePrime_iff.mp hu).1.symm,
      hyx ▸ (mem_partA2DoublePrime_iff.mp hv).1.symm⟩
  by_cases hyu : y = u; · exact .inl (.inl hyu)
  by_cases hyv : y = v; · exact .inl (.inr hyv)
  by_cases hy_adj : G.Adj x y
  · exact .inr ⟨adj_of_partA2DoublePrime hu hy_adj (by rw [hcl]; simp [hyu, hyv]),
      adj_of_partA2DoublePrime hv hy_adj
        (by rw [adjLineClass_eq_of_mem hv_cl, hcl]; simp [hyu, hyv])⟩
  · exact .inr (h_adj_b y (mem_secondNeighbors_iff.mpr ⟨hyx, hy_adj⟩))

private lemma univ_not_mem_nonAdjLines {G : SimpleGraph V} (hG : G.diam = 2)
    {x : V} (h2 : 2 ≤ secondDegree G x) : Set.univ ∉ nonAdjLines G x := fun hm ↦ by
  obtain ⟨b, hb, heq⟩ := mem_nonAdjLines_iff.mp hm
  have h1 := secondNeighbors_inter_graphLine_eq hG hb; rw [← heq, Set.univ_inter] at h1
  have hnc : (secondNeighbors G x).ncard = 1 := by rw [h1, Set.ncard_singleton]
  rw [← secondDegree_def] at hnc; omega

private lemma graphLine_sdiff_not_mem_adj_nonAdj {G : SimpleGraph V} (hG : G.diam = 2)
    {x w b : V} (hw : w ∈ G.neighborSet x) (hb : b ∈ secondNeighbors G x)
    (hnwb : ¬ G.Adj w b) : graphLine G w b ∉ adjLines G x ∪ nonAdjLines G x := fun hm ↦
  not_mem_graphLine_of_not_adj_not_common hG
    (fun h ↦ (mem_secondNeighbors_iff.mp hb).2 (by subst h; exact hw))
    hnwb (G.ne_of_adj hw) (mem_secondNeighbors_iff.mp hb).1.symm
    (fun ⟨_, h⟩ ↦ (mem_secondNeighbors_iff.mp hb).2 h.symm)
    (mem_of_mem_adjLines_union_nonAdjLines hG hm)

-- ## Claim 12

/-- **Claim 12**: If `d_2(x) ≥ 2`, `|L(G)| < |V|`, and `\mathcal{L}_1^x ∩ \mathcal{L}_2^x = ∅`,
then `N(x) = A_2''`. -/
theorem claim_twelve_neighborSet_eq_partA2DoublePrime {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.diam = 2) (hlines : (lineSet G).ncard < Fintype.card V)
    {x : V} (h2 : 2 ≤ secondDegree G x) (hdisj : Disjoint (adjLines G x) (nonAdjLines G x)) :
    G.neighborSet x = partA2DoublePrime G x := by
  classical
  by_contra hne
  have hdiff_ne : (G.neighborSet x \ partA2DoublePrime G x).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun he ↦ hne (Set.Subset.antisymm (Set.sdiff_eq_empty.mp he)
      ((partA2DoublePrime_subset_partA2 G x).trans (partA2_subset_neighborSet G x)))
  obtain ⟨_, _, _, h2''⟩ := adjLines_ncard_decomp hG x
  obtain ⟨hU₀_sub, hU₀_nc, _, _⟩ := base_families_subset_and_ncard hG hdisj
  have h2dp_disj := familyA2DoublePrime_disjoint hG x
  have h2tp_disj := familyA2TriplePrime_disjoint hG x
  have hU_le := Set.ncard_le_ncard (Set.union_subset (Set.union_subset hU₀_sub
    (familyA2DoublePrime_subset_lineSet G x)) (familyA2TriplePrime_subset_lineSet G x))
    (Set.toFinite _)
  rw [Set.ncard_union_eq h2tp_disj.symm, Set.ncard_union_eq h2dp_disj.symm, hU₀_nc,
    familyA2DoublePrime_ncard_eq hG x] at hU_le
  have h2tp_ge := familyA2TriplePrime_ncard_ge hG hdiff_ne
  have hcard := card_eq_degree_add_secondDegree_add_one G x
  obtain ⟨u, hu⟩ := partA2DoublePrime_nonempty hG hlines h2 hdisj; obtain ⟨w₀, hw₀⟩ := hdiff_ne
  have hC2''_pos : 1 ≤ (adjClasses G x (partA2DoublePrime G x)).card :=
    Finset.card_pos.mpr ⟨_, mem_adjClasses.mpr ⟨u, hu, rfl⟩⟩
  have hzero : (adjClasses G x (partA2Prime G x)).card = 0 ∧
      (adjClasses G x (partA3 G x)).card = 0 ∧
      Nat.choose (adjClasses G x (partA2DoublePrime G x)).card 2 = 0 := by omega
  have hC2''_one : (adjClasses G x (partA2DoublePrime G x)).card = 1 :=
    by_contra fun _ ↦ absurd hzero.2.2 (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hA3_card0 : (partA3 G x).ncard = 0 := by
    rw [adjClasses_card_eq_zero_iff.mp hzero.2.1, Set.ncard_empty]
  obtain ⟨v, huv, hv, hv_class, hclass_eq, huv_nadj⟩ := pair_of_partA2DoublePrime hG hu
  have hux := (mem_partA2DoublePrime_iff.mp hu).1
  have hheq_u : adjLineClass G x u = partA2DoublePrime G x :=
    Set.eq_of_subset_of_ncard_le (adjLineClass_subset_partA2DoublePrime hG hu)
      (by rw [(mem_partA2DoublePrime_iff.mp hu).2.1, h2'', hC2''_one]) (Set.toFinite _)
  have hL_full : lineSet G = adjLines G x ∪ nonAdjLines G x ∪ {graphLine G u w₀} :=
    (Set.eq_of_subset_of_ncard_le (Set.union_subset (Set.union_subset (adjLines_subset_lineSet G x)
        (nonAdjLines_subset_lineSet G x)) (Set.singleton_subset_iff.mpr
        (familyA2TriplePrime_subset_lineSet G x ⟨w₀, hw₀, u, hu, rfl⟩))) (by
      rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr fun hm ↦
          Set.disjoint_left.mp h2tp_disj ⟨w₀, hw₀, u, hu, rfl⟩ (.inl (.inl (.inl hm)))),
        Set.ncard_union_eq hdisj, Set.ncard_singleton, ncard_nonAdjLines_eq hG x]; omega)
      (Set.toFinite _)).symm
  have h_one : ∀ {z : V}, z ∈ partA2DoublePrime G x → ∀ b ∈ secondNeighbors G x, G.Adj z b := by
    intro z hz b hb; by_contra hnzb
    have hzx := (mem_partA2DoublePrime_iff.mp hz).1
    have hbz_ne : b ≠ z := fun h ↦ (mem_secondNeighbors_iff.mp hb).2 (h ▸ hzx)
    rcases (hL_full ▸ graphLine_mem_lineSet hbz_ne) with h12 | hL_eq
    · rw [graphLine_comm] at h12; exact graphLine_sdiff_not_mem_adj_nonAdj hG hzx hb hnzb h12
    · obtain ⟨z', hzz', hz'_A2'', _, _, hnzz'⟩ := pair_of_partA2DoublePrime hG hz
      exact not_mem_graphLine_of_not_adj_not_common hG hbz_ne (fun h ↦ hnzb h.symm)
        (fun h ↦ (mem_secondNeighbors_iff.mp hb).2 (h ▸ (mem_partA2DoublePrime_iff.mp hz'_A2'').1))
        hzz'.symm (fun ⟨_, h2⟩ ↦ hnzz' h2) (Set.mem_singleton_iff.mp hL_eq ▸
          ((familyA2TriplePrime_inter_partA2DoublePrime hG hw₀ hu).symm.subset
            (hheq_u.symm.subset hz'_A2'')).1)
  rcases (hL_full ▸ graphLine_eq_univ_of_pair hG hu hv huv hv_class hclass_eq huv_nadj
    (fun b hb ↦ ⟨h_one hu b hb, h_one hv b hb⟩) ▸ graphLine_mem_lineSet huv :
    Set.univ ∈ adjLines G x ∪ nonAdjLines G x ∪ {graphLine G u w₀}) with (h1 | h2') | hL_eq
  · obtain ⟨a, ha, hLa⟩ := mem_adjLines_iff.mp h1
    by_cases ha_u : a ∈ adjLineClass G x u
    · exact (mem_graphLine_neighbor_iff_not_adj hG hux hw₀.1).mp
        ((mem_adjLineClass_iff.mp ha_u).2 ▸ hLa ▸ Set.mem_univ w₀)
        (adj_of_partA2DoublePrime hu hw₀.1 fun h ↦
          hw₀.2 (adjLineClass_subset_partA2DoublePrime hG hu h))
    · exact (mem_graphLine_neighbor_iff_not_adj hG ha hux).mp (hLa ▸ Set.mem_univ u)
        (adj_of_partA2DoublePrime hu ha ha_u).symm
  · exact univ_not_mem_nonAdjLines hG h2 h2'
  · exact x_not_mem_familyA2TriplePrime hG ⟨w₀, hw₀, u, hu, rfl⟩
      (Set.mem_singleton_iff.mp hL_eq ▸ Set.mem_univ x)

-- ## Claim 13

private lemma adj_iff_of_lt {G : SimpleGraph V} {H : SimpleGraph (Fin 5)} {f : Fin 5 → V}
    (h : ∀ i j : Fin 5, i < j → (H.Adj i j ↔ G.Adj (f i) (f j))) (i j : Fin 5) :
    G.Adj (f i) (f j) ↔ H.Adj i j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  exacts [(h i j hij).symm, ⟨(absurd · G.irrefl), (absurd · H.irrefl)⟩,
    by rw [G.adj_comm, H.adj_comm]; exact (h j i hij).symm]

private lemma classify_five_iso {G : SimpleGraph V} {x u b v b' : V}
    (hcov : ∀ z : V, z = x ∨ z = u ∨ z = b ∨ z = v ∨ z = b')
    (hux : G.Adj x u) (hvx : G.Adj x v) (hbx : b ≠ x ∧ ¬ G.Adj x b)
    (hb'x : b' ≠ x ∧ ¬ G.Adj x b') (huv : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hub : G.Adj u b) (hub' : G.Adj u b') (hvb : G.Adj v b) (hvb' : G.Adj v b')
    (hbb'_ne : b ≠ b') : Nonempty (G ≃g k23Graph) ∨ Nonempty (G ≃g k122PrimeGraph) := by
  let g : Fin 5 → V := fun | 0 => x | 1 => u | 2 => b | 3 => v | 4 => b'
  have hlt : ∀ i j : Fin 5, i < j → g i ≠ g j := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first
    | exact absurd h (by decide) | exact G.ne_of_adj hux | exact hbx.1.symm
    | exact G.ne_of_adj hvx | exact hb'x.1.symm | exact G.ne_of_adj hub | exact huv
    | exact G.ne_of_adj hub' | exact (G.ne_of_adj hvb).symm
    | exact hbb'_ne | exact G.ne_of_adj hvb'
  let f : Fin 5 ≃ V := Equiv.ofBijective g ⟨fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [absurd hij (hlt i j h), rfl, absurd hij.symm (hlt j i h)], fun z ↦ by
      rcases hcov z with rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]⟩
  have hf : ∀ i, f i = g i := fun _ ↦ rfl
  let P : Fin 5 → Fin 5 → Prop := fun i j ↦
    (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 2 ∨ j = 4)) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 2 ∧ j = 4 ∧ G.Adj b b')
  have hadj : ∀ i j : Fin 5, i < j → (G.Adj (f i) (f j) ↔ P i j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [P, hf, g] <;> first
    | exact absurd hij (by decide)
    | exact ⟨fun _ ↦ by simp, fun _ ↦ hux⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ hvx⟩
    | exact ⟨fun _ ↦ by simp, fun _ ↦ hub⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ hub'⟩
    | exact ⟨fun _ ↦ by simp, fun _ ↦ hvb.symm⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ hvb'⟩
    | exact ⟨fun h ↦ absurd h hbx.2, fun h ↦ by simp at h⟩
    | exact ⟨fun h ↦ absurd h hb'x.2, fun h ↦ by simp at h⟩
    | exact ⟨fun h ↦ absurd h huv_nadj, fun h ↦ by simp at h⟩ | simp
  by_cases hbb' : G.Adj b b'
  · have hmap := adj_iff_of_lt (H := k122PrimeGraph) fun i j hij ↦
      (by revert hij; fin_cases i <;> fin_cases j <;> simp [P, hbb'] :
        k122PrimeGraph.Adj i j ↔ P i j).trans (hadj i j hij).symm
    exact .inr ⟨({ toEquiv := f, map_rel_iff' := @hmap } : k122PrimeGraph ≃g G).symm⟩
  · let e23 : Fin 5 ≃ Fin 2 ⊕ Fin 3 :=
      { toFun := fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1 | 3 => .inl 1 | 4 => .inr 2
        invFun := fun | .inl 0 => 1 | .inl 1 => 3 | .inr 0 => 0 | .inr 1 => 2 | .inr 2 => 4
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }
    have hmap : ∀ p q : Fin 2 ⊕ Fin 3,
        G.Adj ((e23.symm.trans f) p) ((e23.symm.trans f) q) ↔ k23Graph.Adj p q := fun p q ↦ by
      obtain ⟨i, rfl⟩ := e23.surjective p; obtain ⟨j, rfl⟩ := e23.surjective q
      simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, comap_adj] using
        adj_iff_of_lt (H := k23Graph.comap e23) (fun a c hac ↦
          (by revert hac; fin_cases a <;> fin_cases c <;>
            simp [P, comap_adj, e23, completeBipartiteGraph_adj, hbb'] :
            (k23Graph.comap e23).Adj a c ↔ P a c).trans (hadj a c hac).symm) i j
    exact .inl ⟨({ toEquiv := e23.symm.trans f, map_rel_iff' := @hmap } : k23Graph ≃g G).symm⟩

private lemma false_of_pair_subset_sdiff {α : Type*} [Finite α] {S T : Set α} {a b : α}
    (hle : (S \ T).ncard ≤ 1) (hne : a ≠ b) (ha : a ∈ S \ T) (hb : b ∈ S \ T) : False := by
  have := Set.ncard_le_ncard (Set.pair_subset ha hb) (Set.toFinite _)
  rw [Set.ncard_pair hne] at this; omega

/-- **Claim 13**: If `d_2(x) ≥ 2`, `|L(G)| < |V|`, and `\mathcal{L}_1^x ∩ \mathcal{L}_2^x = ∅`,
then `|A_2''| = 2` and `G` is isomorphic to `K_{2,3}` or `K_{1,2,2}'`. -/
theorem claim_thirteen_disjoint_classification {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.diam = 2) (hlines : (lineSet G).ncard < Fintype.card V)
    {x : V} (h2 : 2 ≤ secondDegree G x) (hdisj : Disjoint (adjLines G x) (nonAdjLines G x)) :
    (partA2DoublePrime G x).ncard = 2 ∧
    (Nonempty (G ≃g k23Graph) ∨ Nonempty (G ≃g k122PrimeGraph)) := by
  classical
  have hNx := claim_twelve_neighborSet_eq_partA2DoublePrime hG hlines h2 hdisj
  have hL_eq : (adjLines G x).ncard = (adjClasses G x (partA2DoublePrime G x)).card :=
    (adjLines_ncard_eq_adjClasses G x).trans (by rw [hNx])
  have h2'' := (adjLines_ncard_decomp hG x).2.2.2
  have hdeg_eq : G.degree x = 2 * (adjClasses G x (partA2DoublePrime G x)).card := by
    rw [← neighborSet_ncard_eq_degree, hNx, h2'']
  have hcard := card_eq_degree_add_secondDegree_add_one G x
  let U := adjLines G x ∪ nonAdjLines G x ∪ familyA2DoublePrime G x
  have hdiff_le1 : (lineSet G \ U).ncard ≤ 1 := by
    have hsum : (lineSet G \ U).ncard + U.ncard = (lineSet G).ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset (Set.union_subset
        (adjLines_subset_lineSet G x) (nonAdjLines_subset_lineSet G x))
        (familyA2DoublePrime_subset_lineSet G x)) (Set.toFinite _)
    have hUnc : U.ncard = (adjClasses G x (partA2DoublePrime G x)).card + secondDegree G x +
        Nat.choose (adjClasses G x (partA2DoublePrime G x)).card 2 := by
      rw [show U = adjLines G x ∪ nonAdjLines G x ∪ familyA2DoublePrime G x from rfl,
        Set.ncard_union_eq ((familyA2DoublePrime_disjoint hG x).mono_right
          (Set.subset_union_left.trans Set.subset_union_left)).symm,
        Set.ncard_union_eq hdisj, hL_eq, ncard_nonAdjLines_eq hG x,
        familyA2DoublePrime_ncard_eq hG x]
    set k := (adjClasses G x (partA2DoublePrime G x)).card
    have h2k : 2 * k ≤ k + Nat.choose k 2 + 1 := by
      rcases lt_or_ge k 3 with hk | hk
      · rcases k with _ | _ | _ | k <;> first | decide | omega
      · have hd := Nat.div_le_div_right (Nat.mul_le_mul_left k (by omega : 2 ≤ k - 1)) (c := 2)
        rw [Nat.mul_div_cancel _ (by decide)] at hd; rw [Nat.choose_two_right]; omega
    omega
  have h_adj_b : ∀ b ∈ secondNeighbors G x, ∀ u ∈ partA2DoublePrime G x, G.Adj u b := by
    intro b hb u hu; by_contra hnub
    have hux := (mem_partA2DoublePrime_iff.mp hu).1
    obtain ⟨v, huv, hv, hv_cl, _, huv_nadj⟩ := pair_of_partA2DoublePrime hG hu
    have hnvb : ¬ G.Adj v b := fun h ↦ hnub (((claim_eight_isIndepSet_and_isModule hG
      hux).2.adj_iff_left (fun m ↦ (mem_secondNeighbors_iff.mp hb).2 (mem_adjLineClass_iff.mp m).1)
      (mem_adjLineClass_self hux) hv_cl).mpr h)
    have hne_b : ∀ {w}, w ∈ partA2DoublePrime G x → w ≠ b :=
      fun hw h ↦ (mem_secondNeighbors_iff.mp hb).2 (h ▸ (mem_partA2DoublePrime_iff.mp hw).1)
    have h_diff_U : ∀ {w w' : V}, w ∈ partA2DoublePrime G x → w' ∈ adjLineClass G x w →
        ¬ G.Adj w b → w ≠ b → w' ∉ graphLine G w b → graphLine G w b ∈ lineSet G \ U :=
      fun hw hw' hnwb hwb hw'_not ↦ ⟨graphLine_mem_lineSet hwb, fun hm ↦ hm.elim
        (graphLine_sdiff_not_mem_adj_nonAdj hG (mem_partA2DoublePrime_iff.mp hw).1 hb hnwb)
        fun hm2dp ↦ by
          obtain ⟨u', hu', v', hv', huv_not', heq⟩ := mem_familyA2DoublePrime_aux.mp hm2dp
          have hi := familyA2DoublePrime_inter_neighborSet hG hu' hv' huv_not'
          have hm' := (hi.subset ⟨heq ▸ mem_graphLine_left ((ediam_eq_two_props hG).1 _ _),
            (mem_partA2DoublePrime_iff.mp hw).1⟩).imp adjLineClass_eq_of_mem adjLineClass_eq_of_mem
          exact hw'_not (heq ▸ (hi.symm.subset (hm'.imp (· ▸ hw') (· ▸ hw'))).1)⟩
    have hv_not := not_mem_graphLine_of_not_adj_not_common
      hG (hne_b hu) hnub huv.symm (hne_b hv) (huv_nadj ·.1)
    exact false_of_pair_subset_sdiff (a := graphLine G u b) (b := graphLine G v b) hdiff_le1
      (fun heq ↦ hv_not (heq ▸ mem_graphLine_left ((ediam_eq_two_props hG).1 v b)))
      (h_diff_U hu hv_cl hnub (hne_b hu) hv_not)
      (h_diff_U hv ((adjLineClass_eq_of_mem hv_cl).symm ▸ mem_adjLineClass_self hux) hnvb
        (hne_b hv) (not_mem_graphLine_of_not_adj_not_common
          hG (hne_b hv) hnvb huv (hne_b hu) (huv_nadj ·.1.symm)))
  obtain ⟨u, hu⟩ := partA2DoublePrime_nonempty hG hlines h2 hdisj
  obtain ⟨v, huv, hv, hv_cl, hclass_eq, huv_nadj⟩ := pair_of_partA2DoublePrime hG hu
  have hux := (mem_partA2DoublePrime_iff.mp hu).1
  have huniv := graphLine_eq_univ_of_pair hG hu hv huv hv_cl hclass_eq huv_nadj
    fun b hb ↦ ⟨h_adj_b b hb u hu, h_adj_b b hb v hv⟩
  obtain ⟨b₁, b₂, hb₁, hb₂, hb12⟩ := (Set.one_lt_ncard_iff (secondNeighbors G x).toFinite).mp
    (by rw [← secondDegree_def]; omega)
  have hLb_diff : graphLine G b₁ b₂ ∈ lineSet G \ U := ⟨graphLine_mem_lineSet hb12, fun hm ↦ hm.elim
    (fun h12' ↦ not_mem_graphLine_of_secondNeighbors hG hb₁ hb₂ hb12
      (mem_of_mem_adjLines_union_nonAdjLines hG h12'))
    fun h2dp' ↦ by
      obtain ⟨u', hu', v', hv', huv_not', heq⟩ := mem_familyA2DoublePrime_aux.mp h2dp'
      exact not_mem_graphLine_of_adj_common hG (adj_of_partA2DoublePrime_symm hu'
        (mem_partA2DoublePrime_iff.mp hv').1 huv_not') (h_adj_b b₁ hb₁ u' hu')
        (h_adj_b b₁ hb₁ v' hv') (heq ▸ mem_graphLine_left ((ediam_eq_two_props hG).1 b₁ b₂))⟩
  have huniv_in_adj : Set.univ ∈ adjLines G x := by_contra fun hnot ↦
    false_of_pair_subset_sdiff hdiff_le1 (show Set.univ ≠ graphLine G b₁ b₂ from fun heq ↦
        not_mem_graphLine_of_secondNeighbors hG hb₁ hb₂ hb12 (heq ▸ Set.mem_univ x))
      ⟨huniv ▸ graphLine_mem_lineSet huv, fun hm ↦ hm.elim
        (fun hm ↦ hm.elim hnot (univ_not_mem_nonAdjLines hG h2))
        (fun h2dp ↦ x_not_mem_familyA2DoublePrime hG h2dp (Set.mem_univ x))⟩ hLb_diff
  obtain ⟨w, hw, hLw⟩ := mem_adjLines_iff.mp huniv_in_adj
  have hA2''_ncard : (partA2DoublePrime G x).ncard = 2 := by
    rw [← hNx, Set.Subset.antisymm (fun w' hw' ↦ by_contra fun hnot ↦
        (mem_graphLine_neighbor_iff_not_adj hG hw hw').mp (hLw ▸ Set.mem_univ w')
          (adj_of_partA2DoublePrime (hNx ▸ hw) hw' hnot))
      (adjLineClass_subset_neighborSet G x w)]
    exact (mem_partA2DoublePrime_iff.mp (hNx ▸ hw)).2.1
  have hk_one : (adjClasses G x (partA2DoublePrime G x)).card = 1 := by omega
  refine ⟨hA2''_ncard, ?_⟩
  have hNx_eq : G.neighborSet x = {u, v} := by
    rw [hNx, ← Set.eq_of_subset_of_ncard_le (adjLineClass_subset_partA2DoublePrime hG hu)
      (by rw [hA2''_ncard, (mem_partA2DoublePrime_iff.mp hu).2.1]) (Set.toFinite _), hclass_eq]
  have hdiff12_le1 : (lineSet G \ (adjLines G x ∪ nonAdjLines G x)).ncard ≤ 1 := by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset
      (adjLines_subset_lineSet G x) (nonAdjLines_subset_lineSet G x)) (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj, hL_eq, hk_one, ncard_nonAdjLines_eq hG x] at hsum; omega
  have h_bb'_eq : ∀ {a₁ a₂ c₁ c₂ : V}, a₁ ∈ secondNeighbors G x → a₂ ∈ secondNeighbors G x →
      a₁ ≠ a₂ → c₁ ∈ secondNeighbors G x → c₂ ∈ secondNeighbors G x → c₁ ≠ c₂ →
      graphLine G a₁ a₂ = graphLine G c₁ c₂ := fun ha₁ ha₂ ha12 hc₁ hc₂ hc12 ↦ by_contra fun hneL ↦
    false_of_pair_subset_sdiff hdiff12_le1 hneL
      ⟨graphLine_mem_lineSet ha12, fun hm ↦ not_mem_graphLine_of_secondNeighbors hG ha₁ ha₂ ha12
        (mem_of_mem_adjLines_union_nonAdjLines hG hm)⟩
      ⟨graphLine_mem_lineSet hc12, fun hm ↦ not_mem_graphLine_of_secondNeighbors hG hc₁ hc₂ hc12
        (mem_of_mem_adjLines_union_nonAdjLines hG hm)⟩
  have hd2_le2 : (secondNeighbors G x).ncard ≤ 2 := by
    by_contra hgt2
    obtain ⟨b₃, hb₃, hb3_not⟩ := Set.not_subset.mp fun hsub ↦
      hgt2 ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_pair hb12).le)
    have hb13 : b₁ ≠ b₃ := fun h ↦ hb3_not (.inl h.symm)
    have hb23 : b₂ ≠ b₃ := fun h ↦ hb3_not (.inr h.symm)
    have huL : ∀ {p q : V}, p ∈ secondNeighbors G x → q ∈ secondNeighbors G x → p ≠ q →
        (u ∈ graphLine G b₁ b₂ ↔ ¬ G.Adj p q) := fun {p q} hp hq hpq ↦ by
      have hL := h_bb'_eq hp hq hpq hb₁ hb₂ hb12
      exact ⟨fun hm h ↦ not_mem_graphLine_of_adj_common hG h
          (h_adj_b p hp u hu).symm (h_adj_b q hq u hu).symm (hL ▸ hm),
        fun h ↦ hL ▸ (graphLine_eq_of_not_adj hG hpq h).symm.subset
          (.inr ⟨(h_adj_b p hp u hu).symm, (h_adj_b q hq u hu).symm⟩)⟩
    have hm3 : b₃ ∈ graphLine G b₁ b₂ := h_bb'_eq hb₁ hb₃ hb13 hb₁ hb₂ hb12 ▸
      mem_graphLine_right ((ediam_eq_two_props hG).1 b₁ b₃)
    by_cases huL_mem : u ∈ graphLine G b₁ b₂
    · rcases (graphLine_eq_of_not_adj hG hb12 ((huL hb₁ hb₂ hb12).mp huL_mem)).subset hm3
        with (rfl | rfl) | ⟨h, _⟩
      exacts [hb13 rfl, hb23 rfl, (huL hb₁ hb₃ hb13).mp huL_mem h]
    · rcases (graphLine_eq_of_adj hG
          (not_not.mp ((huL hb₁ hb₂ hb12).not.mp huL_mem))).subset hm3
        with ((rfl | rfl) | ⟨_, h⟩) | ⟨_, h⟩
      exacts [hb13 rfl, hb23 rfl, h (not_not.mp ((huL hb₂ hb₃ hb23).not.mp huL_mem)),
        h (not_not.mp ((huL hb₁ hb₃ hb13).not.mp huL_mem))]
  have hN2_eq : secondNeighbors G x = {b₁, b₂} := (Set.eq_of_subset_of_ncard_le
    (Set.pair_subset hb₁ hb₂) ((Set.ncard_pair hb12).symm ▸ hd2_le2) (Set.toFinite _)).symm
  have hbx := mem_secondNeighbors_iff.mp hb₁; have hb'x := mem_secondNeighbors_iff.mp hb₂
  refine classify_five_iso (fun z ↦ by
    by_cases hzx : z = x; · exact .inl hzx
    by_cases hxa : G.Adj x z
    · rcases (hNx_eq ▸ hxa : z ∈ ({u, v} : Set V)) with rfl | rfl <;> simp
    · rcases (hN2_eq ▸ mem_secondNeighbors_iff.mpr ⟨hzx, hxa⟩ : z ∈ ({b₁, b₂} : Set V))
        with rfl | rfl <;> simp) hux (mem_partA2DoublePrime_iff.mp hv).1 hbx hb'x huv huv_nadj
    (h_adj_b b₁ hb₁ u hu) (h_adj_b b₂ hb₂ u hu) (h_adj_b b₁ hb₁ v hv) (h_adj_b b₂ hb₂ v hv) hb12

-- ## Literal Claim 9 and disjointLines_case

private lemma k23Graph_adj_of_ncard_two {a v w : Fin 2 ⊕ Fin 3}
    (hnc : (k23Graph.neighborSet a).ncard = 2)
    (hv : k23Graph.Adj a v) (hw : ¬ k23Graph.Adj a w) : k23Graph.Adj v w := by
  rcases a with i | i
  · have hle := Set.ncard_le_ncard (show ({.inr 0, .inr 1, .inr 2} : Set _) ⊆
        k23Graph.neighborSet (.inl i) by rintro z (rfl | rfl | rfl) <;>
      simp [completeBipartiteGraph_adj]) (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp), hnc] at hle; omega
  · rcases v with j | j <;> rcases w with k | k <;> simp_all [completeBipartiteGraph_adj]

private lemma k122PrimeGraph_adj_of_ncard_two {a v w : Fin 5}
    (hnc : (k122PrimeGraph.neighborSet a).ncard = 2)
    (hv : k122PrimeGraph.Adj a v) (hw : ¬ k122PrimeGraph.Adj a w) : k122PrimeGraph.Adj v w := by
  have hcard : (k122PrimeGraph.neighborFinset a).card = 2 := by
    rw [← Set.ncard_coe_finset, k122PrimeGraph.coe_neighborFinset, hnc]
  have ha0 : a = 0 := by fin_cases a <;> first | rfl | exact absurd hcard (by dsimp; decide)
  subst a; fin_cases v <;> fin_cases w <;> revert hv hw <;> decide

private lemma iso_ncard_neighborSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : V) : (H.neighborSet (e x)).ncard = (G.neighborSet x).ncard := by
  rw [← Set.ncard_image_of_injective (G.neighborSet x) e.injective]
  exact congrArg Set.ncard (Set.ext fun y ↦ ⟨fun hy ↦
    ⟨e.symm y, e.map_adj_iff.mp (by simpa using hy), e.apply_symm_apply y⟩,
    by rintro ⟨z, hz, rfl⟩; exact e.map_adj_iff.mpr hz⟩)

/-- **Claim 9**: Deduced non-circularly from Claims 12–13 in the
disjoint-lines case (`d_2(x) ≥ 2`, `|L(G)| < |V|`, `\mathcal{L}_1^x ∩ \mathcal{L}_2^x = ∅`). -/
theorem claim_nine_desline {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.diam = 2) (hlines : (lineSet G).ncard < Fintype.card V)
    {x : V} (h2 : 2 ≤ secondDegree G x) (hdisj : Disjoint (adjLines G x) (nonAdjLines G x))
    {v w u : V} (hu : u ∈ G.neighborSet x \ {v, w}) :
    (adjLineClass G x u ⊆ graphLine G v w ∨ Disjoint (adjLineClass G x u) (graphLine G v w)) ∧
    (v ∈ G.neighborSet x → w ∈ G.neighborSet x → v ≠ w →
      (G.Adj v w → adjLineClass G x v ∪ adjLineClass G x w ⊆ graphLine G v w) ∧
      (¬ G.Adj v w → (adjLineClass G x v ∪ adjLineClass G x w) ∩ graphLine G v w = {v, w})) := by
  classical
  have hNx := claim_twelve_neighborSet_eq_partA2DoublePrime hG hlines h2 hdisj
  obtain ⟨h2'', hcls⟩ := claim_thirteen_disjoint_classification hG hlines h2 hdisj
  have hNx_nc : (G.neighborSet x).ncard = 2 := by rw [hNx, h2'']
  have h_adj_cross : ∀ {a b : V}, a ∈ G.neighborSet x → b ∉ G.neighborSet x → G.Adj a b :=
    fun ha hb ↦ hcls.elim
      (fun ⟨e⟩ ↦ e.map_adj_iff.mp (k23Graph_adj_of_ncard_two ((iso_ncard_neighborSet e x).trans
        hNx_nc) (e.map_adj_iff.mpr ha) fun h ↦ hb (e.map_adj_iff.mp h)))
      (fun ⟨e⟩ ↦ e.map_adj_iff.mp (k122PrimeGraph_adj_of_ncard_two
        ((iso_ncard_neighborSet e x).trans hNx_nc)
        (e.map_adj_iff.mpr ha) fun h ↦ hb (e.map_adj_iff.mp h)))
  refine ⟨?_, fun hv hw hvw ↦ ⟨fun hadj ↦ desline_adj_pair hG hv hw hadj,
    fun hnadj ↦ desline_not_adj_pair hG hv hw hvw hnadj⟩⟩
  by_cases hdisj_vw : Disjoint (adjLineClass G x u) {v, w}
  · exact desline_sharp hG hu (.inl hdisj_vw)
  · by_cases hvw : v = w
    · subst w; exact .inl fun s _ ↦
        mem_graphLine_iff_edist.mpr (.inr (.inr ⟨(ediam_eq_two_props hG).1 v s, by simp⟩))
    have hnot_both : ¬ (v ∈ G.neighborSet x ∧ w ∈ G.neighborSet x) := fun ⟨hv, hw⟩ ↦
      absurd (hNx_nc ▸ Set.ncard_le_ncard (Set.insert_subset hu.1 (Set.pair_subset hv hw))
        (Set.toFinite _)) (by rw [Set.ncard_insert_of_notMem hu.2, Set.ncard_pair hvw]; omega)
    obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.mp hdisj_vw
    have hzx := adjLineClass_subset_neighborSet G x u hz1
    exact desline_sharp hG hu (.inr (hz2.elim
      (fun h ↦ h_adj_cross (h ▸ hzx) fun hw ↦ hnot_both ⟨h ▸ hzx, hw⟩)
      (fun h ↦ (h_adj_cross (h ▸ hzx) fun hv ↦ hnot_both ⟨hv, h ▸ hzx⟩).symm)))

/-- The disjoint-lines case (`d_2(x) ≥ 2`, `|L(G)| < |V|`,
`\mathcal{L}_1^x ∩ \mathcal{L}_2^x = ∅`) places `G` in the exceptional family `\mathcal{F}`. -/
theorem disjointLines_case {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.diam = 2) (hlines : (lineSet G).ncard < Fintype.card V)
    {x : V} (h2 : 2 ≤ secondDegree G x) (hdisj : Disjoint (adjLines G x) (nonAdjLines G x)) :
    InExceptionFamily G :=
  inExceptionFamily_iff.mpr ((claim_thirteen_disjoint_classification hG hlines h2 hdisj).2.elim
    (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inr ∘ .inl))

end Papers.arxiv_2510_19601
