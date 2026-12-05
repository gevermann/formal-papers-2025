module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, Sayinath Udupa N. V., B. R.
   Rakshith, "On Coalition Graphs and Coalition Count of Graphs", arXiv:2511.21112 (v1),
   https://arxiv.org/abs/2511.21112. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Join
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2511_21112.Defs

/-!
# Domatic Lower Bound and Unit Coalition Count Characterizations

Domatic lower bounds on coalition count and algebraic/structural characterizations of graphs with
unit coalition count $c(G) = 1$ from *On Coalition Graphs and Coalition Count of Graphs*
(`arXiv:2511.21112v1`) by Swathi Shetty, Sayinath Udupa N. V., and B. R. Rakshith, formalized in
standard Lean axioms on `SimpleGraph` (`SimpleGraph.domaticNumber`) and `Finpartition` carriers.

## Main declarations

- **Domatic lower bound and sharpness witnesses**:
  `Papers.arxiv_2511_21112.domaticNumber_sub_universalVerts_le_coalitionCount`,
  `Papers.arxiv_2511_21112.domaticNumber_le_coalitionCount_add_universalVerts`,
  `Papers.arxiv_2511_21112.forall_not_isIsolated_starGraph`,
  `Papers.arxiv_2511_21112.universalVerts_ncard_starGraph`,
  `Papers.arxiv_2511_21112.domaticNumber_starGraph`,
  `Papers.arxiv_2511_21112.coalitionCount_starGraph`,
  `Papers.arxiv_2511_21112.domaticNumber_sub_universalVerts_eq_coalitionCount_starGraph`,
  `Papers.arxiv_2511_21112.forall_not_isIsolated_top`,
  `Papers.arxiv_2511_21112.universalVerts_ncard_top`,
  `Papers.arxiv_2511_21112.domaticNumber_sub_universalVerts_eq_coalitionCount_top`.
- **Independence-number characterization of $c(G) = 1$**:
  `Papers.arxiv_2511_21112.coalitionCount_eq_one_iff_indepNum_eq`.
- **Structural characterization of $c(G) = 1$ and boundary counterexamples**:
  `Papers.arxiv_2511_21112.not_coalitionCount_eq_one_top_fin_three_decomp`,
  `Papers.arxiv_2511_21112.coalitionCount_ne_one_join_sum_one_two_one`,
  `Papers.arxiv_2511_21112.coalitionCount_eq_one_iff_join_bot_iso`,
  `Papers.arxiv_2511_21112.coalitionCount_eq_one_iff_exists_join_sum_iso`.

## Source correspondence

Corresponds to `arXiv:2511.21112v1`, Section 3 (lines 189–214):
- Theorem 3.1 (lines 191–197): lower bound $c(G) \ge d(G) - f$ for isolate-free
  graphs with $f$ full vertices (`domaticNumber_sub_universalVerts_le_coalitionCount`,
  `domaticNumber_le_coalitionCount_add_universalVerts`).
- Sharpness remarks after Theorem 3.1 (line 198): equality $c(G) = d(G) - f$ on stars $K_{1, n-1}$
  for $n \ge 3$ and complete graphs $K_n$.
- Theorem 3.2 (lines 201–209): $c(G) = 1 \iff \alpha(G) = n - f$
  (`coalitionCount_eq_one_iff_indepNum_eq`).
- Corollary 3.3 (lines 212–214): structural characterization of graphs with $c(G) = 1$ via joins
  and edgeless graphs (`coalitionCount_eq_one_iff_exists_join_sum_iso`,
  `coalitionCount_eq_one_iff_join_bot_iso`).
-/

public section

namespace Papers.arxiv_2511_21112

/-! ### 1. Partition & Universal-Vertex Helpers -/

section Helpers

variable {V : Type*}

private noncomputable def universalFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun u : V ↦ G.IsUniversal u

private lemma mem_universalFinset_iff [Fintype V] (G : SimpleGraph V) {u : V} :
    u ∈ universalFinset G ↔ G.IsUniversal u := by classical simp [universalFinset]

private lemma coe_universalFinset [Fintype V] (G : SimpleGraph V) :
    (universalFinset G : Set V) = G.universalVerts := by
  ext u; rw [Finset.mem_coe, mem_universalFinset_iff]; rfl

private lemma card_universalFinset [Fintype V] (G : SimpleGraph V) :
    (universalFinset G).card = G.universalVerts.ncard := by
  rw [← coe_universalFinset, Set.ncard_coe_finset]

private noncomputable def nonUniversalFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset V := Finset.univ \ universalFinset G

private lemma mem_nonUniversalFinset_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) {v : V} :
    v ∈ nonUniversalFinset G ↔ ¬ G.IsUniversal v := by
  simp [nonUniversalFinset, mem_universalFinset_iff]

private lemma disjoint_universalFinset_iff_subset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} : Disjoint S (universalFinset G) ↔ S ⊆ nonUniversalFinset G := by
  rw [Finset.disjoint_left]
  exact ⟨fun h v hv ↦ (mem_nonUniversalFinset_iff G).mpr fun hu ↦
      h hv ((mem_universalFinset_iff G).mpr hu),
    fun h v hv hu ↦ (mem_nonUniversalFinset_iff G).mp (h hv) ((mem_universalFinset_iff G).mp hu)⟩

private lemma card_nonUniversalFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (nonUniversalFinset G).card = Fintype.card V - G.universalVerts.ncard := by
  rw [nonUniversalFinset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_universalFinset]

private def mkFinpartitionUniv [Fintype V] [DecidableEq V] (parts : Finset (Finset V))
    (hdisj : ∀ X ∈ parts, ∀ Y ∈ parts, X ≠ Y → Disjoint X Y)
    (hcover : ∀ v : V, ∃ A ∈ parts, v ∈ A) (hne : ∀ A ∈ parts, A.Nonempty) :
    Finpartition (Finset.univ : Finset V) where
  parts := parts
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun X hX Y hY hXY ↦ hdisj X hX Y hY hXY
  sup_parts := by ext v; simp [hcover v]
  bot_notMem := fun hbot ↦ (hne ⊥ hbot).ne_empty rfl

@[simp]
private lemma parts_mkFinpartitionUniv [Fintype V] [DecidableEq V] (parts : Finset (Finset V))
    (hdisj : ∀ X ∈ parts, ∀ Y ∈ parts, X ≠ Y → Disjoint X Y)
    (hcover : ∀ v : V, ∃ A ∈ parts, v ∈ A) (hne : ∀ A ∈ parts, A.Nonempty) :
    (mkFinpartitionUniv parts hdisj hcover hne).parts = parts := rfl

private lemma extendUniversal_exists [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (𝒮 : Finset (Finset V))
    (hdisj : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, X ≠ Y → Disjoint X Y)
    (hsub : ∀ A ∈ 𝒮, A ⊆ nonUniversalFinset G)
    (hcover : ∀ r ∈ nonUniversalFinset G, ∃ A ∈ 𝒮, r ∈ A)
    (hne : ∀ A ∈ 𝒮, A.Nonempty) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      π.parts = (universalFinset G).image singleton ∪ 𝒮 ∧
        π.parts.card = G.universalVerts.ncard + 𝒮.card := by
  have hp : ∀ X ∈ (universalFinset G).image singleton ∪ 𝒮,
      ∀ Y ∈ (universalFinset G).image singleton ∪ 𝒮, X ≠ Y → Disjoint X Y := by
    intro X hX Y hY hXY
    rcases Finset.mem_union.mp hX with hXU | hX𝒮 <;> rcases Finset.mem_union.mp hY with hYU | hY𝒮
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hXU; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hYU
      exact Finset.disjoint_singleton.mpr fun huv ↦ hXY (congrArg singleton huv)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hXU
      exact Finset.disjoint_singleton_left.mpr fun huY ↦
        (mem_nonUniversalFinset_iff G).mp (hsub Y hY𝒮 huY) ((mem_universalFinset_iff G).mp hu)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hYU
      exact Finset.disjoint_singleton_right.mpr fun hvX ↦
        (mem_nonUniversalFinset_iff G).mp (hsub X hX𝒮 hvX) ((mem_universalFinset_iff G).mp hv)
    · exact hdisj X hX𝒮 Y hY𝒮 hXY
  have hc : ∀ v : V, ∃ A ∈ (universalFinset G).image singleton ∪ 𝒮, v ∈ A := fun v ↦ by
    by_cases hv : G.IsUniversal v
    · exact ⟨{v}, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨v, (mem_universalFinset_iff G).mpr hv, rfl⟩),
        Finset.mem_singleton_self v⟩
    · obtain ⟨A, hA, hvA⟩ := hcover v ((mem_nonUniversalFinset_iff G).mpr hv)
      exact ⟨A, Finset.mem_union_right _ hA, hvA⟩
  have hn : ∀ X ∈ (universalFinset G).image singleton ∪ 𝒮, X.Nonempty := fun X hX ↦ by
    rcases Finset.mem_union.mp hX with hU | h𝒮
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU; exact Finset.singleton_nonempty u
    · exact hne X h𝒮
  refine ⟨mkFinpartitionUniv _ hp hc hn, rfl, ?_⟩
  rw [parts_mkFinpartitionUniv, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ Finset.singleton_injective, card_universalFinset]
  rw [Finset.disjoint_left]; intro X hX hX𝒮
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hX
  exact (mem_nonUniversalFinset_iff G).mp (hsub {u} hX𝒮 (Finset.mem_singleton_self u))
    ((mem_universalFinset_iff G).mp hu)

private lemma exists_domaticPartition_extendUniversal [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (𝒮 : Finset (Finset V))
    (hdisj : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, X ≠ Y → Disjoint X Y)
    (hsub : ∀ A ∈ 𝒮, A ⊆ nonUniversalFinset G)
    (hcover : ∀ r ∈ nonUniversalFinset G, ∃ A ∈ 𝒮, r ∈ A)
    (hne : ∀ A ∈ 𝒮, A.Nonempty) (hdom : ∀ A ∈ 𝒮, G.IsDominatingSet (A : Set V)) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      G.IsDomaticPartition P ∧ P.parts.card = G.universalVerts.ncard + 𝒮.card := by
  obtain ⟨P, hparts, hcard⟩ := extendUniversal_exists G 𝒮 hdisj hsub hcover hne
  refine ⟨P, (SimpleGraph.isDomaticPartition_iff G P).mpr fun A hA ↦ ?_, hcard⟩
  rw [hparts] at hA
  rcases Finset.mem_union.mp hA with hU | h𝒮
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
    rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal]
    exact (mem_universalFinset_iff G).mp hu
  · exact hdom A h𝒮

private lemma exists_coalitionPartition_extendUniversal [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (𝒮 : Finset (Finset V))
    (hdisj : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, X ≠ Y → Disjoint X Y)
    (hsub : ∀ A ∈ 𝒮, A ⊆ nonUniversalFinset G)
    (hcover : ∀ r ∈ nonUniversalFinset G, ∃ A ∈ 𝒮, r ∈ A)
    (hne : ∀ A ∈ 𝒮, A.Nonempty) (hnondom : ∀ A ∈ 𝒮, ¬ G.IsDominatingSet (A : Set V))
    (hcoal : ∀ A ∈ 𝒮, ∃ B ∈ 𝒮, G.IsCoalition (A : Set V) (B : Set V)) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsCoalitionPartition π ∧
        ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, G.IsCoalition (A : Set V) (B : Set V) →
          {A, B} ∈ coalitionsInPartition G π := by
  obtain ⟨π, hparts, _⟩ := extendUniversal_exists G 𝒮 hdisj hsub hcover hne
  refine ⟨π, (G.isCoalitionPartition_iff π).mpr ⟨fun A hA hnA ↦ ?_, fun A hA hdA ↦ ?_⟩,
    fun A hA B hB hc ↦ ?_⟩
  · rw [hparts] at hA
    rcases Finset.mem_union.mp hA with hU | h𝒮
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
      rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal] at hnA
      exact absurd ((mem_universalFinset_iff G).mp hu) hnA
    · obtain ⟨B, hB, hc⟩ := hcoal A h𝒮; exact ⟨B, hparts ▸ Finset.mem_union_right _ hB, hc⟩
  · rw [hparts] at hA
    rcases Finset.mem_union.mp hA with hU | h𝒮
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU; exact Finset.card_singleton u
    · exact absurd hdA (hnondom A h𝒮)
  · rw [mem_coalitionsInPartition_iff, hparts]
    exact ⟨A, Finset.mem_union_right _ hA, B, Finset.mem_union_right _ hB, hc, rfl⟩

/-- Every dominating subset `X` containing no universal vertices of a nontrivial finite graph
contains two nonempty disjoint subsets `M₁, M₂ ⊆ X` forming a coalition in `G`. -/
private lemma exists_sub_coalition_of_isDominatingSet [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} {X : Finset V}
    (hdom : G.IsDominatingSet (X : Set V)) (hsub : X ⊆ nonUniversalFinset G) :
    ∃ M₁ M₂ : Finset V, M₁.Nonempty ∧ M₂.Nonempty ∧ Disjoint M₁ M₂ ∧ M₁ ∪ M₂ ⊆ X ∧
      G.IsCoalition (M₁ : Set V) (M₂ : Set V) := by
  classical
  let 𝒟 : Finset (Finset V) := X.powerset.filter fun S : Finset V ↦ G.IsDominatingSet (S : Set V)
  have hX𝒟 : X ∈ 𝒟 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hdom⟩
  obtain ⟨M, hM𝒟, hMmin⟩ := 𝒟.exists_min_image Finset.card ⟨X, hX𝒟⟩
  have hMX : M ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hM𝒟).1
  have hMdom : G.IsDominatingSet (M : Set V) := (Finset.mem_filter.mp hM𝒟).2
  have hMne : M.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hMeq
    rw [hMeq, Finset.coe_empty, SimpleGraph.isDominatingSet_empty_iff] at hMdom
    exact not_isEmpty_of_nonempty V hMdom
  have hMcard_ne1 : M.card ≠ 1 := by
    intro hc1; obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal] at hMdom
    exact (mem_nonUniversalFinset_iff G).mp (hsub (hMX (Finset.mem_singleton_self u))) hMdom
  have hMpos : 1 ≤ M.card := Finset.card_pos.mpr hMne
  obtain ⟨a, haM⟩ := hMne
  let M₁ : Finset V := {a}; let M₂ : Finset V := M.erase a
  have hM₂_card : M₂.card = M.card - 1 := Finset.card_erase_of_mem haM
  have hdisj : Disjoint M₁ M₂ := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a M)
  have hunion : M₁ ∪ M₂ = M := by rw [Finset.singleton_union, Finset.insert_erase haM]
  have hnM₁ : ¬ G.IsDominatingSet (M₁ : Set V) := fun h1 ↦ by
    have hle := hMmin M₁ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.singleton_subset_iff.mpr haM).trans hMX), h1⟩)
    rw [Finset.card_singleton] at hle; omega
  have hnM₂ : ¬ G.IsDominatingSet (M₂ : Set V) := fun h2 ↦ by
    have hle := hMmin M₂ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a M).trans hMX), h2⟩)
    omega
  refine ⟨M₁, M₂, Finset.singleton_nonempty a, Finset.card_pos.mp (by omega), hdisj,
    hunion ▸ hMX, (G.isCoalition_iff _ _).mpr
      ⟨Finset.disjoint_coe.mpr hdisj, hnM₁, hnM₂, by rwa [← Finset.coe_union, hunion]⟩⟩

private lemma pairwiseDisjoint_insert [DecidableEq V] {A : Finset V} {𝒮 : Finset (Finset V)}
    (hAB : ∀ X ∈ 𝒮, Disjoint A X) (hB : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, X ≠ Y → Disjoint X Y) :
    ∀ X ∈ insert A 𝒮, ∀ Y ∈ insert A 𝒮, X ≠ Y → Disjoint X Y := fun X hX Y hY hXY ↦ by
  rcases Finset.mem_insert.mp hX with rfl | hX𝒮 <;>
    rcases Finset.mem_insert.mp hY with rfl | hY𝒮 <;>
    [exact absurd rfl hXY; exact hAB Y hY𝒮; exact (hAB X hX𝒮).symm; exact hB X hX𝒮 Y hY𝒮 hXY]

private lemma pairwiseDisjoint_pair [DecidableEq V] {A B : Finset V} (hAB : Disjoint A B) :
    ∀ X ∈ ({A, B} : Finset (Finset V)), ∀ Y ∈ ({A, B} : Finset (Finset V)),
      X ≠ Y → Disjoint X Y :=
  pairwiseDisjoint_insert (fun _ hX ↦ (Finset.mem_singleton.mp hX) ▸ hAB)
    fun _ hX _ hY hXY ↦ absurd ((Finset.mem_singleton.mp hX).trans
      (Finset.mem_singleton.mp hY).symm) hXY

private lemma pairwiseDisjoint_three [DecidableEq V] {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∀ X ∈ ({A, B, C} : Finset (Finset V)), ∀ Y ∈ ({A, B, C} : Finset (Finset V)),
      X ≠ Y → Disjoint X Y :=
  pairwiseDisjoint_insert (fun X hX ↦ by
    rcases Finset.mem_insert.mp hX with rfl | hX <;>
      [exact hAB; exact (Finset.mem_singleton.mp hX) ▸ hAC]) (pairwiseDisjoint_pair hBC)

private lemma coalitionCount_le_one_of_union_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (R : Finset V)
    (hunion : ∀ {X Y : Finset V}, G.IsCoalition (X : Set V) (Y : Set V) → X ∪ Y = R) :
    coalitionCount G ≤ 1 := by
  obtain ⟨π, _, hcount⟩ := exists_isCoalitionPartition_partitionCoalitionCount_eq G
  rw [← hcount, partitionCoalitionCount_def]
  refine Finset.card_le_one.mpr fun P₁ hP₁ P₂ hP₂ ↦ ?_
  obtain ⟨A, hA, B, hB, hcAB, rfl⟩ := (mem_coalitionsInPartition_iff G π).mp hP₁
  obtain ⟨C, hC, D, hD, hcCD, rfl⟩ := (mem_coalitionsInPartition_iff G π).mp hP₂
  have hAB_R := hunion hcAB; have hCD_R := hunion hcCD
  have hmem : ∀ {X : Finset V}, X ∈ π.parts → X ⊆ C ∪ D → X = A ∨ X = B := fun hXP hXsub ↦ by
    obtain ⟨x, hxX⟩ := π.nonempty_of_mem_parts hXP
    rcases Finset.mem_union.mp (hAB_R.symm ▸ hCD_R ▸ hXsub hxX) with hxA | hxB
    · left; by_contra hne; exact Finset.disjoint_left.mp (π.disjoint hXP hA hne) hxX hxA
    · right; by_contra hne; exact Finset.disjoint_left.mp (π.disjoint hXP hB hne) hxX hxB
  have hCD_ne : C ≠ D := fun h ↦ hcCD.ne (Finset.coe_inj.mpr h)
  rcases hmem hC Finset.subset_union_left with rfl | rfl <;>
    rcases hmem hD Finset.subset_union_right with rfl | rfl <;>
    [exact absurd rfl hCD_ne; rfl; exact Finset.pair_comm D C; exact absurd rfl hCD_ne]

end Helpers

/-! ### 2. Domatic Lower Bound on Coalition Count and Sharpness Witnesses -/

section DomaticBound

variable {V : Type*}

private lemma card_inter_universalFinset_le_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hP : G.IsDomaticPartition P)
    (hcard : P.parts.card = G.domaticNumber) {A : Finset V} (hA : A ∈ P.parts) :
    (A ∩ universalFinset G).card ≤ 1 := by
  by_contra hgt
  obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (A ∩ universalFinset G).card)
  have hu₁A : u₁ ∈ A := (Finset.mem_inter.mp hu₁).1
  have hu₁U : G.IsUniversal u₁ := (mem_universalFinset_iff G).mp (Finset.mem_inter.mp hu₁).2
  have hu₂A : u₂ ∈ A := (Finset.mem_inter.mp hu₂).1
  have hu₂U : G.IsUniversal u₂ := (mem_universalFinset_iff G).mp (Finset.mem_inter.mp hu₂).2
  have hu₂_erase : u₂ ∈ A.erase u₁ := Finset.mem_erase.mpr ⟨hne12.symm, hu₂A⟩
  let parts' : Finset (Finset V) := insert {u₁} (insert (A.erase u₁) (P.parts.erase A))
  have hdisj' : ∀ X ∈ parts', ∀ Y ∈ parts', X ≠ Y → Disjoint X Y := by
    intro X hX Y hY hXY
    simp only [parts', Finset.mem_insert, Finset.mem_erase] at hX hY
    rcases hX with rfl | rfl | ⟨hXA, hXP⟩ <;> rcases hY with rfl | rfl | ⟨hYA, hYP⟩
    · exact absurd rfl hXY
    · exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u₁ A)
    · exact (P.disjoint hA hYP (Ne.symm hYA)).mono_left (Finset.singleton_subset_iff.mpr hu₁A)
    · exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase u₁ A)
    · exact absurd rfl hXY
    · exact (P.disjoint hA hYP (Ne.symm hYA)).mono_left (Finset.erase_subset u₁ A)
    · exact (P.disjoint hXP hA hXA).mono_right (Finset.singleton_subset_iff.mpr hu₁A)
    · exact (P.disjoint hXP hA hXA).mono_right (Finset.erase_subset u₁ A)
    · exact P.disjoint hXP hYP hXY
  have hcover' : ∀ v : V, ∃ B ∈ parts', v ∈ B := fun v ↦ by
    obtain ⟨B, hBP, hvB⟩ := P.exists_mem (Finset.mem_univ v)
    by_cases hBA : B = A
    · subst hBA
      by_cases hvu : v = u₁
      · subst hvu; exact ⟨{v}, by simp [parts'], Finset.mem_singleton_self v⟩
      · exact ⟨B.erase u₁, by simp [parts'], Finset.mem_erase.mpr ⟨hvu, hvB⟩⟩
    · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hBA, hBP⟩)), hvB⟩
  have hne' : ∀ B ∈ parts', B.Nonempty := fun B hB ↦ by
    simp only [parts', Finset.mem_insert, Finset.mem_erase] at hB
    rcases hB with rfl | rfl | ⟨_, hBP⟩
    · exact Finset.singleton_nonempty u₁
    · exact ⟨u₂, hu₂_erase⟩
    · exact P.nonempty_of_mem_parts hBP
  let P' := mkFinpartitionUniv parts' hdisj' hcover' hne'
  have hP'_dom : G.IsDomaticPartition P' := by
    refine (SimpleGraph.isDomaticPartition_iff G P').mpr fun B hB ↦ ?_
    change B ∈ parts' at hB
    simp only [parts', Finset.mem_insert, Finset.mem_erase] at hB
    rcases hB with rfl | rfl | ⟨_, hBP⟩
    · rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal]; exact hu₁U
    · exact ((isDominatingSet_singleton_iff_isUniversal G u₂).mpr hu₂U).mono
        (Set.singleton_subset_iff.mpr hu₂_erase)
    · exact (SimpleGraph.isDomaticPartition_iff G P).mp hP B hBP
  have hnot1 : ({u₁} : Finset V) ∉ insert (A.erase u₁) (P.parts.erase A) := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨fun heq ↦ Finset.notMem_erase u₁ A (heq ▸ Finset.mem_singleton_self u₁),
      fun hne hmem ↦ Finset.disjoint_left.mp (P.disjoint hmem hA hne)
        (Finset.mem_singleton_self u₁) hu₁A⟩
  have hnot2 : A.erase u₁ ∉ P.parts.erase A := by
    simp only [Finset.mem_erase, not_and]
    exact fun hne hmem ↦ Finset.disjoint_left.mp (P.disjoint hmem hA hne) hu₂_erase hu₂A
  have hcard' : P'.parts.card = G.domaticNumber + 1 := by
    change parts'.card = G.domaticNumber + 1
    dsimp only [parts']
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2]
    have herase := Finset.card_erase_add_one hA; omega
  have hle := SimpleGraph.card_le_domaticNumber_of_isDomaticPartition hP'_dom
  omega

private lemma le_coalitionCount_of_split_rest [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P_0 : Finset (Finset V)} {B₀ : Finset V} {M₁ M₂ : Finset V → Finset V}
    (hM_spec : ∀ {A : Finset V}, A ∈ P_0.erase B₀ →
      (M₁ A).Nonempty ∧ (M₂ A).Nonempty ∧ Disjoint (M₁ A) (M₂ A) ∧ M₁ A ∪ M₂ A ⊆ A ∧
        G.IsCoalition (M₁ A : Set V) (M₂ A : Set V))
    (hAQ_sub : ∀ {A : Finset V}, A ∈ P_0.erase B₀ → A ⊆ nonUniversalFinset G)
    (hdisj_Q : ∀ {A A' : Finset V}, A ∈ P_0.erase B₀ → A' ∈ P_0.erase B₀ → A ≠ A' →
      Disjoint (M₁ A ∪ M₂ A) (M₁ A' ∪ M₂ A'))
    {ℛ : Finset (Finset V)} {C₁ C₂ : Finset V} (hC₁ : C₁ ∈ ℛ) (hC₂ : C₂ ∈ ℛ)
    (hcoal_C : G.IsCoalition (C₁ : Set V) (C₂ : Set V))
    (hℛ_disj : ∀ X ∈ ℛ, ∀ Y ∈ ℛ, X ≠ Y → Disjoint X Y)
    (hℛ_sub : ∀ X ∈ ℛ, X ⊆ nonUniversalFinset G \ (P_0.erase B₀).biUnion fun A ↦ M₁ A ∪ M₂ A)
    (hℛ_cover : ∀ r ∈ nonUniversalFinset G \ (P_0.erase B₀).biUnion fun A ↦ M₁ A ∪ M₂ A,
      ∃ X ∈ ℛ, r ∈ X)
    (hℛ_ne : ∀ X ∈ ℛ, X.Nonempty)
    (hℛ_nondom : ∀ X ∈ ℛ, ¬ G.IsDominatingSet (X : Set V))
    (hℛ_partner : ∀ X ∈ ℛ, ∃ Y ∈ ℛ, G.IsCoalition (X : Set V) (Y : Set V)) :
    P_0.card ≤ coalitionCount G := by
  let Q := P_0.erase B₀
  let usedQ := Q.biUnion fun A ↦ M₁ A ∪ M₂ A
  let Rest := nonUniversalFinset G \ usedQ
  let Qparts := Q.image M₁ ∪ Q.image M₂
  let 𝒮 : Finset (Finset V) := ℛ ∪ Qparts
  have hRest_disj_Q : ∀ {S X : Finset V}, S ⊆ Rest → X ∈ Qparts → Disjoint S X := fun hS hX ↦
    (Finset.sdiff_disjoint.mono_left hS).mono_right <| by
      rcases Finset.mem_union.mp hX with h1 | h2
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.subset_union_left.trans
          (Finset.subset_biUnion_of_mem (fun C ↦ M₁ C ∪ M₂ C) hA)
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.subset_union_right.trans
          (Finset.subset_biUnion_of_mem (fun C ↦ M₁ C ∪ M₂ C) hA)
  have hQparts_disj : ∀ X ∈ Qparts, ∀ Y ∈ Qparts, X ≠ Y → Disjoint X Y := fun X hX Y hY hXY ↦ by
    rcases Finset.mem_union.mp hX with hx1 | hx2 <;> rcases Finset.mem_union.mp hY with hy1 | hy2
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hy1
      exact (hdisj_Q hA hB fun h ↦ hXY (congrArg M₁ h)).mono
        Finset.subset_union_left Finset.subset_union_left
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hy2
      by_cases hAB : A = B
      · subst hAB; exact (hM_spec hA).2.2.1
      · exact (hdisj_Q hA hB hAB).mono Finset.subset_union_left Finset.subset_union_right
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx2; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hy1
      by_cases hAB : A = B
      · subst hAB; exact (hM_spec hA).2.2.1.symm
      · exact (hdisj_Q hA hB hAB).mono Finset.subset_union_right Finset.subset_union_left
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx2; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hy2
      exact (hdisj_Q hA hB fun h ↦ hXY (congrArg M₂ h)).mono
        Finset.subset_union_right Finset.subset_union_right
  have hdisj : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, X ≠ Y → Disjoint X Y := fun X hX Y hY hXY ↦ by
    rcases Finset.mem_union.mp hX with hXℛ | hXQ <;> rcases Finset.mem_union.mp hY with hYℛ | hYQ
    · exact hℛ_disj X hXℛ Y hYℛ hXY
    · exact hRest_disj_Q (hℛ_sub X hXℛ) hYQ
    · exact (hRest_disj_Q (hℛ_sub Y hYℛ) hXQ).symm
    · exact hQparts_disj X hXQ Y hYQ hXY
  have hsub : ∀ X ∈ 𝒮, X ⊆ nonUniversalFinset G := fun X hX ↦ by
    rcases Finset.mem_union.mp hX with hXℛ | hXQ
    · exact (hℛ_sub X hXℛ).trans Finset.sdiff_subset
    · rcases Finset.mem_union.mp hXQ with h1 | h2
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h1
        exact (Finset.subset_union_left.trans (hM_spec hA).2.2.2.1).trans (hAQ_sub hA)
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h2
        exact (Finset.subset_union_right.trans (hM_spec hA).2.2.2.1).trans (hAQ_sub hA)
  have hcover : ∀ r ∈ nonUniversalFinset G, ∃ X ∈ 𝒮, r ∈ X := fun r hr ↦ by
    by_cases hru : r ∈ usedQ
    · obtain ⟨A, hA, hrA⟩ := Finset.mem_biUnion.mp hru
      rcases Finset.mem_union.mp hrA with hr1 | hr2
      · exact ⟨M₁ A, Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨A, hA, rfl⟩)), hr1⟩
      · exact ⟨M₂ A, Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨A, hA, rfl⟩)), hr2⟩
    · obtain ⟨X, hXℛ, hrX⟩ := hℛ_cover r (Finset.mem_sdiff.mpr ⟨hr, hru⟩)
      exact ⟨X, Finset.mem_union_left _ hXℛ, hrX⟩
  have hne : ∀ X ∈ 𝒮, X.Nonempty := fun X hX ↦ by
    rcases Finset.mem_union.mp hX with hXℛ | hXQ
    · exact hℛ_ne X hXℛ
    · rcases Finset.mem_union.mp hXQ with h1 | h2
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h1; exact (hM_spec hA).1
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h2; exact (hM_spec hA).2.1
  have hnondom : ∀ X ∈ 𝒮, ¬ G.IsDominatingSet (X : Set V) := fun X hX ↦ by
    rcases Finset.mem_union.mp hX with hXℛ | hXQ
    · exact hℛ_nondom X hXℛ
    · rcases Finset.mem_union.mp hXQ with h1 | h2
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h1
        exact (hM_spec hA).2.2.2.2.not_isDominatingSet_left
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h2
        exact (hM_spec hA).2.2.2.2.not_isDominatingSet_right
  have hpartner : ∀ X ∈ 𝒮, ∃ Y ∈ 𝒮, G.IsCoalition (X : Set V) (Y : Set V) := fun X hX ↦ by
    rcases Finset.mem_union.mp hX with hXℛ | hXQ
    · obtain ⟨Y, hYℛ, hc⟩ := hℛ_partner X hXℛ; exact ⟨Y, Finset.mem_union_left _ hYℛ, hc⟩
    · rcases Finset.mem_union.mp hXQ with h1 | h2
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨M₂ A, Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨A, hA, rfl⟩)), (hM_spec hA).2.2.2.2⟩
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨M₁ A, Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨A, hA, rfl⟩)), (hM_spec hA).2.2.2.2.symm⟩
  obtain ⟨π, hπ, hmem_coal⟩ :=
    exists_coalitionPartition_extendUniversal G 𝒮 hdisj hsub hcover hne hnondom hpartner
  let f_coal : Finset V → Finset (Finset V) := fun A ↦
    if A = B₀ then {C₁, C₂} else {M₁ A, M₂ A}
  have hf_maps : ∀ A ∈ P_0, f_coal A ∈ coalitionsInPartition G π := fun A hA ↦ by
    dsimp only [f_coal]; split_ifs with hAB₀
    · exact hmem_coal C₁ (Finset.mem_union_left _ hC₁) C₂ (Finset.mem_union_left _ hC₂) hcoal_C
    · have hAQ : A ∈ Q := Finset.mem_erase.mpr ⟨hAB₀, hA⟩
      exact hmem_coal (M₁ A) (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨A, hAQ, rfl⟩)))
        (M₂ A) (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨A, hAQ, rfl⟩))) (hM_spec hAQ).2.2.2.2
  have hf_inj : Set.InjOn f_coal (P_0 : Set (Finset V)) := fun A hA B hB hAB_eq ↦ by
    by_contra hAB
    have hsup_eq : (f_coal A).sup id = (f_coal B).sup id := congrArg (·.sup id) hAB_eq
    have hC_sub : C₁ ∪ C₂ ⊆ Rest := Finset.union_subset (hℛ_sub C₁ hC₁) (hℛ_sub C₂ hC₂)
    have hsup_disj : Disjoint ((f_coal A).sup id) ((f_coal B).sup id) := by
      dsimp only [f_coal]; split_ifs with hA0 hB0 hB0 <;>
        simp only [Finset.sup_insert, Finset.sup_singleton, id_eq]
      · exact absurd (hA0.trans hB0.symm) hAB
      · exact (Finset.sdiff_disjoint.mono_left hC_sub).mono_right
          (Finset.subset_biUnion_of_mem (fun C ↦ M₁ C ∪ M₂ C) (Finset.mem_erase.mpr ⟨hB0, hB⟩))
      · exact ((Finset.sdiff_disjoint.mono_left hC_sub).mono_right
          (Finset.subset_biUnion_of_mem (fun C ↦ M₁ C ∪ M₂ C)
            (Finset.mem_erase.mpr ⟨hA0, hA⟩))).symm
      · exact hdisj_Q (Finset.mem_erase.mpr ⟨hA0, hA⟩) (Finset.mem_erase.mpr ⟨hB0, hB⟩) hAB
    have hsup_ne : ((f_coal A).sup id).Nonempty := by
      dsimp only [f_coal]; split_ifs with hA0 <;>
        simp only [Finset.sup_insert, Finset.sup_singleton, id_eq]
      · exact (hℛ_ne C₁ hC₁).mono Finset.subset_union_left
      · exact (hM_spec (Finset.mem_erase.mpr ⟨hA0, hA⟩)).1.mono Finset.subset_union_left
    obtain ⟨x, hx⟩ := hsup_ne
    exact Finset.disjoint_left.mp hsup_disj hx (hsup_eq ▸ hx)
  calc
    P_0.card ≤ (coalitionsInPartition G π).card :=
        Finset.card_le_card_of_injOn f_coal hf_maps hf_inj
    _ = partitionCoalitionCount G π := (partitionCoalitionCount_def G π).symm
    _ ≤ coalitionCount G := partitionCoalitionCount_le_coalitionCount hπ

/-- For any finite graph `G` with no isolated vertices, the coalition count `coalitionCount G` is
at least `G.domaticNumber - G.universalVerts.ncard`. -/
theorem domaticNumber_sub_universalVerts_le_coalitionCount [Fintype V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    G.domaticNumber - G.universalVerts.ncard ≤ coalitionCount G := by
  classical
  by_cases hle : G.domaticNumber ≤ G.universalVerts.ncard
  · omega
  · have hgt : G.universalVerts.ncard < G.domaticNumber := by omega
    have hcard_pos : 0 < Fintype.card V := lt_of_lt_of_le (Nat.zero_lt_of_lt hgt)
      (SimpleGraph.domaticNumber_le_card G)
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    obtain ⟨w₀, hadj₀⟩ := G.exists_adj_iff_not_isIsolated.mpr (hiso v₀)
    have : Nontrivial V := ⟨v₀, w₀, G.ne_of_adj hadj₀⟩
    obtain ⟨P, hP, hPcard⟩ := SimpleGraph.exists_isDomaticPartition_card_eq_domaticNumber G
    let P_0 := P.parts.filter fun A ↦ Disjoint A (universalFinset G)
    let P_U := P.parts.filter fun A ↦ ¬ Disjoint A (universalFinset G)
    have hPU_card : P_U.card = G.universalVerts.ncard := by
      rw [← card_universalFinset]; symm
      refine Finset.card_bij (fun u _ ↦ P.part u) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
        (fun A hA ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨P.part_mem.mpr (Finset.mem_univ u),
          Finset.not_disjoint_iff.mpr ⟨u, P.mem_part (Finset.mem_univ u), hu⟩⟩
      · have hle1 := card_inter_universalFinset_le_one hP hPcard
          (P.part_mem.mpr (Finset.mem_univ u₁))
        exact Finset.card_le_one.mp hle1 _
          (Finset.mem_inter.mpr ⟨P.mem_part (Finset.mem_univ u₁), hu₁⟩) _
          (Finset.mem_inter.mpr ⟨heq ▸ P.mem_part (Finset.mem_univ u₂), hu₂⟩)
      · have hAP : A ∈ P.parts := (Finset.mem_filter.mp hA).1
        obtain ⟨u, huA, huU⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hA).2
        refine ⟨u, huU, ?_⟩; by_contra hne
        exact Finset.disjoint_left.mp
          (P.disjoint (P.part_mem.mpr (Finset.mem_univ u)) hAP hne)
          (P.mem_part (Finset.mem_univ u)) huA
    have hP0_card : P_0.card = G.domaticNumber - G.universalVerts.ncard := by
      have hadd : P_0.card + P_U.card = P.parts.card := Finset.card_filter_add_card_filter_not _
      omega
    obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (by omega : 0 < P_0.card)
    have hB₀P : B₀ ∈ P.parts := (Finset.mem_filter.mp hB₀).1
    have hB₀_sub : B₀ ⊆ nonUniversalFinset G :=
      (disjoint_universalFinset_iff_subset G).mp (Finset.mem_filter.mp hB₀).2
    let Q := P_0.erase B₀
    have hAQ_P : ∀ {A : Finset V}, A ∈ Q → A ∈ P.parts := fun hA ↦
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hA)).1
    have hAQ_sub : ∀ {A : Finset V}, A ∈ Q → A ⊆ nonUniversalFinset G := fun hA ↦
      (disjoint_universalFinset_iff_subset G).mp
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hA)).2
    have hQ_ex : ∀ A : Q, ∃ p : Finset V × Finset V,
        p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 ⊆ A.1 ∧
          G.IsCoalition (p.1 : Set V) (p.2 : Set V) := fun ⟨A, hA⟩ ↦ by
      obtain ⟨M₁, M₂, h1, h2, h3, h4, h5⟩ := exists_sub_coalition_of_isDominatingSet
        ((SimpleGraph.isDomaticPartition_iff G P).mp hP A (hAQ_P hA)) (hAQ_sub hA)
      exact ⟨(M₁, M₂), h1, h2, h3, h4, h5⟩
    let pairOf : Finset V → Finset V × Finset V := fun A ↦
      if hA : A ∈ Q then (hQ_ex ⟨A, hA⟩).choose else (∅, ∅)
    let M₁ : Finset V → Finset V := fun A ↦ (pairOf A).1
    let M₂ : Finset V → Finset V := fun A ↦ (pairOf A).2
    have hM_spec : ∀ {A : Finset V}, A ∈ Q →
        (M₁ A).Nonempty ∧ (M₂ A).Nonempty ∧ Disjoint (M₁ A) (M₂ A) ∧ M₁ A ∪ M₂ A ⊆ A ∧
          G.IsCoalition (M₁ A : Set V) (M₂ A : Set V) := fun hA ↦ by
      have hp : pairOf _ = (hQ_ex ⟨_, hA⟩).choose := dite_eq_left_of_eq_true (eq_true hA)
      simpa only [M₁, M₂, hp] using (hQ_ex ⟨_, hA⟩).choose_spec
    have hdisj_Q : ∀ {A A' : Finset V}, A ∈ Q → A' ∈ Q → A ≠ A' →
        Disjoint (M₁ A ∪ M₂ A) (M₁ A' ∪ M₂ A') := fun hA hA' hne ↦
      (P.disjoint (hAQ_P hA) (hAQ_P hA') hne).mono (hM_spec hA).2.2.2.1 (hM_spec hA').2.2.2.1
    let usedQ : Finset V := Q.biUnion fun A ↦ M₁ A ∪ M₂ A
    let Rest : Finset V := nonUniversalFinset G \ usedQ
    have hB₀_Rest : B₀ ⊆ Rest := fun v hv ↦ Finset.mem_sdiff.mpr ⟨hB₀_sub hv, by
      simp only [usedQ, Finset.mem_biUnion, not_exists, not_and]
      exact fun A hA hvM ↦ Finset.disjoint_left.mp
        (P.disjoint hB₀P (hAQ_P hA) (Finset.mem_erase.mp hA).1.symm) hv ((hM_spec hA).2.2.2.1 hvM)⟩
    have hRest_dom : G.IsDominatingSet (Rest : Set V) :=
      ((SimpleGraph.isDomaticPartition_iff G P).mp hP B₀ hB₀P).mono hB₀_Rest
    obtain ⟨M₁₀, M₂₀, hM₁₀_ne, hM₂₀_ne, hdisj₀, hsub₀, hcoal₀⟩ :=
      exists_sub_coalition_of_isDominatingSet hRest_dom Finset.sdiff_subset
    let W : Finset V := Rest \ (M₁₀ ∪ M₂₀)
    have hW_disj₀ : Disjoint (M₁₀ ∪ M₂₀) W := Finset.disjoint_sdiff
    rw [← hP0_card]
    by_cases hMW : ¬ G.IsDominatingSet ((M₂₀ ∪ W : Finset V) : Set V)
    · let M₂₀' : Finset V := M₂₀ ∪ W
      have hdisj₀' : Disjoint M₁₀ M₂₀' :=
        Finset.disjoint_union_right.mpr ⟨hdisj₀, hW_disj₀.mono_left Finset.subset_union_left⟩
      have hunion₀' : M₁₀ ∪ M₂₀' = Rest := by
        dsimp only [M₂₀', W]; rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hsub₀]
      have hcoal₀' : G.IsCoalition (M₁₀ : Set V) (M₂₀' : Set V) :=
        (G.isCoalition_iff _ _).mpr ⟨Finset.disjoint_coe.mpr hdisj₀',
          hcoal₀.not_isDominatingSet_left, hMW, by rwa [← Finset.coe_union, hunion₀']⟩
      exact le_coalitionCount_of_split_rest (B₀ := B₀) hM_spec hAQ_sub hdisj_Q (ℛ := {M₁₀, M₂₀'})
        (by simp) (by simp) hcoal₀' (pairwiseDisjoint_pair hdisj₀')
        (fun X hX ↦ by
          rcases Finset.mem_insert.mp hX with rfl | hX
          · change X ⊆ Rest; rw [← hunion₀']; exact Finset.subset_union_left
          · rw [Finset.mem_singleton.mp hX]; change M₂₀' ⊆ Rest
            rw [← hunion₀']; exact Finset.subset_union_right)
        (fun r hr ↦ (Finset.mem_union.mp (hunion₀' ▸ hr)).elim
          (fun h ↦ ⟨M₁₀, by simp, h⟩) fun h ↦ ⟨M₂₀', by simp, h⟩)
        (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact hM₁₀_ne;
           (rw [Finset.mem_singleton.mp hX]; exact hM₂₀_ne.mono Finset.subset_union_left)])
        (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact hcoal₀'.not_isDominatingSet_left;
           (rw [Finset.mem_singleton.mp hX]; exact hcoal₀'.not_isDominatingSet_right)])
        (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact ⟨M₂₀', by simp, hcoal₀'⟩;
           (rw [Finset.mem_singleton.mp hX]; exact ⟨M₁₀, by simp, hcoal₀'.symm⟩)])
    · push Not at hMW
      have hW_ne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hW0 ↦
        hcoal₀.not_isDominatingSet_right (by simpa [hW0] using hMW)
      have hW_nondom : ¬ G.IsDominatingSet (W : Set V) := by
        intro hWdom
        let M : Finset V → Finset V := fun A ↦ M₁ A ∪ M₂ A
        let 𝒮_d : Finset (Finset V) := insert (M₁₀ ∪ M₂₀) (insert W (Q.image M))
        have hRest_QM : ∀ {S X : Finset V}, S ⊆ Rest → X ∈ Q.image M → Disjoint S X := by
          intro S X hS hX; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
          exact (Finset.sdiff_disjoint.mono_left hS).mono_right
            (Finset.subset_biUnion_of_mem (fun C ↦ M₁ C ∪ M₂ C) hA)
        have hdisj_WQ : ∀ X ∈ insert W (Q.image M), ∀ Y ∈ insert W (Q.image M),
            X ≠ Y → Disjoint X Y :=
          pairwiseDisjoint_insert (fun X hX ↦ hRest_QM Finset.sdiff_subset hX)
            fun X hX Y hY hXY ↦ by
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
              obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
              exact hdisj_Q hA hB fun h ↦ hXY (congrArg M h)
        have hdisj_d : ∀ X ∈ 𝒮_d, ∀ Y ∈ 𝒮_d, X ≠ Y → Disjoint X Y :=
          pairwiseDisjoint_insert (fun X hX ↦ by
            rcases Finset.mem_insert.mp hX with rfl | hX <;>
              [exact hW_disj₀; exact hRest_QM hsub₀ hX]) hdisj_WQ
        have hsub_d : ∀ X ∈ 𝒮_d, X ⊆ nonUniversalFinset G := fun X hX ↦ by
          rcases Finset.mem_insert.mp hX with rfl | hX
          · exact hsub₀.trans Finset.sdiff_subset
          · rcases Finset.mem_insert.mp hX with rfl | hX
            · exact Finset.sdiff_subset.trans Finset.sdiff_subset
            · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
              exact (hM_spec hA).2.2.2.1.trans (hAQ_sub hA)
        have hcover_d : ∀ r ∈ nonUniversalFinset G, ∃ X ∈ 𝒮_d, r ∈ X := fun r hr ↦ by
          by_cases hru : r ∈ usedQ
          · obtain ⟨A, hA, hrA⟩ := Finset.mem_biUnion.mp hru
            exact ⟨M A, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨A, hA, rfl⟩)), hrA⟩
          · by_cases hr0 : r ∈ M₁₀ ∪ M₂₀
            · exact ⟨M₁₀ ∪ M₂₀, by simp [𝒮_d], hr0⟩
            · exact ⟨W, by simp [𝒮_d], Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hr, hru⟩, hr0⟩⟩
        have hne_d : ∀ X ∈ 𝒮_d, X.Nonempty := fun X hX ↦ by
          rcases Finset.mem_insert.mp hX with rfl | hX
          · exact hM₁₀_ne.mono Finset.subset_union_left
          · rcases Finset.mem_insert.mp hX with rfl | hX
            · exact hW_ne
            · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
              exact (hM_spec hA).1.mono Finset.subset_union_left
        have hdom_d : ∀ X ∈ 𝒮_d, G.IsDominatingSet (X : Set V) := fun X hX ↦ by
          rcases Finset.mem_insert.mp hX with rfl | hX
          · simpa [Finset.coe_union] using hcoal₀.isDominatingSet_union
          · rcases Finset.mem_insert.mp hX with rfl | hX
            · exact hWdom
            · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
              simpa [M, Finset.coe_union] using (hM_spec hA).2.2.2.2.isDominatingSet_union
        obtain ⟨P_d, hPd_dom, hPd_card⟩ :=
          exists_domaticPartition_extendUniversal G 𝒮_d hdisj_d hsub_d hcover_d hne_d hdom_d
        have hQM_card : (Q.image M).card = Q.card :=
          Finset.card_image_of_injOn fun A hA B hB hAB ↦ by
            by_contra hne; obtain ⟨x, hx⟩ := (hM_spec hA).1
            have hxM : x ∈ M A := Finset.mem_union_left _ hx
            rw [hAB] at hxM
            exact Finset.disjoint_left.mp (hdisj_Q hA hB hne) (Finset.mem_union_left _ hx) hxM
        have hnot_M0 : M₁₀ ∪ M₂₀ ∉ insert W (Q.image M) := by
          simp only [Finset.mem_insert, not_or]
          obtain ⟨x, hx⟩ := hM₁₀_ne; have hx0 : x ∈ M₁₀ ∪ M₂₀ := Finset.mem_union_left _ hx
          exact ⟨fun heq ↦ Finset.disjoint_left.mp hW_disj₀ hx0 (heq ▸ hx0),
            fun hmem ↦ Finset.disjoint_left.mp (hRest_QM hsub₀ hmem) hx0 hx0⟩
        have hnot_W : W ∉ Q.image M := fun hmem ↦ by
          obtain ⟨x, hx⟩ := hW_ne
          exact Finset.disjoint_left.mp (hRest_QM Finset.sdiff_subset hmem) hx hx
        have hcard_eq : P_d.parts.card = G.domaticNumber + 1 := by
          rw [hPd_card]; dsimp only [𝒮_d]
          rw [Finset.card_insert_of_notMem hnot_M0, Finset.card_insert_of_notMem hnot_W, hQM_card]
          have hQ_card := Finset.card_erase_add_one hB₀; dsimp only [Q]; omega
        have hle_dom := SimpleGraph.card_le_domaticNumber_of_isDomaticPartition hPd_dom; omega
      have hcoalW : G.IsCoalition (W : Set V) (M₂₀ : Set V) :=
        (G.isCoalition_iff _ _).mpr ⟨Finset.disjoint_coe.mpr
          (hW_disj₀.mono_left Finset.subset_union_right).symm,
          hW_nondom, hcoal₀.not_isDominatingSet_right,
          by simpa [Finset.coe_union, Set.union_comm] using hMW⟩
      exact le_coalitionCount_of_split_rest (B₀ := B₀) hM_spec hAQ_sub hdisj_Q
        (ℛ := {M₁₀, M₂₀, W}) (by simp) (by simp) hcoal₀
        (pairwiseDisjoint_three hdisj₀ (hW_disj₀.mono_left Finset.subset_union_left)
          (hW_disj₀.mono_left Finset.subset_union_right))
        (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact Finset.subset_union_left.trans hsub₀;
           (rcases Finset.mem_insert.mp hX with rfl | hX <;>
             [exact Finset.subset_union_right.trans hsub₀;
              (rw [Finset.mem_singleton.mp hX]; exact Finset.sdiff_subset)])])
        (fun r hr ↦ by
          by_cases hr1 : r ∈ M₁₀
          · exact ⟨M₁₀, by simp, hr1⟩
          · by_cases hr2 : r ∈ M₂₀
            · exact ⟨M₂₀, by simp, hr2⟩
            · exact ⟨W, by simp, Finset.mem_sdiff.mpr ⟨hr, by simp [hr1, hr2]⟩⟩)
        (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact hM₁₀_ne; (rcases Finset.mem_insert.mp hX with rfl | hX <;>
            [exact hM₂₀_ne; (rw [Finset.mem_singleton.mp hX]; exact hW_ne)])])
        (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact hcoal₀.not_isDominatingSet_left;
           (rcases Finset.mem_insert.mp hX with rfl | hX <;>
             [exact hcoal₀.not_isDominatingSet_right;
              (rw [Finset.mem_singleton.mp hX]; exact hW_nondom)])])
        (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact ⟨M₂₀, by simp, hcoal₀⟩; (rcases Finset.mem_insert.mp hX with rfl | hX <;>
            [exact ⟨M₁₀, by simp, hcoal₀.symm⟩;
             (rw [Finset.mem_singleton.mp hX]; exact ⟨M₂₀, by simp, hcoalW⟩)])])

/-- Additive form of `domaticNumber_sub_universalVerts_le_coalitionCount`: on any finite graph `G`
with no isolated vertices, `G.domaticNumber ≤ coalitionCount G + G.universalVerts.ncard`. -/
theorem domaticNumber_le_coalitionCount_add_universalVerts [Fintype V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    G.domaticNumber ≤ coalitionCount G + G.universalVerts.ncard :=
  Nat.le_add_of_sub_le (domaticNumber_sub_universalVerts_le_coalitionCount hiso)

/-- On the star graph `SimpleGraph.starGraph (0 : Fin n)` with `2 ≤ n`, no vertex is isolated. -/
theorem forall_not_isIsolated_starGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v : Fin n) :
    ¬ (SimpleGraph.starGraph (0 : Fin n)).IsIsolated v := by
  rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
  by_cases hv : v = 0
  · subst hv; exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  · exact ⟨0, by simp [hv]⟩

/-- For `3 ≤ n`, the star graph `SimpleGraph.starGraph (0 : Fin n)` has a unique universal vertex
(its center `0`). -/
theorem universalVerts_ncard_starGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (SimpleGraph.starGraph (0 : Fin n)).universalVerts.ncard = 1 := by
  have heq : (SimpleGraph.starGraph (0 : Fin n)).universalVerts = {(0 : Fin n)} := by
    ext v; simp only [SimpleGraph.universalVerts, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ SimpleGraph.isUniversal_starGraph_self⟩
    by_contra hne0
    let w : Fin n := if v = ⟨1, by omega⟩ then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hvw : v ≠ w := by
      dsimp only [w]; split_ifs with hv1
      · rw [hv1]; simp [Fin.ext_iff]
      · exact hv1
    have hw0 : w ≠ 0 := by dsimp only [w]; split_ifs <;> intro hw <;> simp [Fin.ext_iff] at hw
    exact ((SimpleGraph.starGraph_adj.mp (hv hvw)).2).elim hne0 hw0
  rw [heq, Set.ncard_singleton]

/-- For `2 ≤ n`, the star graph `SimpleGraph.starGraph (0 : Fin n)` has domatic number `2`. -/
theorem domaticNumber_starGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (SimpleGraph.starGraph (0 : Fin n)).domaticNumber = 2 := by
  let G := SimpleGraph.starGraph (0 : Fin n); let L : Finset (Fin n) := Finset.univ.erase 0
  have h1L : (⟨1, by omega⟩ : Fin n) ∈ L :=
    Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP, hcard⟩ := SimpleGraph.exists_isDomaticPartition_card_eq_domaticNumber G
    rw [← hcard]
    let A₀ := P.part (0 : Fin n)
    have hA₀ : A₀ ∈ P.parts := P.part_mem.mpr (Finset.mem_univ 0)
    have h0A₀ : (0 : Fin n) ∈ A₀ := P.mem_part (Finset.mem_univ 0)
    have herase_le : (P.parts.erase A₀).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun B hB C hC ↦ ?_
      have hBP : B ∈ P.parts := Finset.mem_of_mem_erase hB
      have hCP : C ∈ P.parts := Finset.mem_of_mem_erase hC
      let v₁ : Fin n := ⟨1, by omega⟩
      have hv₁_mem : ∀ {X : Finset (Fin n)}, X ∈ P.parts.erase A₀ → v₁ ∈ X := fun hX ↦ by
        have hXP : _ ∈ P.parts := Finset.mem_of_mem_erase hX
        have h0notX : (0 : Fin n) ∉ _ :=
          Finset.disjoint_right.mp (P.disjoint hXP hA₀ (Finset.mem_erase.mp hX).1) h0A₀
        by_contra hnot
        obtain ⟨u, huX, hadj⟩ :=
          (G.isDominatingSet_iff (_ : Set (Fin n))).mp
            ((SimpleGraph.isDomaticPartition_iff G P).mp hP _ hXP) v₁ hnot
        exact (SimpleGraph.starGraph_adj.mp hadj).2.elim (by simp [v₁, Fin.ext_iff])
          fun hu0 ↦ h0notX (hu0 ▸ huX)
      by_contra hBC
      exact Finset.disjoint_left.mp (P.disjoint hBP hCP hBC) (hv₁_mem hB) (hv₁_mem hC)
    have hc := Finset.card_erase_add_one hA₀; omega
  · let parts : Finset (Finset (Fin n)) := {{0}, L}
    have h0L_ne : ({(0 : Fin n)} : Finset (Fin n)) ≠ L := fun heq ↦
      Finset.notMem_erase 0 Finset.univ (heq ▸ Finset.mem_singleton_self 0)
    let P := mkFinpartitionUniv parts
      (pairwiseDisjoint_pair
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ)))
      (fun v ↦ by
        by_cases hv : v = 0
        · subst hv; exact ⟨{0}, by simp [parts], Finset.mem_singleton_self 0⟩
        · exact ⟨L, by simp [parts], Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩)
      (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
        [exact Finset.singleton_nonempty 0;
         (rw [Finset.mem_singleton.mp hX]; exact ⟨⟨1, by omega⟩, h1L⟩)])
    have hP : G.IsDomaticPartition P := by
      refine (SimpleGraph.isDomaticPartition_iff G P).mpr fun X hX ↦ ?_; change X ∈ parts at hX
      rcases Finset.mem_insert.mp hX with rfl | hX
      · rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal]
        exact SimpleGraph.isUniversal_starGraph_self
      · rw [Finset.mem_singleton.mp hX, SimpleGraph.isDominatingSet_iff]; intro u hu
        have hu0 : u = 0 := by
          by_contra hne; exact hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩)
        subst hu0; exact ⟨⟨1, by omega⟩, h1L, by simp [G, Fin.ext_iff]⟩
    have hle : parts.card ≤ G.domaticNumber :=
      SimpleGraph.card_le_domaticNumber_of_isDomaticPartition hP
    rwa [Finset.card_pair h0L_ne] at hle

/-- For `3 ≤ n`, the star graph `SimpleGraph.starGraph (0 : Fin n)` has coalition count `1`. -/
theorem coalitionCount_starGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    coalitionCount (SimpleGraph.starGraph (0 : Fin n)) = 1 := by
  let G := SimpleGraph.starGraph (0 : Fin n)
  refine le_antisymm ?_ ?_
  · refine coalitionCount_le_one_of_union_eq G (Finset.univ.erase 0) fun {X Y} hc ↦ ?_
    have h0dom : G.IsDominatingSet ({(0 : Fin n)} : Set (Fin n)) :=
      (isDominatingSet_singleton_iff_isUniversal G 0).mpr SimpleGraph.isUniversal_starGraph_self
    have h0X : (0 : Fin n) ∉ X := fun h0 ↦
      hc.not_isDominatingSet_left (h0dom.mono (Set.singleton_subset_iff.mpr h0))
    have h0Y : (0 : Fin n) ∉ Y := fun h0 ↦
      hc.not_isDominatingSet_right (h0dom.mono (Set.singleton_subset_iff.mpr h0))
    ext v; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hv ↦ ?_, fun hv0 ↦ ?_⟩
    · rintro rfl; exact hv.elim h0X h0Y
    · by_contra hnot
      have hnot' : v ∉ (X : Set (Fin n)) ∪ Y := by simpa using hnot
      obtain ⟨u, hu, hadj⟩ := (G.isDominatingSet_iff _).mp hc.isDominatingSet_union v hnot'
      exact (SimpleGraph.starGraph_adj.mp hadj).2.elim hv0 fun hu0 ↦ by
        subst hu0; exact hu.elim h0X h0Y
  · have hbound := domaticNumber_sub_universalVerts_le_coalitionCount
      (forall_not_isIsolated_starGraph (n := n) (by omega))
    rw [domaticNumber_starGraph (by omega), universalVerts_ncard_starGraph hn] at hbound
    exact hbound

/-- Sharpness of `domaticNumber_sub_universalVerts_le_coalitionCount` on stars $K_{1, n-1}$
(`3 ≤ n`): `domaticNumber - universalVerts.ncard = 2 - 1 = 1 = coalitionCount`. -/
theorem domaticNumber_sub_universalVerts_eq_coalitionCount_starGraph {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) :
    (SimpleGraph.starGraph (0 : Fin n)).domaticNumber -
        (SimpleGraph.starGraph (0 : Fin n)).universalVerts.ncard =
      coalitionCount (SimpleGraph.starGraph (0 : Fin n)) := by
  rw [domaticNumber_starGraph (by omega), universalVerts_ncard_starGraph hn,
    coalitionCount_starGraph hn]

/-- On the complete graph `(⊤ : SimpleGraph (Fin n))` with `2 ≤ n`, no vertex is isolated. -/
theorem forall_not_isIsolated_top {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsIsolated v := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  exact (SimpleGraph.IsUniversal.top (v := v)).not_isIsolated v

/-- Every vertex of `(⊤ : SimpleGraph (Fin n))` is universal, so `universalVerts.ncard = n`. -/
theorem universalVerts_ncard_top (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).universalVerts.ncard = n := by
  have heq : (⊤ : SimpleGraph (Fin n)).universalVerts = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ SimpleGraph.IsUniversal.top
  rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Sharpness of `domaticNumber_sub_universalVerts_le_coalitionCount` on complete graphs $K_n$:
`domaticNumber - universalVerts.ncard = n - n = 0 = coalitionCount`. -/
theorem domaticNumber_sub_universalVerts_eq_coalitionCount_top (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).domaticNumber -
        (⊤ : SimpleGraph (Fin n)).universalVerts.ncard =
      coalitionCount (⊤ : SimpleGraph (Fin n)) := by
  rw [SimpleGraph.domaticNumber_top, Fintype.card_fin, universalVerts_ncard_top, Nat.sub_self,
    coalitionCount_top]

end DomaticBound

/-! ### 3. Independence-Number Characterization of Unit Coalition Count -/

section IndepNumCharacterization

variable {V : Type*}

private lemma indepNum_le_card_sub_universalVerts [Fintype V] {G : SimpleGraph V}
    (hlt : G.universalVerts.ncard < Fintype.card V) :
    G.indepNum ≤ Fintype.card V - G.universalVerts.ncard := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum; rw [← hs.2, ← card_nonUniversalFinset]
  by_cases hdisj : Disjoint s (universalFinset G)
  · exact Finset.card_le_card ((disjoint_universalFinset_iff_subset G).mp hdisj)
  · obtain ⟨u, hus, huU⟩ := Finset.not_disjoint_iff.mp hdisj
    have hu_univ : G.IsUniversal u := (mem_universalFinset_iff G).mp huU
    have hs_sub : s ⊆ {u} := fun v hvs ↦ Finset.mem_singleton.mpr <| by
      by_contra hvu; exact hs.1 hus hvs (Ne.symm hvu) (hu_univ (Ne.symm hvu))
    have hs_le1 : s.card ≤ 1 := (Finset.card_le_card hs_sub).trans_eq (Finset.card_singleton u)
    have hR_pos : 1 ≤ (nonUniversalFinset G).card := by rw [card_nonUniversalFinset]; omega
    omega

private lemma indepNum_eq_card_sub_universalVerts_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hR2 : 2 ≤ (nonUniversalFinset G).card) :
    G.indepNum = Fintype.card V - G.universalVerts.ncard ↔
      G.IsIndepSet (nonUniversalFinset G : Set V) := by
  have hlt : G.universalVerts.ncard < Fintype.card V := by
    have := card_nonUniversalFinset G; have := universalVerts_ncard_le_card G; omega
  refine ⟨fun heq ↦ ?_, fun hindep ↦ ?_⟩
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hs_card : s.card = (nonUniversalFinset G).card := by
      rw [hs.2, heq, card_nonUniversalFinset]
    have hdisj : Disjoint s (universalFinset G) := by
      by_contra hnd; obtain ⟨u, hus, huU⟩ := Finset.not_disjoint_iff.mp hnd
      have hu_univ : G.IsUniversal u := (mem_universalFinset_iff G).mp huU
      have hs_sub : s ⊆ {u} := fun v hvs ↦ Finset.mem_singleton.mpr <| by
        by_contra hvu; exact hs.1 hus hvs (Ne.symm hvu) (hu_univ (Ne.symm hvu))
      have hs_le1 : s.card ≤ 1 := (Finset.card_le_card hs_sub).trans_eq (Finset.card_singleton u)
      omega
    exact (Finset.eq_of_subset_of_card_le ((disjoint_universalFinset_iff_subset G).mp hdisj)
      (by omega)) ▸ hs.1
  · exact le_antisymm (indepNum_le_card_sub_universalVerts hlt)
      ((card_nonUniversalFinset G) ▸ hindep.card_le_indepNum)

private lemma coalitionCount_eq_one_of_isIndepSet_nonUniversal [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hR2 : 2 ≤ (nonUniversalFinset G).card)
    (hindep : G.IsIndepSet (nonUniversalFinset G : Set V)) :
    coalitionCount G = 1 := by
  have hdom_iff : ∀ {S : Finset V}, S ⊆ nonUniversalFinset G →
      (G.IsDominatingSet (S : Set V) ↔ S = nonUniversalFinset G) := fun {S} hS ↦ by
    refine ⟨fun hdom ↦ Finset.Subset.antisymm hS fun r hrR ↦ ?_, fun hSR ↦ ?_⟩
    · by_contra hrS
      obtain ⟨v, hvS, hadj⟩ := (G.isDominatingSet_iff (S : Set V)).mp hdom r hrS
      exact hindep hrR (hS hvS) (G.ne_of_adj hadj) hadj
    · subst hSR; rw [SimpleGraph.isDominatingSet_iff]; intro u hu
      have hu_univ : G.IsUniversal u := by
        by_contra hnu; exact hu ((mem_nonUniversalFinset_iff G).mpr hnu)
      obtain ⟨r, hrR⟩ := Finset.card_pos.mp (by omega : 0 < (nonUniversalFinset G).card)
      exact ⟨r, hrR, hu_univ fun heq ↦ hu (heq ▸ hrR)⟩
  refine le_antisymm ?_ ?_
  · refine coalitionCount_le_one_of_union_eq G (nonUniversalFinset G) fun {X Y} hc ↦ ?_
    have hsubR : ∀ {Z : Finset V}, ¬ G.IsDominatingSet (Z : Set V) → Z ⊆ nonUniversalFinset G :=
      fun hnZ v hvZ ↦ (mem_nonUniversalFinset_iff G).mpr fun hvU ↦ hnZ <|
        ((isDominatingSet_singleton_iff_isUniversal G v).mpr hvU).mono
          (Set.singleton_subset_iff.mpr hvZ)
    exact (hdom_iff (Finset.union_subset
      (hsubR hc.not_isDominatingSet_left) (hsubR hc.not_isDominatingSet_right))).mp
      (by simpa [Finset.coe_union] using hc.isDominatingSet_union)
  · obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < (nonUniversalFinset G).card)
    let S₁ : Finset V := {r₀}
    let S₂ : Finset V := (nonUniversalFinset G).erase r₀
    have hS₂_card : S₂.card = (nonUniversalFinset G).card - 1 := Finset.card_erase_of_mem hr₀
    have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
    have hdisj12 : Disjoint S₁ S₂ :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase r₀ _)
    have hunion12 : S₁ ∪ S₂ = nonUniversalFinset G := by
      rw [Finset.singleton_union, Finset.insert_erase hr₀]
    have hnS₁ : ¬ G.IsDominatingSet (S₁ : Set V) := fun h ↦ by
      have := congrArg Finset.card ((hdom_iff (Finset.singleton_subset_iff.mpr hr₀)).mp h)
      rw [Finset.card_singleton] at this; omega
    have hnS₂ : ¬ G.IsDominatingSet (S₂ : Set V) := fun h ↦ by
      have := congrArg Finset.card ((hdom_iff (Finset.erase_subset r₀ _)).mp h)
      rw [hS₂_card] at this; omega
    have hcoal12 : G.IsCoalition (S₁ : Set V) (S₂ : Set V) :=
      (G.isCoalition_iff _ _).mpr ⟨Finset.disjoint_coe.mpr hdisj12, hnS₁, hnS₂,
        by rw [← Finset.coe_union, hunion12]; exact (hdom_iff Finset.Subset.rfl).mpr rfl⟩
    let 𝒮 : Finset (Finset V) := {S₁, S₂}
    obtain ⟨π, hπ, hmem_coal⟩ := exists_coalitionPartition_extendUniversal G 𝒮
      (pairwiseDisjoint_pair hdisj12)
      (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
        [exact Finset.singleton_subset_iff.mpr hr₀;
         (rw [Finset.mem_singleton.mp hX]; exact Finset.erase_subset r₀ _)])
      (fun r hr ↦ (Finset.mem_union.mp (hunion12 ▸ hr)).elim
        (fun h ↦ ⟨S₁, by simp [𝒮], h⟩) fun h ↦ ⟨S₂, by simp [𝒮], h⟩)
      (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
        [exact Finset.singleton_nonempty r₀; (rw [Finset.mem_singleton.mp hX]; exact hS₂_ne)])
      (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
        [exact hnS₁; (rw [Finset.mem_singleton.mp hX]; exact hnS₂)])
      (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
        [exact ⟨S₂, by simp [𝒮], hcoal12⟩;
         (rw [Finset.mem_singleton.mp hX]; exact ⟨S₁, by simp [𝒮], hcoal12.symm⟩)])
    calc
      1 ≤ (coalitionsInPartition G π).card :=
          Finset.card_pos.mpr ⟨{S₁, S₂}, hmem_coal S₁ (by simp [𝒮]) S₂ (by simp [𝒮]) hcoal12⟩
      _ = partitionCoalitionCount G π := (partitionCoalitionCount_def G π).symm
      _ ≤ coalitionCount G := partitionCoalitionCount_le_coalitionCount hπ

private lemma two_le_coalitionCount_of_extendUniversal [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {𝒮 : Finset (Finset V)}
    (hdisj : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, X ≠ Y → Disjoint X Y)
    (hsub : ∀ A ∈ 𝒮, A ⊆ nonUniversalFinset G)
    (hcover : ∀ r ∈ nonUniversalFinset G, ∃ A ∈ 𝒮, r ∈ A)
    (hne : ∀ A ∈ 𝒮, A.Nonempty) (hnondom : ∀ A ∈ 𝒮, ¬ G.IsDominatingSet (A : Set V))
    (hcoal : ∀ A ∈ 𝒮, ∃ B ∈ 𝒮, G.IsCoalition (A : Set V) (B : Set V))
    {A₁ B₁ A₂ B₂ : Finset V} (hA₁ : A₁ ∈ 𝒮) (hB₁ : B₁ ∈ 𝒮) (hc₁ : G.IsCoalition (A₁ : Set V) B₁)
    (hA₂ : A₂ ∈ 𝒮) (hB₂ : B₂ ∈ 𝒮) (hc₂ : G.IsCoalition (A₂ : Set V) B₂)
    (hne_pair : ({A₁, B₁} : Finset (Finset V)) ≠ {A₂, B₂}) :
    2 ≤ coalitionCount G := by
  obtain ⟨π, hπ, hmem⟩ :=
    exists_coalitionPartition_extendUniversal G 𝒮 hdisj hsub hcover hne hnondom hcoal
  calc
    2 ≤ (coalitionsInPartition G π).card := Finset.one_lt_card.mpr
        ⟨{A₁, B₁}, hmem A₁ hA₁ B₁ hB₁ hc₁, {A₂, B₂}, hmem A₂ hA₂ B₂ hB₂ hc₂, hne_pair⟩
    _ = partitionCoalitionCount G π := (partitionCoalitionCount_def G π).symm
    _ ≤ coalitionCount G := partitionCoalitionCount_le_coalitionCount hπ

private lemma two_le_coalitionCount_of_split_A₂ [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : V} {A₂ A₃ : Finset V}
    (hxR : x ∈ nonUniversalFinset G) (hA₂_sub : A₂ ⊆ nonUniversalFinset G)
    (hA₃_sub : A₃ ⊆ nonUniversalFinset G) (hA₃_ne : A₃.Nonempty)
    (hx_not_A₂ : x ∉ A₂) (hdisj_x2 : Disjoint ({x} : Finset V) A₂)
    (hdisj_x3 : Disjoint ({x} : Finset V) A₃) (hdisj_23 : Disjoint A₂ A₃)
    (hunion_R : ({x} : Finset V) ∪ A₂ ∪ A₃ = nonUniversalFinset G)
    (hn_x : ¬ G.IsDominatingSet (({x} : Finset V) : Set V))
    (hn_A₃ : ¬ G.IsDominatingSet (A₃ : Set V))
    (hcoal_x3 : G.IsCoalition (({x} : Finset V) : Set V) (A₃ : Set V))
    {ℱ : Finset (Finset V)} {C₁ C₂ : Finset V} (hC₁ : C₁ ∈ ℱ) (hC₂ : C₂ ∈ ℱ)
    (hcoal_C : G.IsCoalition (C₁ : Set V) (C₂ : Set V))
    (hℱ_disj : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, X ≠ Y → Disjoint X Y)
    (hℱ_sub : ∀ X ∈ ℱ, X ⊆ A₂) (hℱ_cover : ∀ a ∈ A₂, ∃ X ∈ ℱ, a ∈ X)
    (hℱ_ne : ∀ X ∈ ℱ, X.Nonempty) (hℱ_nondom : ∀ X ∈ ℱ, ¬ G.IsDominatingSet (X : Set V))
    (hℱ_partner : ∀ X ∈ ℱ, ∃ Y ∈ ℱ, G.IsCoalition (X : Set V) (Y : Set V)) :
    2 ≤ coalitionCount G := by
  let 𝒮 : Finset (Finset V) := insert {x} (insert A₃ ℱ)
  have hx_mem : ({x} : Finset V) ∈ 𝒮 := Finset.mem_insert_self _ _
  have h3_mem : A₃ ∈ 𝒮 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hC₁_mem : C₁ ∈ 𝒮 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC₁)
  have hC₂_mem : C₂ ∈ 𝒮 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC₂)
  have hdisj_3ℱ : ∀ X ∈ insert A₃ ℱ, ∀ Y ∈ insert A₃ ℱ, X ≠ Y → Disjoint X Y :=
    pairwiseDisjoint_insert (fun X hX ↦ hdisj_23.symm.mono_right (hℱ_sub X hX)) hℱ_disj
  have hdisj_𝒮 : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, X ≠ Y → Disjoint X Y :=
    pairwiseDisjoint_insert (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hXℱ <;>
      [exact hdisj_x3; exact hdisj_x2.mono_right (hℱ_sub X hXℱ)]) hdisj_3ℱ
  refine two_le_coalitionCount_of_extendUniversal hdisj_𝒮
    (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
      [exact Finset.singleton_subset_iff.mpr hxR;
       (rcases Finset.mem_insert.mp hX with rfl | hXℱ <;>
         [exact hA₃_sub; exact (hℱ_sub X hXℱ).trans hA₂_sub])])
    (fun r hr ↦ by
      rcases Finset.mem_union.mp (hunion_R ▸ hr) with hr12 | hr3
      · rcases Finset.mem_union.mp hr12 with hr1 | hr2
        · exact ⟨{x}, hx_mem, hr1⟩
        · obtain ⟨X, hXℱ, hrX⟩ := hℱ_cover r hr2
          exact ⟨X, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hXℱ), hrX⟩
      · exact ⟨A₃, h3_mem, hr3⟩)
    (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
      [exact Finset.singleton_nonempty x;
       (rcases Finset.mem_insert.mp hX with rfl | hXℱ <;> [exact hA₃_ne; exact hℱ_ne X hXℱ])])
    (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
      [exact hn_x; (rcases Finset.mem_insert.mp hX with rfl | hXℱ <;>
        [exact hn_A₃; exact hℱ_nondom X hXℱ])])
    (fun X hX ↦ by
      rcases Finset.mem_insert.mp hX with rfl | hX
      · exact ⟨A₃, h3_mem, hcoal_x3⟩
      · rcases Finset.mem_insert.mp hX with rfl | hXℱ
        · exact ⟨{x}, hx_mem, hcoal_x3.symm⟩
        · obtain ⟨Y, hYℱ, hcoalY⟩ := hℱ_partner X hXℱ
          exact ⟨Y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hYℱ), hcoalY⟩)
    hC₁_mem hC₂_mem hcoal_C hx_mem h3_mem hcoal_x3 ?_
  intro heq
  have hxmem : ({x} : Finset V) ∈ ({C₁, C₂} : Finset (Finset V)) :=
    heq.symm ▸ Finset.mem_insert_self {x} {A₃}
  rcases Finset.mem_insert.mp hxmem with h1 | h2 <;>
    [exact hx_not_A₂ (hℱ_sub C₁ hC₁ (h1 ▸ Finset.mem_singleton_self x));
     exact hx_not_A₂ (hℱ_sub C₂ hC₂ ((Finset.mem_singleton.mp h2) ▸ Finset.mem_singleton_self x))]

private lemma two_le_coalitionCount_of_not_isIndepSet_nonUniversal [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hR2 : 2 ≤ (nonUniversalFinset G).card)
    (hnot_indep : ¬ G.IsIndepSet (nonUniversalFinset G : Set V)) :
    2 ≤ coalitionCount G := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le (by omega : 1 < (nonUniversalFinset G).card)
      (nonUniversalFinset G).card_le_univ)
  rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot_indep; push Not at hnot_indep
  obtain ⟨x, hxR, y, hyR, _, hxy_adj⟩ := hnot_indep
  let A₂ : Finset V := (nonUniversalFinset G).filter fun z ↦ G.Adj x z
  let A₃ : Finset V := nonUniversalFinset G \ insert x A₂
  have hyA₂ : y ∈ A₂ := Finset.mem_filter.mpr ⟨hyR, hxy_adj⟩
  have hA₂_ne : A₂.Nonempty := ⟨y, hyA₂⟩
  have hx_not_A₂ : x ∉ A₂ := fun hx ↦ G.loopless.irrefl x (Finset.mem_filter.mp hx).2
  have hA₂_sub : A₂ ⊆ nonUniversalFinset G := Finset.filter_subset _ _
  have hA₃_sub : A₃ ⊆ nonUniversalFinset G := Finset.sdiff_subset
  have hA₃_ne : A₃.Nonempty := by
    have hx_not_univ : ¬ G.IsUniversal x := (mem_nonUniversalFinset_iff G).mp hxR
    simp only [SimpleGraph.IsUniversal, not_forall, exists_prop] at hx_not_univ
    obtain ⟨z, hxz, hnot_adj⟩ := hx_not_univ
    have hzR : z ∈ nonUniversalFinset G := (mem_nonUniversalFinset_iff G).mpr fun hzU ↦
      hnot_adj (hzU hxz.symm).symm
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hzR, by simp [A₂, Ne.symm hxz, hnot_adj]⟩⟩
  have hx_not_A₃ : x ∉ A₃ := fun hx ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_self x A₂)
  have hdisj_23 : Disjoint A₂ A₃ := Finset.disjoint_sdiff.mono_left (Finset.subset_insert x A₂)
  have hdisj_x2 : Disjoint ({x} : Finset V) A₂ := Finset.disjoint_singleton_left.mpr hx_not_A₂
  have hdisj_x3 : Disjoint ({x} : Finset V) A₃ := Finset.disjoint_singleton_left.mpr hx_not_A₃
  have hunion_R : ({x} : Finset V) ∪ A₂ ∪ A₃ = nonUniversalFinset G := by
    rw [Finset.singleton_union]
    exact Finset.union_sdiff_of_subset (Finset.insert_subset hxR hA₂_sub)
  have hn_x : ¬ G.IsDominatingSet (({x} : Finset V) : Set V) := by
    rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal]
    exact (mem_nonUniversalFinset_iff G).mp hxR
  have hn_A₃ : ¬ G.IsDominatingSet (A₃ : Set V) := by
    rw [SimpleGraph.isDominatingSet_iff]; push Not
    exact ⟨x, hx_not_A₃, fun z hzA₃ hadj ↦ (Finset.mem_sdiff.mp hzA₃).2
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hA₃_sub hzA₃, hadj⟩))⟩
  have hdom_x3 : G.IsDominatingSet ((({x} ∪ A₃ : Finset V) : Set V)) := by
    rw [SimpleGraph.isDominatingSet_iff]; intro w hw
    by_cases hwR : w ∈ nonUniversalFinset G
    · have hwA₂ : w ∈ A₂ := by
        have hw_all : w ∈ ({x} : Finset V) ∪ A₂ ∪ A₃ := hunion_R.symm ▸ hwR
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hw
        rcases Finset.mem_union.mp hw_all with h12 | h3
        · exact (Finset.mem_union.mp h12).elim (fun h1 ↦ absurd (Or.inl h1) hw) id
        · exact absurd (Or.inr h3) hw
      exact ⟨x, Finset.mem_union_left _ (Finset.mem_singleton_self x),
        (Finset.mem_filter.mp hwA₂).2.symm⟩
    · have hwU : G.IsUniversal w := by
        by_contra hnw; exact hwR ((mem_nonUniversalFinset_iff G).mpr hnw)
      exact ⟨x, Finset.mem_union_left _ (Finset.mem_singleton_self x),
        hwU fun heq ↦ hwR (heq ▸ hxR)⟩
  have hcoal_x3 : G.IsCoalition (({x} : Finset V) : Set V) (A₃ : Set V) :=
    (G.isCoalition_iff _ _).mpr
      ⟨Finset.disjoint_coe.mpr hdisj_x3, hn_x, hn_A₃, by simpa [Finset.coe_union] using hdom_x3⟩
  have hdom_23 : G.IsDominatingSet (((A₂ ∪ A₃ : Finset V) : Set V)) := by
    rw [SimpleGraph.isDominatingSet_iff]; intro w hw
    by_cases hwR : w ∈ nonUniversalFinset G
    · have hwx : w = x := by
        have hw_all : w ∈ ({x} : Finset V) ∪ A₂ ∪ A₃ := hunion_R.symm ▸ hwR
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hw
        rcases Finset.mem_union.mp hw_all with h12 | h3
        · exact (Finset.mem_union.mp h12).elim Finset.mem_singleton.mp
            fun h2 ↦ absurd (Or.inl h2) hw
        · exact absurd (Or.inr h3) hw
      subst hwx; exact ⟨y, Finset.mem_union_left _ hyA₂, hxy_adj⟩
    · have hwU : G.IsUniversal w := by
        by_contra hnw; exact hwR ((mem_nonUniversalFinset_iff G).mpr hnw)
      exact ⟨y, Finset.mem_union_left _ hyA₂, hwU fun heq ↦ hwR (heq ▸ hyR)⟩
  by_cases hA₂_dom : ¬ G.IsDominatingSet (A₂ : Set V)
  · have hcoal_23 : G.IsCoalition (A₂ : Set V) (A₃ : Set V) :=
      (G.isCoalition_iff _ _).mpr ⟨Finset.disjoint_coe.mpr hdisj_23, hA₂_dom, hn_A₃,
        by simpa [Finset.coe_union] using hdom_23⟩
    let 𝒮 : Finset (Finset V) := {{x}, A₂, A₃}
    have hx_mem : ({x} : Finset V) ∈ 𝒮 := by simp [𝒮]
    have h2_mem : A₂ ∈ 𝒮 := by simp [𝒮]
    have h3_mem : A₃ ∈ 𝒮 := by simp [𝒮]
    refine two_le_coalitionCount_of_extendUniversal
      (pairwiseDisjoint_three hdisj_x2 hdisj_x3 hdisj_23)
      (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
        [exact Finset.singleton_subset_iff.mpr hxR;
         (rcases Finset.mem_insert.mp hX with rfl | hX <;>
           [exact hA₂_sub; (rw [Finset.mem_singleton.mp hX]; exact hA₃_sub)])])
      (fun r hr ↦ by
        rcases Finset.mem_union.mp (hunion_R ▸ hr) with hr12 | hr3
        · rcases Finset.mem_union.mp hr12 with hr1 | hr2 <;>
            [exact ⟨{x}, hx_mem, hr1⟩; exact ⟨A₂, h2_mem, hr2⟩]
        · exact ⟨A₃, h3_mem, hr3⟩)
      (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
        [exact Finset.singleton_nonempty x;
         (rcases Finset.mem_insert.mp hX with rfl | hX <;>
           [exact hA₂_ne; (rw [Finset.mem_singleton.mp hX]; exact hA₃_ne)])])
      (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
        [exact hn_x; (rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact hA₂_dom; (rw [Finset.mem_singleton.mp hX]; exact hn_A₃)])])
      (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
        [exact ⟨A₃, h3_mem, hcoal_x3⟩; (rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact ⟨A₃, h3_mem, hcoal_23⟩;
           (rw [Finset.mem_singleton.mp hX]; exact ⟨{x}, hx_mem, hcoal_x3.symm⟩)])])
      hx_mem h3_mem hcoal_x3 h2_mem h3_mem hcoal_23 ?_
    intro heq
    have hxmem : ({x} : Finset V) ∈ ({A₂, A₃} : Finset (Finset V)) :=
      heq ▸ Finset.mem_insert_self {x} {A₃}
    rcases Finset.mem_insert.mp hxmem with h1 | h2 <;>
      [exact hx_not_A₂ (h1 ▸ Finset.mem_singleton_self x);
       exact hx_not_A₃ ((Finset.mem_singleton.mp h2) ▸ Finset.mem_singleton_self x)]
  · push Not at hA₂_dom
    obtain ⟨M₁, M₂, hM₁_ne, hM₂_ne, hdisj_M, hM_sub_A₂, hcoal_M⟩ :=
      exists_sub_coalition_of_isDominatingSet hA₂_dom hA₂_sub
    let D : Finset V := A₂ \ (M₁ ∪ M₂)
    have hdisj_MD : Disjoint (M₁ ∪ M₂) D := Finset.disjoint_sdiff
    by_cases hD_dom : G.IsDominatingSet (D : Set V)
    · have hiso : ∀ v : V, ¬ G.IsIsolated v := fun v ↦ by
        rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
        by_cases hvM : v ∈ M₁ ∪ M₂
        · obtain ⟨w, _, hadj⟩ := (G.isDominatingSet_iff (D : Set V)).mp hD_dom v
            (Finset.disjoint_left.mp hdisj_MD hvM)
          exact ⟨w, hadj⟩
        · obtain ⟨w, _, hadj⟩ := (G.isDominatingSet_iff _).mp hcoal_M.isDominatingSet_union v
            (by simpa using hvM)
          exact ⟨w, hadj⟩
      let M : Finset V := M₁ ∪ M₂; let M' : Finset V := nonUniversalFinset G \ M
      have hx_in_M' : x ∈ M' := Finset.mem_sdiff.mpr ⟨hxR, fun hxM ↦ hx_not_A₂ (hM_sub_A₂ hxM)⟩
      have hMM'_ne : M ≠ M' := fun heq ↦
        Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint M M')
          (heq.symm ▸ hx_in_M') hx_in_M'
      obtain ⟨P_d, hPd_dom, hPd_card⟩ := exists_domaticPartition_extendUniversal G {M, M'}
        (pairwiseDisjoint_pair Finset.disjoint_sdiff)
        (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact hM_sub_A₂.trans hA₂_sub;
           (rw [Finset.mem_singleton.mp hX]; exact Finset.sdiff_subset)])
        (fun r hr ↦ by by_cases hrM : r ∈ M <;>
          [exact ⟨M, by simp, hrM⟩; exact ⟨M', by simp, Finset.mem_sdiff.mpr ⟨hr, hrM⟩⟩])
        (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
          [exact hM₁_ne.mono Finset.subset_union_left;
           (rw [Finset.mem_singleton.mp hX]; exact ⟨x, hx_in_M'⟩)])
        (fun X hX ↦ by
          rcases Finset.mem_insert.mp hX with rfl | hX
          · simpa [M, Finset.coe_union] using hcoal_M.isDominatingSet_union
          · rw [Finset.mem_singleton.mp hX]
            exact hD_dom.mono fun z hz ↦ Finset.mem_sdiff.mpr
              ⟨hA₂_sub (Finset.sdiff_subset hz), (Finset.mem_sdiff.mp hz).2⟩)
      rw [Finset.card_pair hMM'_ne] at hPd_card
      have hdom_ge : G.universalVerts.ncard + 2 ≤ G.domaticNumber :=
        hPd_card ▸ SimpleGraph.card_le_domaticNumber_of_isDomaticPartition hPd_dom
      have hbound := domaticNumber_sub_universalVerts_le_coalitionCount hiso; omega
    · by_cases hM₂D : ¬ G.IsDominatingSet ((M₂ ∪ D : Finset V) : Set V)
      · let M₂' : Finset V := M₂ ∪ D
        have hdisj_M' : Disjoint M₁ M₂' :=
          Finset.disjoint_union_right.mpr ⟨hdisj_M, hdisj_MD.mono_left Finset.subset_union_left⟩
        have hunion_M' : M₁ ∪ M₂' = A₂ := by
          dsimp only [M₂', D]; rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hM_sub_A₂]
        have hcoal_M' : G.IsCoalition (M₁ : Set V) (M₂' : Set V) :=
          (G.isCoalition_iff _ _).mpr ⟨Finset.disjoint_coe.mpr hdisj_M',
            hcoal_M.not_isDominatingSet_left, hM₂D, by rwa [← Finset.coe_union, hunion_M']⟩
        refine two_le_coalitionCount_of_split_A₂ hxR hA₂_sub hA₃_sub hA₃_ne hx_not_A₂
          hdisj_x2 hdisj_x3 hdisj_23 hunion_R hn_x hn_A₃ hcoal_x3
          (ℱ := {M₁, M₂'}) (by simp) (by simp) hcoal_M'
          (pairwiseDisjoint_pair hdisj_M')
          (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
            [exact Finset.subset_union_left.trans hM_sub_A₂;
             (rw [Finset.mem_singleton.mp hX]; exact hunion_M' ▸ Finset.subset_union_right)])
          (fun a ha ↦ (Finset.mem_union.mp (hunion_M' ▸ ha)).elim
            (fun h ↦ ⟨M₁, by simp, h⟩) fun h ↦ ⟨M₂', by simp, h⟩)
          (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
            [exact hM₁_ne;
             (rw [Finset.mem_singleton.mp hX]; exact hM₂_ne.mono Finset.subset_union_left)])
          (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
            [exact hcoal_M'.not_isDominatingSet_left;
             (rw [Finset.mem_singleton.mp hX]; exact hcoal_M'.not_isDominatingSet_right)])
          (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
            [exact ⟨M₂', by simp, hcoal_M'⟩;
             (rw [Finset.mem_singleton.mp hX]; exact ⟨M₁, by simp, hcoal_M'.symm⟩)])
      · push Not at hM₂D
        have hD_ne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hD0 ↦
          hcoal_M.not_isDominatingSet_right (by simpa [hD0] using hM₂D)
        have hcoal_M₂D : G.IsCoalition (D : Set V) (M₂ : Set V) :=
          (G.isCoalition_iff _ _).mpr
            ⟨Finset.disjoint_coe.mpr (hdisj_MD.mono_left Finset.subset_union_right).symm,
              hD_dom, hcoal_M.not_isDominatingSet_right,
              by simpa [Finset.coe_union, Set.union_comm] using hM₂D⟩
        refine two_le_coalitionCount_of_split_A₂ hxR hA₂_sub hA₃_sub hA₃_ne hx_not_A₂
          hdisj_x2 hdisj_x3 hdisj_23 hunion_R hn_x hn_A₃ hcoal_x3
          (ℱ := {M₁, M₂, D}) (by simp) (by simp) hcoal_M
          (pairwiseDisjoint_three hdisj_M (hdisj_MD.mono_left Finset.subset_union_left)
            (hdisj_MD.mono_left Finset.subset_union_right))
          (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
            [exact Finset.subset_union_left.trans hM_sub_A₂;
             (rcases Finset.mem_insert.mp hX with rfl | hX <;>
               [exact Finset.subset_union_right.trans hM_sub_A₂;
                (rw [Finset.mem_singleton.mp hX]; exact Finset.sdiff_subset)])])
          (fun a ha ↦ by
            by_cases ha1 : a ∈ M₁
            · exact ⟨M₁, by simp, ha1⟩
            · by_cases ha2 : a ∈ M₂
              · exact ⟨M₂, by simp, ha2⟩
              · exact ⟨D, by simp, Finset.mem_sdiff.mpr ⟨ha, by simp [ha1, ha2]⟩⟩)
          (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
            [exact hM₁_ne; (rcases Finset.mem_insert.mp hX with rfl | hX <;>
              [exact hM₂_ne; (rw [Finset.mem_singleton.mp hX]; exact hD_ne)])])
          (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
            [exact hcoal_M.not_isDominatingSet_left;
             (rcases Finset.mem_insert.mp hX with rfl | hX <;>
               [exact hcoal_M.not_isDominatingSet_right;
                (rw [Finset.mem_singleton.mp hX]; exact hD_dom)])])
          (fun X hX ↦ by rcases Finset.mem_insert.mp hX with rfl | hX <;>
            [exact ⟨M₂, by simp, hcoal_M⟩; (rcases Finset.mem_insert.mp hX with rfl | hX <;>
              [exact ⟨M₁, by simp, hcoal_M.symm⟩;
               (rw [Finset.mem_singleton.mp hX]; exact ⟨M₂, by simp, hcoal_M₂D⟩)])])

/-- A nonempty finite graph `G` has coalition count `1` if and only if its independence number
`G.indepNum` equals `Fintype.card V - G.universalVerts.ncard`. -/
theorem coalitionCount_eq_one_iff_indepNum_eq [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    coalitionCount G = 1 ↔ G.indepNum = Fintype.card V - G.universalVerts.ncard := by
  classical
  have hne1 : (nonUniversalFinset G).card ≠ 1 := by
    rw [card_nonUniversalFinset]
    have := universalVerts_ncard_le_card G; have := universalVerts_ncard_ne_card_sub_one G
    have : 1 ≤ Fintype.card V := Fintype.card_pos; omega
  by_cases hR0 : (nonUniversalFinset G).card = 0
  · have hsub0 : Fintype.card V - G.universalVerts.ncard = 0 := by rwa [← card_nonUniversalFinset]
    have hG_top : G = ⊤ := SimpleGraph.eq_top_iff_forall_isUniversal.mpr fun v ↦ by
      by_contra hnv
      have hv : v ∈ nonUniversalFinset G := (mem_nonUniversalFinset_iff G).mpr hnv
      rw [Finset.card_eq_zero.mp hR0] at hv; exact Finset.notMem_empty v hv
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hindep_v0 : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
    have hindep1 : 1 ≤ G.indepNum := Finset.card_singleton v₀ ▸ hindep_v0.card_le_indepNum
    have hc0 : coalitionCount G = 0 := by rw [hG_top, coalitionCount_top]
    omega
  · have hR2 : 2 ≤ (nonUniversalFinset G).card := by omega
    rw [indepNum_eq_card_sub_universalVerts_iff hR2]
    refine ⟨fun hc1 ↦ ?_, coalitionCount_eq_one_of_isIndepSet_nonUniversal hR2⟩
    by_contra hnot; have h2 := two_le_coalitionCount_of_not_isIndepSet_nonUniversal hR2 hnot; omega

end IndepNumCharacterization

/-! ### 4. Structural Characterization of Unit Coalition Count and Boundary Counterexamples -/

section StructuralCharacterization

variable {V W : Type*}

private def sumOfIsEmptyRight [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G ⊕g H ≃g G where
  toFun | .inl u => u | .inr w => isEmptyElim w
  invFun := Sum.inl
  left_inv | .inl _ => rfl | .inr w => isEmptyElim w
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | w <;>
      [rcases y with v | w' <;> [simp; exact isEmptyElim w']; exact isEmptyElim w]

/-- Boundary counterexample at `p = 0, q = 0` (`f = n`): on `G = (⊤ : SimpleGraph (Fin 3))`,
`G.universalVerts.ncard = 3`, `3 + 0 + 0 = 3`, and
`G ≃g ((⊤ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 0))) ⊕g (⊥ : SimpleGraph (Fin 0))`,
while `coalitionCount G = 0 ≠ 1`. -/
theorem not_coalitionCount_eq_one_top_fin_three_decomp :
    let G := (⊤ : SimpleGraph (Fin 3))
    G.universalVerts.ncard = 3 ∧ G.universalVerts.ncard + 0 + 0 = Fintype.card (Fin 3) ∧
      Nonempty (G ≃g
        ((⊤ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 0))) ⊕g
          (⊥ : SimpleGraph (Fin 0))) ∧
      coalitionCount G = 0 ∧ coalitionCount G ≠ 1 := by
  intro G
  refine ⟨universalVerts_ncard_top 3, by simp [G, universalVerts_ncard_top], ⟨?_⟩,
    coalitionCount_top, by simp [G]⟩
  exact (SimpleGraph.Iso.joinOfIsEmptyRight (⊤ : SimpleGraph (Fin 3))
    (⊥ : SimpleGraph (Fin 0))).symm.trans (sumOfIsEmptyRight _ (⊥ : SimpleGraph (Fin 0))).symm

private def joinSumOneTwoOnePi :
    Finpartition (Finset.univ : Finset ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)) where
  parts := {{.inr 0}, {.inl (.inl 0)}, {.inl (.inr 0), .inl (.inr 1)}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Boundary counterexample at `(f, p, q) = (1, 2, 1)`: for
`H = ((⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin 1))`,
no vertex of `H` is universal (`H.universalVerts.ncard = 0`) and `2 ≤ coalitionCount H`
(hence `coalitionCount H ≠ 1`). -/
theorem coalitionCount_ne_one_join_sum_one_two_one :
    let H := ((⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))) ⊕g
      (⊥ : SimpleGraph (Fin 1))
    H.universalVerts.ncard = 0 ∧ 2 ≤ coalitionCount H ∧ coalitionCount H ≠ 1 := by
  intro H
  have hU_empty : H.universalVerts = ∅ := by
    ext x; simp only [SimpleGraph.universalVerts, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    intro hx; rcases x with u | w
    · exact SimpleGraph.not_adj_sum_inl_inr u (0 : Fin 1) (hx (by simp))
    · exact SimpleGraph.not_adj_sum_inl_inr (.inl (0 : Fin 1)) w (hx (by simp)).symm
  have hU0 : H.universalVerts.ncard = 0 := by rw [hU_empty, Set.ncard_empty]
  let A : Finset ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) := {.inr 0}
  let B : Finset ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) := {.inl (.inl 0)}
  let C : Finset ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) := {.inl (.inr 0), .inl (.inr 1)}
  have hcAB : H.IsCoalition (A : Set _) (B : Set _) := by decide
  have hcAC : H.IsCoalition (A : Set _) (C : Set _) := by decide
  have hπ : H.IsCoalitionPartition joinSumOneTwoOnePi := by
    rw [SimpleGraph.isCoalitionPartition_iff]
    refine ⟨fun X hX _ ↦ ?_, fun X hX hdX ↦ ?_⟩ <;>
      change X ∈ ({A, B, C} : Finset _) at hX <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    · rcases hX with rfl | rfl | rfl <;>
        [exact ⟨B, by decide, hcAB⟩; exact ⟨A, by decide, hcAB.symm⟩;
         exact ⟨A, by decide, hcAC.symm⟩]
    · rcases hX with rfl | rfl | rfl <;>
        [exact absurd hdX hcAB.not_isDominatingSet_left;
         exact absurd hdX hcAB.not_isDominatingSet_right;
         exact absurd hdX hcAC.not_isDominatingSet_right]
  have hmAB : {A, B} ∈ coalitionsInPartition H joinSumOneTwoOnePi :=
    (mem_coalitionsInPartition_iff H joinSumOneTwoOnePi).mpr ⟨A, by decide, B, by decide, hcAB, rfl⟩
  have hmAC : {A, C} ∈ coalitionsInPartition H joinSumOneTwoOnePi :=
    (mem_coalitionsInPartition_iff H joinSumOneTwoOnePi).mpr ⟨A, by decide, C, by decide, hcAC, rfl⟩
  have hle2 : 2 ≤ coalitionCount H := calc
    2 ≤ (coalitionsInPartition H joinSumOneTwoOnePi).card :=
        Finset.one_lt_card.mpr ⟨{A, B}, hmAB, {A, C}, hmAC, by decide⟩
    _ = partitionCoalitionCount H joinSumOneTwoOnePi :=
        (partitionCoalitionCount_def H joinSumOneTwoOnePi).symm
    _ ≤ coalitionCount H := partitionCoalitionCount_le_coalitionCount hπ
  exact ⟨hU0, hle2, by omega⟩

/-- Canonical join characterization of unit coalition count: a finite graph `G` satisfies
`coalitionCount G = 1` if and only if `G.universalVerts.ncard < Fintype.card V` and `G` is
isomorphic to the join of `K_f` (`f = G.universalVerts.ncard`) with the edgeless graph on
`Fintype.card V - f` vertices. -/
theorem coalitionCount_eq_one_iff_join_bot_iso [Fintype V] (G : SimpleGraph V) :
    coalitionCount G = 1 ↔
      G.universalVerts.ncard < Fintype.card V ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin G.universalVerts.ncard)).join
          (⊥ : SimpleGraph (Fin (Fintype.card V - G.universalVerts.ncard)))) := by
  classical
  by_cases hV : IsEmpty V
  · have hc0 : coalitionCount G = 0 := by
      have hle := coalitionCount_le_choose_two G
      rw [Fintype.card_eq_zero] at hle; exact Nat.eq_zero_of_le_zero hle
    rw [hc0, Fintype.card_eq_zero]; simp
  · have : Nonempty V := not_isEmpty_iff.mp hV
    refine ⟨fun hc1 ↦ ?_, fun ⟨hlt, ⟨e⟩⟩ ↦ ?_⟩
    · have hlt : G.universalVerts.ncard < Fintype.card V := by
        have hle := universalVerts_ncard_le_card G; by_contra hge
        have heq : (universalFinset G).card = Fintype.card V := by rw [card_universalFinset]; omega
        have hU_univ : universalFinset G = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [heq])
        have hG_top : G = ⊤ := SimpleGraph.eq_top_iff_forall_isUniversal.mpr fun v ↦
          (mem_universalFinset_iff G).mp (hU_univ ▸ Finset.mem_univ v)
        rw [hG_top, coalitionCount_top] at hc1; omega
      have hne1 := universalVerts_ncard_ne_card_sub_one G
      have hR2 : 2 ≤ (nonUniversalFinset G).card := by rw [card_nonUniversalFinset]; omega
      have hindep : G.IsIndepSet (nonUniversalFinset G : Set V) :=
        (indepNum_eq_card_sub_universalVerts_iff hR2).mp
          ((coalitionCount_eq_one_iff_indepNum_eq G).mp hc1)
      let p : V → Prop := fun v ↦ v ∈ universalFinset G
      let eqSplit : V ≃ {v : V // p v} ⊕ {v : V // ¬ p v} := (Equiv.sumCompl p).symm
      let eqU : {v : V // p v} ≃ Fin G.universalVerts.ncard :=
        (Fintype.equivFin {v : V // p v}).trans (finCongr <| by
          rw [Fintype.card_subtype, ← card_universalFinset]; congr 1; ext v; simp [p])
      let eqR : {v : V // ¬ p v} ≃ Fin (Fintype.card V - G.universalVerts.ncard) :=
        (Fintype.equivFin {v : V // ¬ p v}).trans (finCongr <| by
          rw [Fintype.card_subtype, ← card_nonUniversalFinset, nonUniversalFinset]
          congr 1; ext v; simp [p])
      refine ⟨hlt, ⟨{
        toEquiv := eqSplit.trans (eqU.sumCongr eqR)
        map_rel_iff' := fun {x y} ↦ by
          dsimp only [eqSplit, Equiv.trans_apply]
          by_cases hx : p x <;> by_cases hy : p y
          · simp only [Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCompl_symm_apply_of_pos hy,
              Equiv.sumCongr_apply, Sum.map_inl, SimpleGraph.join_adj_inl, SimpleGraph.top_adj]
            exact ⟨fun hne ↦ ((mem_universalFinset_iff G).mp hx) fun heq ↦
                hne (congrArg eqU (Subtype.ext heq)),
              fun hadj heq ↦ G.ne_of_adj hadj (congrArg Subtype.val (eqU.injective heq))⟩
          · simp only [Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCompl_symm_apply_of_neg hy,
              Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, SimpleGraph.join_adj_inl_inr,
              true_iff]
            exact ((mem_universalFinset_iff G).mp hx) (by rintro rfl; exact hy hx)
          · simp only [Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCompl_symm_apply_of_pos hy,
              Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, SimpleGraph.join_adj_inr_inl,
              true_iff]
            exact (((mem_universalFinset_iff G).mp hy) (by rintro rfl; exact hx hy)).symm
          · simp only [Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCompl_symm_apply_of_neg hy,
              Equiv.sumCongr_apply, Sum.map_inr, SimpleGraph.join_adj_inr, SimpleGraph.bot_adj]
            have hxR : x ∈ nonUniversalFinset G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
            have hyR : y ∈ nonUniversalFinset G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
            exact ⟨False.elim, fun hadj ↦ hindep hxR hyR (G.ne_of_adj hadj) hadj⟩ }⟩⟩
    · rw [coalitionCount_eq_one_iff_indepNum_eq]
      refine le_antisymm (indepNum_le_card_sub_universalVerts hlt) ?_
      let emb : Fin (Fintype.card V - G.universalVerts.ncard) ↪ V :=
        (Function.Embedding.inr : _ ↪ _).trans e.symm.toEquiv.toEmbedding
      let T : Finset V := Finset.univ.map emb
      have hT_indep : G.IsIndepSet (T : Set V) := fun u hu v hv _ hadj ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
        have hadj' := e.symm.map_adj_iff.mp hadj; simp at hadj'
      exact (by simp [T] : T.card = Fintype.card V - G.universalVerts.ncard) ▸
        hT_indep.card_le_indepNum

/-- Sharp `(K_f + p K_1) ∪ q K_1` characterization of unit coalition count: `coalitionCount G = 1`
if and only if there exist `p, q : ℕ` with `0 < p + q`, `G.universalVerts.ncard + p + q =
Fintype.card V`, and
`G ≃g ((⊤ : SimpleGraph (Fin G.universalVerts.ncard)).join (⊥ : SimpleGraph (Fin p))) ⊕g
  (⊥ : SimpleGraph (Fin q))`. -/
theorem coalitionCount_eq_one_iff_exists_join_sum_iso [Fintype V] (G : SimpleGraph V) :
    coalitionCount G = 1 ↔
      ∃ p q : ℕ, 0 < p + q ∧ G.universalVerts.ncard + p + q = Fintype.card V ∧
        Nonempty (G ≃g
          ((⊤ : SimpleGraph (Fin G.universalVerts.ncard)).join (⊥ : SimpleGraph (Fin p))) ⊕g
            (⊥ : SimpleGraph (Fin q))) := by
  classical
  refine ⟨fun hc1 ↦ ?_, fun ⟨p, q, hpq_pos, hsum, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨hlt, ⟨e⟩⟩ := (coalitionCount_eq_one_iff_join_bot_iso G).mp hc1
    refine ⟨Fintype.card V - G.universalVerts.ncard, 0, by omega, by omega,
      ⟨e.trans (sumOfIsEmptyRight _ (⊥ : SimpleGraph (Fin 0))).symm⟩⟩
  · have hcard_pos : 0 < Fintype.card V := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
    have hlt : G.universalVerts.ncard < Fintype.card V := by omega
    have hpq_eq : p + q = Fintype.card V - G.universalVerts.ncard := by omega
    rw [coalitionCount_eq_one_iff_indepNum_eq]
    refine le_antisymm (indepNum_le_card_sub_universalVerts hlt) ?_
    let ιFun : Fin p ⊕ Fin q → (Fin G.universalVerts.ncard ⊕ Fin p) ⊕ Fin q
      | .inl i => .inl (.inr i)
      | .inr j => .inr j
    have hι_inj : Function.Injective ιFun := by
      rintro (i₁ | j₁) (i₂ | j₂) h <;> simp [ιFun] at h <;> simp [h]
    let ι : Fin p ⊕ Fin q ↪ V :=
      (Function.Embedding.mk ιFun hι_inj).trans e.symm.toEquiv.toEmbedding
    let T : Finset V := (Finset.univ : Finset (Fin p ⊕ Fin q)).map ι
    have hT_indep : G.IsIndepSet (T : Set V) := fun u hu v hv _ hadj ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hv
      have hadj' : (((⊤ : SimpleGraph (Fin G.universalVerts.ncard)).join (⊥ : SimpleGraph (Fin p)))
          ⊕g (⊥ : SimpleGraph (Fin q))).Adj (ιFun a) (ιFun b) :=
        e.symm.map_adj_iff.mp hadj
      rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂ <;> simp [ιFun] at hadj'
    exact (by simp [T, hpq_eq] : T.card = Fintype.card V - G.universalVerts.ncard) ▸
      hT_indep.card_le_indepNum

end StructuralCharacterization

end Papers.arxiv_2511_21112
