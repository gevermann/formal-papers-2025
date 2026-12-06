module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imran Allie, Brandon du Preez, Dean Reagon,
   Adriana Roux, "Bounds on the propagation radius in power domination", arXiv:2510.02211v2,
   https://arxiv.org/abs/2510.02211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Rat.Lemmas
public import Papers.arxiv_2510_02211.Preliminaries

/-!
# Split Graphs

Upper bounds on the propagation radius of connected split graphs in terms of clique number,
order, and power domination number, formalizing the main results of Section 6 of Imran Allie,
Brandon du Preez, Dean Reagon, and Adriana Roux,
*Bounds on the propagation radius in power domination* (`arXiv:2510.02211v2`). The sharpness family
$S(p, g)$ is formalized in `Papers.arxiv_2510_02211.SplitGraphSharpness`.

## Main declarations

- **Neighborhood inclusion & optimal clique PDS**:
  `Papers.arxiv_2510_02211.mem_left_of_isSplitPartition_of_mem_right_of_adj`,
  `Papers.arxiv_2510_02211.closedNeighborSet_subset_of_isSplitPartition_of_mem_right_of_adj`,
  `Papers.arxiv_2510_02211.setNeighborSet_right_subset_left_of_isSplitPartition`,
  `Papers.arxiv_2510_02211.exists_isOptimalPowerDominatingSet_subset_setNeighborSet`.
- **Clique-number upper bound**:
  `Papers.arxiv_2510_02211.propagationRadius_le_ncard_sdiff_add_one_of_isSplitPartition`,
  `Papers.arxiv_2510_02211.propagationRadius_le_cliqueNum_sub_add_one_of_isSplitPartition`,
  `Papers.arxiv_2510_02211.propagationRadius_le_cliqueNum_sub_add_one_of_isSplit`.
- **Order-and-$\gamma_p$ upper bound & exact exception characterization**:
  `Papers.arxiv_2510_02211.two_mul_rad_sub_one_add_three_mul_le_of_exists_two_le`,
  `Papers.arxiv_2510_02211.two_mul_rad_sub_one_add_three_mul_le_of_isSplitPartition`,
  `Papers.arxiv_2510_02211.rat_propagationRadius_le_of_isSplitPartition`,
  `Papers.arxiv_2510_02211.two_mul_rad_sub_one_add_three_mul_le_of_isSplit`,
  `Papers.arxiv_2510_02211.rat_propagationRadius_le_of_isSplit`.
- **Counterexample at $P_4$**:
  `Papers.arxiv_2510_02211.isSplitPartition_pathGraph_four`,
  `Papers.arxiv_2510_02211.ncard_pathGraph_four_clique_eq_cliqueNum`,
  `Papers.arxiv_2510_02211.powerDominationNumber_pathGraph_four`,
  `Papers.arxiv_2510_02211.propagationRadius_pathGraph_four`,
  `Papers.arxiv_2510_02211.erratum_split_graph_pathGraph_four`.

## Source correspondence

- **Remark 6.1** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:948–951`):
  `Papers.arxiv_2510_02211.mem_left_of_isSplitPartition_of_mem_right_of_adj`,
  `Papers.arxiv_2510_02211.closedNeighborSet_subset_of_isSplitPartition_of_mem_right_of_adj`.
- **Lemma 6.2** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:953–971`):
  `Papers.arxiv_2510_02211.setNeighborSet_right_subset_left_of_isSplitPartition`,
  `Papers.arxiv_2510_02211.exists_isOptimalPowerDominatingSet_subset_setNeighborSet`.
- **Proposition 6.3** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:973–985`):
  `Papers.arxiv_2510_02211.propagationRadius_le_ncard_sdiff_add_one_of_isSplitPartition`,
  `Papers.arxiv_2510_02211.propagationRadius_le_cliqueNum_sub_add_one_of_isSplitPartition`,
  `Papers.arxiv_2510_02211.propagationRadius_le_cliqueNum_sub_add_one_of_isSplit`.
- **Theorem 6.4** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:987–1022`):
  `Papers.arxiv_2510_02211.two_mul_rad_sub_one_add_three_mul_le_of_exists_two_le`,
  `Papers.arxiv_2510_02211.two_mul_rad_sub_one_add_three_mul_le_of_isSplitPartition`,
  `Papers.arxiv_2510_02211.rat_propagationRadius_le_of_isSplitPartition`,
  `Papers.arxiv_2510_02211.two_mul_rad_sub_one_add_three_mul_le_of_isSplit`,
  `Papers.arxiv_2510_02211.rat_propagationRadius_le_of_isSplit`.

## Formalization Notes

- In **Theorem 6.4** (`arXiv:2510.02211v2`,
  `Bounds_on_the_propagation_radius_in_power_domination_v2.tex:987–1022`, lines 1001–1003),
  the proof reduces to the case where some vertex of $C$ has at least two neighbors in $I$ by
  observing that otherwise $\mathrm{rad}_p(G) \le 2$. Under the standing assumptions of Section 6
  (lines 941–942: connected split graph $G = (C \sqcup I, E)$ with $C, I$ nonempty and $C$ a
  maximum clique), the bound $\mathrm{rad}_p(G) \le (n - 3\gamma_p(G))/2 + 1$ fails uniquely for
  $G \cong P_4$: `SimpleGraph.pathGraph 4` has split partition `({1, 2}, {0, 3})` with nonempty
  parts, `({1, 2}).ncard = 2 = (pathGraph 4).cliqueNum`, `powerDominationNumber = 1`, and
  `propagationRadius = 2`, whereas `(4 - 3) / 2 + 1 = 3 / 2 < 2`
  (`Papers.arxiv_2510_02211.erratum_split_graph_pathGraph_four`). For every other connected split
  graph satisfying Section 6's standing assumptions (equivalently `IsEmpty (G ≃g pathGraph 4)`), and
  in particular whenever some vertex of $C$ has at least two neighbors in $I$ or
  $\mathrm{rad}_p(G) \ge 3$, the sharp inequality
  $2(\mathrm{rad}_p(G) - 1) + 3\gamma_p(G) \le |V(G)|$ holds.
-/

public section

namespace Papers.arxiv_2510_02211

open SimpleGraph

section Helpers

/-- Cardinality of a finite pairwise-disjoint indexed union of finite sets. -/
theorem ncard_biUnion_finset {α β : Type*} (s : Finset α)
    (f : α → Set β) (hdisj : (s : Set α).PairwiseDisjoint f)
    (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert] at hdisj
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj' : Disjoint (f a) (⋃ x ∈ s, f x) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Set.mem_insert a _) (Set.mem_insert_of_mem a hi) (fun h ↦ ha (h ▸ hi))
    have hfin_u : (⋃ x ∈ s, f x).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    rw [Set.ncard_union_eq hdisj' (hfin a (Finset.mem_insert_self a s)) hfin_u,
      ih (hdisj.subset (Set.subset_insert a _)) fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)]

end Helpers

/-! ### 1. Independent-Set Vertices and Optimal Clique Power Dominating Sets -/

section SplitOptimalPDS

variable {V : Type*}

/-- In a split partition `(C, I)` of `G`, every neighbor `u` of a vertex `v ∈ I` lies in `C`. -/
theorem mem_left_of_isSplitPartition_of_mem_right_of_adj {G : SimpleGraph V} {C I : Set V}
    (hpart : G.IsSplitPartition C I) {v u : V} (hv : v ∈ I) (hadj : G.Adj v u) : u ∈ C :=
  (hpart.mem_or_mem u).resolve_right fun huI ↦ hpart.isIndepSet hv huI hadj.ne hadj

/-- In a split partition `(C, I)` of `G`, if `v ∈ I` is adjacent to `u`, then
$N[v] \subseteq N[u]$. -/
theorem closedNeighborSet_subset_of_isSplitPartition_of_mem_right_of_adj {G : SimpleGraph V}
    {C I : Set V} (hpart : G.IsSplitPartition C I) {v u : V} (hv : v ∈ I) (hadj : G.Adj v u) :
    G.closedNeighborSet v ⊆ G.closedNeighborSet u := by
  have huC : u ∈ C := mem_left_of_isSplitPartition_of_mem_right_of_adj hpart hv hadj
  rintro w (rfl | hvw)
  · exact Or.inr hadj.symm
  · by_cases hwu : w = u
    · exact Or.inl hwu
    · exact Or.inr (hpart.isClique huC
        (mem_left_of_isSplitPartition_of_mem_right_of_adj hpart hv hvw) (Ne.symm hwu))

/-- In any split partition `(C, I)` of `G`, the open neighborhood $N(I)$ is contained in `C`. -/
theorem setNeighborSet_right_subset_left_of_isSplitPartition {G : SimpleGraph V} {C I : Set V}
    (hpart : G.IsSplitPartition C I) : G.setNeighborSet I ⊆ C := by
  intro u hu
  obtain ⟨v, hvI, hvu⟩ := (G.mem_setNeighborSet I u).mp hu
  exact mem_left_of_isSplitPartition_of_mem_right_of_adj hpart hvI hvu

/-- In a connected split graph `(C, I)` with `C` nonempty, every vertex `v ∈ I` has a neighbor
`u ∈ C`. -/
theorem exists_adj_left_of_isSplitPartition {G : SimpleGraph V} {C I : Set V}
    (hconn : G.Connected) (hpart : G.IsSplitPartition C I) (hC : C.Nonempty)
    {v : V} (hv : v ∈ I) : ∃ u ∈ C, G.Adj v u := by
  obtain ⟨c, hcC⟩ := hC
  have hvc : v ≠ c := fun h ↦ Set.disjoint_left.mp hpart.disjoint hcC (h ▸ hv)
  obtain ⟨p⟩ := hconn.preconnected v c
  cases p with
  | nil => exact absurd rfl hvc
  | @cons _ u _ hvu _ =>
    exact ⟨u, mem_left_of_isSplitPartition_of_mem_right_of_adj hpart hv hvu, hvu⟩

private lemma setClosedNeighborSet_subset_replace_single {G : SimpleGraph V} (T : Set V)
    {v u : V} (hvu : G.closedNeighborSet v ⊆ G.closedNeighborSet u) :
    G.setClosedNeighborSet T ⊆ G.setClosedNeighborSet ((T \ {v}) ∪ {u}) := by
  intro w hw
  rcases (G.mem_setClosedNeighborSet T w).mp hw with hwT | ⟨x, hxT, hxw⟩
  · by_cases hwv : w = v
    · subst hwv
      rcases hvu (G.self_mem_closedNeighborSet w) with rfl | huw
      · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inl (Or.inr rfl))
      · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨u, Or.inr rfl, huw⟩)
    · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inl (Or.inl ⟨hwT, hwv⟩))
  · by_cases hxv : x = v
    · subst hxv
      rcases hvu (Or.inr hxw) with rfl | huw
      · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inl (Or.inr rfl))
      · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨u, Or.inr rfl, huw⟩)
    · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨x, Or.inl ⟨hxT, hxv⟩, hxw⟩)

private lemma isOptimalPowerDominatingSet_replace_single [Finite V] {G : SimpleGraph V}
    {T : Set V} (hT : IsOptimalPowerDominatingSet G T) {v u : V} (hvT : v ∈ T)
    (hvu : G.closedNeighborSet v ⊆ G.closedNeighborSet u) :
    IsOptimalPowerDominatingSet G ((T \ {v}) ∪ {u}) := by
  have hsub := setClosedNeighborSet_subset_replace_single T hvu
  have hPDS : IsPowerDominatingSet G ((T \ {v}) ∪ {u}) :=
    isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq (k := 1) hT.1.1
      (by simpa only [powerDomSeq_one] using hsub)
  have hrad_le : propagationRadiusOf G ((T \ {v}) ∪ {u}) ≤ propagationRadius G :=
    hT.2 ▸ propagationRadiusOf_anti_setClosedNeighborSet hT.1.1 hsub
  have hcard_le : ((T \ {v}) ∪ {u}).ncard ≤ powerDominationNumber G := by
    have h1 := Set.ncard_union_le (T \ {v}) {u}
    rw [Set.ncard_sdiff_singleton_of_mem hvT, Set.ncard_singleton, hT.1.2] at h1
    have hpos : 1 ≤ powerDominationNumber G := by
      have : Nonempty V := ⟨v⟩
      exact one_le_powerDominationNumber G
    omega
  have hmin : IsMinimumPowerDominatingSet G ((T \ {v}) ∪ {u}) :=
    ⟨hPDS, le_antisymm hcard_le (powerDominationNumber_le_of_isPowerDominatingSet hPDS)⟩
  exact ⟨hmin, le_antisymm hrad_le (propagationRadius_le_propagationRadiusOf hmin)⟩

/-- Every finite connected split graph `G` with nonempty clique `C` and nonempty independent set
`I` admits an optimal power dominating set `S` satisfying $S \subseteq N(I) \subseteq C$. -/
theorem exists_isOptimalPowerDominatingSet_subset_setNeighborSet [Finite V]
    {G : SimpleGraph V} {C I : Set V}
    (hconn : G.Connected) (hpart : G.IsSplitPartition C I) (hC : C.Nonempty) (hI : I.Nonempty) :
    ∃ S : Set V, IsOptimalPowerDominatingSet G S ∧ S ⊆ G.setNeighborSet I ∧
      G.setNeighborSet I ⊆ C := by
  let M : Set ℕ := {k : ℕ | ∃ T : Set V, IsOptimalPowerDominatingSet G T ∧
    (T \ G.setNeighborSet I).ncard = k}
  have hM : M.Nonempty := by
    obtain ⟨T₀, hT₀⟩ := exists_isOptimalPowerDominatingSet G
    exact ⟨_, T₀, hT₀, rfl⟩
  obtain ⟨T, hT, hk⟩ := Nat.sInf_mem hM
  refine ⟨T, hT, ?_, setNeighborSet_right_subset_left_of_isSplitPartition hpart⟩
  by_contra hnot
  obtain ⟨v, hvT, hvnotN⟩ := Set.not_subset.mp hnot
  have hvsdiff : v ∈ T \ G.setNeighborSet I := ⟨hvT, hvnotN⟩
  rcases hpart.mem_or_mem v with hvC | hvI
  · by_cases hother : ∃ x ∈ T ∩ C, x ≠ v
    · obtain ⟨x, ⟨hxT, hxC⟩, hxv⟩ := hother
      have hsub : G.setClosedNeighborSet T ⊆ G.setClosedNeighborSet (T \ {v}) := by
        intro w hw
        rcases (G.mem_setClosedNeighborSet T w).mp hw with hwT | ⟨y, hyT, hyw⟩
        · by_cases hwv : w = v
          · exact (G.mem_setClosedNeighborSet (T \ {v}) w).mpr
              (Or.inr ⟨x, ⟨hxT, hxv⟩, hwv ▸ hpart.isClique hxC hvC hxv⟩)
          · exact (G.mem_setClosedNeighborSet (T \ {v}) w).mpr (Or.inl ⟨hwT, hwv⟩)
        · by_cases hyv : y = v
          · subst hyv
            have hwC : w ∈ C := (hpart.mem_or_mem w).resolve_right fun hwI ↦
              hvnotN ((G.mem_setNeighborSet I y).mpr ⟨w, hwI, hyw.symm⟩)
            by_cases hwx : w = x
            · exact (G.mem_setClosedNeighborSet (T \ {y}) w).mpr (Or.inl ⟨hwx ▸ hxT, hwx ▸ hxv⟩)
            · exact (G.mem_setClosedNeighborSet (T \ {y}) w).mpr
                (Or.inr ⟨x, ⟨hxT, hxv⟩, hpart.isClique hxC hwC (Ne.symm hwx)⟩)
          · exact (G.mem_setClosedNeighborSet (T \ {v}) w).mpr (Or.inr ⟨y, ⟨hyT, hyv⟩, hyw⟩)
      have hPDS' : IsPowerDominatingSet G (T \ {v}) :=
        isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq (k := 1) hT.1.1
          (by simpa only [powerDomSeq_one] using hsub)
      have hlt : (T \ {v}).ncard < powerDominationNumber G := by
        rw [← hT.1.2]
        exact Set.ncard_sdiff_singleton_lt_of_mem hvT
      exact absurd (powerDominationNumber_le_of_isPowerDominatingSet hPDS') (not_le.mpr hlt)
    · push Not at hother
      obtain ⟨y, hyI⟩ := hI
      obtain ⟨w, hwC, hyw⟩ := exists_adj_left_of_isSplitPartition hconn hpart hC hyI
      have hwN : w ∈ G.setNeighborSet I := (G.mem_setNeighborSet I w).mpr ⟨y, hyI, hyw⟩
      have hvw_ne : v ≠ w := fun h ↦ hvnotN (h ▸ hwN)
      have hvw : G.Adj v w := hpart.isClique hvC hwC hvw_ne
      have hcl : G.closedNeighborSet v ⊆ G.closedNeighborSet w := by
        rintro z (rfl | hvz)
        · exact Or.inr hvw.symm
        · have hzC : z ∈ C := (hpart.mem_or_mem z).resolve_right fun hzI ↦
            hvnotN ((G.mem_setNeighborSet I v).mpr ⟨z, hzI, hvz.symm⟩)
          by_cases hzw : z = w
          · exact Or.inl hzw
          · exact Or.inr (hpart.isClique hwC hzC (Ne.symm hzw))
      have hT' := isOptimalPowerDominatingSet_replace_single hT hvT hcl
      have hsdiff_eq : ((T \ {v}) ∪ {w}) \ G.setNeighborSet I =
          (T \ G.setNeighborSet I) \ {v} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        refine ⟨fun ⟨hz, hzN⟩ ↦ ⟨⟨hz.elim And.left (fun h ↦ absurd (h ▸ hwN) hzN), hzN⟩,
            hz.elim And.right (fun h hzv ↦ hvw_ne (hzv ▸ h))⟩,
          fun ⟨⟨hzT, hzN⟩, hzv⟩ ↦ ⟨Or.inl ⟨hzT, hzv⟩, hzN⟩⟩
      have hlt : (((T \ {v}) ∪ {w}) \ G.setNeighborSet I).ncard < sInf M := by
        rw [hsdiff_eq, ← hk]
        exact Set.ncard_sdiff_singleton_lt_of_mem hvsdiff
      have hmem : (((T \ {v}) ∪ {w}) \ G.setNeighborSet I).ncard ∈ M :=
        ⟨(T \ {v}) ∪ {w}, hT', rfl⟩
      exact absurd (Nat.sInf_le hmem) (not_le.mpr hlt)
  · obtain ⟨u, _, hvu⟩ := exists_adj_left_of_isSplitPartition hconn hpart hC hvI
    have huN : u ∈ G.setNeighborSet I := (G.mem_setNeighborSet I u).mpr ⟨v, hvI, hvu⟩
    have hcl := closedNeighborSet_subset_of_isSplitPartition_of_mem_right_of_adj hpart hvI hvu
    have hT' := isOptimalPowerDominatingSet_replace_single hT hvT hcl
    have hsdiff_eq : ((T \ {v}) ∪ {u}) \ G.setNeighborSet I =
        (T \ G.setNeighborSet I) \ {v} := by
      ext z; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      refine ⟨fun ⟨hz, hzN⟩ ↦ ⟨⟨hz.elim And.left (fun h ↦ absurd (h ▸ huN) hzN), hzN⟩,
          hz.elim And.right (fun h hzv ↦ hvnotN (hzv ▸ h ▸ huN))⟩,
        fun ⟨⟨hzT, hzN⟩, hzv⟩ ↦ ⟨Or.inl ⟨hzT, hzv⟩, hzN⟩⟩
    have hlt : (((T \ {v}) ∪ {u}) \ G.setNeighborSet I).ncard < sInf M := by
      rw [hsdiff_eq, ← hk]
      exact Set.ncard_sdiff_singleton_lt_of_mem hvsdiff
    have hmem : (((T \ {v}) ∪ {u}) \ G.setNeighborSet I).ncard ∈ M :=
      ⟨(T \ {v}) ∪ {u}, hT', rfl⟩
    exact absurd (Nat.sInf_le hmem) (not_le.mpr hlt)

end SplitOptimalPDS

/-! ### 2. Upper Bounds on the Propagation Radius of Split Graphs -/

section SplitBounds

variable {V : Type*}

private lemma left_subset_setClosedNeighborSet_of_isSplitPartition {G : SimpleGraph V}
    {C I S : Set V} (hpart : G.IsSplitPartition C I) (hSC : S ⊆ C) (hS : S.Nonempty) :
    C ⊆ G.setClosedNeighborSet S := by
  obtain ⟨s, hsS⟩ := hS
  intro c hcC
  by_cases hcs : c = s
  · exact (G.mem_setClosedNeighborSet S c).mpr (Or.inl (hcs ▸ hsS))
  · exact (G.mem_setClosedNeighborSet S c).mpr
      (Or.inr ⟨s, hsS, hpart.isClique (hSC hsS) hcC (Ne.symm hcs)⟩)

private lemma propagatingVertices_powerDomSeq_subset_sdiff {G : SimpleGraph V}
    {C I S : Set V} (hpart : G.IsSplitPartition C I) (hSC : S ⊆ C) (hS : S.Nonempty)
    {i : ℕ} (hi : 1 ≤ i) :
    propagatingVertices G (powerDomSeq G S i) ⊆ C \ S := by
  intro u hu
  have hu_not_S : u ∉ S :=
    Set.disjoint_right.mp (disjoint_propagatingVertices_powerDomSeq G S hi) hu
  refine ⟨(hpart.mem_or_mem u).resolve_right fun huI ↦ ?_, hu_not_S⟩
  obtain ⟨_, v, hzf⟩ := hu
  have hvC : v ∈ C := mem_left_of_isSplitPartition_of_mem_right_of_adj hpart huI hzf.2.2.1
  have hv1 : v ∈ powerDomSeq G S 1 :=
    left_subset_setClosedNeighborSet_of_isSplitPartition hpart hSC hS hvC
  exact hzf.2.1 (powerDomSeq_mono_step G S hi hv1)

private lemma propagationRadiusOf_le_ncard_sdiff_add_one_of_subset_left [Finite V]
    {G : SimpleGraph V} {C I S : Set V} (hpart : G.IsSplitPartition C I)
    (hPDS : IsPowerDominatingSet G S) (hSC : S ⊆ C) (hS : S.Nonempty) :
    propagationRadiusOf G S ≤ (C \ S).ncard + 1 := by
  let r := propagationRadiusOf G S
  have hr1 : 1 ≤ r := hPDS.one_le_propagationRadiusOf
  have hdisj : (Finset.Ico 1 r : Set ℕ).PairwiseDisjoint
      (fun i ↦ propagatingVertices G (powerDomSeq G S i)) := fun i hi j hj hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact disjoint_propagatingVertices_powerDomSeq_of_lt G S (Finset.mem_Ico.mp hi).1 hlt
    · exact (disjoint_propagatingVertices_powerDomSeq_of_lt G S (Finset.mem_Ico.mp hj).1 hgt).symm
  have hsum_le : ∑ i ∈ Finset.Ico 1 r, (propagatingVertices G (powerDomSeq G S i)).ncard ≤
      (C \ S).ncard := by
    rw [← ncard_biUnion_finset (Finset.Ico 1 r) _ hdisj fun _ _ ↦ Set.toFinite _]
    refine Set.ncard_le_ncard (Set.iUnion₂_subset fun i hi ↦ ?_) (Set.toFinite _)
    exact propagatingVertices_powerDomSeq_subset_sdiff hpart hSC hS (Finset.mem_Ico.mp hi).1
  have hsum_ge : r - 1 ≤
      ∑ i ∈ Finset.Ico 1 r, (propagatingVertices G (powerDomSeq G S i)).ncard := by
    calc r - 1 = ∑ _ ∈ Finset.Ico 1 r, 1 := by simp
      _ ≤ ∑ i ∈ Finset.Ico 1 r, (propagatingVertices G (powerDomSeq G S i)).ncard := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨hi1, hir⟩ := Finset.mem_Ico.mp hi
          exact (hPDS.one_le_ncard_powerDomSeq_add_one_sdiff hi1 hir).trans
            (ncard_powerDomSeq_add_one_sdiff_le_propagatingVertices G S hi1)
  omega

/-- For a connected split graph with split partition `(C, I)` and nonempty parts,
$\mathrm{rad}_p(G) \le |C| - \gamma_p(G) + 1$. -/
theorem propagationRadius_le_ncard_sdiff_add_one_of_isSplitPartition [Finite V]
    {G : SimpleGraph V} {C I : Set V}
    (hconn : G.Connected) (hpart : G.IsSplitPartition C I) (hC : C.Nonempty) (hI : I.Nonempty) :
    propagationRadius G ≤ C.ncard - powerDominationNumber G + 1 := by
  obtain ⟨S, hSopt, hSN, hNC⟩ :=
    exists_isOptimalPowerDominatingSet_subset_setNeighborSet hconn hpart hC hI
  have hSC : S ⊆ C := hSN.trans hNC
  have hSne : S.Nonempty := by
    obtain ⟨y, _⟩ := hI
    have : Nonempty V := ⟨y⟩
    have hpos : 0 < S.ncard := by
      rw [hSopt.1.2]; exact one_le_powerDominationNumber G
    exact (Set.ncard_pos (Set.toFinite S)).mp hpos
  have hle := propagationRadiusOf_le_ncard_sdiff_add_one_of_subset_left hpart hSopt.1.1 hSC hSne
  rw [hSopt.2, Set.ncard_sdiff hSC, hSopt.1.2] at hle
  exact hle

/-- Under the standing assumptions that `(C, I)` is a split partition with nonempty parts and
$G[C]$ is a maximum clique (`C.ncard = G.cliqueNum`),
$\mathrm{rad}_p(G) \le \omega(G) - \gamma_p(G) + 1$. -/
theorem propagationRadius_le_cliqueNum_sub_add_one_of_isSplitPartition
    [Finite V] {G : SimpleGraph V} {C I : Set V}
    (hconn : G.Connected) (hpart : G.IsSplitPartition C I) (hC : C.Nonempty) (hI : I.Nonempty)
    (hmax : C.ncard = G.cliqueNum) :
    propagationRadius G ≤ G.cliqueNum - powerDominationNumber G + 1 :=
  hmax ▸ propagationRadius_le_ncard_sdiff_add_one_of_isSplitPartition hconn hpart hC hI

private lemma propagationRadius_top_eq_one [Finite V] [Nonempty V] :
    propagationRadius (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_propagationRadius (⊤ : SimpleGraph V))
  obtain ⟨v⟩ := ‹Nonempty V›
  have hdom : (⊤ : SimpleGraph V).IsDominatingSet {v} := by
    rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, setClosedNeighborSet_singleton,
      closedNeighborSet_top]
  have hmin : IsMinimumPowerDominatingSet (⊤ : SimpleGraph V) {v} :=
    ⟨IsDominatingSet.isPowerDominatingSet hdom, by simp [powerDominationNumber_top]⟩
  exact (propagationRadius_le_propagationRadiusOf hmin).trans_eq
    ((propagationRadiusOf_eq_one_iff_isDominatingSet hmin.1).mpr hdom)

/-- Every finite nonempty connected split graph satisfies
$\mathrm{rad}_p(G) \le \omega(G) - \gamma_p(G) + 1$. -/
theorem propagationRadius_le_cliqueNum_sub_add_one_of_isSplit
    [Finite V] [Nonempty V] {G : SimpleGraph V} (hconn : G.Connected) (hsplit : G.IsSplit) :
    propagationRadius G ≤ G.cliqueNum - powerDominationNumber G + 1 := by
  cases nonempty_fintype V
  classical
  obtain ⟨C, I, hpart⟩ := hsplit
  by_cases hI : I.Nonempty
  · by_cases hC : C.Nonempty
    · have hcl : G.IsClique ((Set.toFinite C).toFinset : Set V) := by
        simpa [Set.Finite.coe_toFinset] using hpart.isClique
      have hC_le : C.ncard ≤ G.cliqueNum := by
        simpa [Set.ncard_eq_toFinset_card'] using hcl.card_le_cliqueNum
      have h1 := propagationRadius_le_ncard_sdiff_add_one_of_isSplitPartition hconn hpart hC hI
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hC
      have hIuniv : I = Set.univ := by simpa [hC] using hpart.union_eq_univ
      have hGbot : G = ⊥ := by
        ext u v; refine ⟨fun huv ↦ ?_, False.elim⟩
        exact hpart.isIndepSet (hIuniv ▸ Set.mem_univ u) (hIuniv ▸ Set.mem_univ v) huv.ne huv
      have hsub : Subsingleton V := ⟨fun u v ↦ by
        obtain ⟨p⟩ := hconn.preconnected u v
        cases p with
        | nil => rfl
        | @cons _ w _ hadj _ => rw [hGbot] at hadj; exact False.elim hadj⟩
      have hGtop : G = ⊤ := by ext u v; simp [hGbot, Subsingleton.elim u v]
      rw [hGtop, propagationRadius_top_eq_one, powerDominationNumber_top, cliqueNum_top,
        Nat.card_unique]
  · rw [Set.not_nonempty_iff_eq_empty] at hI
    have hCuniv : C = Set.univ := by simpa [hI] using hpart.union_eq_univ
    have hGtop : G = ⊤ := by
      ext u v; refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
      exact hpart.isClique (hCuniv ▸ Set.mem_univ u) (hCuniv ▸ Set.mem_univ v) hne
    rw [hGtop, propagationRadius_top_eq_one, powerDominationNumber_top, cliqueNum_top]
    have hcard : 1 ≤ Nat.card V := Nat.card_pos
    omega

private lemma setClosedNeighborSet_left_eq_union {G : SimpleGraph V} {C I S : Set V}
    (hpart : G.IsSplitPartition C I) (hSC : S ⊆ C) (hS : S.Nonempty) :
    G.setClosedNeighborSet S = C ∪ (G.setNeighborSet S ∩ I) := by
  ext w
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rcases hpart.mem_or_mem w with hwC | hwI
    · exact Or.inl hwC
    · rcases (G.mem_setClosedNeighborSet S w).mp hw with hwS | ⟨s, hsS, hsw⟩
      · exact absurd hwI (Set.disjoint_left.mp hpart.disjoint (hSC hwS))
      · exact Or.inr ⟨(G.mem_setNeighborSet S w).mpr ⟨s, hsS, hsw⟩, hwI⟩
  · rcases hw with hwC | ⟨hwN, _⟩
    · exact left_subset_setClosedNeighborSet_of_isSplitPartition hpart hSC hS hwC
    · exact (G.mem_setClosedNeighborSet S w).mpr (Or.inr ((G.mem_setNeighborSet S w).mp hwN))

private lemma ncard_setClosedNeighborSet_left_eq [Finite V] {G : SimpleGraph V} {C I S : Set V}
    (hpart : G.IsSplitPartition C I) (hSC : S ⊆ C) (hS : S.Nonempty) :
    (G.setClosedNeighborSet S).ncard = C.ncard + (G.setNeighborSet S ∩ I).ncard := by
  rw [setClosedNeighborSet_left_eq_union hpart hSC hS]
  exact Set.ncard_union_eq
    (Set.disjoint_left.mpr fun _ hxC hxI ↦ Set.disjoint_left.mp hpart.disjoint hxC hxI.2)
    (Set.toFinite _) (Set.toFinite _)

private lemma isPowerDominatingSet_singleton_left_of_isPowerDominatingSet_singleton
    [Finite V] {G : SimpleGraph V} {C I : Set V} (hpart : G.IsSplitPartition C I)
    {u c : V} (huC : u ∈ C) (hcC : c ∈ C)
    (huPDS : IsPowerDominatingSet G {u}) (hu_deg : (G.neighborSet u ∩ I).ncard ≤ 1) :
    IsPowerDominatingSet G {c} := by
  have hC_sub_c : C ⊆ powerDomSeq G {c} 1 := by
    rw [powerDomSeq_one]
    exact left_subset_setClosedNeighborSet_of_isSplitPartition hpart
      (Set.singleton_subset_iff.mpr hcC) ⟨c, rfl⟩
  have hsub2 : G.setClosedNeighborSet {u} ⊆ powerDomSeq G {c} 2 := by
    rw [powerDomSeq_succ_succ, powerDomSeq_one]
    intro w hw
    rcases (G.mem_setClosedNeighborSet {u} w).mp hw with hw_eq | ⟨_, hs_eq, huw⟩
    · rw [Set.mem_singleton_iff.mp hw_eq]; exact Or.inl (hC_sub_c huC)
    · rw [Set.mem_singleton_iff.mp hs_eq] at huw
      rcases hpart.mem_or_mem w with hwC | hwI
      · exact Or.inl (hC_sub_c hwC)
      · by_cases hw1 : w ∈ G.setClosedNeighborSet {c}
        · exact Or.inl hw1
        · refine Or.inr ⟨u, hC_sub_c huC, hw1, huw, fun z huz hz1 ↦ ?_⟩
          have hzI : z ∈ I := (hpart.mem_or_mem z).resolve_left fun hzC ↦ hz1 (hC_sub_c hzC)
          exact (Set.ncard_le_one_iff (Set.toFinite _)).mp hu_deg
            (show z ∈ G.neighborSet u ∩ I from ⟨huz, hzI⟩)
            (show w ∈ G.neighborSet u ∩ I from ⟨huw, hwI⟩)
  exact isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq (k := 2) huPDS hsub2

private lemma exists_left_two_neighbors_le_propagationRadiusOf [Finite V]
    {G : SimpleGraph V} {C I : Set V} (hpart : G.IsSplitPartition C I)
    {u c : V} (huC : u ∈ C) (hcC : c ∈ C) (hc2 : 2 ≤ (G.neighborSet c ∩ I).ncard)
    (huPDS : IsPowerDominatingSet G {u}) (hu_deg : (G.neighborSet u ∩ I).ncard ≤ 1)
    (hr3 : 3 ≤ propagationRadiusOf G {u}) :
    ∃ c' ∈ C, 2 ≤ (G.neighborSet c' ∩ I).ncard ∧
      propagationRadiusOf G {c'} ≤ propagationRadiusOf G {u} := by
  have hC_sub_c : C ⊆ G.setClosedNeighborSet {c} :=
    left_subset_setClosedNeighborSet_of_isSplitPartition hpart (Set.singleton_subset_iff.mpr hcC)
      ⟨c, rfl⟩
  by_cases hsubN : G.neighborSet u ∩ I ⊆ G.neighborSet c ∩ I
  · have hsub1 : G.setClosedNeighborSet {u} ⊆ G.setClosedNeighborSet {c} := by
      rw [setClosedNeighborSet_left_eq_union hpart (Set.singleton_subset_iff.mpr huC) ⟨u, rfl⟩,
        setClosedNeighborSet_left_eq_union hpart (Set.singleton_subset_iff.mpr hcC) ⟨c, rfl⟩]
      simpa only [setNeighborSet_singleton] using Set.union_subset_union_right C hsubN
    exact ⟨c, hcC, hc2, propagationRadiusOf_anti_setClosedNeighborSet huPDS hsub1⟩
  · obtain ⟨y, ⟨huy, hyI⟩, hync⟩ := Set.not_subset.mp hsubN
    have hu_eq : G.neighborSet u ∩ I = {y} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨⟨huy, hyI⟩, fun _ hz ↦
        (Set.ncard_le_one_iff (Set.toFinite _)).mp hu_deg hz ⟨huy, hyI⟩⟩
    by_cases hw_ex : ∃ w ∈ C, G.Adj w y ∧ 2 ≤ (G.neighborSet w ∩ I).ncard
    · obtain ⟨w, hwC, hwy, hw2⟩ := hw_ex
      have hsub1 : G.setClosedNeighborSet {u} ⊆ G.setClosedNeighborSet {w} := by
        rw [setClosedNeighborSet_left_eq_union hpart (Set.singleton_subset_iff.mpr huC) ⟨u, rfl⟩,
          setClosedNeighborSet_left_eq_union hpart (Set.singleton_subset_iff.mpr hwC) ⟨w, rfl⟩]
        simp only [setNeighborSet_singleton, hu_eq]
        exact Set.union_subset_union_right C (Set.singleton_subset_iff.mpr ⟨hwy, hyI⟩)
      exact ⟨w, hwC, hw2, propagationRadiusOf_anti_setClosedNeighborSet huPDS hsub1⟩
    · push Not at hw_ex
      have hsub12 : G.setClosedNeighborSet {u} ⊆ powerDomSeq G {c} 2 := by
        rw [powerDomSeq_succ_succ, powerDomSeq_one]
        intro x hx
        rcases (G.mem_setClosedNeighborSet {u} x).mp hx with hx_eq | ⟨_, hs_eq, hux⟩
        · rw [Set.mem_singleton_iff.mp hx_eq]; exact Or.inl (hC_sub_c huC)
        · rw [Set.mem_singleton_iff.mp hs_eq] at hux
          rcases hpart.mem_or_mem x with hxC | hxI
          · exact Or.inl (hC_sub_c hxC)
          · have hxy : x = y := by
              have : x ∈ G.neighborSet u ∩ I := ⟨hux, hxI⟩
              rwa [hu_eq, Set.mem_singleton_iff] at this
            subst hxy
            have hyn1 : x ∉ G.setClosedNeighborSet {c} := fun hxc ↦ by
              rcases (G.mem_setClosedNeighborSet {c} x).mp hxc with hx_c | ⟨_, hs_c, hcx⟩
              · exact Set.disjoint_left.mp hpart.disjoint
                  (Set.mem_singleton_iff.mp hx_c ▸ hcC) hxI
              · rw [Set.mem_singleton_iff.mp hs_c] at hcx; exact hync ⟨hcx, hxI⟩
            refine Or.inr ⟨u, hC_sub_c huC, hyn1, hux, fun z huz hz1 ↦ ?_⟩
            have hzI : z ∈ I := (hpart.mem_or_mem z).resolve_left fun hzC ↦ hz1 (hC_sub_c hzC)
            have hzx : z ∈ G.neighborSet u ∩ I := ⟨huz, hzI⟩
            rwa [hu_eq, Set.mem_singleton_iff] at hzx
      have hP2 : powerDomSeq G {u} 2 ⊆ powerDomSeq G {c} 2 := by
        rw [powerDomSeq_succ_succ, powerDomSeq_one]
        intro z hz
        rcases hz with hz1 | ⟨w, _, hzn1, hwz, huniq⟩
        · exact hsub12 hz1
        · by_cases hzc1 : z ∈ G.setClosedNeighborSet {c}
          · exact powerDomSeq_step_subset G {c} 1 (by simpa only [powerDomSeq_one] using hzc1)
          · have hzI : z ∈ I := (hpart.mem_or_mem z).resolve_left fun hzC ↦ hzc1 (hC_sub_c hzC)
            have hwC : w ∈ C :=
              mem_left_of_isSplitPartition_of_mem_right_of_adj hpart hzI hwz.symm
            have hzy_ne : z ≠ y := fun hzy ↦
              hzn1 (by
                rw [hzy]
                exact (G.mem_setClosedNeighborSet {u} y).mpr (Or.inr ⟨u, rfl, huy⟩))
            have hnwy : ¬ G.Adj w y := fun hwy ↦ by
              have hw1_deg : (G.neighborSet w ∩ I).ncard ≤ 1 :=
                Nat.le_of_lt_succ (hw_ex w hwC hwy)
              exact hzy_ne ((Set.ncard_le_one_iff (Set.toFinite _)).mp hw1_deg
                (show z ∈ G.neighborSet w ∩ I from ⟨hwz, hzI⟩)
                (show y ∈ G.neighborSet w ∩ I from ⟨hwy, hyI⟩))
            rw [powerDomSeq_succ_succ, powerDomSeq_one]
            refine Or.inr ⟨w, hC_sub_c hwC, hzc1, hwz, fun x hwx hxc1 ↦ ?_⟩
            refine huniq x hwx fun hxu1 ↦ hxc1 ?_
            rcases hpart.mem_or_mem x with hxC | hxI
            · exact hC_sub_c hxC
            · have hxu : x ∈ G.neighborSet u ∩ I := by
                rcases (G.mem_setClosedNeighborSet {u} x).mp hxu1 with hx_u | ⟨_, hs_u, hux⟩
                · exact absurd hxI (Set.disjoint_left.mp hpart.disjoint
                    (Set.mem_singleton_iff.mp hx_u ▸ huC))
                · rw [Set.mem_singleton_iff.mp hs_u] at hux; exact ⟨hux, hxI⟩
              rw [hu_eq, Set.mem_singleton_iff] at hxu
              exact absurd (hxu ▸ hwx) hnwy
      have hiter : ∀ k, powerDomSeq G {u} (k + 2) ⊆ powerDomSeq G {c} (k + 2) := by
        intro k; induction k with
        | zero => exact hP2
        | succ k ih =>
          rw [show k + 1 + 2 = (k + 2) + 1 by omega,
            powerDomSeq_add_one_of_pos G {u} (by omega),
            powerDomSeq_add_one_of_pos G {c} (by omega)]
          exact zeroForcingStep_mono ih
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr3
      have hcPDS : IsPowerDominatingSet G {c} :=
        isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq (k := 2) huPDS hsub12
      have hle : propagationRadiusOf G {c} ≤ propagationRadiusOf G {u} := by
        rw [propagationRadiusOf_le_iff hcPDS (by omega), hm, Nat.add_comm 3 m,
          show m + 3 = (m + 1) + 2 by omega]
        refine Set.eq_univ_of_univ_subset ?_
        have huniv := huPDS.powerDomSeq_propagationRadiusOf
        rw [hm, Nat.add_comm 3 m, show m + 3 = (m + 1) + 2 by omega] at huniv
        rw [← huniv]
        exact hiter (m + 1)
      exact ⟨c, hcC, hc2, hle⟩

private lemma two_le_ncard_externalPrivateNeighbors_inter_of_two_le_ncard [Finite V]
    {G : SimpleGraph V} {C I S : Set V} (hpart : G.IsSplitPartition C I) (hSC : S ⊆ C)
    (hSmin : IsMinimumPowerDominatingSet G S) (hcard2 : 2 ≤ S.ncard)
    {u : V} (huS : u ∈ S) : 2 ≤ (externalPrivateNeighbors G S u ∩ I).ncard := by
  have hpos_diff : 0 < (S \ {u}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem huS]; omega
  obtain ⟨s', hs'⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos_diff
  have hsubI : externalPrivateNeighbors G S u ⊆ I := fun v hv ↦
    (hpart.mem_or_mem v).resolve_left fun hvC ↦ by
      have hvs' : v ≠ s' := fun h ↦ hv.2 (h ▸ hs'.1)
      exact hv.1.2.2 s' hs'.1 hs'.2 (hpart.isClique (hSC hs'.1) hvC hvs'.symm)
  rw [Set.inter_eq_left.mpr hsubI]
  by_contra hlt; push Not at hlt
  have hC_sub : C ⊆ G.setClosedNeighborSet (S \ {u}) :=
    left_subset_setClosedNeighborSet_of_isSplitPartition hpart
      (Set.sdiff_subset.trans hSC) ⟨s', hs'⟩
  have hsub2 : G.setClosedNeighborSet S ⊆ powerDomSeq G (S \ {u}) 2 := by
    rw [powerDomSeq_succ_succ, powerDomSeq_one]
    intro w hw
    by_cases hw1 : w ∈ G.setClosedNeighborSet (S \ {u})
    · exact Or.inl hw1
    · have hw_ext : w ∈ externalPrivateNeighbors G S u := by
        rcases (G.mem_setClosedNeighborSet S w).mp hw with hwS | ⟨s, hsS, hsw⟩
        · by_cases hwu : w = u
          · exact absurd (hC_sub (hwu ▸ hSC huS)) hw1
          · exact absurd ((G.mem_setClosedNeighborSet (S \ {u}) w).mpr (Or.inl ⟨hwS, hwu⟩)) hw1
        · by_cases hsu : s = u
          · subst hsu
            refine ⟨⟨huS, hsw, fun v hvS hvu hvw ↦ hw1 ?_⟩, fun hwS ↦ ?_⟩
            · exact (G.mem_setClosedNeighborSet (S \ {s}) w).mpr (Or.inr ⟨v, ⟨hvS, hvu⟩, hvw⟩)
            · by_cases hwu : w = s
              · exact hw1 (hC_sub (hwu ▸ hSC hsS))
              · exact hw1 ((G.mem_setClosedNeighborSet (S \ {s}) w).mpr (Or.inl ⟨hwS, hwu⟩))
          · exact absurd
              ((G.mem_setClosedNeighborSet (S \ {u}) w).mpr (Or.inr ⟨s, ⟨hsS, hsu⟩, hsw⟩)) hw1
      refine Or.inr ⟨u, hC_sub (hSC huS), hw1, hw_ext.1.2.1, fun z huz hz1 ↦ ?_⟩
      have hz_ext : z ∈ externalPrivateNeighbors G S u := by
        refine ⟨⟨huS, huz, fun v hvS hvu hvz ↦ hz1 ?_⟩, fun hzS ↦ ?_⟩
        · exact (G.mem_setClosedNeighborSet (S \ {u}) z).mpr (Or.inr ⟨v, ⟨hvS, hvu⟩, hvz⟩)
        · by_cases hzu : z = u
          · exact hz1 (hC_sub (hzu ▸ hSC huS))
          · exact hz1 ((G.mem_setClosedNeighborSet (S \ {u}) z).mpr (Or.inl ⟨hzS, hzu⟩))
      exact (Set.ncard_le_one_iff (Set.toFinite _)).mp (by omega) hz_ext hw_ext
  have hPDS' := isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq (k := 2)
    hSmin.1 hsub2
  have hlt_card : (S \ {u}).ncard < powerDominationNumber G := by
    rw [← hSmin.2]; exact Set.ncard_sdiff_singleton_lt_of_mem huS
  exact absurd (powerDominationNumber_le_of_isPowerDominatingSet hPDS') (not_le.mpr hlt_card)

private lemma two_le_ncard_externalPrivateNeighbors_inter_of_isOptimal [Finite V]
    {G : SimpleGraph V} {C I S : Set V} (hpart : G.IsSplitPartition C I) (hSC : S ⊆ C)
    (hSopt : IsOptimalPowerDominatingSet G S)
    (hmax : ∀ T : Set V, IsOptimalPowerDominatingSet G T → T ⊆ G.setNeighborSet I →
      (G.setClosedNeighborSet T).ncard ≤ (G.setClosedNeighborSet S).ncard)
    (hex2 : ∃ c ∈ C, 2 ≤ (G.neighborSet c ∩ I).ncard)
    (hr3 : 3 ≤ propagationRadius G)
    {u : V} (huS : u ∈ S) : 2 ≤ (externalPrivateNeighbors G S u ∩ I).ncard := by
  by_cases hcard1 : S.ncard = 1
  · obtain ⟨u₀, hSeq⟩ := Set.ncard_eq_one.mp hcard1
    have hu_eq : u = u₀ := by rw [hSeq] at huS; exact huS
    subst hu_eq
    subst hSeq
    have hext_eq : externalPrivateNeighbors G {u} u ∩ I = G.neighborSet u ∩ I := by
      ext v
      simp only [Set.mem_inter_iff, mem_externalPrivateNeighbors, isExternalPrivateNeighbor_iff,
        isPrivateNeighbor_iff, Set.mem_singleton_iff, mem_neighborSet]
      refine ⟨fun ⟨⟨⟨_, huv, _⟩, _⟩, hvI⟩ ↦ ⟨huv, hvI⟩,
        fun ⟨huv, hvI⟩ ↦ ⟨⟨⟨trivial, huv, fun _ hw hne ↦ absurd hw hne⟩,
          fun hv ↦ Set.disjoint_left.mp hpart.disjoint (hv ▸ hSC huS) hvI⟩, hvI⟩⟩
    rw [hext_eq]
    by_contra hlt; push Not at hlt
    obtain ⟨c, hcC, hc2⟩ := hex2
    obtain ⟨c', hc'C, hc'2, hc'_rad⟩ :=
      exists_left_two_neighbors_le_propagationRadiusOf hpart (hSC huS) hcC hc2 hSopt.1.1
        (by omega) (hSopt.2 ▸ hr3)
    have hc'PDS : IsPowerDominatingSet G {c'} :=
      isPowerDominatingSet_singleton_left_of_isPowerDominatingSet_singleton hpart
        (hSC huS) hc'C hSopt.1.1 (by omega)
    have hc'N : ({c'} : Set V) ⊆ G.setNeighborSet I := by
      obtain ⟨y, hyc', hyI⟩ :=
        (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (G.neighborSet c' ∩ I).ncard)
      exact Set.singleton_subset_iff.mpr ((G.mem_setNeighborSet I c').mpr ⟨y, hyI, hyc'.symm⟩)
    have hc'_min : IsMinimumPowerDominatingSet G {c'} :=
      ⟨hc'PDS, by rw [Set.ncard_singleton, ← hSopt.1.2, hcard1]⟩
    have hc'_opt : IsOptimalPowerDominatingSet G {c'} :=
      ⟨hc'_min, le_antisymm (hc'_rad.trans_eq hSopt.2)
        (propagationRadius_le_propagationRadiusOf hc'_min)⟩
    have hle := hmax {c'} hc'_opt hc'N
    rw [ncard_setClosedNeighborSet_left_eq hpart (Set.singleton_subset_iff.mpr hc'C) ⟨c', rfl⟩,
      ncard_setClosedNeighborSet_left_eq hpart hSC ⟨u, huS⟩,
      setNeighborSet_singleton, setNeighborSet_singleton] at hle
    omega
  · have hpos : 1 ≤ S.ncard := by
      have : Nonempty V := ⟨u⟩
      rw [hSopt.1.2]; exact one_le_powerDominationNumber G
    exact two_le_ncard_externalPrivateNeighbors_inter_of_two_le_ncard hpart hSC hSopt.1
      (by omega) huS

private lemma exists_max_closedNeighbor_isOptimal [Finite V] {G : SimpleGraph V}
    {C I : Set V} (hconn : G.Connected) (hpart : G.IsSplitPartition C I)
    (hC : C.Nonempty) (hI : I.Nonempty) :
    ∃ S : Set V, IsOptimalPowerDominatingSet G S ∧ S ⊆ G.setNeighborSet I ∧
      ∀ T : Set V, IsOptimalPowerDominatingSet G T → T ⊆ G.setNeighborSet I →
        (G.setClosedNeighborSet T).ncard ≤ (G.setClosedNeighborSet S).ncard := by
  let M : Set ℕ := {k : ℕ | ∃ T : Set V, IsOptimalPowerDominatingSet G T ∧
    T ⊆ G.setNeighborSet I ∧ (G.setClosedNeighborSet T).ncard = k}
  have hM : M.Nonempty := by
    obtain ⟨S₀, hS₀, hSN, _⟩ :=
      exists_isOptimalPowerDominatingSet_subset_setNeighborSet hconn hpart hC hI
    exact ⟨_, S₀, hS₀, hSN, rfl⟩
  have hMbdd : BddAbove M := ⟨Nat.card V, fun _ ⟨_, _, _, hcard⟩ ↦
    hcard ▸ (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (Set.ncard_univ V)⟩
  obtain ⟨S, hS, hSN, hSk⟩ := Nat.sSup_mem hM hMbdd
  exact ⟨S, hS, hSN, fun T hT hTN ↦ hSk ▸ le_csSup hMbdd ⟨T, hT, hTN, rfl⟩⟩

private lemma powerDomSeq_singleton_two_eq_univ_of_forall_le_one [Finite V] {G : SimpleGraph V}
    {C I : Set V} (hconn : G.Connected) (hpart : G.IsSplitPartition C I)
    (hC : C.Nonempty) (hle1 : ∀ c ∈ C, (G.neighborSet c ∩ I).ncard ≤ 1)
    {c₀ : V} (hc₀ : c₀ ∈ C) :
    powerDomSeq G {c₀} 2 = Set.univ := by
  have hC_sub : C ⊆ G.setClosedNeighborSet {c₀} :=
    left_subset_setClosedNeighborSet_of_isSplitPartition hpart
      (Set.singleton_subset_iff.mpr hc₀) ⟨c₀, rfl⟩
  rw [powerDomSeq_succ_succ, powerDomSeq_one]
  refine Set.eq_univ_of_forall fun v ↦ ?_
  rcases hpart.mem_or_mem v with hvC | hvI
  · exact Or.inl (hC_sub hvC)
  · by_cases hv1 : v ∈ G.setClosedNeighborSet {c₀}
    · exact Or.inl hv1
    · obtain ⟨c, hcC, hvc⟩ := exists_adj_left_of_isSplitPartition hconn hpart hC hvI
      refine Or.inr ⟨c, hC_sub hcC, hv1, hvc.symm, fun w hcw hw1 ↦ ?_⟩
      have hwI : w ∈ I := (hpart.mem_or_mem w).resolve_left fun hwC ↦ hw1 (hC_sub hwC)
      exact (Set.ncard_le_one_iff (Set.toFinite _)).mp (hle1 c hcC)
        (show w ∈ G.neighborSet c ∩ I from ⟨hcw, hwI⟩)
        (show v ∈ G.neighborSet c ∩ I from ⟨hvc.symm, hvI⟩)

private lemma powerDominationNumber_and_rad_le_two_of_forall_le_one [Finite V]
    {G : SimpleGraph V} {C I : Set V}
    (hconn : G.Connected) (hpart : G.IsSplitPartition C I) (hC : C.Nonempty)
    (hle1 : ∀ c ∈ C, (G.neighborSet c ∩ I).ncard ≤ 1) :
    powerDominationNumber G = 1 ∧ propagationRadius G ≤ 2 := by
  obtain ⟨c₀, hc₀⟩ := hC
  have : Nonempty V := ⟨c₀⟩
  have hP2 := powerDomSeq_singleton_two_eq_univ_of_forall_le_one hconn hpart ⟨c₀, hc₀⟩ hle1 hc₀
  have hPDS : IsPowerDominatingSet G {c₀} :=
    Set.eq_univ_of_univ_subset (hP2 ▸ powerDomSeq_subset_powerDomClosure G {c₀} 2)
  have hγ : powerDominationNumber G = 1 := le_antisymm
    (by simpa using powerDominationNumber_le_of_isPowerDominatingSet hPDS)
    (one_le_powerDominationNumber G)
  have hmin : IsMinimumPowerDominatingSet G {c₀} := ⟨hPDS, by rw [Set.ncard_singleton, hγ]⟩
  have hrad : propagationRadius G ≤ 2 :=
    (propagationRadius_le_propagationRadiusOf hmin).trans
      ((propagationRadiusOf_le_iff hPDS (by omega)).mpr hP2)
  exact ⟨hγ, hrad⟩

private lemma three_mul_powerDominationNumber_le_of_two_le_powerDom [Fintype V]
    {G : SimpleGraph V} {C I : Set V}
    (hconn : G.Connected) (hpart : G.IsSplitPartition C I) (hC : C.Nonempty) (hI : I.Nonempty)
    (hγ2 : 2 ≤ powerDominationNumber G) :
    3 * powerDominationNumber G ≤ Fintype.card V := by
  classical
  obtain ⟨S, hSopt, hSN, hNC⟩ :=
    exists_isOptimalPowerDominatingSet_subset_setNeighborSet hconn hpart hC hI
  have hSC : S ⊆ C := hSN.trans hNC
  have hdisj : S.PairwiseDisjoint (fun u ↦ externalPrivateNeighbors G S u ∩ I) :=
    fun _ _ _ _ hne ↦ (disjoint_externalPrivateNeighbors hne).mono Set.inter_subset_left
      Set.inter_subset_left
  have hsub : (⋃ u ∈ S, externalPrivateNeighbors G S u ∩ I) ⊆ I :=
    Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hSfin := Set.toFinite S
  have hsum : 2 * S.ncard ≤ (⋃ u ∈ S, externalPrivateNeighbors G S u ∩ I).ncard := by
    have hbi : (⋃ u ∈ S, externalPrivateNeighbors G S u ∩ I) =
        ⋃ u ∈ hSfin.toFinset, externalPrivateNeighbors G S u ∩ I := by
      ext v; simp
    rw [hbi, ncard_biUnion_finset hSfin.toFinset _
      (by simpa [Set.Finite.coe_toFinset] using hdisj) (fun _ _ ↦ Set.toFinite _)]
    calc 2 * S.ncard = ∑ _ ∈ hSfin.toFinset, 2 := by
          rw [Set.ncard_eq_toFinset_card S hSfin]; simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ hSfin.toFinset, (externalPrivateNeighbors G S u ∩ I).ncard :=
          Finset.sum_le_sum fun u hu ↦
            two_le_ncard_externalPrivateNeighbors_inter_of_two_le_ncard hpart hSC hSopt.1
              (hSopt.1.2 ▸ hγ2) (hSfin.mem_toFinset.mp hu)
  have hI_ge : 2 * powerDominationNumber G ≤ I.ncard := by
    rw [← hSopt.1.2]
    exact hsum.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
  have hC_ge : powerDominationNumber G ≤ C.ncard := by
    rw [← hSopt.1.2]; exact Set.ncard_le_ncard hSC (Set.toFinite C)
  have hcardV : C.ncard + I.ncard = Fintype.card V := by
    rw [← Set.ncard_union_eq hpart.disjoint (Set.toFinite C) (Set.toFinite I),
      hpart.union_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

/-- In a finite connected split graph `(C, I)` with nonempty parts, if some vertex of `C` has at
least two neighbors in `I`, then $2(\mathrm{rad}_p(G) - 1) + 3\gamma_p(G) \le |V(G)|$. -/
theorem two_mul_rad_sub_one_add_three_mul_le_of_exists_two_le [Fintype V]
    {G : SimpleGraph V} {C I : Set V}
    (hconn : G.Connected) (hpart : G.IsSplitPartition C I) (hC : C.Nonempty) (hI : I.Nonempty)
    (hex2 : ∃ c ∈ C, 2 ≤ (G.neighborSet c ∩ I).ncard) :
    2 * (propagationRadius G - 1) + 3 * powerDominationNumber G ≤ Fintype.card V := by
  classical
  have ⟨y₀, _⟩ := hI
  have : Nonempty V := ⟨y₀⟩
  have hcardV : C.ncard + I.ncard = Fintype.card V := by
    rw [← Set.ncard_union_eq hpart.disjoint (Set.toFinite C) (Set.toFinite I),
      hpart.union_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
  by_cases hr1 : propagationRadius G ≤ 1
  · by_cases hγ2 : 2 ≤ powerDominationNumber G
    · have h3 := three_mul_powerDominationNumber_le_of_two_le_powerDom hconn hpart hC hI hγ2
      omega
    · obtain ⟨c, hcC, hc2⟩ := hex2
      have hC1 : 1 ≤ C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr ⟨c, hcC⟩
      have hI2 : 2 ≤ I.ncard :=
        hc2.trans (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite I))
      omega
  · by_cases hr2 : propagationRadius G = 2 ∧ powerDominationNumber G = 1
    · obtain ⟨hr2_eq, hg1⟩ := hr2
      obtain ⟨c, hcC, hc2⟩ := hex2
      have hC_ge2 : 2 ≤ C.ncard := by
        have h1 := propagationRadius_le_ncard_sdiff_add_one_of_isSplitPartition hconn hpart hC hI
        omega
      have hc_not_dom : ¬ G.IsDominatingSet {c} := fun hdom ↦ by
        have hcPDS := IsDominatingSet.isPowerDominatingSet hdom
        have hc_min : IsMinimumPowerDominatingSet G {c} :=
          ⟨hcPDS, by rw [Set.ncard_singleton, hg1]⟩
        have hrad1 := (propagationRadius_le_propagationRadiusOf hc_min).trans_eq
          ((propagationRadiusOf_eq_one_iff_isDominatingSet hcPDS).mpr hdom)
        omega
      have hI_sdiff_ne : (I \ G.neighborSet c).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        apply hc_not_dom
        rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ,
          setClosedNeighborSet_left_eq_union hpart (Set.singleton_subset_iff.mpr hcC) ⟨c, rfl⟩,
          setNeighborSet_singleton]
        refine Set.eq_univ_of_forall fun v ↦ ?_
        rcases hpart.mem_or_mem v with hvC | hvI
        · exact Or.inl hvC
        · by_contra hvn
          exact Set.notMem_empty v (hemp ▸ ⟨hvI, fun hvc ↦ hvn (Or.inr ⟨hvc, hvI⟩)⟩)
      have hI_ge3 : 3 ≤ I.ncard := by
        have hsub : G.neighborSet c ∩ I ⊆ I := Set.inter_subset_right
        have hsplitI := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite I)
        have hdiff_eq : I \ (G.neighborSet c ∩ I) = I \ G.neighborSet c := by ext v; simp
        rw [hdiff_eq] at hsplitI
        have hpos := (Set.ncard_pos (Set.toFinite _)).mpr hI_sdiff_ne
        omega
      omega
    · have hr_case : 3 ≤ propagationRadius G ∨ 2 ≤ powerDominationNumber G := by
        have hgp1 := one_le_powerDominationNumber G
        omega
      obtain ⟨S, hSopt, hSN, hmax⟩ := exists_max_closedNeighbor_isOptimal hconn hpart hC hI
      have hSC : S ⊆ C := hSN.trans (setNeighborSet_right_subset_left_of_isSplitPartition hpart)
      have hSne : S.Nonempty := by
        have hpos : 0 < S.ncard := by rw [hSopt.1.2]; exact one_le_powerDominationNumber G
        exact (Set.ncard_pos (Set.toFinite S)).mp hpos
      have hex_epn : ∀ u ∈ S, 2 ≤ (externalPrivateNeighbors G S u ∩ I).ncard := fun u huS ↦
        hr_case.elim
          (fun hr3 ↦ two_le_ncard_externalPrivateNeighbors_inter_of_isOptimal hpart hSC hSopt
            hmax hex2 hr3 huS)
          (fun hg2 ↦ two_le_ncard_externalPrivateNeighbors_inter_of_two_le_ncard hpart hSC hSopt.1
            (hSopt.1.2 ▸ hg2) huS)
      have hNS_I_ge : 2 * powerDominationNumber G ≤ (G.setNeighborSet S ∩ I).ncard := by
        have hdisj : S.PairwiseDisjoint (fun u ↦ externalPrivateNeighbors G S u ∩ I) :=
          fun _ _ _ _ hne ↦ (disjoint_externalPrivateNeighbors hne).mono Set.inter_subset_left
            Set.inter_subset_left
        have hsub : (⋃ u ∈ S, externalPrivateNeighbors G S u ∩ I) ⊆ G.setNeighborSet S ∩ I :=
          Set.iUnion₂_subset fun u huS v hv ↦
            ⟨(G.mem_setNeighborSet S v).mpr ⟨u, huS, hv.1.1.2.1⟩, hv.2⟩
        have hSfin := Set.toFinite S
        have hsum : 2 * S.ncard ≤ (⋃ u ∈ S, externalPrivateNeighbors G S u ∩ I).ncard := by
          have hbi : (⋃ u ∈ S, externalPrivateNeighbors G S u ∩ I) =
              ⋃ u ∈ hSfin.toFinset, externalPrivateNeighbors G S u ∩ I := by
            ext v; simp
          rw [hbi, ncard_biUnion_finset hSfin.toFinset _
            (by simpa [Set.Finite.coe_toFinset] using hdisj) (fun _ _ ↦ Set.toFinite _)]
          calc 2 * S.ncard = ∑ _ ∈ hSfin.toFinset, 2 := by
                rw [Set.ncard_eq_toFinset_card S hSfin]; simp [Nat.mul_comm]
            _ ≤ ∑ u ∈ hSfin.toFinset, (externalPrivateNeighbors G S u ∩ I).ncard :=
                Finset.sum_le_sum fun u hu ↦ hex_epn u (hSfin.mem_toFinset.mp hu)
        rw [← hSopt.1.2]
        exact hsum.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
      have hC_sdiff_ge : propagationRadius G - 1 ≤ (C \ S).ncard := by
        have h1 := propagationRadiusOf_le_ncard_sdiff_add_one_of_subset_left hpart hSopt.1.1
          hSC hSne
        rw [hSopt.2] at h1; omega
      have hI_sdiff_ge : propagationRadius G - 1 ≤ (I \ G.setNeighborSet S).ncard := by
        let r := propagationRadius G
        have hr_eq : propagationRadiusOf G S = r := hSopt.2
        have huniv : powerDomSeq G S r = Set.univ :=
          hr_eq ▸ hSopt.1.1.powerDomSeq_propagationRadiusOf
        have hV_sdiff : Set.univ \ powerDomSeq G S 1 = I \ G.setNeighborSet S := by
          rw [powerDomSeq_one, setClosedNeighborSet_left_eq_union hpart hSC hSne]
          ext v; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union,
            Set.mem_inter_iff, not_or, not_and]
          refine ⟨fun ⟨hvC, hvn⟩ ↦ ⟨(hpart.mem_or_mem v).resolve_left hvC, fun hvN ↦ hvn hvN
            ((hpart.mem_or_mem v).resolve_left hvC)⟩,
            fun ⟨hvI, hvN⟩ ↦ ⟨fun hvC ↦ Set.disjoint_left.mp hpart.disjoint hvC hvI,
              fun h ↦ absurd h hvN⟩⟩
        have hsum_le : ∑ i ∈ Finset.Ico 1 r, (powerDomSeq G S (i + 1) \ powerDomSeq G S i).ncard ≤
            (I \ G.setNeighborSet S).ncard := by
          rw [← hV_sdiff, ← huniv]
          have hdisj : (Finset.Ico 1 r : Set ℕ).PairwiseDisjoint
              (fun i ↦ powerDomSeq G S (i + 1) \ powerDomSeq G S i) := fun i hi j hj hij ↦ by
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact Set.disjoint_left.mpr fun x ⟨hx1, _⟩ ⟨_, hxnot⟩ ↦
                hxnot (powerDomSeq_mono_step G S (by omega) hx1)
            · exact Set.disjoint_left.mpr fun x ⟨_, hxnot⟩ ⟨hx1, _⟩ ↦
                hxnot (powerDomSeq_mono_step G S (by omega) hx1)
          rw [← ncard_biUnion_finset (Finset.Ico 1 r) _ hdisj fun _ _ ↦ Set.toFinite _]
          refine Set.ncard_le_ncard (Set.iUnion₂_subset fun i hi x hx ↦ ?_) (Set.toFinite _)
          exact ⟨powerDomSeq_mono_step G S (Finset.mem_Ico.mp hi).2 hx.1, fun hx1 ↦
            hx.2 (powerDomSeq_mono_step G S (Finset.mem_Ico.mp hi).1 hx1)⟩
        have hsum_ge : r - 1 ≤ ∑ i ∈ Finset.Ico 1 r,
            (powerDomSeq G S (i + 1) \ powerDomSeq G S i).ncard := by
          calc r - 1 = ∑ _ ∈ Finset.Ico 1 r, 1 := by simp
            _ ≤ ∑ i ∈ Finset.Ico 1 r, (powerDomSeq G S (i + 1) \ powerDomSeq G S i).ncard :=
                Finset.sum_le_sum fun i hi ↦ by
                  obtain ⟨hi1, hir⟩ := Finset.mem_Ico.mp hi
                  exact hSopt.1.1.one_le_ncard_powerDomSeq_add_one_sdiff hi1 (hr_eq ▸ hir)
        exact hsum_ge.trans hsum_le
      have hC_split := Set.ncard_sdiff_add_ncard_of_subset hSC (Set.toFinite C)
      have hI_split := Set.ncard_sdiff_add_ncard_of_subset
        (Set.inter_subset_right : G.setNeighborSet S ∩ I ⊆ I) (Set.toFinite I)
      have hI_diff : I \ (G.setNeighborSet S ∩ I) = I \ G.setNeighborSet S := by ext v; simp
      rw [hI_diff] at hI_split
      rw [hSopt.1.2] at hC_split
      omega

private lemma two_le_ncard_left_of_cliqueNum [Finite V] {G : SimpleGraph V} {C I : Set V}
    (hconn : G.Connected) (hpart : G.IsSplitPartition C I) (hC : C.Nonempty) (hI : I.Nonempty)
    (hmax : C.ncard = G.cliqueNum) : 2 ≤ C.ncard := by
  classical
  by_contra hlt
  have hC1 : C.ncard = 1 := by
    have := (Set.ncard_pos (Set.toFinite C)).mpr hC; omega
  obtain ⟨c, hCeq⟩ := Set.ncard_eq_one.mp hC1
  obtain ⟨y, hyI⟩ := hI
  obtain ⟨u, huC, hyu⟩ := exists_adj_left_of_isSplitPartition hconn hpart hC hyI
  have huc : u = c := by rw [hCeq] at huC; exact huC
  subst huc
  have hcl : G.IsClique ({u, y} : Finset V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hyu.symm
    · exact hyu
    · exact absurd rfl hab
  have h2 : 2 ≤ G.cliqueNum := by
    have hcard : ({u, y} : Finset V).card = 2 := Finset.card_pair hyu.ne'
    exact hcard ▸ hcl.card_le_cliqueNum
  omega

private lemma nonempty_iso_pathGraph_four_of_ncard_eq_two [Finite V] {G : SimpleGraph V}
    {C I : Set V} (hconn : G.Connected) (hpart : G.IsSplitPartition C I)
    (hC2 : C.ncard = 2) (hI2 : I.ncard = 2)
    (hle1 : ∀ c ∈ C, (G.neighborSet c ∩ I).ncard ≤ 1) :
    Nonempty (G ≃g pathGraph 4) := by
  obtain ⟨c₁, c₂, hc₁₂, hCeq⟩ := Set.ncard_eq_two.mp hC2
  obtain ⟨y₁, y₂, hy₁₂, hIeq⟩ := Set.ncard_eq_two.mp hI2
  have hc₁C : c₁ ∈ C := by rw [hCeq]; exact Or.inl rfl
  have hc₂C : c₂ ∈ C := by rw [hCeq]; exact Or.inr rfl
  have hy₁I : y₁ ∈ I := by rw [hIeq]; exact Or.inl rfl
  have hy₂I : y₂ ∈ I := by rw [hIeq]; exact Or.inr rfl
  have hne_CI : ∀ c ∈ C, ∀ y ∈ I, c ≠ y := fun c hc y hy hcy ↦
    Set.disjoint_left.mp hpart.disjoint hc (hcy ▸ hy)
  obtain ⟨a₁, ha₁C, hy₁a₁⟩ := exists_adj_left_of_isSplitPartition hconn hpart ⟨c₁, hc₁C⟩ hy₁I
  obtain ⟨a₂, ha₂C, hy₂a₂⟩ := exists_adj_left_of_isSplitPartition hconn hpart ⟨c₁, hc₁C⟩ hy₂I
  have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ by
    subst heq
    exact hy₁₂ ((Set.ncard_le_one_iff (Set.toFinite _)).mp (hle1 a₁ ha₁C)
      (show y₁ ∈ G.neighborSet a₁ ∩ I from ⟨hy₁a₁.symm, hy₁I⟩)
      (show y₂ ∈ G.neighborSet a₁ ∩ I from ⟨hy₂a₂.symm, hy₂I⟩))
  have hCeq' : C = {a₁, a₂} := by
    rw [hCeq] at ha₁C ha₂C ⊢
    rcases ha₁C with rfl | rfl <;> rcases ha₂C with rfl | rfl
    · exact absurd rfl ha₁₂
    · rfl
    · exact Set.pair_comm _ _
    · exact absurd rfl ha₁₂
  have hn_y₁a₂ : ¬ G.Adj y₁ a₂ := fun hadj ↦
    hy₁₂ ((Set.ncard_le_one_iff (Set.toFinite _)).mp (hle1 a₂ ha₂C)
      (show y₁ ∈ G.neighborSet a₂ ∩ I from ⟨hadj.symm, hy₁I⟩)
      (show y₂ ∈ G.neighborSet a₂ ∩ I from ⟨hy₂a₂.symm, hy₂I⟩))
  have hn_y₂a₁ : ¬ G.Adj y₂ a₁ := fun hadj ↦
    hy₁₂ ((Set.ncard_le_one_iff (Set.toFinite _)).mp (hle1 a₁ ha₁C)
      (show y₁ ∈ G.neighborSet a₁ ∩ I from ⟨hy₁a₁.symm, hy₁I⟩)
      (show y₂ ∈ G.neighborSet a₁ ∩ I from ⟨hadj.symm, hy₂I⟩))
  have ha₁a₂ : G.Adj a₁ a₂ := hpart.isClique ha₁C ha₂C ha₁₂
  have hn_y₁y₂ : ¬ G.Adj y₁ y₂ := fun hadj ↦ hpart.isIndepSet hy₁I hy₂I hy₁₂ hadj
  have h_a₁y₁ : a₁ ≠ y₁ := hne_CI a₁ ha₁C y₁ hy₁I
  have h_a₁y₂ : a₁ ≠ y₂ := hne_CI a₁ ha₁C y₂ hy₂I
  have h_a₂y₁ : a₂ ≠ y₁ := hne_CI a₂ ha₂C y₁ hy₁I
  have h_a₂y₂ : a₂ ≠ y₂ := hne_CI a₂ ha₂C y₂ hy₂I
  let f : Fin 4 → V := fun i ↦
    match i with
    | ⟨0, _⟩ => y₁
    | ⟨1, _⟩ => a₁
    | ⟨2, _⟩ => a₂
    | ⟨3, _⟩ => y₂
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢ <;>
      simp_all [eq_comm]
  have hfsurj : Function.Surjective f := fun v ↦ by
    rcases hpart.mem_or_mem v with hvC | hvI
    · rw [hCeq'] at hvC
      rcases hvC with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rw [hIeq] at hvI
      rcases hvI with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
  let e : Fin 4 ≃ V := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  refine ⟨(RelIso.mk e ?_).symm⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [f, e, pathGraph_adj, Nat.reduceAdd, Nat.reduceEqDiff, or_self, or_true, true_or,
      iff_true, iff_false, SimpleGraph.irrefl]
  · exact hy₁a₁
  · exact hn_y₁a₂
  · exact hn_y₁y₂
  · exact hy₁a₁.symm
  · exact ha₁a₂
  · exact fun h ↦ hn_y₂a₁ h.symm
  · exact fun h ↦ hn_y₁a₂ h.symm
  · exact ha₁a₂.symm
  · exact hy₂a₂.symm
  · exact fun h ↦ hn_y₁y₂ h.symm
  · exact hn_y₂a₁
  · exact hy₂a₂

/-- **Sharp Split-Graph Upper Bound**: for every finite connected split graph `G` with split
partition `(C, I)`, nonempty `C` and `I`, maximum clique `C`, and `G` not isomorphic to $P_4$,
$2(\mathrm{rad}_p(G) - 1) + 3\gamma_p(G) \le |V(G)|$. -/
theorem two_mul_rad_sub_one_add_three_mul_le_of_isSplitPartition [Fintype V]
    {G : SimpleGraph V} {C I : Set V}
    (hconn : G.Connected) (hpart : G.IsSplitPartition C I) (hC : C.Nonempty) (hI : I.Nonempty)
    (hmax : C.ncard = G.cliqueNum) (hne : IsEmpty (G ≃g pathGraph 4)) :
    2 * (propagationRadius G - 1) + 3 * powerDominationNumber G ≤ Fintype.card V := by
  by_cases hex2 : ∃ c ∈ C, 2 ≤ (G.neighborSet c ∩ I).ncard
  · exact two_mul_rad_sub_one_add_three_mul_le_of_exists_two_le hconn hpart hC hI hex2
  · push Not at hex2
    have hle1 : ∀ c ∈ C, (G.neighborSet c ∩ I).ncard ≤ 1 := fun c hc ↦ Nat.le_of_lt_succ (hex2 c hc)
    obtain ⟨hγ1, hrad2⟩ := powerDominationNumber_and_rad_le_two_of_forall_le_one hconn hpart hC hle1
    have hC2 : 2 ≤ C.ncard := two_le_ncard_left_of_cliqueNum hconn hpart hC hI hmax
    have hI1 : 1 ≤ I.ncard := (Set.ncard_pos (Set.toFinite I)).mpr hI
    have hcardV : C.ncard + I.ncard = Fintype.card V := by
      rw [← Set.ncard_union_eq hpart.disjoint (Set.toFinite C) (Set.toFinite I),
        hpart.union_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
    by_cases hrad1 : propagationRadius G ≤ 1
    · omega
    · by_cases hI2 : 2 ≤ I.ncard
      · by_cases hcard5 : 5 ≤ Fintype.card V
        · omega
        · exfalso
          have hCeq2 : C.ncard = 2 := by omega
          have hIeq2 : I.ncard = 2 := by omega
          exact hne.elim (nonempty_iso_pathGraph_four_of_ncard_eq_two hconn hpart hCeq2 hIeq2
            hle1).some
      · have hIeq1 : I.ncard = 1 := by omega
        obtain ⟨y, hIeq⟩ := Set.ncard_eq_one.mp hIeq1
        obtain ⟨c, hcC, hyc⟩ := exists_adj_left_of_isSplitPartition hconn hpart hC
          (by rw [hIeq]; rfl)
        have hdom : G.IsDominatingSet {c} := by
          rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ,
            setClosedNeighborSet_left_eq_union hpart (Set.singleton_subset_iff.mpr hcC) ⟨c, rfl⟩,
            setNeighborSet_singleton]
          refine Set.eq_univ_of_forall fun v ↦ ?_
          rcases hpart.mem_or_mem v with hvC | hvI
          · exact Or.inl hvC
          · rw [hIeq, Set.mem_singleton_iff] at hvI
            exact Or.inr ⟨hvI ▸ hyc.symm, hIeq ▸ hvI ▸ rfl⟩
        have hmin : IsMinimumPowerDominatingSet G {c} :=
          ⟨IsDominatingSet.isPowerDominatingSet hdom, by rw [Set.ncard_singleton, hγ1]⟩
        have hle1_rad := (propagationRadius_le_propagationRadiusOf hmin).trans_eq
          ((propagationRadiusOf_eq_one_iff_isDominatingSet hmin.1).mpr hdom)
        omega

/-- Rational form of the sharp split-graph upper bound:
$\mathrm{rad}_p(G) \le \frac{|V(G)| - 3\gamma_p(G)}{2} + 1$ for every finite connected split
graph `(C, I)` with nonempty parts, maximum clique `C`, and `G ≇ P_4`. -/
theorem rat_propagationRadius_le_of_isSplitPartition [Fintype V]
    {G : SimpleGraph V} {C I : Set V}
    (hconn : G.Connected) (hpart : G.IsSplitPartition C I) (hC : C.Nonempty) (hI : I.Nonempty)
    (hmax : C.ncard = G.cliqueNum) (hne : IsEmpty (G ≃g pathGraph 4)) :
    (propagationRadius G : ℚ) ≤
      ((Fintype.card V : ℚ) - 3 * (powerDominationNumber G : ℚ)) / 2 + 1 := by
  have hnat := two_mul_rad_sub_one_add_three_mul_le_of_isSplitPartition
    hconn hpart hC hI hmax hne
  have h1 : 1 ≤ propagationRadius G := one_le_propagationRadius G
  have hle : 2 * propagationRadius G + 3 * powerDominationNumber G ≤ Fintype.card V + 2 := by omega
  have hrat : 2 * (propagationRadius G : ℚ) + 3 * (powerDominationNumber G : ℚ) ≤
      (Fintype.card V : ℚ) + 2 := by exact_mod_cast hle
  linarith

/-- For any finite nonempty connected split graph with $\mathrm{rad}_p(G) \ge 3$,
$2(\mathrm{rad}_p(G) - 1) + 3\gamma_p(G) \le |V(G)|$. -/
theorem two_mul_rad_sub_one_add_three_mul_le_of_isSplit [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) (hsplit : G.IsSplit)
    (hrad : 3 ≤ propagationRadius G) :
    2 * (propagationRadius G - 1) + 3 * powerDominationNumber G ≤ Fintype.card V := by
  obtain ⟨C, I, hpart⟩ := hsplit
  by_cases hI : I.Nonempty
  · by_cases hC : C.Nonempty
    · have hex2 : ∃ c ∈ C, 2 ≤ (G.neighborSet c ∩ I).ncard := by
        by_contra hall; push Not at hall
        have hle2 := (powerDominationNumber_and_rad_le_two_of_forall_le_one hconn hpart hC
          fun c hc ↦ Nat.le_of_lt_succ (hall c hc)).2
        omega
      exact two_mul_rad_sub_one_add_three_mul_le_of_exists_two_le hconn hpart hC hI hex2
    · rw [Set.not_nonempty_iff_eq_empty] at hC
      have hIuniv : I = Set.univ := by simpa [hC] using hpart.union_eq_univ
      have hGbot : G = ⊥ := by
        ext u v; refine ⟨fun huv ↦ ?_, False.elim⟩
        exact hpart.isIndepSet (hIuniv ▸ Set.mem_univ u) (hIuniv ▸ Set.mem_univ v) huv.ne huv
      have hsub : Subsingleton V := ⟨fun u v ↦ by
        obtain ⟨p⟩ := hconn.preconnected u v
        cases p with
        | nil => rfl
        | @cons _ w _ hadj _ => rw [hGbot] at hadj; exact False.elim hadj⟩
      have hGtop : G = ⊤ := by ext u v; simp [hGbot, Subsingleton.elim u v]
      rw [hGtop, propagationRadius_top_eq_one] at hrad
      omega
  · rw [Set.not_nonempty_iff_eq_empty] at hI
    have hCuniv : C = Set.univ := by simpa [hI] using hpart.union_eq_univ
    have hGtop : G = ⊤ := by
      ext u v; refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
      exact hpart.isClique (hCuniv ▸ Set.mem_univ u) (hCuniv ▸ Set.mem_univ v) hne
    rw [hGtop, propagationRadius_top_eq_one] at hrad
    omega

/-- Rational form of the split-graph bound on any finite nonempty connected split graph with
$\mathrm{rad}_p(G) \ge 3$. -/
theorem rat_propagationRadius_le_of_isSplit [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) (hsplit : G.IsSplit)
    (hrad : 3 ≤ propagationRadius G) :
    (propagationRadius G : ℚ) ≤
      ((Fintype.card V : ℚ) - 3 * (powerDominationNumber G : ℚ)) / 2 + 1 := by
  have hnat := two_mul_rad_sub_one_add_three_mul_le_of_isSplit hconn hsplit hrad
  have hle : 2 * propagationRadius G + 3 * powerDominationNumber G ≤ Fintype.card V + 2 := by omega
  have hrat : 2 * (propagationRadius G : ℚ) + 3 * (powerDominationNumber G : ℚ) ≤
      (Fintype.card V : ℚ) + 2 := by exact_mod_cast hle
  linarith

/-- `({1, 2}, {0, 3})` is a split partition of `pathGraph 4`. -/
theorem isSplitPartition_pathGraph_four :
    (pathGraph 4).IsSplitPartition ({1, 2} : Set (Fin 4)) ({0, 3} : Set (Fin 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    fin_cases v <;> simp at hv₁ hv₂
  · ext v; fin_cases v <;> simp
  · intro u hu v hv hne; fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
  · intro u hu v hv _ hadj; fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]

/-- The clique part `{1, 2}` of `pathGraph 4` has cardinality equal to `(pathGraph 4).cliqueNum`. -/
theorem ncard_pathGraph_four_clique_eq_cliqueNum :
    ({1, 2} : Set (Fin 4)).ncard = (pathGraph 4).cliqueNum := by
  rw [Set.ncard_pair (by decide)]
  refine le_antisymm ?_ ?_
  · have hcl : (pathGraph 4).IsNClique 2 {1, 2} :=
      ⟨by intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj], by decide⟩
    exact hcl.isClique.card_le_cliqueNum
  · obtain ⟨K, hK⟩ := (pathGraph 4).exists_isNClique_cliqueNum
    rw [← hK.card_eq]
    by_contra hlt; push Not at hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
    have h1 := hK.isClique ha hb hab
    have h2 := hK.isClique ha hc hac
    have h3 := hK.isClique hb hc hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [pathGraph_adj]

private lemma powerDomSeq_pathGraph_four_one_two :
    powerDomSeq (pathGraph 4) {1} 2 = Set.univ := by
  rw [powerDomSeq_succ_succ, powerDomSeq_one]
  refine Set.eq_univ_of_forall fun v ↦ ?_
  fin_cases v
  · exact Or.inl (((pathGraph 4).mem_setClosedNeighborSet {1} 0).mpr
      (Or.inr ⟨1, rfl, by simp [pathGraph_adj]⟩))
  · exact Or.inl (((pathGraph 4).mem_setClosedNeighborSet {1} 1).mpr (Or.inl rfl))
  · exact Or.inl (((pathGraph 4).mem_setClosedNeighborSet {1} 2).mpr
      (Or.inr ⟨1, rfl, by simp [pathGraph_adj]⟩))
  · refine Or.inr ⟨2, ((pathGraph 4).mem_setClosedNeighborSet {1} 2).mpr
      (Or.inr ⟨1, rfl, by simp [pathGraph_adj]⟩), ?_, by simp [pathGraph_adj], fun w hw hwn ↦ ?_⟩
    · simp [pathGraph_adj]
    · fin_cases w <;> simp_all [pathGraph_adj]

/-- The 4-vertex path graph `pathGraph 4` has power domination number `1`. -/
theorem powerDominationNumber_pathGraph_four : powerDominationNumber (pathGraph 4) = 1 := by
  refine le_antisymm ?_ (one_le_powerDominationNumber (pathGraph 4))
  have hPDS : IsPowerDominatingSet (pathGraph 4) {1} :=
    Set.eq_univ_of_univ_subset
      (powerDomSeq_pathGraph_four_one_two ▸ powerDomSeq_subset_powerDomClosure _ _ 2)
  simpa using powerDominationNumber_le_of_isPowerDominatingSet hPDS

/-- The 4-vertex path graph `pathGraph 4` has propagation radius `2`. -/
theorem propagationRadius_pathGraph_four : propagationRadius (pathGraph 4) = 2 := by
  refine le_antisymm ?_ ?_
  · have hPDS : IsPowerDominatingSet (pathGraph 4) {1} :=
      Set.eq_univ_of_univ_subset
        (powerDomSeq_pathGraph_four_one_two ▸ powerDomSeq_subset_powerDomClosure _ _ 2)
    have hmin : IsMinimumPowerDominatingSet (pathGraph 4) {1} :=
      ⟨hPDS, by rw [Set.ncard_singleton, powerDominationNumber_pathGraph_four]⟩
    exact (propagationRadius_le_propagationRadiusOf hmin).trans
      ((propagationRadiusOf_le_iff hPDS (by omega)).mpr powerDomSeq_pathGraph_four_one_two)
  · rw [le_propagationRadius_iff]
    intro S ⟨hPDS, hcard⟩
    rw [powerDominationNumber_pathGraph_four] at hcard
    obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp hcard
    by_contra hlt; push Not at hlt
    have h1 := hPDS.one_le_propagationRadiusOf
    have heq1 : propagationRadiusOf (pathGraph 4) {v} = 1 := by omega
    have huniv : powerDomSeq (pathGraph 4) {v} 1 = Set.univ := by
      rw [← propagationRadiusOf_le_iff hPDS le_rfl, heq1]
    rw [powerDomSeq_one, setClosedNeighborSet_singleton] at huniv
    fin_cases v
    · have h3 := Set.eq_univ_iff_forall.mp huniv 3; simp [pathGraph_adj] at h3
    · have h3 := Set.eq_univ_iff_forall.mp huniv 3; simp [pathGraph_adj] at h3
    · have h0 := Set.eq_univ_iff_forall.mp huniv 0; simp [pathGraph_adj] at h0
    · have h0 := Set.eq_univ_iff_forall.mp huniv 0; simp [pathGraph_adj] at h0

/-- Counterexample on `pathGraph 4` certifying connectivity, a split partition `({1, 2}, {0, 3})`
with nonempty parts and maximum clique `{1, 2}`, $\gamma_p(P_4) = 1$, and $\mathrm{rad}_p(P_4) = 2$,
while disproving the unguarded inequality $\mathrm{rad}_p(G) \le (n - 3\gamma_p(G))/2 + 1$
(`2 > (4 - 3) / 2 + 1 = 3 / 2`). -/
theorem erratum_split_graph_pathGraph_four :
    (pathGraph 4).Connected ∧
      (pathGraph 4).IsSplitPartition ({1, 2} : Set (Fin 4)) ({0, 3} : Set (Fin 4)) ∧
      ({1, 2} : Set (Fin 4)).Nonempty ∧
      ({0, 3} : Set (Fin 4)).Nonempty ∧
      ({1, 2} : Set (Fin 4)).ncard = (pathGraph 4).cliqueNum ∧
      powerDominationNumber (pathGraph 4) = 1 ∧
      propagationRadius (pathGraph 4) = 2 ∧
      ¬ (2 * (propagationRadius (pathGraph 4) - 1) + 3 * powerDominationNumber (pathGraph 4) ≤
          Fintype.card (Fin 4)) ∧
      ¬ ((propagationRadius (pathGraph 4) : ℚ) ≤
          ((Fintype.card (Fin 4) : ℚ) - 3 * (powerDominationNumber (pathGraph 4) : ℚ)) / 2 +
            1) := by
  refine ⟨connected_pathGraph.mpr (by decide), isSplitPartition_pathGraph_four, ⟨1, Or.inl rfl⟩,
    ⟨0, Or.inl rfl⟩, ncard_pathGraph_four_clique_eq_cliqueNum,
    powerDominationNumber_pathGraph_four, propagationRadius_pathGraph_four, ?_, ?_⟩
  · rw [propagationRadius_pathGraph_four, powerDominationNumber_pathGraph_four]; decide
  · rw [propagationRadius_pathGraph_four, powerDominationNumber_pathGraph_four]; norm_num

end SplitBounds

end Papers.arxiv_2510_02211
