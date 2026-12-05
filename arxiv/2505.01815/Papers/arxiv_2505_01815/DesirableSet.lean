module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Michael A. Henning, "Paired
   domination in graphs with minimum degree four", arXiv:2505.01815,
   https://arxiv.org/abs/2505.01815, DOI: https://doi.org/10.1016/j.disc.2025.114923. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01815.ColoredGraph

/-!
# Potential Weights, $D$-Desirable Sets, and Recoloring Weight-Drop Bounds

Potential-function and augmenting-set machinery for the paired-domination upper bound on
minimum-degree-$4$ graphs: vertex weights $\mathrm{w}(v)$ and total graph weights
$\mathrm{w}(G_D)$, characterization of paired dominating sets via $\mathrm{w}(G_D) = 0$, weight
decrease $\xi(S) = \mathrm{w}(G_D) - \mathrm{w}(G_{D \cup S})$, $D$-desirable sets satisfying
$\xi(S) \ge 76.5 |S|$, constructors for single-edge, two-disjoint-edge, and pairwise-disjoint
edge-union augmenting sets, and reusable amber-recoloring and beige-edge-loss weight-drop bounds.

## Main declarations

- **Potential weights and paired domination**: `pdVertexWeight`,
  `pdVertexWeight_of_mem_beigeSet`, `pdGraphWeight`,
  `pdGraphWeight_eq`, `pdGraphWeight_empty`,
  `isPairedDominatingSet_iff_cyanFinset_eq_univ`,
  `isPairedDominatingSet_iff_pdGraphWeight_eq_zero`,
  `pdGraphWeight_pos_iff_amberFinset_nonempty`,
  `pdVertexWeight_mono_antitone`,
  `sum_pdVertexWeight_sub_le_pdGraphWeight_sub`.
- **Weight decrease and $D$-desirable sets**: `pdWeightDecrease`,
  `IsDesirableSet`, `IsDesirableSet.even_card`,
  `IsDesirableSet.two_le_card`, `isDesirableSet_of_le`,
  `isDesirableSet_of_sum_le`, `isDesirableSet_pair_of_le`,
  `isDesirableSet_pair_of_sum_le`, `isDesirableSet_four_of_le`,
  `isDesirableSet_four_of_sum_le`,
  `isDesirableSet_biUnion_pair_of_le`,
  `isDesirableSet_biUnion_pair_of_sum_le`.
- **Recoloring and beige-edge-loss bounds**:
  `twelve_le_pdVertexWeight_sub_of_mem_amberSet`,
  `pdVertexWeight_sub_eq_of_amberDegree_eq_zero`,
  `fourteen_le_pdVertexWeight_sub_of_amberDegree_le_three`,
  `sixteen_le_pdVertexWeight_sub_of_amberDegree_le_two`,
  `eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one`,
  `amberDegree_union_eq_zero_of_amberNeighborFinset_subset`,
  `mem_cyanSet_union_of_mem_beigeSet_of_amberNeighborFinset_subset`,
  `pdVertexWeight_sub_eq_self_of_mem_beigeSet_of_amberNeighborFinset_subset`,
  `pdVertexWeight_sub_eq_of_mem_beigeOfDeg_one`,
  `two_mul_setDegree_le_pdVertexWeight_sub`,
  `two_mul_card_neighborFinset_inter_le_pdVertexWeight_sub`,
  `two_mul_sum_setDegree_le_sum_pdVertexWeight_sub`,
  `two_mul_sum_card_neighborFinset_inter_le_sum_pdVertexWeight_sub`.

## Source correspondence

Corresponds to `main.tex` (Section 4):
- `\label{S:proof}` (Table 3, vertex weights $\mathrm{w}(v)$, graph weight $\mathrm{w}(G_D)$, and
  characterization $\mathrm{w}(G_D) = 0$): `pdVertexWeight`,
  `pdVertexWeight_of_mem_beigeSet`, `pdGraphWeight`,
  `pdGraphWeight_eq`, `pdGraphWeight_empty`,
  `isPairedDominatingSet_iff_cyanFinset_eq_univ`,
  `isPairedDominatingSet_iff_pdGraphWeight_eq_zero`,
  `pdGraphWeight_pos_iff_amberFinset_nonempty`,
  `pdVertexWeight_mono_antitone`.
- `\label{S:proof}` (weight decrease $\xi(S) = \mathrm{w}(G_D) - \mathrm{w}(G_{D \cup S})$ and
  $D$-desirable sets $\xi(S) \ge 76.5|S|$): `pdWeightDecrease`,
  `IsDesirableSet`, `IsDesirableSet.even_card`,
  `IsDesirableSet.two_le_card`, `isDesirableSet_of_le`,
  `isDesirableSet_pair_of_le`, `isDesirableSet_four_of_le`,
  `isDesirableSet_biUnion_pair_of_le`.
- `\label{S:proof}` and `\label{f:fact1}` (Table 4 amber-to-beige weight decreases and Table 5
  beige-edge-removal weight decreases): `twelve_le_pdVertexWeight_sub_of_mem_amberSet`,
  `pdVertexWeight_sub_eq_of_amberDegree_eq_zero`,
  `fourteen_le_pdVertexWeight_sub_of_amberDegree_le_three`,
  `sixteen_le_pdVertexWeight_sub_of_amberDegree_le_two`,
  `eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one`,
  `amberDegree_union_eq_zero_of_amberNeighborFinset_subset`,
  `mem_cyanSet_union_of_mem_beigeSet_of_amberNeighborFinset_subset`,
  `pdVertexWeight_sub_eq_self_of_mem_beigeSet_of_amberNeighborFinset_subset`,
  `pdVertexWeight_sub_eq_of_mem_beigeOfDeg_one`,
  `two_mul_card_neighborFinset_inter_le_pdVertexWeight_sub`,
  `two_mul_sum_card_neighborFinset_inter_le_sum_pdVertexWeight_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01815

open SimpleGraph

section MatchingHelpers

private lemma card_biUnion_pair {ι V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {I : Finset ι} {f g : ι → V} (hadj : ∀ i ∈ I, G.Adj (f i) (g i))
    (hdisj : (I : Set ι).PairwiseDisjoint fun i ↦ ({f i, g i} : Finset V)) :
    (I.biUnion fun i ↦ ({f i, g i} : Finset V)).card = 2 * I.card := by
  rw [Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun i hi ↦ Finset.card_pair (hadj i hi).ne,
    Finset.sum_const, smul_eq_mul, mul_comm]

end MatchingHelpers

/-! ### 2. Potential Weights and $D$-Desirable Sets -/

section PotentialAndDesirableSet

variable {V : Type*} [Fintype V]

/-- Paired-domination vertex potential weight $\mathrm{w}(v)$ in $G_D$: `45` on amber vertices,
`33` on $B_{\ge 4}$, `31` on $B_3$, `29` on $B_2$, `27` on $B_1$, and `0` otherwise. -/
noncomputable def pdVertexWeight (G : SimpleGraph V) (D : Set V) (v : V) : ℕ := by
  classical
  exact if v ∈ amberFinset G D then 45
    else if v ∈ beigeGeFour G D then 33
    else if v ∈ beigeOfDeg G D 3 then 31
    else if v ∈ beigeOfDeg G D 2 then 29
    else if v ∈ beigeOfDeg G D 1 then 27
    else 0

lemma pdVertexWeight_def [DecidableEq V] (G : SimpleGraph V) (D : Set V) (v : V) :
    pdVertexWeight G D v =
      if v ∈ amberFinset G D then 45
      else if v ∈ beigeGeFour G D then 33
      else if v ∈ beigeOfDeg G D 3 then 31
      else if v ∈ beigeOfDeg G D 2 then 29
      else if v ∈ beigeOfDeg G D 1 then 27
      else 0 := by
  dsimp only [pdVertexWeight]; split_ifs <;> rfl

lemma pdVertexWeight_le_fortyFive (G : SimpleGraph V) (D : Set V) (v : V) :
    pdVertexWeight G D v ≤ 45 := by classical dsimp only [pdVertexWeight]; split_ifs <;> omega

lemma pdVertexWeight_of_mem_amberSet {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∈ amberSet G D) : pdVertexWeight G D v = 45 := by classical simp [pdVertexWeight, hv]

lemma pdVertexWeight_of_mem_beigeGeFour {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∈ beigeGeFour G D) : pdVertexWeight G D v = 33 := by
  obtain ⟨hvB, h4⟩ := mem_beigeGeFour.mp hv
  classical simp [pdVertexWeight, notMem_amberSet_of_mem_beigeSet hvB, hvB, h4]

lemma pdVertexWeight_of_mem_beigeOfDeg_four {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∈ beigeOfDeg G D 4) : pdVertexWeight G D v = 33 := by
  obtain ⟨hvB, hdeg⟩ := mem_beigeOfDeg.mp hv
  exact pdVertexWeight_of_mem_beigeGeFour (mem_beigeGeFour.mpr ⟨hvB, by omega⟩)

lemma pdVertexWeight_of_mem_beigeOfDeg_three {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∈ beigeOfDeg G D 3) : pdVertexWeight G D v = 31 := by
  obtain ⟨hvB, hdeg⟩ := mem_beigeOfDeg.mp hv
  classical simp [pdVertexWeight, notMem_amberSet_of_mem_beigeSet hvB, hvB, hdeg]

lemma pdVertexWeight_of_mem_beigeOfDeg_two {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∈ beigeOfDeg G D 2) : pdVertexWeight G D v = 29 := by
  obtain ⟨hvB, hdeg⟩ := mem_beigeOfDeg.mp hv
  classical simp [pdVertexWeight, notMem_amberSet_of_mem_beigeSet hvB, hvB, hdeg]

lemma pdVertexWeight_of_mem_beigeOfDeg_one {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∈ beigeOfDeg G D 1) : pdVertexWeight G D v = 27 := by
  obtain ⟨hvB, hdeg⟩ := mem_beigeOfDeg.mp hv
  classical simp [pdVertexWeight, notMem_amberSet_of_mem_beigeSet hvB, hvB, hdeg]

lemma pdVertexWeight_of_mem_cyanSet {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {v : V} (hv : v ∈ cyanSet G D) :
    pdVertexWeight G D v = 0 := by
  have hA : v ∉ amberSet G D :=
    Set.disjoint_right.mp (disjoint_amberSet_cyanSet_of_isPerfectMatching hD) hv
  have hB : v ∉ beigeSet G D := Set.disjoint_right.mp (disjoint_beigeSet_cyanSet G D) hv
  classical simp [pdVertexWeight, hA, hB]

/-- Unified formula for the weight of any beige vertex when `G[D]` admits a perfect matching:
$\mathrm{w}(v) = 25 + 2 \min(\deg_A(v), 4)$. -/
theorem pdVertexWeight_of_mem_beigeSet {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {v : V} (hv : v ∈ beigeSet G D) :
    pdVertexWeight G D v = 25 + 2 * min (amberDegree G D v) 4 := by
  have h1 := one_le_amberDegree_of_mem_beigeSet hD hv
  obtain hge | h3 | h2 | h1' :
      4 ≤ amberDegree G D v ∨ amberDegree G D v = 3 ∨ amberDegree G D v = 2 ∨
        amberDegree G D v = 1 := by omega
  · rw [pdVertexWeight_of_mem_beigeGeFour (mem_beigeGeFour.mpr ⟨hv, hge⟩)]; omega
  · rw [pdVertexWeight_of_mem_beigeOfDeg_three (mem_beigeOfDeg.mpr ⟨hv, h3⟩)]; omega
  · rw [pdVertexWeight_of_mem_beigeOfDeg_two (mem_beigeOfDeg.mpr ⟨hv, h2⟩)]; omega
  · rw [pdVertexWeight_of_mem_beigeOfDeg_one (mem_beigeOfDeg.mpr ⟨hv, h1'⟩)]; omega

/-- Total potential weight $\mathrm{w}(G_D) = \sum_{v \in V} \mathrm{w}(v)$ of $G_D$. -/
noncomputable def pdGraphWeight (G : SimpleGraph V) (D : Set V) : ℕ :=
  ∑ v : V, pdVertexWeight G D v

lemma pdGraphWeight_def (G : SimpleGraph V) (D : Set V) :
    pdGraphWeight G D = ∑ v : V, pdVertexWeight G D v := by rfl

private lemma sum_pdVertexWeight_eq_mul_card {G : SimpleGraph V} {D : Set V} {T : Finset V}
    {c : ℕ} (hc : ∀ v ∈ T, pdVertexWeight G D v = c) :
    ∑ v ∈ T, pdVertexWeight G D v = c * T.card := by
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Explicit linear-combination formula for `pdGraphWeight` when `G[D]` has a perfect matching. -/
theorem pdGraphWeight_eq {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) :
    pdGraphWeight G D =
      45 * (amberFinset G D).card + 33 * (beigeGeFour G D).card +
        31 * (beigeOfDeg G D 3).card + 29 * (beigeOfDeg G D 2).card +
        27 * (beigeOfDeg G D 1).card := by
  classical
  have hdAB := disjoint_amberFinset_beigeFinset G D
  have hdABC := Finset.disjoint_union_left.mpr
    ⟨disjoint_amberFinset_cyanFinset_of_isPerfectMatching hD, disjoint_beigeFinset_cyanFinset G D⟩
  rw [pdGraphWeight_def, ← amberFinset_union_beigeFinset_union_cyanFinset G D,
    Finset.sum_union hdABC, Finset.sum_union hdAB, sum_beigeFinset_eq hD,
    sum_pdVertexWeight_eq_mul_card fun _ hv ↦
      pdVertexWeight_of_mem_amberSet (mem_amberFinset.mp hv),
    sum_pdVertexWeight_eq_mul_card fun _ hv ↦ pdVertexWeight_of_mem_beigeGeFour hv,
    sum_pdVertexWeight_eq_mul_card fun _ hv ↦ pdVertexWeight_of_mem_beigeOfDeg_three hv,
    sum_pdVertexWeight_eq_mul_card fun _ hv ↦ pdVertexWeight_of_mem_beigeOfDeg_two hv,
    sum_pdVertexWeight_eq_mul_card fun _ hv ↦ pdVertexWeight_of_mem_beigeOfDeg_one hv,
    sum_pdVertexWeight_eq_mul_card fun _ hv ↦
      pdVertexWeight_of_mem_cyanSet hD (mem_cyanFinset.mp hv)]
  omega

/-- At $D = \emptyset$, all vertices are amber and $\mathrm{w}(G_\emptyset) = 45 |V|$. -/
@[simp]
theorem pdGraphWeight_empty (G : SimpleGraph V) : pdGraphWeight G ∅ = 45 * Fintype.card V := by
  rw [pdGraphWeight_def, sum_pdVertexWeight_eq_mul_card fun v _ ↦
    pdVertexWeight_of_mem_amberSet (by simp : v ∈ amberSet G ∅), Finset.card_univ]

lemma isDominatingSet_iff_cyanFinset_eq_univ {G : SimpleGraph V} {D : Set V} :
    G.IsDominatingSet D ↔ cyanFinset G D = Finset.univ := by
  rw [isDominatingSet_iff_cyanSet_eq_univ, ← coe_cyanFinset, ← Finset.coe_univ, Finset.coe_inj]

/-- When `G[D]` admits a perfect matching, `D` is paired dominating iff `cyanFinset D = univ`. -/
theorem isPairedDominatingSet_iff_cyanFinset_eq_univ {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) :
    G.IsPairedDominatingSet D ↔ cyanFinset G D = Finset.univ := by
  rw [isPairedDominatingSet_iff, isDominatingSet_iff_cyanFinset_eq_univ]; exact and_iff_left hD

/-- When `G[D]` admits a perfect matching, `D` is paired dominating iff `pdGraphWeight D = 0`. -/
theorem isPairedDominatingSet_iff_pdGraphWeight_eq_zero {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) :
    G.IsPairedDominatingSet D ↔ pdGraphWeight G D = 0 := by
  rw [isPairedDominatingSet_iff_cyanFinset_eq_univ hD, pdGraphWeight_eq hD]
  refine ⟨fun hC ↦ ?_, fun h0 ↦ ?_⟩
  · have hA : amberFinset G D = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
        Finset.disjoint_left.mp (disjoint_amberFinset_cyanFinset_of_isPerfectMatching hD) hv
          (hC ▸ Finset.mem_univ v)
    have hBcard : (beigeFinset G D).card = 0 := by
      simp [beigeFinset_eq_empty_of_amberFinset_eq_empty hD hA]
    rw [card_beigeFinset_eq hD] at hBcard
    have hAcard : (amberFinset G D).card = 0 := by simp [hA]
    omega
  · classical
    have hA : amberFinset G D = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [hA, beigeFinset_eq_empty_of_amberFinset_eq_empty hD hA] using
      amberFinset_union_beigeFinset_union_cyanFinset G D

/-- When `G[D]` admits a perfect matching, `0 < pdGraphWeight D` iff `amberFinset D` is nonempty. -/
theorem pdGraphWeight_pos_iff_amberFinset_nonempty {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) :
    0 < pdGraphWeight G D ↔ (amberFinset G D).Nonempty := by
  rw [pdGraphWeight_eq hD]
  refine ⟨fun hpos ↦ Finset.card_pos.mp ?_, fun hne ↦ ?_⟩
  · by_contra hnot
    have hA : amberFinset G D = ∅ := Finset.card_eq_zero.mp (by omega)
    have hBcard : (beigeFinset G D).card = 0 := by
      simp [beigeFinset_eq_empty_of_amberFinset_eq_empty hD hA]
    rw [card_beigeFinset_eq hD] at hBcard; omega
  · have hcard := Finset.one_le_card.mpr hne; omega

/-- Pointwise antitonicity of `pdVertexWeight` under set inclusion when both `G[D]` and `G[D']`
admit perfect matchings. -/
theorem pdVertexWeight_mono_antitone {G : SimpleGraph V} {D D' : Set V} (hsub : D ⊆ D')
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce D').Subgraph, M.IsPerfectMatching) (v : V) :
    pdVertexWeight G D' v ≤ pdVertexWeight G D v := by
  rcases (amberSet_union_beigeSet_union_cyanSet G D ▸ Set.mem_univ v :
      v ∈ amberSet G D ∪ beigeSet G D ∪ cyanSet G D) with (hvA | hvB) | hvC
  · rw [pdVertexWeight_of_mem_amberSet hvA]; exact pdVertexWeight_le_fortyFive G D' v
  · have hvnotA' : v ∉ amberSet G D' := fun hvA' ↦
      Set.disjoint_left.mp (disjoint_amberSet_beigeSet G D) (amberSet_anti hsub hvA') hvB
    rcases (amberSet_union_beigeSet_union_cyanSet G D' ▸ Set.mem_univ v :
        v ∈ amberSet G D' ∪ beigeSet G D' ∪ cyanSet G D') with (hvA' | hvB') | hvC'
    · exact (hvnotA' hvA').elim
    · rw [pdVertexWeight_of_mem_beigeSet hD' hvB', pdVertexWeight_of_mem_beigeSet hD hvB]
      have hdeg := amberDegree_anti (G := G) hsub v; omega
    · rw [pdVertexWeight_of_mem_cyanSet hD' hvC']; exact Nat.zero_le _
  · rw [pdVertexWeight_of_mem_cyanSet hD' (cyanSet_mono hsub hvC),
      pdVertexWeight_of_mem_cyanSet hD hvC]

lemma pdGraphWeight_mono_antitone {G : SimpleGraph V} {D D' : Set V} (hsub : D ⊆ D')
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce D').Subgraph, M.IsPerfectMatching) :
    pdGraphWeight G D' ≤ pdGraphWeight G D :=
  Finset.sum_le_sum fun v _ ↦ pdVertexWeight_mono_antitone hsub hD hD' v

lemma sum_pdVertexWeight_sub_eq_pdGraphWeight_sub {G : SimpleGraph V} {D D' : Set V}
    (hsub : D ⊆ D') (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce D').Subgraph, M.IsPerfectMatching) :
    ∑ v : V, (pdVertexWeight G D v - pdVertexWeight G D' v) =
      pdGraphWeight G D - pdGraphWeight G D' := by
  have hadd : (∑ v : V, (pdVertexWeight G D v - pdVertexWeight G D' v)) + pdGraphWeight G D' =
      pdGraphWeight G D := by
    rw [pdGraphWeight_def, pdGraphWeight_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦
      Nat.sub_add_cancel (pdVertexWeight_mono_antitone hsub hD hD' v)
  omega

/-- Lower bound on `pdGraphWeight D - pdGraphWeight D'` by the pointwise drop over `Z`. -/
theorem sum_pdVertexWeight_sub_le_pdGraphWeight_sub {G : SimpleGraph V} {D D' : Set V}
    (hsub : D ⊆ D') (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce D').Subgraph, M.IsPerfectMatching) (Z : Finset V) :
    ∑ v ∈ Z, (pdVertexWeight G D v - pdVertexWeight G D' v) ≤
      pdGraphWeight G D - pdGraphWeight G D' := by
  rw [← sum_pdVertexWeight_sub_eq_pdGraphWeight_sub hsub hD hD']
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ Z)

lemma add_sum_pdVertexWeight_sub_le_pdGraphWeight_sub {G : SimpleGraph V} {D D' : Set V}
    (hsub : D ⊆ D') (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce D').Subgraph, M.IsPerfectMatching) {Z₁ Z₂ : Finset V}
    (hdisj : Disjoint Z₁ Z₂) :
    (∑ v ∈ Z₁, (pdVertexWeight G D v - pdVertexWeight G D' v)) +
        (∑ v ∈ Z₂, (pdVertexWeight G D v - pdVertexWeight G D' v)) ≤
      pdGraphWeight G D - pdGraphWeight G D' := by
  classical
  rw [← Finset.sum_union hdisj]
  exact sum_pdVertexWeight_sub_le_pdGraphWeight_sub hsub hD hD' (Z₁ ∪ Z₂)

/-- Real-valued weight decrease $\xi(S) = \mathrm{w}(G_D) - \mathrm{w}(G_{D \cup S})$. -/
noncomputable def pdWeightDecrease (G : SimpleGraph V) (D S : Set V) : ℝ :=
  (pdGraphWeight G D : ℝ) - (pdGraphWeight G (D ∪ S) : ℝ)

lemma pdWeightDecrease_def (G : SimpleGraph V) (D S : Set V) :
    pdWeightDecrease G D S = (pdGraphWeight G D : ℝ) - (pdGraphWeight G (D ∪ S) : ℝ) := by rfl

lemma pdWeightDecrease_eq_cast_sub {G : SimpleGraph V} {D S : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) :
    pdWeightDecrease G D S = ((pdGraphWeight G D - pdGraphWeight G (D ∪ S) : ℕ) : ℝ) := by
  rw [pdWeightDecrease_def,
    Nat.cast_sub (pdGraphWeight_mono_antitone Set.subset_union_left hD hD')]

/-- A nonempty finset `S` disjoint from `D` is a **$D$-desirable set** if `G[S]` admits a perfect
matching and $\xi(S) \ge 76.5 |S|$. -/
def IsDesirableSet (G : SimpleGraph V) (D : Set V) (S : Finset V) : Prop :=
  S.Nonempty ∧ Disjoint D (S : Set V) ∧
    (∃ M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching) ∧
    (76.5 : ℝ) * (S.card : ℝ) ≤ pdWeightDecrease G D (S : Set V)

lemma isDesirableSet_def (G : SimpleGraph V) (D : Set V) (S : Finset V) :
    IsDesirableSet G D S =
      (S.Nonempty ∧ Disjoint D (S : Set V) ∧
        (∃ M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching) ∧
        (76.5 : ℝ) * (S.card : ℝ) ≤ pdWeightDecrease G D (S : Set V)) := by rfl

@[grind =]
lemma isDesirableSet_iff {G : SimpleGraph V} {D : Set V} {S : Finset V} :
    IsDesirableSet G D S ↔
      S.Nonempty ∧ Disjoint D (S : Set V) ∧
        (∃ M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching) ∧
        (76.5 : ℝ) * (S.card : ℝ) ≤ pdWeightDecrease G D (S : Set V) := by rfl

lemma IsDesirableSet.nonempty {G : SimpleGraph V} {D : Set V} {S : Finset V}
    (h : IsDesirableSet G D S) : S.Nonempty := h.1

lemma IsDesirableSet.disjoint {G : SimpleGraph V} {D : Set V} {S : Finset V}
    (h : IsDesirableSet G D S) : Disjoint D (S : Set V) := h.2.1

lemma IsDesirableSet.exists_isPerfectMatching {G : SimpleGraph V} {D : Set V} {S : Finset V}
    (h : IsDesirableSet G D S) : ∃ M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching :=
  h.2.2.1

lemma IsDesirableSet.le_pdWeightDecrease {G : SimpleGraph V} {D : Set V} {S : Finset V}
    (h : IsDesirableSet G D S) : (76.5 : ℝ) * (S.card : ℝ) ≤ pdWeightDecrease G D (S : Set V) :=
  h.2.2.2

/-- Every $D$-desirable set has even cardinality. -/
theorem IsDesirableSet.even_card {G : SimpleGraph V} {D : Set V} {S : Finset V}
    (h : IsDesirableSet G D S) : Even S.card := by
  obtain ⟨M, hM⟩ := h.exists_isPerfectMatching; simpa using hM.even_card

/-- Every $D$-desirable set has cardinality at least `2`. -/
theorem IsDesirableSet.two_le_card {G : SimpleGraph V} {D : Set V} {S : Finset V}
    (h : IsDesirableSet G D S) : 2 ≤ S.card := by
  have hpos := Finset.one_le_card.mpr h.nonempty; obtain ⟨k, hk⟩ := h.even_card; omega

lemma IsDesirableSet.exists_isPerfectMatching_union {G : SimpleGraph V} {D : Set V} {S : Finset V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) (hS : IsDesirableSet G D S) :
    ∃ M : (G.induce (D ∪ (S : Set V))).Subgraph, M.IsPerfectMatching :=
  exists_isPerfectMatching_induce_union hS.disjoint hD hS.exists_isPerfectMatching

lemma IsDesirableSet.nat_le {G : SimpleGraph V} {D : Set V} {S : Finset V}
    (h : IsDesirableSet G D S) :
    153 * S.card + 2 * pdGraphWeight G (D ∪ (S : Set V)) ≤ 2 * pdGraphWeight G D := by
  have hreal := h.le_pdWeightDecrease; rw [pdWeightDecrease_def] at hreal
  have hcast : ((153 * S.card + 2 * pdGraphWeight G (D ∪ (S : Set V)) : ℕ) : ℝ) ≤
      ((2 * pdGraphWeight G D : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast hcast

lemma IsDesirableSet.pdGraphWeight_union_lt {G : SimpleGraph V} {D : Set V} {S : Finset V}
    (h : IsDesirableSet G D S) : pdGraphWeight G (D ∪ (S : Set V)) < pdGraphWeight G D := by
  have hcard := h.two_le_card; have hle := h.nat_le; omega

/-- Cleared-denominator `ℕ` introduction rule for `IsDesirableSet`. -/
theorem isDesirableSet_of_le {G : SimpleGraph V} {D : Set V} {S : Finset V} (hne : S.Nonempty)
    (hdisj : Disjoint D (S : Set V))
    (hS : ∃ M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching)
    (hle : 153 * S.card ≤ 2 * (pdGraphWeight G D - pdGraphWeight G (D ∪ (S : Set V)))) :
    IsDesirableSet G D S := by
  refine ⟨hne, hdisj, hS, ?_⟩
  have hpos := Finset.one_le_card.mpr hne
  have hwle : pdGraphWeight G (D ∪ (S : Set V)) ≤ pdGraphWeight G D := by omega
  rw [pdWeightDecrease_def, ← Nat.cast_sub hwle]
  have hcast : (153 : ℝ) * (S.card : ℝ) ≤
      2 * ((pdGraphWeight G D - pdGraphWeight G (D ∪ (S : Set V)) : ℕ) : ℝ) := by
    exact_mod_cast hle
  linarith

/-- Subset-sum introduction rule for `IsDesirableSet` over any witness finset `Z`. -/
theorem isDesirableSet_of_sum_le {G : SimpleGraph V} {D : Set V} {S : Finset V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) (hne : S.Nonempty)
    (hdisj : Disjoint D (S : Set V))
    (hS : ∃ M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching) (Z : Finset V)
    (hle : 153 * S.card ≤
      2 * ∑ v ∈ Z, (pdVertexWeight G D v - pdVertexWeight G (D ∪ (S : Set V)) v)) :
    IsDesirableSet G D S := by
  have hD' := exists_isPerfectMatching_induce_union hdisj hD hS
  have hsum := sum_pdVertexWeight_sub_le_pdGraphWeight_sub Set.subset_union_left hD hD' Z
  exact isDesirableSet_of_le hne hdisj hS (by omega)

/-- Pair constructor for `IsDesirableSet`: `{a, b}` is $D$-desirable whenever `G.Adj a b`,
`a ∉ D`, `b ∉ D`, and $\mathrm{w}(G_D) - \mathrm{w}(G_{D \cup \{a, b\}}) \ge 153$. -/
theorem isDesirableSet_pair_of_le [DecidableEq V] {G : SimpleGraph V} {D : Set V} {a b : V}
    (hadj : G.Adj a b) (ha : a ∉ D) (hb : b ∉ D)
    (hle : 153 ≤ pdGraphWeight G D - pdGraphWeight G (D ∪ ({a, b} : Set V))) :
    IsDesirableSet G D {a, b} := by
  have hcoe : (({a, b} : Finset V) : Set V) = ({a, b} : Set V) := by simp
  have hdisj : Disjoint D (({a, b} : Finset V) : Set V) := by
    rw [hcoe]; simp [Set.disjoint_right, ha, hb]
  refine isDesirableSet_of_le (Finset.insert_nonempty a {b}) hdisj
    (hcoe ▸ exists_isPerfectMatching_induce_pair hadj) ?_
  rw [Finset.card_pair hadj.ne, hcoe]; omega

/-- Subset-sum pair constructor for `IsDesirableSet`. -/
theorem isDesirableSet_pair_of_sum_le [DecidableEq V] {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {a b : V} (hadj : G.Adj a b)
    (ha : a ∉ D) (hb : b ∉ D) (Z : Finset V)
    (hle : 153 ≤ ∑ v ∈ Z, (pdVertexWeight G D v - pdVertexWeight G (D ∪ ({a, b} : Set V)) v)) :
    IsDesirableSet G D {a, b} := by
  have hdisj : Disjoint D ({a, b} : Set V) := by simp [Set.disjoint_right, ha, hb]
  have hD' := exists_isPerfectMatching_induce_union hdisj hD
    (exists_isPerfectMatching_induce_pair hadj)
  exact isDesirableSet_pair_of_le hadj ha hb
    (hle.trans (sum_pdVertexWeight_sub_le_pdGraphWeight_sub Set.subset_union_left hD hD' Z))

/-- Four-element constructor for `IsDesirableSet` from two vertex-disjoint edges `{a, b}` and
`{c, d}` outside `D` with weight decrease at least `306`. -/
theorem isDesirableSet_four_of_le [DecidableEq V] {G : SimpleGraph V} {D : Set V} {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (ha : a ∉ D) (hb : b ∉ D) (hc : c ∉ D) (hd : d ∉ D)
    (hle : 306 ≤ pdGraphWeight G D - pdGraphWeight G (D ∪ ({a, b, c, d} : Set V))) :
    IsDesirableSet G D {a, b, c, d} := by
  have hcoe : (({a, b, c, d} : Finset V) : Set V) = ({a, b, c, d} : Set V) := by simp
  have hdisj : Disjoint D (({a, b, c, d} : Finset V) : Set V) := by
    rw [hcoe]; simp [Set.disjoint_right, ha, hb, hc, hd]
  have hcard : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd.ne]
    · simp [hbc, hbd]
    · simp [hab.ne, hac, had]
  refine isDesirableSet_of_le (Finset.insert_nonempty a {b, c, d}) hdisj
    (hcoe ▸ exists_isPerfectMatching_induce_four hab hcd hac had hbc hbd) ?_
  rw [hcard, hcoe]; omega

/-- Subset-sum four-element constructor for `IsDesirableSet` from two vertex-disjoint edges. -/
theorem isDesirableSet_four_of_sum_le [DecidableEq V] {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (ha : a ∉ D) (hb : b ∉ D) (hc : c ∉ D) (hd : d ∉ D) (Z : Finset V)
    (hle : 306 ≤
      ∑ v ∈ Z, (pdVertexWeight G D v - pdVertexWeight G (D ∪ ({a, b, c, d} : Set V)) v)) :
    IsDesirableSet G D {a, b, c, d} := by
  have hdisj : Disjoint D ({a, b, c, d} : Set V) := by simp [Set.disjoint_right, ha, hb, hc, hd]
  have hD' := exists_isPerfectMatching_induce_union hdisj hD
    (exists_isPerfectMatching_induce_four hab hcd hac had hbc hbd)
  exact isDesirableSet_four_of_le hab hcd hac had hbc hbd ha hb hc hd
    (hle.trans (sum_pdVertexWeight_sub_le_pdGraphWeight_sub Set.subset_union_left hD hD' Z))

/-- Constructor for `IsDesirableSet` on a nonempty pairwise disjoint `Finset.biUnion` of edges. -/
theorem isDesirableSet_biUnion_pair_of_le {ι : Type*} [DecidableEq V] {G : SimpleGraph V}
    {D : Set V} {I : Finset ι} (hI : I.Nonempty) {f g : ι → V}
    (hadj : ∀ i ∈ I, G.Adj (f i) (g i))
    (hdisjI : (I : Set ι).PairwiseDisjoint fun i ↦ ({f i, g i} : Finset V))
    (hfD : ∀ i ∈ I, f i ∉ D) (hgD : ∀ i ∈ I, g i ∉ D)
    (hle : 153 * I.card ≤ pdGraphWeight G D -
      pdGraphWeight G (D ∪ ((I.biUnion fun i ↦ ({f i, g i} : Finset V)) : Set V))) :
    IsDesirableSet G D (I.biUnion fun i ↦ ({f i, g i} : Finset V)) := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hne : (I.biUnion fun i ↦ ({f i, g i} : Finset V)).Nonempty :=
    ⟨f i₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, by simp⟩⟩
  have hdisjD : Disjoint D ((I.biUnion fun i ↦ ({f i, g i} : Finset V)) : Set V) := by
    rw [Set.disjoint_right]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    rcases Finset.mem_insert.mp hxi with rfl | hxi'
    · exact hfD i hi
    · rw [Finset.mem_singleton.mp hxi']; exact hgD i hi
  refine isDesirableSet_of_le hne hdisjD
    (exists_isPerfectMatching_induce_biUnion_pair hadj hdisjI) ?_
  rw [card_biUnion_pair hadj hdisjI]; omega

/-- Subset-sum constructor for `IsDesirableSet` on a nonempty pairwise disjoint `Finset.biUnion`
of edges. -/
theorem isDesirableSet_biUnion_pair_of_sum_le {ι : Type*} [DecidableEq V] {G : SimpleGraph V}
    {D : Set V} (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {I : Finset ι}
    (hI : I.Nonempty) {f g : ι → V} (hadj : ∀ i ∈ I, G.Adj (f i) (g i))
    (hdisjI : (I : Set ι).PairwiseDisjoint fun i ↦ ({f i, g i} : Finset V))
    (hfD : ∀ i ∈ I, f i ∉ D) (hgD : ∀ i ∈ I, g i ∉ D) (Z : Finset V)
    (hle : 153 * I.card ≤ ∑ v ∈ Z, (pdVertexWeight G D v -
      pdVertexWeight G (D ∪ ((I.biUnion fun i ↦ ({f i, g i} : Finset V)) : Set V)) v)) :
    IsDesirableSet G D (I.biUnion fun i ↦ ({f i, g i} : Finset V)) := by
  have hdisjD : Disjoint D ((I.biUnion fun i ↦ ({f i, g i} : Finset V)) : Set V) := by
    rw [Set.disjoint_right]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    rcases Finset.mem_insert.mp hxi with rfl | hxi'
    · exact hfD i hi
    · rw [Finset.mem_singleton.mp hxi']; exact hgD i hi
  have hD' := exists_isPerfectMatching_induce_union hdisjD hD
    (exists_isPerfectMatching_induce_biUnion_pair hadj hdisjI)
  exact isDesirableSet_biUnion_pair_of_le hI hadj hdisjI hfD hgD
    (hle.trans (sum_pdVertexWeight_sub_le_pdGraphWeight_sub Set.subset_union_left hD hD' Z))

/-! ### 3. Reusable Recoloring, Amber-Drop, and Beige-Edge-Loss Lemmas -/

lemma pdVertexWeight_union_eq_zero_of_mem_right {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {u : V} (hu : u ∈ S) :
    pdVertexWeight G (D ∪ S) u = 0 :=
  pdVertexWeight_of_mem_cyanSet hD' (mem_cyanSet_union_of_mem_right hu)

lemma pdVertexWeight_sub_eq_self_of_mem_right {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {u : V} (hu : u ∈ S) :
    pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u = pdVertexWeight G D u := by
  rw [pdVertexWeight_union_eq_zero_of_mem_right hD' hu, Nat.sub_zero]

lemma pdVertexWeight_sub_eq_of_mem_amberSet_of_mem_right {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {u : V}
    (huA : u ∈ amberSet G D) (huS : u ∈ S) :
    pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u = 45 := by
  rw [pdVertexWeight_sub_eq_self_of_mem_right hD' huS, pdVertexWeight_of_mem_amberSet huA]

lemma mem_cyanSet_of_mem_setNeighborSet_of_amberDegree_eq_zero {G : SimpleGraph V} {D' : Set V}
    (hD' : ∃ M : (G.induce D').Subgraph, M.IsPerfectMatching) {u : V}
    (hu : u ∈ G.setNeighborSet D') (hdeg : amberDegree G D' u = 0) : u ∈ cyanSet G D' :=
  (mem_cyanSet_iff_of_isPerfectMatching hD').mpr
    ⟨hu, fun w hadj hwA ↦ amberDegree_eq_zero_iff.mp hdeg w hwA hadj⟩

lemma mem_cyanSet_union_of_forall_amberNeighborFinset {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {u : V}
    (hu : u ∈ G.setNeighborSet (D ∪ S))
    (hall : ∀ w ∈ amberNeighborFinset G D u, ∃ s ∈ S, G.Adj s w) :
    u ∈ cyanSet G (D ∪ S) := by
  refine mem_cyanSet_of_mem_setNeighborSet_of_amberDegree_eq_zero hD' hu
    (amberDegree_eq_zero_iff.mpr fun w hwA hadj ↦ ?_)
  obtain ⟨hwD, hwS⟩ := amberSet_union G D S ▸ hwA
  obtain ⟨s, hs, hsw⟩ := hall w (mem_amberNeighborFinset.mpr ⟨hadj, hwD⟩)
  exact mem_amberSet_iff.mp hwS s hs hsw

lemma amberDegree_union_add_one_le {G : SimpleGraph V} {D S : Set V} {u z : V}
    (hadj : G.Adj u z) (hzA : z ∈ amberSet G D) (hzS : ∃ s ∈ S, G.Adj s z) :
    amberDegree G (D ∪ S) u + 1 ≤ amberDegree G D u := by
  classical
  have hzmem : z ∈ amberNeighborFinset G D u := mem_amberNeighborFinset.mpr ⟨hadj, hzA⟩
  have hznot : z ∉ amberNeighborFinset G (D ∪ S) u := by
    simp only [mem_amberNeighborFinset, amberSet_union, Set.mem_inter_iff, mem_amberSet_iff]
    rintro ⟨-, -, hno⟩; obtain ⟨s, hs, hsz⟩ := hzS; exact hno s hs hsz
  have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨hzmem, amberNeighborFinset_anti (G := G) (T := D ∪ S) Set.subset_union_left u⟩)
  rwa [Finset.card_insert_of_notMem hznot, ← amberDegree_def, ← amberDegree_def] at hcard

lemma amberDegree_union_add_one_le_of_adj_mem {G : SimpleGraph V} {D S : Set V}
    (hS : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) {u s : V}
    (hadj : G.Adj u s) (hsA : s ∈ amberSet G D) (hsS : s ∈ S) :
    amberDegree G (D ∪ S) u + 1 ≤ amberDegree G D u := by
  obtain ⟨M, hM⟩ := hS
  obtain ⟨t, ht, -⟩ := Subgraph.isPerfectMatching_iff.mp hM ⟨s, hsS⟩
  exact amberDegree_union_add_one_le hadj hsA ⟨t.1, t.2, (M.adj_sub ht).symm⟩

private lemma amber_recolor_sub_ge {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {u : V}
    (hu : u ∈ amberSet G D) (hadj : ∃ s ∈ S, G.Adj s u) :
    20 - 2 * min (amberDegree G (D ∪ S) u) 4 ≤
      pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u := by
  obtain ⟨s, hs, hsu⟩ := hadj
  have hunotA : u ∉ amberSet G (D ∪ S) := fun hA ↦ mem_amberSet_iff.mp hA s (Or.inr hs) hsu
  rw [pdVertexWeight_of_mem_amberSet hu]
  rcases (amberSet_union_beigeSet_union_cyanSet G (D ∪ S) ▸ Set.mem_univ u :
      u ∈ amberSet G (D ∪ S) ∪ beigeSet G (D ∪ S) ∪ cyanSet G (D ∪ S)) with (huA' | huB') | huC'
  · exact (hunotA huA').elim
  · rw [pdVertexWeight_of_mem_beigeSet hD' huB']; omega
  · rw [pdVertexWeight_of_mem_cyanSet hD' huC']; omega

/-- Any $G_D$-amber vertex `u` adjacent to `S` loses at least `12` in weight in $G_{D \cup S}$. -/
theorem twelve_le_pdVertexWeight_sub_of_mem_amberSet {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {u : V}
    (hu : u ∈ amberSet G D) (hadj : ∃ s ∈ S, G.Adj s u) :
    12 ≤ pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u := by
  have h := amber_recolor_sub_ge hD' hu hadj; omega

/-- Any $G_D$-amber vertex `u` adjacent to `S` with `amberDegree (D ∪ S) u = 0` loses `45`. -/
theorem pdVertexWeight_sub_eq_of_amberDegree_eq_zero {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {u : V}
    (hu : u ∈ amberSet G D) (hadj : ∃ s ∈ S, G.Adj s u) (hdeg : amberDegree G (D ∪ S) u = 0) :
    pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u = 45 := by
  obtain ⟨s, hs, hsu⟩ := hadj
  have huN := (G.mem_setNeighborSet (D ∪ S) u).mpr ⟨s, Or.inr hs, hsu⟩
  rw [pdVertexWeight_of_mem_amberSet hu, pdVertexWeight_of_mem_cyanSet hD'
    (mem_cyanSet_of_mem_setNeighborSet_of_amberDegree_eq_zero hD' huN hdeg)]

/-- Any $G_D$-amber vertex `u` adjacent to `S` with `amberDegree (D ∪ S) u ≤ 3` loses at least
`14` in weight. -/
theorem fourteen_le_pdVertexWeight_sub_of_amberDegree_le_three {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {u : V}
    (hu : u ∈ amberSet G D) (hadj : ∃ s ∈ S, G.Adj s u) (hdeg : amberDegree G (D ∪ S) u ≤ 3) :
    14 ≤ pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u := by
  have h := amber_recolor_sub_ge hD' hu hadj; omega

/-- Any $G_D$-amber vertex `u` adjacent to `S` with `amberDegree (D ∪ S) u ≤ 2` loses at least
`16` in weight. -/
theorem sixteen_le_pdVertexWeight_sub_of_amberDegree_le_two {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {u : V}
    (hu : u ∈ amberSet G D) (hadj : ∃ s ∈ S, G.Adj s u) (hdeg : amberDegree G (D ∪ S) u ≤ 2) :
    16 ≤ pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u := by
  have h := amber_recolor_sub_ge hD' hu hadj; omega

/-- Any $G_D$-amber vertex `u` adjacent to `S` with `amberDegree (D ∪ S) u ≤ 1` loses at least
`18` in weight. -/
theorem eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {u : V}
    (hu : u ∈ amberSet G D) (hadj : ∃ s ∈ S, G.Adj s u) (hdeg : amberDegree G (D ∪ S) u ≤ 1) :
    18 ≤ pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u := by
  have h := amber_recolor_sub_ge hD' hu hadj; omega

lemma pdVertexWeight_sub_eq_self_of_mem_beigeSet_of_amberDegree_eq_zero {G : SimpleGraph V}
    {D S : Set V} (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {y : V}
    (hy : y ∈ beigeSet G D) (hdeg : amberDegree G (D ∪ S) y = 0) :
    pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y = pdVertexWeight G D y := by
  obtain ⟨u, huD, huy⟩ := (mem_beigeSet_iff.mp hy).1
  have hyN := (G.mem_setNeighborSet (D ∪ S) y).mpr ⟨u, Or.inl huD, huy⟩
  rw [pdVertexWeight_of_mem_cyanSet hD'
    (mem_cyanSet_of_mem_setNeighborSet_of_amberDegree_eq_zero hD' hyN hdeg), Nat.sub_zero]

/-- If all $G_D$-amber neighbors of `y` belong to `U` and `(U : Set V) ⊆ G.setNeighborSet S`, then
`y` has amber-degree `0` in $G_{D \cup S}$. -/
theorem amberDegree_union_eq_zero_of_amberNeighborFinset_subset {G : SimpleGraph V} {D S : Set V}
    {U : Finset V} (hU : (U : Set V) ⊆ G.setNeighborSet S) {y : V}
    (hyU : amberNeighborFinset G D y ⊆ U) : amberDegree G (D ∪ S) y = 0 := by
  refine amberDegree_eq_zero_iff.mpr fun w hwA hadj ↦ ?_
  obtain ⟨hwD, hwS⟩ := amberSet_union G D S ▸ hwA
  have hwU : w ∈ (U : Set V) := hyU (mem_amberNeighborFinset.mpr ⟨hadj, hwD⟩)
  obtain ⟨s, hs, hsw⟩ := (G.mem_setNeighborSet S w).mp (hU hwU)
  exact mem_amberSet_iff.mp hwS s hs hsw

/-- A $G_D$-beige vertex `y` whose $G_D$-amber neighborhood lies in `U ⊆ G.setNeighborSet S` is
recolored cyan in $G_{D \cup S}$. -/
theorem mem_cyanSet_union_of_mem_beigeSet_of_amberNeighborFinset_subset {G : SimpleGraph V}
    {D S : Set V} (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {U : Finset V}
    (hU : (U : Set V) ⊆ G.setNeighborSet S) {y : V} (hy : y ∈ beigeSet G D)
    (hyU : amberNeighborFinset G D y ⊆ U) : y ∈ cyanSet G (D ∪ S) := by
  obtain ⟨d, hd, hdy⟩ := (mem_beigeSet_iff.mp hy).1
  exact mem_cyanSet_of_mem_setNeighborSet_of_amberDegree_eq_zero hD'
    ((G.mem_setNeighborSet (D ∪ S) y).mpr ⟨d, Or.inl hd, hdy⟩)
    (amberDegree_union_eq_zero_of_amberNeighborFinset_subset hU hyU)

/-- A $G_D$-beige vertex `y` whose $G_D$-amber neighborhood lies in `U ⊆ G.setNeighborSet S` loses
its entire weight $\mathrm{w}(y)$ in $G_{D \cup S}$. -/
theorem pdVertexWeight_sub_eq_self_of_mem_beigeSet_of_amberNeighborFinset_subset
    {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {U : Finset V}
    (hU : (U : Set V) ⊆ G.setNeighborSet S) {y : V} (hy : y ∈ beigeSet G D)
    (hyU : amberNeighborFinset G D y ⊆ U) :
    pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y = pdVertexWeight G D y :=
  pdVertexWeight_sub_eq_self_of_mem_beigeSet_of_amberDegree_eq_zero hD' hy
    (amberDegree_union_eq_zero_of_amberNeighborFinset_subset hU hyU)

/-- Removing the unique amber neighbor `u` of `y ∈ B_1` recolors `y` cyan and decreases its weight
by `27`. -/
theorem pdVertexWeight_sub_eq_of_mem_beigeOfDeg_one {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching) {y u : V}
    (hy : y ∈ beigeOfDeg G D 1) (hu : u ∈ amberSet G D) (hyu : G.Adj y u)
    (huS : ∃ s ∈ S, G.Adj s u) :
    pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y = 27 := by
  obtain ⟨hyB, hdeg1⟩ := mem_beigeOfDeg.mp hy
  have hle := amberDegree_union_add_one_le hyu hu huS
  rw [pdVertexWeight_sub_eq_self_of_mem_beigeSet_of_amberDegree_eq_zero hD' hyB (by omega),
    pdVertexWeight_of_mem_beigeOfDeg_one hy]

/-- Beige edge-loss weight-drop bound in terms of `setDegree` when $\Delta_A(B) \le 4$: every edge
from `y ∈ B` to `U ⊆ A ∩ N(S)` decreases the weight of `y` by at least `2`. -/
theorem two_mul_setDegree_le_pdVertexWeight_sub {G : SimpleGraph V} {D S : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching)
    (hmax : maxAmberDegreeBeige G D ≤ 4) {U : Finset V}
    (hU : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S) {y : V} (hy : y ∈ beigeSet G D) :
    2 * setDegree G U y ≤ pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y := by
  classical
  have hydeg4 : amberDegree G D y ≤ 4 := (amberDegree_le_maxAmberDegreeBeige hy).trans hmax
  have hwD : pdVertexWeight G D y = 25 + 2 * amberDegree G D y := by
    rw [pdVertexWeight_of_mem_beigeSet hD hy]; omega
  have hsub1 : U.filter (G.Adj y) ⊆ amberNeighborFinset G D y := fun u hu ↦
    let ⟨huU, hyu⟩ := Finset.mem_filter.mp hu; mem_amberNeighborFinset.mpr ⟨hyu, (hU huU).1⟩
  have hsub2 := amberNeighborFinset_anti (G := G) (S := D) (T := D ∪ S) Set.subset_union_left y
  have hdisj : Disjoint (U.filter (G.Adj y)) (amberNeighborFinset G (D ∪ S) y) := by
    refine Finset.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    obtain ⟨s, hs, hsu⟩ := (G.mem_setNeighborSet S u).mp (hU (Finset.mem_filter.mp hu1).1).2
    exact mem_amberSet_iff.mp (amberSet_union G D S ▸ (mem_amberNeighborFinset.mp hu2).2).2 s hs hsu
  have hcard : setDegree G U y + amberDegree G (D ∪ S) y ≤ amberDegree G D y := by
    rw [setDegree_def G U y, amberDegree_def, amberDegree_def,
      ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  have hynotA' : y ∉ amberSet G (D ∪ S) := fun hyA' ↦
    Set.disjoint_left.mp (disjoint_amberSet_beigeSet G D)
      (amberSet_anti Set.subset_union_left hyA') hy
  rcases (amberSet_union_beigeSet_union_cyanSet G (D ∪ S) ▸ Set.mem_univ y :
      y ∈ amberSet G (D ∪ S) ∪ beigeSet G (D ∪ S) ∪ cyanSet G (D ∪ S)) with (hyA' | hyB') | hyC'
  · exact (hynotA' hyA').elim
  · rw [hwD, pdVertexWeight_of_mem_beigeSet hD' hyB']; omega
  · rw [hwD, pdVertexWeight_of_mem_cyanSet hD' hyC']; omega

/-- Beige edge-loss weight-drop bound when $\Delta_A(B) \le 4$: every edge from `y ∈ B` to
`U ⊆ A ∩ N(S)` decreases the weight of `y` by at least `2`. -/
theorem two_mul_card_neighborFinset_inter_le_pdVertexWeight_sub [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D S : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching)
    (hmax : maxAmberDegreeBeige G D ≤ 4) {U : Finset V}
    (hU : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S) {y : V} (hy : y ∈ beigeSet G D) :
    2 * (G.neighborFinset y ∩ U).card ≤ pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y := by
  rw [← setDegree_eq_card_neighborFinset_inter G U y]
  exact two_mul_setDegree_le_pdVertexWeight_sub hD hD' hmax hU hy

/-- Double-counting edge-loss bound in terms of `setDegree` between `U ⊆ A ∩ N(S)` and `B₀ ⊆ B`
when $\Delta_A(B) \le 4$. -/
theorem two_mul_sum_setDegree_le_sum_pdVertexWeight_sub {G : SimpleGraph V} {D S : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching)
    (hmax : maxAmberDegreeBeige G D ≤ 4) {U B₀ : Finset V}
    (hU : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S) (hB₀ : B₀ ⊆ beigeFinset G D) :
    2 * ∑ u ∈ U, setDegree G B₀ u ≤
      ∑ y ∈ B₀, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
  rw [sum_setDegree_comm G U B₀, Finset.mul_sum]
  exact Finset.sum_le_sum fun y hy ↦
    two_mul_setDegree_le_pdVertexWeight_sub hD hD' hmax hU (mem_beigeFinset.mp (hB₀ hy))

/-- Double-counting edge-loss bound between `U ⊆ A ∩ N(S)` and `B₀ ⊆ B` when $\Delta_A(B) \le 4$. -/
theorem two_mul_sum_card_neighborFinset_inter_le_sum_pdVertexWeight_sub [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D S : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching)
    (hmax : maxAmberDegreeBeige G D ≤ 4) {U B₀ : Finset V}
    (hU : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S) (hB₀ : B₀ ⊆ beigeFinset G D) :
    2 * ∑ u ∈ U, (G.neighborFinset u ∩ B₀).card ≤
      ∑ y ∈ B₀, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
  have heq : ∑ u ∈ U, (G.neighborFinset u ∩ B₀).card = ∑ u ∈ U, setDegree G B₀ u :=
    Finset.sum_congr rfl fun u _ ↦ (setDegree_eq_card_neighborFinset_inter G B₀ u).symm
  rw [heq]
  exact two_mul_sum_setDegree_le_sum_pdVertexWeight_sub hD hD' hmax hU hB₀

end PotentialAndDesirableSet

end Papers.arxiv_2505_01815
