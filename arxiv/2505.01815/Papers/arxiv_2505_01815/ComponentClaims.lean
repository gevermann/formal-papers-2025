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

public import Papers.arxiv_2505_01815.ColoredComponents
public import Papers.arxiv_2505_01815.DegreeClaims

/-!
# Amber Component Elimination and Beige Strata Reduction (Claims 6–10)

Structural elimination of long amber paths, amber cycles, high-degree beige strata, mixed
$P_1$–$P_2$ beige bridges, and the degree-$1$ beige stratum $B_1$ in the colored graph $G_D$ of a
minimum-degree-$4$ graph $G$ whose vertices of degree at least $5$ form an independent set, assuming
$G[D]$ admits a perfect matching and $G$ contains no $D$-desirable augmenting set:

- **Claim 6** (`isEmpty_iso_pathGraph_amberGraph_component`): $G[A]$ contains no path
  component $P_k$ of order $k \ge 3$.
- **Claim 7** (`isEmpty_iso_cycleGraph_amberGraph_component`): $G[A]$ contains no cycle
  component $C_k$ ($k \ge 3$), whence $G[A]$ is acyclic (`amberGraph_isAcyclic`) and
  $\Delta_A(A) \le 1$ (`maxAmberDegreeAmber_le_one`).
- **Claim 8** (`maxAmberDegreeBeige_le_two`): $\Delta_A(B) \le 2$.
- **Claim 9** (`not_adj_pathGraph_one_and_two_of_mem_beigeSet`,
  `not_adj_amberDegree_zero_and_one_of_mem_beigeSet`): no beige vertex has both a
  neighbor in a $P_1$-component ($\deg_A = 0$) and a neighbor in a $P_2$-component ($\deg_A = 1$)
  of $G[A]$.
- **Claim 10** (`beigeOfDeg_one_eq_empty`): $B_1 = \emptyset$, so $B = B_2$
  (`beigeFinset_eq_beigeOfDeg_two`) and every connected component of the active colored
  graph $G_D[A \cup B]$ is either a type-1 component or a type-2 component
  (`isTypeOneComponent_or_isTypeTwoComponent_of_no_desirableSet`).

## Main declarations

- `isEmpty_iso_pathGraph_amberGraph_component`: $G[A]$ has no $P_k$-component for
  $k \ge 3$.
- `isEmpty_iso_cycleGraph_amberGraph_component`: $G[A]$ has no $C_k$-component for
  $k \ge 3$.
- `maxAmberDegreeAmber_le_one`: $\Delta_A(A) \le 1$.
- `amberGraph_isAcyclic`: $G[A]$ is acyclic.
- `maxAmberDegreeBeige_le_two`: $\Delta_A(B) \le 2$.
- `not_adj_pathGraph_one_and_two_of_mem_beigeSet`: no beige vertex has neighbors in
  both a $P_1$-component and a $P_2$-component of $G[A]$.
- `not_adj_amberDegree_zero_and_one_of_mem_beigeSet`: degree-form of Claim 9 ruling out
  beige bridges between $\deg_A = 0$ and $\deg_A = 1$ amber vertices.
- `beigeOfDeg_one_eq_empty`: $B_1 = \emptyset$.
- `beigeFinset_eq_beigeOfDeg_two`: $B = B_2$.
- `isTypeOneComponent_or_isTypeTwoComponent_of_no_desirableSet`: every connected
  component of $G_D[A \cup B]$ is either a type-1 component or a type-2 component.

## Source correspondence

Corresponds to `main.tex` (Section 4, proof of
`\label{f:fact1}`, lines 498–576):
- `\label{c:claim6}` (no $P_k$-component of order $k \ge 3$ in $G[A]$):
  `isEmpty_iso_pathGraph_amberGraph_component`.
- `\label{c:claim7}` (no cycle component in $G[A]$) and post-Claim-7 reduction to isolated vertices
  and $P_2$-components ($\Delta_A(A) \le 1$):
  `isEmpty_iso_cycleGraph_amberGraph_component`,
  `amberGraph_isAcyclic`, `maxAmberDegreeAmber_le_one`.
- `\label{c:claim8}` ($\Delta_A(B) \le 2$): `maxAmberDegreeBeige_le_two`.
- `\label{c:claim9}` (no beige vertex adjacent to both a $P_1$-component and a $P_2$-component of
  $G[A]$): `not_adj_pathGraph_one_and_two_of_mem_beigeSet`,
  `not_adj_amberDegree_zero_and_one_of_mem_beigeSet`.
- `\label{c:claim10}` ($B_1 = \emptyset$): `beigeOfDeg_one_eq_empty`.
- Preamble to `\label{c:claim11}` ($B = B_2$ and decomposition of $G_D[A \cup B]$ into type-1 and
  type-2 components): `beigeFinset_eq_beigeOfDeg_two`,
  `isTypeOneComponent_or_isTypeTwoComponent_of_no_desirableSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01815

open SimpleGraph

/-! ### Private Potential-Drop and Double-Counting Helpers -/

section Helpers

private lemma mul_card_le_sum {α : Type*} {T : Finset α} {f : α → ℕ} {c : ℕ}
    (h : ∀ x ∈ T, c ≤ f x) : c * T.card ≤ ∑ x ∈ T, f x := by
  calc c * T.card = ∑ _ ∈ T, c := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ T, f x := Finset.sum_le_sum h

private lemma exists_isPerfectMatching_union_pair {V : Type*} {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {a b : V}
    (hadj : G.Adj a b) (ha : a ∉ D) (hb : b ∉ D) :
    ∃ M : (G.induce (D ∪ ({a, b} : Set V))).Subgraph, M.IsPerfectMatching :=
  exists_isPerfectMatching_induce_union (by simp [Set.disjoint_right, ha, hb]) hD
    (exists_isPerfectMatching_induce_pair hadj)

private lemma exists_isPerfectMatching_union_four {V : Type*} {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (ha : a ∉ D) (hb : b ∉ D) (hc : c ∉ D) (hd : d ∉ D) :
    ∃ M : (G.induce (D ∪ ({a, b, c, d} : Set V))).Subgraph, M.IsPerfectMatching :=
  exists_isPerfectMatching_induce_union (by simp [Set.disjoint_right, ha, hb, hc, hd]) hD
    (exists_isPerfectMatching_induce_four hab hcd hac had hbc hbd)

private lemma sub_amberDegree_le_beigeDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V} (hδ : 4 ≤ G.minDegree)
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {u : V}
    (huA : u ∈ amberSet G D) :
    4 - amberDegree G D u ≤ beigeDegree G D u := by
  have hsum := amberDegree_add_beigeDegree_eq_degree hD huA
  have hdeg := hδ.trans (G.minDegree_le_degree u)
  omega

private lemma exists_adj_mem_beigeSet_of_amberDegree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V} (hδ : 4 ≤ G.minDegree)
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {u : V}
    (huA : u ∈ amberSet G D) (hudeg : amberDegree G D u ≤ 2) :
    ∃ z ∈ beigeSet G D, G.Adj u z := by
  have hge := sub_amberDegree_le_beigeDegree hδ hD huA
  obtain ⟨z, hz⟩ := Finset.one_le_card.mp (show 1 ≤ (beigeNeighborFinset G D u).card by
    rw [← beigeDegree_def]; omega)
  obtain ⟨huz, hzB⟩ := (mem_beigeNeighborFinset_of_mem_amberSet huA).mp hz
  exact ⟨z, hzB, huz⟩

private lemma twentySeven_le_pdVertexWeight_of_mem_beigeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {y : V} (hy : y ∈ beigeSet G D) :
    27 ≤ pdVertexWeight G D y := by
  have h1 := one_le_amberDegree_of_mem_beigeSet hD hy
  rw [pdVertexWeight_of_mem_beigeSet hD hy]
  omega

private lemma twentyNine_le_pdVertexWeight_of_adj_pair {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    {y x₁ x₂ : V} (hy : y ∈ beigeSet G D)
    (hx₁ : x₁ ∈ amberSet G D) (hx₂ : x₂ ∈ amberSet G D)
    (hadj₁ : G.Adj y x₁) (hadj₂ : G.Adj y x₂) (hne : x₁ ≠ x₂) :
    29 ≤ pdVertexWeight G D y := by
  classical
  have hcard : 2 ≤ amberDegree G D y := by
    rw [amberDegree_def, ← Finset.card_pair hne]
    exact Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨mem_amberNeighborFinset.mpr ⟨hadj₁, hx₁⟩,
        Finset.singleton_subset_iff.mpr (mem_amberNeighborFinset.mpr ⟨hadj₂, hx₂⟩)⟩)
  rw [pdVertexWeight_of_mem_beigeSet hD hy]
  omega

private lemma disjoint_of_subset_amberSet_of_subset_beigeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Set V} {U B₀ : Finset V}
    (hU : ∀ u ∈ U, u ∈ amberSet G D) (hB₀ : B₀ ⊆ beigeFinset G D) :
    Disjoint U B₀ :=
  Finset.disjoint_left.mpr fun u huU huB₀ ↦
    notMem_amberSet_of_mem_beigeSet (mem_beigeFinset.mp (hB₀ huB₀)) (hU u huU)

private lemma setDegree_singleton_le_one {V : Type*} (G : SimpleGraph V) (x y : V) :
    setDegree G {y} x ≤ 1 := by
  classical
  rw [setDegree_def G]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_singleton y)

private lemma sum_pdVertexWeight_sub_eq_fortyFive_mul_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching)
    {U : Finset V} (hU : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S)
    (hcl : ∀ u ∈ U, u ∈ S ∨ amberNeighborFinset G D u ⊆ U) :
    ∑ u ∈ U, (pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u) = 45 * U.card := by
  have hpt : ∀ u ∈ U, pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u = 45 := by
    intro u hu
    obtain ⟨huA, huN⟩ := hU hu
    rcases hcl u hu with huS | hsub
    · exact pdVertexWeight_sub_eq_of_mem_amberSet_of_mem_right hD' huA huS
    · exact pdVertexWeight_sub_eq_of_amberDegree_eq_zero hD' huA
        ((G.mem_setNeighborSet S u).mp huN)
        (amberDegree_union_eq_zero_of_amberNeighborFinset_subset (fun x hx ↦ (hU hx).2) hsub)
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma mul_sum_beigeDegree_le_mul_sum_pdVertexWeight_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching)
    {U : Finset V} (hU : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S)
    (hnoBridge : ∀ y ∈ (beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G U y),
      amberNeighborFinset G D y ⊆ U)
    {a b : ℕ} (hwt : ∀ y ∈ (beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G U y),
      a * amberDegree G D y ≤ b * pdVertexWeight G D y) :
    a * ∑ x ∈ U, beigeDegree G D x ≤
      b * ∑ y ∈ (beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G U y),
        (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
  classical
  have hdeg_x : ∀ x ∈ U, beigeDegree G D x ≤
      setDegree G ((beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G U y)) x := by
    intro x hx
    rw [beigeDegree_def, setDegree_def G]
    refine Finset.card_le_card fun y hy ↦ ?_
    obtain ⟨hxy, hyB⟩ := (mem_beigeNeighborFinset_of_mem_amberSet (hU hx).1).mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_beigeFinset.mpr hyB, one_le_setDegree_iff.mpr ⟨x, hx, hxy.symm⟩⟩, hxy⟩
  have hdeg_y : ∀ y ∈ (beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G U y),
      a * setDegree G U y ≤ b * (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
    intro y hy
    have hyB : y ∈ beigeSet G D := mem_beigeFinset.mp (Finset.mem_filter.mp hy).1
    have hset_le : setDegree G U y ≤ amberDegree G D y := by
      rw [setDegree_def G, amberDegree_def]
      exact Finset.card_le_card fun x hx ↦
        let ⟨hxU, hyx⟩ := Finset.mem_filter.mp hx
        mem_amberNeighborFinset.mpr ⟨hyx, (hU hxU).1⟩
    rw [pdVertexWeight_sub_eq_self_of_mem_beigeSet_of_amberNeighborFinset_subset hD'
      (fun x hx ↦ (hU hx).2) hyB (hnoBridge y hy)]
    exact (Nat.mul_le_mul_left a hset_le).trans (hwt y hy)
  calc a * ∑ x ∈ U, beigeDegree G D x
      ≤ a * ∑ x ∈ U, setDegree G ((beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G U y)) x :=
        Nat.mul_le_mul_left a (Finset.sum_le_sum hdeg_x)
    _ = ∑ y ∈ (beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G U y), a * setDegree G U y := by
        rw [sum_setDegree_comm G U _, Finset.mul_sum]
    _ ≤ ∑ y ∈ (beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G U y),
          b * (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) :=
        Finset.sum_le_sum hdeg_y
    _ = b * ∑ y ∈ (beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G U y),
          (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) :=
        (Finset.mul_sum _ _ _).symm

private lemma cycle_image_drop_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D S : Set V}
    (hD' : ∃ M : (G.induce (D ∪ S)).Subgraph, M.IsPerfectMatching)
    {k : ℕ} [NeZero k] {v : Fin k → V} (hvinj : Function.Injective v)
    (hvA : ∀ i, v i ∈ amberSet G D)
    (hvnbhd : ∀ i : Fin k, amberNeighborFinset G D (v i) = {v (i - 1), v (i + 1)})
    (hdom : ∀ i : Fin k, ∃ s ∈ S, G.Adj s (v i)) :
    (Finset.univ.image v : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S ∧
      ∑ x ∈ Finset.univ.image v,
        (pdVertexWeight G D x - pdVertexWeight G (D ∪ S) x) = 45 * k := by
  let V_C := Finset.univ.image v
  have hsub : (V_C : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hvA i, (G.mem_setNeighborSet S (v i)).mpr (hdom i)⟩
  have hcl : ∀ x ∈ V_C, x ∈ S ∨ amberNeighborFinset G D x ⊆ V_C := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    right
    rw [hvnbhd i]
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_image_of_mem v (Finset.mem_univ _),
        Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem v (Finset.mem_univ _))⟩
  have hcard : V_C.card = k := by
    rw [Finset.card_image_of_injective _ hvinj, Finset.card_fin]
  refine ⟨hsub, ?_⟩
  rw [sum_pdVertexWeight_sub_eq_fortyFive_mul_card hD' hsub hcl, hcard]

private lemma fin_mk_add_one {k m : ℕ} [NeZero k] (hm : m + 1 < k) :
    (⟨m, by omega⟩ : Fin k) + 1 = ⟨m + 1, hm⟩ := by
  ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt hm]

private lemma v_ne_of_val_ne {V : Type*} {n : ℕ} {v : Fin n → V} (hvinj : Function.Injective v)
    {i j : Fin n} (hij : (i : ℕ) ≠ (j : ℕ)) : v i ≠ v j :=
  fun h ↦ hij (congrArg Fin.val (hvinj h))

end Helpers

/-! ### Claim 6: Elimination of Amber Path Components of Order $\ge 3$ -/

/-- **Claim 6**: when `4 ≤ G.minDegree`, `G[D]` admits a perfect matching, and `G` contains no
$D$-desirable set, `amberGraph G D` has no connected component isomorphic to `pathGraph k` for
`3 ≤ k`. -/
theorem isEmpty_iso_pathGraph_amberGraph_component {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S)
    (C : (amberGraph G D).ConnectedComponent) {k : ℕ} (hk : 3 ≤ k) :
    IsEmpty (C.toSimpleGraph ≃g pathGraph k) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨v, hvinj, hvA, -, hvadj, hvnbhd⟩ := exists_amber_path_of_iso_pathGraph e
  obtain rfl | hk4 : k = 3 ∨ 4 ≤ k := by omega
  · have hv₁deg : amberDegree G D (v 1) = 2 :=
      amberDegree_interior_of_amber_path hvinj hvnbhd (i := 1) (by decide) (by decide)
    obtain ⟨u, huB, hv₁u⟩ := exists_adj_mem_beigeSet_of_amberDegree_le_two hδ hD (hvA 1) (by omega)
    let S : Set V := {v 1, u}
    have hv₁D : v 1 ∉ D := notMem_of_mem_amberSet hD (hvA 1)
    have huD : u ∉ D := notMem_of_mem_beigeSet huB
    have hD' := exists_isPerfectMatching_union_pair hD hv₁u hv₁D huD
    let U : Finset V := Finset.univ.image v
    have hUcard : U.card = 3 := by
      rw [Finset.card_image_of_injective _ hvinj, Finset.card_fin]
    have hUsub : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hvA i, (G.mem_setNeighborSet S (v i)).mpr ?_⟩
      fin_cases i
      · exact ⟨v 1, Or.inl rfl, (hvadj 1 0).mpr (Or.inr rfl)⟩
      · exact ⟨u, Or.inr rfl, hv₁u.symm⟩
      · exact ⟨v 1, Or.inl rfl, (hvadj 1 2).mpr (Or.inl rfl)⟩
    have hUcl : ∀ x ∈ U, x ∈ S ∨ amberNeighborFinset G D x ⊆ U := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      fin_cases i
      · right
        rw [amberNeighborFinset_zero_of_amber_path (by decide) hvnbhd rfl]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem v (Finset.mem_univ 1))
      · exact Or.inl (Or.inl rfl)
      · right
        rw [amberNeighborFinset_last_of_amber_path (by decide) hvnbhd rfl]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem v (Finset.mem_univ 1))
    have hUdrop := sum_pdVertexWeight_sub_eq_fortyFive_mul_card hD' hUsub hUcl
    have hunotU : u ∉ U := fun hu ↦ notMem_amberSet_of_mem_beigeSet huB (hUsub hu).1
    have hudrop : 27 ≤ pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u := by
      rw [pdVertexWeight_sub_eq_self_of_mem_right hD' (Or.inr rfl)]
      exact twentySeven_le_pdVertexWeight_of_mem_beigeSet hD huB
    refine hno ⟨{v 1, u}, isDesirableSet_pair_of_sum_le hD hv₁u hv₁D huD (insert u U) ?_⟩
    rw [Finset.sum_insert hunotU]
    dsimp only [S] at hUdrop hudrop
    rw [hUdrop, hUcard]
    omega
  · let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    let i₂ : Fin k := ⟨2, by omega⟩
    let i₃ : Fin k := ⟨3, by omega⟩
    have hadj₁₂ : G.Adj (v i₁) (v i₂) := (hvadj i₁ i₂).mpr (Or.inl rfl)
    have hadj₁₀ : G.Adj (v i₁) (v i₀) := (hvadj i₁ i₀).mpr (Or.inr rfl)
    have hadj₂₃ : G.Adj (v i₂) (v i₃) := (hvadj i₂ i₃).mpr (Or.inl rfl)
    have hv₁D : v i₁ ∉ D := notMem_of_mem_amberSet hD (hvA i₁)
    have hv₂D : v i₂ ∉ D := notMem_of_mem_amberSet hD (hvA i₂)
    let S : Set V := {v i₁, v i₂}
    have hD' := exists_isPerfectMatching_union_pair hD hadj₁₂ hv₁D hv₂D
    let U : Finset V := {v i₀, v i₁, v i₂}
    have hUcard : U.card = 3 := by
      rw [Finset.card_insert_of_notMem,
        Finset.card_pair (v_ne_of_val_ne hvinj (by dsimp [i₁, i₂]; omega))]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨v_ne_of_val_ne hvinj (by dsimp [i₀, i₁]; omega),
        v_ne_of_val_ne hvinj (by dsimp [i₀, i₂]; omega)⟩
    have hUsub : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ⟨hvA i₀, (G.mem_setNeighborSet S _).mpr ⟨v i₁, Or.inl rfl, hadj₁₀⟩⟩
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact ⟨hvA i₁, (G.mem_setNeighborSet S _).mpr ⟨v i₂, Or.inr rfl, hadj₁₂.symm⟩⟩
        · rw [Finset.mem_singleton.mp hx2]
          exact ⟨hvA i₂, (G.mem_setNeighborSet S _).mpr ⟨v i₁, Or.inl rfl, hadj₁₂⟩⟩
    have hUcl : ∀ x ∈ U, x ∈ S ∨ amberNeighborFinset G D x ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · right
        rw [amberNeighborFinset_zero_of_amber_path (by omega) hvnbhd rfl]
        exact Finset.singleton_subset_iff.mpr (by simp [U, i₁])
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact Or.inl (Or.inl rfl)
        · rw [Finset.mem_singleton.mp hx2]
          exact Or.inl (Or.inr rfl)
    have hUdrop := sum_pdVertexWeight_sub_eq_fortyFive_mul_card hD' hUsub hUcl
    have hv₃deg_le : amberDegree G D (v i₃) ≤ 2 := by
      obtain rfl | hk5 : k = 4 ∨ 5 ≤ k := by omega
      · rw [amberDegree_last_of_amber_path (by omega) hvnbhd (by dsimp [i₃])]; omega
      · rw [amberDegree_interior_of_amber_path hvinj hvnbhd (by dsimp [i₃]; omega)
          (by dsimp [i₃]; omega)]
    have hv₃deg' : amberDegree G (D ∪ S) (v i₃) ≤ 1 := by
      have hle := amberDegree_union_add_one_le (S := S) hadj₂₃.symm (hvA i₂)
        ⟨v i₁, Or.inl rfl, hadj₁₂⟩
      omega
    have hv₃drop : 18 ≤ pdVertexWeight G D (v i₃) - pdVertexWeight G (D ∪ S) (v i₃) :=
      eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one hD' (hvA i₃)
        ⟨v i₂, Or.inr rfl, hadj₂₃⟩ hv₃deg'
    have hv₃notU : v i₃ ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨v_ne_of_val_ne hvinj (by dsimp [i₃, i₀]; omega),
        v_ne_of_val_ne hvinj (by dsimp [i₃, i₁]; omega),
        v_ne_of_val_ne hvinj (by dsimp [i₃, i₂]; omega)⟩
    refine hno ⟨{v i₁, v i₂},
      isDesirableSet_pair_of_sum_le hD hadj₁₂ hv₁D hv₂D (insert (v i₃) U) ?_⟩
    rw [Finset.sum_insert hv₃notU]
    dsimp only [S] at hUdrop hv₃drop
    rw [hUdrop, hUcard]
    omega

/-! ### Claim 7: Elimination of Amber Cycle Components and Acyclicity of $G[A]$ -/

/-- **Claim 7**: when `4 ≤ G.minDegree`, `{v | 5 ≤ G.degree v}` is independent in `G`, `G[D]`
admits a perfect matching, and `G` contains no $D$-desirable set, `amberGraph G D` has no connected
component isomorphic to `cycleGraph k` for `3 ≤ k`. -/
theorem isEmpty_iso_cycleGraph_amberGraph_component {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S)
    (C : (amberGraph G D).ConnectedComponent) {k : ℕ} (hk : 3 ≤ k) :
    IsEmpty (C.toSimpleGraph ≃g cycleGraph k) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  have : NeZero k := ⟨by omega⟩
  obtain ⟨v, hvinj, hvA, -, hvsucc, -, hvnbhd, hvdeg⟩ := exists_amber_cycle_of_iso_cycleGraph hk e
  have hΔA2 := maxAmberDegreeAmber_le_two hδ hindep hD hno
  have hΔB4 := maxAmberDegreeBeige_le_four hindep hD hno
  have hΔB3 := maxAmberDegreeBeige_le_three hδ hindep hD hno
  have hvD : ∀ i : Fin k, v i ∉ D := fun i ↦ notMem_of_mem_amberSet hD (hvA i)
  have hvBdeg : ∀ i : Fin k, 2 ≤ beigeDegree G D (v i) := fun i ↦ by
    have hge := sub_amberDegree_le_beigeDegree hδ hD (hvA i)
    rw [hvdeg i] at hge
    exact hge
  obtain hk8 | rfl | rfl | rfl | rfl | rfl :
      8 ≤ k ∨ k = 7 ∨ k = 6 ∨ k = 5 ∨ k = 4 ∨ k = 3 := by omega
  · -- Case `8 ≤ k`: take `S = {v 1, v 2, v 5, v 6}`
    let j0 : Fin k := ⟨0, by omega⟩
    let j1 : Fin k := ⟨1, by omega⟩
    let j2 : Fin k := ⟨2, by omega⟩
    let j3 : Fin k := ⟨3, by omega⟩
    let j4 : Fin k := ⟨4, by omega⟩
    let j5 : Fin k := ⟨5, by omega⟩
    let j6 : Fin k := ⟨6, by omega⟩
    let j7 : Fin k := ⟨7, by omega⟩
    have hs0 : j0 + 1 = j1 := fin_mk_add_one (by omega)
    have hs1 : j1 + 1 = j2 := fin_mk_add_one (by omega)
    have hs2 : j2 + 1 = j3 := fin_mk_add_one (by omega)
    have hs3 : j3 + 1 = j4 := fin_mk_add_one (by omega)
    have hs4 : j4 + 1 = j5 := fin_mk_add_one (by omega)
    have hs5 : j5 + 1 = j6 := fin_mk_add_one (by omega)
    have hs6 : j6 + 1 = j7 := fin_mk_add_one (by omega)
    have hadj01 : G.Adj (v j0) (v j1) := hs0 ▸ hvsucc j0
    have hadj12 : G.Adj (v j1) (v j2) := hs1 ▸ hvsucc j1
    have hadj23 : G.Adj (v j2) (v j3) := hs2 ▸ hvsucc j2
    have hadj45 : G.Adj (v j4) (v j5) := hs4 ▸ hvsucc j4
    have hadj56 : G.Adj (v j5) (v j6) := hs5 ▸ hvsucc j5
    have hadj67 : G.Adj (v j6) (v j7) := hs6 ▸ hvsucc j6
    have h15 : v j1 ≠ v j5 := v_ne_of_val_ne hvinj (by dsimp [j1, j5]; omega)
    have h16 : v j1 ≠ v j6 := v_ne_of_val_ne hvinj (by dsimp [j1, j6]; omega)
    have h25 : v j2 ≠ v j5 := v_ne_of_val_ne hvinj (by dsimp [j2, j5]; omega)
    have h26 : v j2 ≠ v j6 := v_ne_of_val_ne hvinj (by dsimp [j2, j6]; omega)
    let S : Set V := {v j1, v j2, v j5, v j6}
    have hD' := exists_isPerfectMatching_union_four hD hadj12 hadj56 h15 h16 h25 h26
      (hvD j1) (hvD j2) (hvD j5) (hvD j6)
    let I6 : Finset (Fin k) := {j1, j2, j3, j4, j5, j6}
    let U : Finset V := I6.image v
    have hUcard : U.card = 6 := by
      rw [Finset.card_image_of_injective _ hvinj]
      repeat
        (rw [Finset.card_insert_of_notMem]; swap
         · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, j1, j2, j3, j4, j5, j6]
           omega)
      simp
    have hUsub : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hvA j, (G.mem_setNeighborSet S (v j)).mpr ?_⟩
      simp only [I6, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨v j2, by simp [S], hadj12.symm⟩
      · exact ⟨v j1, by simp [S], hadj12⟩
      · exact ⟨v j2, by simp [S], hadj23⟩
      · exact ⟨v j5, by simp [S], hadj45.symm⟩
      · exact ⟨v j6, by simp [S], hadj56.symm⟩
      · exact ⟨v j5, by simp [S], hadj56⟩
    have hUcl : ∀ x ∈ U, x ∈ S ∨ amberNeighborFinset G D x ⊆ U := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      simp only [I6, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by simp [S])
      · exact Or.inl (by simp [S])
      · right
        rw [hvnbhd j3, ← eq_sub_of_add_eq hs2, hs3]
        exact Finset.insert_subset_iff.mpr
          ⟨Finset.mem_image_of_mem v (by simp [I6]),
            Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem v (by simp [I6]))⟩
      · right
        rw [hvnbhd j4, ← eq_sub_of_add_eq hs3, hs4]
        exact Finset.insert_subset_iff.mpr
          ⟨Finset.mem_image_of_mem v (by simp [I6]),
            Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem v (by simp [I6]))⟩
      · exact Or.inl (by simp [S])
      · exact Or.inl (by simp [S])
    have hUdrop := sum_pdVertexWeight_sub_eq_fortyFive_mul_card hD' hUsub hUcl
    have h0drop : 18 ≤ pdVertexWeight G D (v j0) - pdVertexWeight G (D ∪ S) (v j0) := by
      have hle := amberDegree_union_add_one_le (S := S) hadj01 (hvA j1)
        ⟨v j2, by simp [S], hadj12.symm⟩
      exact eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one hD' (hvA j0)
        ⟨v j1, Or.inl rfl, hadj01.symm⟩ (by dsimp only [S] at hle ⊢; rw [hvdeg j0] at hle; omega)
    have h7drop : 18 ≤ pdVertexWeight G D (v j7) - pdVertexWeight G (D ∪ S) (v j7) := by
      have hle := amberDegree_union_add_one_le (S := S) hadj67.symm (hvA j6)
        ⟨v j5, by simp [S], hadj56⟩
      exact eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one hD' (hvA j7)
        ⟨v j6, Or.inr (Or.inr (Or.inr rfl)), hadj67⟩
        (by dsimp only [S] at hle ⊢; rw [hvdeg j7] at hle; omega)
    have hj0not : v j0 ∉ insert (v j7) U := by
      simp only [U, I6, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton, hvinj.eq_iff,
        Fin.ext_iff, j0, j1, j2, j3, j4, j5, j6, j7]
      omega
    have hj7not : v j7 ∉ U := by
      simp only [U, I6, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, hvinj.eq_iff,
        Fin.ext_iff, j1, j2, j3, j4, j5, j6, j7]
      omega
    refine hno ⟨{v j1, v j2, v j5, v j6},
      isDesirableSet_four_of_sum_le hD hadj12 hadj56 h15 h16 h25 h26
        (hvD j1) (hvD j2) (hvD j5) (hvD j6) (insert (v j0) (insert (v j7) U)) ?_⟩
    rw [Finset.sum_insert hj0not, Finset.sum_insert hj7not]
    dsimp only [S] at hUdrop h0drop h7drop
    rw [hUdrop, hUcard]
    omega
  · -- Case `k = 7`: take `S = {v 1, v 2, v 5, v 6}`
    have h12 : G.Adj (v 1) (v 2) := hvsucc 1
    have h56 : G.Adj (v 5) (v 6) := hvsucc 5
    let S : Set V := {v 1, v 2, v 5, v 6}
    have hD' := exists_isPerfectMatching_union_four hD h12 h56
      (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
      (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
      (hvD 1) (hvD 2) (hvD 5) (hvD 6)
    have hdom : ∀ i : Fin 7, ∃ s ∈ S, G.Adj s (v i) := fun i ↦ by
      fin_cases i
      · exact ⟨v 6, by simp [S], hvsucc 6⟩
      · exact ⟨v 2, by simp [S], h12.symm⟩
      · exact ⟨v 1, by simp [S], h12⟩
      · exact ⟨v 2, by simp [S], hvsucc 2⟩
      · exact ⟨v 5, by simp [S], (hvsucc 4).symm⟩
      · exact ⟨v 6, by simp [S], h56.symm⟩
      · exact ⟨v 5, by simp [S], h56⟩
    obtain ⟨-, hCdrop⟩ := cycle_image_drop_eq hD' hvinj hvA hvnbhd hdom
    refine hno ⟨{v 1, v 2, v 5, v 6},
      isDesirableSet_four_of_sum_le hD h12 h56
        (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
        (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
        (hvD 1) (hvD 2) (hvD 5) (hvD 6) (Finset.univ.image v) ?_⟩
    rw [hCdrop]
    omega
  · -- Case `k = 6`
    let V_C : Finset V := Finset.univ.image v
    let B_C : Finset V := (beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G V_C y)
    by_cases hbridge : ∃ y ∈ B_C, ¬ amberNeighborFinset G D y ⊆ V_C
    · -- Subcase 6a: `y ∈ B` bridges `v i₀ ∈ V_C` to `z' ∈ A \ V_C`
      obtain ⟨y, hyBC, hynot⟩ := hbridge
      obtain ⟨hyBF, hydeg_pos⟩ := Finset.mem_filter.mp hyBC
      obtain ⟨x₀, hx₀VC, hyx₀⟩ := one_le_setDegree_iff.mp hydeg_pos
      have hyB : y ∈ beigeSet G D := mem_beigeFinset.mp hyBF
      obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hx₀VC
      obtain ⟨z', hz'mem, hz'notVC⟩ := Finset.not_subset.mp hynot
      obtain ⟨hyz', hz'A⟩ := mem_amberNeighborFinset.mp hz'mem
      have hadj34 : G.Adj (v (i₀ + 3)) (v (i₀ + 4)) := by
        simpa [add_assoc] using hvsucc (i₀ + 3)
      have hy_ne3 : y ≠ v (i₀ + 3) := fun h ↦ notMem_amberSet_of_mem_beigeSet hyB (h ▸ hvA _)
      have hy_ne4 : y ≠ v (i₀ + 4) := fun h ↦ notMem_amberSet_of_mem_beigeSet hyB (h ▸ hvA _)
      have h03 : v i₀ ≠ v (i₀ + 3) := fun h ↦ by
        have heq := congrArg Fin.val (hvinj h)
        simp only [Fin.val_add] at heq
        have := i₀.isLt
        omega
      have h04 : v i₀ ≠ v (i₀ + 4) := fun h ↦ by
        have heq := congrArg Fin.val (hvinj h)
        simp only [Fin.val_add] at heq
        have := i₀.isLt
        omega
      have hyD : y ∉ D := notMem_of_mem_beigeSet hyB
      let S : Set V := {y, v i₀, v (i₀ + 3), v (i₀ + 4)}
      have hD' := exists_isPerfectMatching_union_four hD hyx₀ hadj34
        hy_ne3 hy_ne4 h03 h04 hyD (hvD i₀) (hvD (i₀ + 3)) (hvD (i₀ + 4))
      have hdom : ∀ j : Fin 6, ∃ s ∈ S, G.Adj s (v j) := fun j ↦ by
        obtain ⟨r, rfl⟩ : ∃ r : Fin 6, j = i₀ + r := ⟨j - i₀, (add_sub_cancel i₀ j).symm⟩
        fin_cases r
        · simpa using ⟨y, by simp [S], hyx₀⟩
        · exact ⟨v i₀, by simp [S], hvsucc i₀⟩
        · refine ⟨v (i₀ + 3), by simp [S], ?_⟩
          simpa [add_assoc] using (hvsucc (i₀ + 2)).symm
        · exact ⟨v (i₀ + 4), by simp [S], hadj34.symm⟩
        · exact ⟨v (i₀ + 3), by simp [S], hadj34⟩
        · refine ⟨v (i₀ + 4), by simp [S], ?_⟩
          simpa [add_assoc] using hvsucc (i₀ + 4)
      obtain ⟨hVCsub, hCdrop⟩ := cycle_image_drop_eq hD' hvinj hvA hvnbhd hdom
      have hydrop : 29 ≤ pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y := by
        rw [pdVertexWeight_sub_eq_self_of_mem_right hD' (Or.inl rfl)]
        exact twentyNine_le_pdVertexWeight_of_adj_pair hD hyB (hvA i₀) hz'A hyx₀ hyz'
          (fun h ↦ hz'notVC (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ i₀)))
      have hz'drop : 16 ≤ pdVertexWeight G D z' - pdVertexWeight G (D ∪ S) z' :=
        sixteen_le_pdVertexWeight_sub_of_amberDegree_le_two hD' hz'A ⟨y, Or.inl rfl, hyz'⟩
          ((amberDegree_anti (G := G) (T := D ∪ S) Set.subset_union_left z').trans
            ((amberDegree_le_maxAmberDegreeAmber hz'A).trans hΔA2))
      have hynot : y ∉ insert z' V_C := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h ↦ notMem_amberSet_of_mem_beigeSet hyB (h ▸ hz'A),
          fun h ↦ notMem_amberSet_of_mem_beigeSet hyB (hVCsub h).1⟩
      refine hno ⟨{y, v i₀, v (i₀ + 3), v (i₀ + 4)},
        isDesirableSet_four_of_sum_le hD hyx₀ hadj34 hy_ne3 hy_ne4 h03 h04
          hyD (hvD i₀) (hvD (i₀ + 3)) (hvD (i₀ + 4)) (insert y (insert z' V_C)) ?_⟩
      rw [Finset.sum_insert hynot, Finset.sum_insert hz'notVC]
      dsimp only [S, V_C] at hCdrop hydrop hz'drop ⊢
      rw [hCdrop]
      omega
    · -- Subcase 6b: all beige neighbors of `V_C` have amber neighbors only in `V_C`
      push Not at hbridge
      have h01 : G.Adj (v 0) (v 1) := hvsucc 0
      have h34 : G.Adj (v 3) (v 4) := hvsucc 3
      let S : Set V := {v 0, v 1, v 3, v 4}
      have hD' := exists_isPerfectMatching_union_four hD h01 h34
        (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
        (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
        (hvD 0) (hvD 1) (hvD 3) (hvD 4)
      have hdom : ∀ i : Fin 6, ∃ s ∈ S, G.Adj s (v i) := fun i ↦ by
        fin_cases i
        · exact ⟨v 1, by simp [S], h01.symm⟩
        · exact ⟨v 0, by simp [S], h01⟩
        · exact ⟨v 1, by simp [S], hvsucc 1⟩
        · exact ⟨v 4, by simp [S], h34.symm⟩
        · exact ⟨v 3, by simp [S], h34⟩
        · exact ⟨v 4, by simp [S], hvsucc 4⟩
      obtain ⟨hVCsub, hCdrop⟩ := cycle_image_drop_eq hD' hvinj hvA hvnbhd hdom
      have hBdrop : 10 * ∑ x ∈ V_C, beigeDegree G D x ≤
          1 * ∑ y ∈ B_C, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) :=
        mul_sum_beigeDegree_le_mul_sum_pdVertexWeight_sub hD' hVCsub hbridge fun y hy ↦ by
          have hyB := mem_beigeFinset.mp (Finset.mem_filter.mp hy).1
          have h1 := one_le_amberDegree_of_mem_beigeSet hD hyB
          have h3 := (amberDegree_le_maxAmberDegreeBeige hyB).trans hΔB3
          rw [pdVertexWeight_of_mem_beigeSet hD hyB]
          omega
      have hVCcard : V_C.card = 6 := by
        rw [Finset.card_image_of_injective _ hvinj, Finset.card_fin]
      have hBsum_ge : 2 * V_C.card ≤ ∑ x ∈ V_C, beigeDegree G D x :=
        mul_card_le_sum fun x hx ↦ by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          exact hvBdeg i
      have hdisj := disjoint_of_subset_amberSet_of_subset_beigeFinset (B₀ := B_C)
        (fun x hx ↦ (hVCsub hx).1) (Finset.filter_subset _ _)
      refine hno ⟨{v 0, v 1, v 3, v 4},
        isDesirableSet_four_of_sum_le hD h01 h34
          (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
          (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
          (hvD 0) (hvD 1) (hvD 3) (hvD 4) (V_C ∪ B_C) ?_⟩
      rw [Finset.sum_union hdisj]
      dsimp only [S, V_C, B_C] at hCdrop hBdrop hVCcard hBsum_ge ⊢
      rw [hCdrop]
      omega
  · -- Case `k = 5`
    let V_C : Finset V := Finset.univ.image v
    let B_C : Finset V := (beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G V_C y)
    by_cases hbridge : ∃ y ∈ B_C, ¬ amberNeighborFinset G D y ⊆ V_C
    · -- Subcase 5a: `y ∈ B` bridges `v i₀ ∈ V_C` to `z' ∈ A \ V_C`
      obtain ⟨y, hyBC, hynot⟩ := hbridge
      obtain ⟨hyBF, hydeg_pos⟩ := Finset.mem_filter.mp hyBC
      obtain ⟨x₀, hx₀VC, hyx₀⟩ := one_le_setDegree_iff.mp hydeg_pos
      have hyB : y ∈ beigeSet G D := mem_beigeFinset.mp hyBF
      obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hx₀VC
      obtain ⟨z', hz'mem, hz'notVC⟩ := Finset.not_subset.mp hynot
      obtain ⟨hyz', hz'A⟩ := mem_amberNeighborFinset.mp hz'mem
      have hadj23 : G.Adj (v (i₀ + 2)) (v (i₀ + 3)) := by
        simpa [add_assoc] using hvsucc (i₀ + 2)
      have hy_ne2 : y ≠ v (i₀ + 2) := fun h ↦ notMem_amberSet_of_mem_beigeSet hyB (h ▸ hvA _)
      have hy_ne3 : y ≠ v (i₀ + 3) := fun h ↦ notMem_amberSet_of_mem_beigeSet hyB (h ▸ hvA _)
      have hz'_ne2 : z' ≠ v (i₀ + 2) := fun h ↦
        hz'notVC (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      have hz'_ne3 : z' ≠ v (i₀ + 3) := fun h ↦
        hz'notVC (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      have hyD : y ∉ D := notMem_of_mem_beigeSet hyB
      have hz'D : z' ∉ D := notMem_of_mem_amberSet hD hz'A
      let S : Set V := {y, z', v (i₀ + 2), v (i₀ + 3)}
      have hD' := exists_isPerfectMatching_union_four hD hyz' hadj23
        hy_ne2 hy_ne3 hz'_ne2 hz'_ne3 hyD hz'D (hvD (i₀ + 2)) (hvD (i₀ + 3))
      have hdom : ∀ j : Fin 5, ∃ s ∈ S, G.Adj s (v j) := fun j ↦ by
        obtain ⟨r, rfl⟩ : ∃ r : Fin 5, j = i₀ + r := ⟨j - i₀, (add_sub_cancel i₀ j).symm⟩
        fin_cases r
        · simpa using ⟨y, by simp [S], hyx₀⟩
        · refine ⟨v (i₀ + 2), by simp [S], ?_⟩
          simpa [add_assoc] using (hvsucc (i₀ + 1)).symm
        · exact ⟨v (i₀ + 3), by simp [S], hadj23.symm⟩
        · exact ⟨v (i₀ + 2), by simp [S], hadj23⟩
        · refine ⟨v (i₀ + 3), by simp [S], ?_⟩
          simpa [add_assoc] using hvsucc (i₀ + 3)
      obtain ⟨hVCsub, hCdrop⟩ := cycle_image_drop_eq hD' hvinj hvA hvnbhd hdom
      let U : Finset V := insert z' V_C
      have hUcard : U.card = 6 := by
        rw [Finset.card_insert_of_notMem hz'notVC, Finset.card_image_of_injective _ hvinj,
          Finset.card_fin]
      have hUsub : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
        intro u hu
        rcases Finset.mem_insert.mp hu with hu1 | huVC
        · subst u
          exact ⟨hz'A, (G.mem_setNeighborSet S z').mpr ⟨y, by simp [S], hyz'⟩⟩
        · exact hVCsub huVC
      have hz'drop : pdVertexWeight G D z' - pdVertexWeight G (D ∪ S) z' = 45 :=
        pdVertexWeight_sub_eq_of_mem_amberSet_of_mem_right hD' hz'A (Or.inr (Or.inl rfl))
      have hydrop : 29 ≤ pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y := by
        rw [pdVertexWeight_sub_eq_self_of_mem_right hD' (Or.inl rfl)]
        exact twentyNine_le_pdVertexWeight_of_adj_pair hD hyB (hvA i₀) hz'A hyx₀ hyz'
          (fun h ↦ hz'notVC (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ i₀)))
      let B₀ : Finset V := (beigeFinset G D).erase y
      have hBdrop : 2 * ∑ u ∈ U, setDegree G B₀ u ≤
          ∑ b ∈ B₀, (pdVertexWeight G D b - pdVertexWeight G (D ∪ S) b) :=
        two_mul_sum_setDegree_le_sum_pdVertexWeight_sub hD hD' hΔB4 hUsub (Finset.erase_subset y _)
      have hBeq : beigeFinset G D = ({y} : Finset V) ∪ B₀ := by
        ext b
        simp only [Finset.mem_union, Finset.mem_singleton, B₀, Finset.mem_erase]
        exact ⟨fun hb ↦ by by_cases hby : b = y <;> simp [hb, hby],
          fun h ↦ h.elim (fun hby ↦ hby ▸ hyBF) And.right⟩
      have hd_yB₀ : Disjoint ({y} : Finset V) B₀ :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase y _)
      have hUB_total : 2 * U.card ≤ ∑ u ∈ U, setDegree G (beigeFinset G D) u := by
        refine mul_card_le_sum fun u hu ↦ ?_
        have huA := (hUsub hu).1
        rw [setDegree_beigeFinset_of_mem_amberSet huA]
        have hge := sub_amberDegree_le_beigeDegree hδ hD huA
        have hle2 := (amberDegree_le_maxAmberDegreeAmber huA).trans hΔA2
        omega
      have hUB_split : ∑ u ∈ U, setDegree G (beigeFinset G D) u =
          setDegree G U y + ∑ u ∈ U, setDegree G B₀ u := by
        have hcongr : ∑ u ∈ U, setDegree G (beigeFinset G D) u =
            ∑ u ∈ U, (setDegree G {y} u + setDegree G B₀ u) :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hBeq, setDegree_union hd_yB₀]
        rw [hcongr, Finset.sum_add_distrib, sum_setDegree_comm G U {y}, Finset.sum_singleton]
      have hyU_le3 : setDegree G U y ≤ 3 := by
        have hle : setDegree G U y ≤ amberDegree G D y := by
          rw [setDegree_def G, amberDegree_def]
          exact Finset.card_le_card fun u hu ↦
            let ⟨huU, hyu⟩ := Finset.mem_filter.mp hu
            mem_amberNeighborFinset.mpr ⟨hyu, (hUsub huU).1⟩
        exact hle.trans ((amberDegree_le_maxAmberDegreeBeige hyB).trans hΔB3)
      have hd_UB₀ := disjoint_of_subset_amberSet_of_subset_beigeFinset
        (fun u hu ↦ (hUsub hu).1) (Finset.erase_subset y _)
      have hynot : y ∉ U ∪ B₀ := by
        rw [Finset.mem_union, not_or]
        exact ⟨fun h ↦ notMem_amberSet_of_mem_beigeSet hyB (hUsub h).1, Finset.notMem_erase y _⟩
      refine hno ⟨{y, z', v (i₀ + 2), v (i₀ + 3)},
        isDesirableSet_four_of_sum_le hD hyz' hadj23 hy_ne2 hy_ne3 hz'_ne2 hz'_ne3
          hyD hz'D (hvD (i₀ + 2)) (hvD (i₀ + 3)) (insert y (U ∪ B₀)) ?_⟩
      rw [Finset.sum_insert hynot, Finset.sum_union hd_UB₀, Finset.sum_insert hz'notVC,
        hz'drop, hCdrop]
      dsimp only [S, B₀] at hydrop hBdrop hUB_split ⊢
      omega
    · -- Subcase 5b: all beige neighbors of `V_C` have amber neighbors only in `V_C`
      push Not at hbridge
      have h01 : G.Adj (v 0) (v 1) := hvsucc 0
      have h34 : G.Adj (v 3) (v 4) := hvsucc 3
      let S : Set V := {v 0, v 1, v 3, v 4}
      have hD' := exists_isPerfectMatching_union_four hD h01 h34
        (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
        (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
        (hvD 0) (hvD 1) (hvD 3) (hvD 4)
      have hdom : ∀ i : Fin 5, ∃ s ∈ S, G.Adj s (v i) := fun i ↦ by
        fin_cases i
        · exact ⟨v 1, by simp [S], h01.symm⟩
        · exact ⟨v 0, by simp [S], h01⟩
        · exact ⟨v 1, by simp [S], hvsucc 1⟩
        · exact ⟨v 4, by simp [S], h34.symm⟩
        · exact ⟨v 3, by simp [S], h34⟩
      obtain ⟨hVCsub, hCdrop⟩ := cycle_image_drop_eq hD' hvinj hvA hvnbhd hdom
      have hBdrop : 10 * ∑ x ∈ V_C, beigeDegree G D x ≤
          1 * ∑ y ∈ B_C, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) :=
        mul_sum_beigeDegree_le_mul_sum_pdVertexWeight_sub hD' hVCsub hbridge fun y hy ↦ by
          have hyB := mem_beigeFinset.mp (Finset.mem_filter.mp hy).1
          have h1 := one_le_amberDegree_of_mem_beigeSet hD hyB
          have h3 := (amberDegree_le_maxAmberDegreeBeige hyB).trans hΔB3
          rw [pdVertexWeight_of_mem_beigeSet hD hyB]
          omega
      have hVCcard : V_C.card = 5 := by
        rw [Finset.card_image_of_injective _ hvinj, Finset.card_fin]
      have hBsum_ge : 2 * V_C.card ≤ ∑ x ∈ V_C, beigeDegree G D x :=
        mul_card_le_sum fun x hx ↦ by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          exact hvBdeg i
      have hdisj := disjoint_of_subset_amberSet_of_subset_beigeFinset (B₀ := B_C)
        (fun x hx ↦ (hVCsub hx).1) (Finset.filter_subset _ _)
      refine hno ⟨{v 0, v 1, v 3, v 4},
        isDesirableSet_four_of_sum_le hD h01 h34
          (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
          (v_ne_of_val_ne hvinj (by simp)) (v_ne_of_val_ne hvinj (by simp))
          (hvD 0) (hvD 1) (hvD 3) (hvD 4) (V_C ∪ B_C) ?_⟩
      rw [Finset.sum_union hdisj]
      dsimp only [S, V_C, B_C] at hCdrop hBdrop hVCcard hBsum_ge ⊢
      rw [hCdrop]
      omega
  · -- Case `k = 4`: take `S = {v 0, v 1}`
    have h01 : G.Adj (v 0) (v 1) := hvsucc 0
    let S : Set V := {v 0, v 1}
    have hD' := exists_isPerfectMatching_union_pair hD h01 (hvD 0) (hvD 1)
    have hdom : ∀ i : Fin 4, ∃ s ∈ S, G.Adj s (v i) := fun i ↦ by
      fin_cases i
      · exact ⟨v 1, Or.inr rfl, h01.symm⟩
      · exact ⟨v 0, Or.inl rfl, h01⟩
      · exact ⟨v 1, Or.inr rfl, hvsucc 1⟩
      · exact ⟨v 0, Or.inl rfl, (hvsucc 3).symm⟩
    obtain ⟨-, hCdrop⟩ := cycle_image_drop_eq hD' hvinj hvA hvnbhd hdom
    refine hno ⟨{v 0, v 1}, isDesirableSet_pair_of_sum_le hD h01 (hvD 0) (hvD 1)
      (Finset.univ.image v) ?_⟩
    rw [hCdrop]
    omega
  · -- Case `k = 3`: take `S = {v 0, z}` for a beige neighbor `z` of `v 0`
    obtain ⟨z, hzB, hv₀z⟩ := exists_adj_mem_beigeSet_of_amberDegree_le_two hδ hD (hvA 0)
      (by rw [hvdeg 0])
    have hzD : z ∉ D := notMem_of_mem_beigeSet hzB
    let S : Set V := {v 0, z}
    have hD' := exists_isPerfectMatching_union_pair hD hv₀z (hvD 0) hzD
    have hdom : ∀ i : Fin 3, ∃ s ∈ S, G.Adj s (v i) := fun i ↦ by
      fin_cases i
      · exact ⟨z, Or.inr rfl, hv₀z.symm⟩
      · exact ⟨v 0, Or.inl rfl, hvsucc 0⟩
      · exact ⟨v 0, Or.inl rfl, (hvsucc 2).symm⟩
    obtain ⟨hVCsub, hCdrop⟩ := cycle_image_drop_eq hD' hvinj hvA hvnbhd hdom
    have hznot : z ∉ Finset.univ.image v := fun hz ↦
      notMem_amberSet_of_mem_beigeSet hzB (hVCsub hz).1
    have hzdrop : 27 ≤ pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z := by
      rw [pdVertexWeight_sub_eq_self_of_mem_right hD' (Or.inr rfl)]
      exact twentySeven_le_pdVertexWeight_of_mem_beigeSet hD hzB
    refine hno ⟨{v 0, z}, isDesirableSet_pair_of_sum_le hD hv₀z (hvD 0) hzD
      (insert z (Finset.univ.image v)) ?_⟩
    rw [Finset.sum_insert hznot, hCdrop]
    dsimp only [S] at hzdrop
    omega

/-- Consequence of Claims 6 and 7: when `4 ≤ G.minDegree`, `{v | 5 ≤ G.degree v}` is independent in
`G`, `G[D]` admits a perfect matching, and `G` contains no $D$-desirable set, every amber vertex in
$G_D$ has amber-degree at most `1` ($\Delta_A(A) \le 1$). -/
theorem maxAmberDegreeAmber_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) :
    maxAmberDegreeAmber G D ≤ 1 :=
  maxAmberDegreeAmber_le_one_of_no_long_path_or_cycle
    (maxAmberDegreeAmber_le_two hδ hindep hD hno)
    (fun C _ hk ↦ isEmpty_iso_pathGraph_amberGraph_component hδ hD hno C hk)
    (fun C _ hk ↦ isEmpty_iso_cycleGraph_amberGraph_component hδ hindep hD hno C hk)

/-- Consequence of Claims 6 and 7: when `4 ≤ G.minDegree`, `{v | 5 ≤ G.degree v}` is independent in
`G`, `G[D]` admits a perfect matching, and `G` contains no $D$-desirable set, `amberGraph G D` is
acyclic. -/
theorem amberGraph_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) :
    (amberGraph G D).IsAcyclic := by
  classical
  have hΔ := maxAmberDegreeAmber_le_one hδ hindep hD hno
  rw [isAcyclic_iff_forall_not_isCycle]
  intro u c hc
  have h1 : c.snd.1 ∈ amberNeighborFinset G D u.1 :=
    mem_amberNeighborFinset.mpr ⟨amberGraph_adj.mp (c.adj_snd hc.not_nil), c.snd.2⟩
  have h2 : c.penultimate.1 ∈ amberNeighborFinset G D u.1 :=
    mem_amberNeighborFinset.mpr
      ⟨amberGraph_adj.mp (c.adj_penultimate hc.not_nil).symm, c.penultimate.2⟩
  have hne : c.snd.1 ≠ c.penultimate.1 := fun h ↦ hc.snd_ne_penultimate (Subtype.ext h)
  have hcard : 2 ≤ amberDegree G D u.1 := by
    rw [amberDegree_def, ← Finset.card_pair hne]
    exact Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩)
  have hle := (amberDegree_le_maxAmberDegreeAmber u.2).trans hΔ
  omega

/-! ### Claim 8: Beige Maximum Amber-Degree Bound $\Delta_A(B) \le 2$ -/

/-- **Claim 8**: when `4 ≤ G.minDegree`, `{v | 5 ≤ G.degree v}` is independent in `G`, `G[D]`
admits a perfect matching, and `G` contains no $D$-desirable set, every beige vertex in $G_D$ has
amber-degree at most `2` ($\Delta_A(B) \le 2$). -/
theorem maxAmberDegreeBeige_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) :
    maxAmberDegreeBeige G D ≤ 2 := by
  classical
  have hΔB := maxAmberDegreeBeige_le_three hδ hindep hD hno
  have hΔA := maxAmberDegreeAmber_le_one hδ hindep hD hno
  by_contra hlt
  obtain ⟨w, hwF, hwdeg⟩ := exists_mem_beigeFinset_amberDegree_eq_of_one_le (G := G) (S := D)
    (by omega)
  have hwB : w ∈ beigeSet G D := mem_beigeFinset.mp hwF
  have hwD : w ∉ D := notMem_of_mem_beigeSet hwB
  have hw3 : amberDegree G D w = 3 := by omega
  have hwwt : pdVertexWeight G D w = 31 :=
    pdVertexWeight_of_mem_beigeOfDeg_three (mem_beigeOfDeg.mpr ⟨hwB, hw3⟩)
  let Y := amberBoundary G D w
  obtain ⟨w', hw', hw'max⟩ := exists_mem_amberNeighborFinset_max_setDegree Y
    (by omega : 1 ≤ amberDegree G D w)
  obtain ⟨hww', hw'A⟩ := mem_amberNeighborFinset.mp hw'
  have hw'D : w' ∉ D := notMem_of_mem_amberSet hD hw'A
  let S : Set V := {w, w'}
  have hD' := exists_isPerfectMatching_union_pair hD hww' hwD hw'D
  let R := (amberNeighborFinset G D w).erase w'
  let T := Y.filter (G.Adj w')
  have hRcard : R.card = 2 := by
    have hc : R.card + 1 = (amberNeighborFinset G D w).card := Finset.card_erase_add_one hw'
    rw [← amberDegree_def, hw3] at hc
    omega
  have hd_pair_R : Disjoint ({w, w'} : Finset V) R := by
    rw [Finset.disjoint_left]
    intro x hx hxR
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact notMem_amberNeighborFinset_self G D x (Finset.erase_subset w' _ hxR)
    · rw [Finset.mem_singleton.mp hx'] at hxR
      exact Finset.notMem_erase w' _ hxR
  have hd_cl_T : Disjoint (({w, w'} : Finset V) ∪ R) T := by
    have hcl : ({w, w'} : Finset V) ∪ R = amberClosedNeighborFinset G D w := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, R, Finset.mem_erase,
        amberClosedNeighborFinset_eq_insert]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim Or.inl fun h'' ↦ Or.inr (h'' ▸ hw'))
          (fun h' ↦ Or.inr h'.2),
        fun h ↦ h.elim (fun h' ↦ Or.inl (Or.inl h')) fun hxN ↦ by
          by_cases hxw' : x = w'
          · exact Or.inl (Or.inr hxw')
          · exact Or.inr ⟨hxw', hxN⟩⟩
    rw [hcl]
    exact (disjoint_amberClosedNeighborFinset_amberBoundary G D w).mono_right
      (Finset.filter_subset _ _)
  by_cases hY0 : setDegree G Y w' = 0
  · have hRsum : 45 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset w' _ hz
      obtain ⟨hwz, hzA⟩ := mem_amberNeighborFinset.mp hzN
      have hzle := amberDegree_union_le_setDegree_amberBoundary
        (exists_isPerfectMatching_induce_pair hww') (Or.inl rfl) hzN
      have hzY := (hw'max z hzN).trans_eq hY0
      rw [pdVertexWeight_sub_eq_of_amberDegree_eq_zero hD' hzA ⟨w, Or.inl rfl, hwz⟩
        (Nat.eq_zero_of_le_zero (hzle.trans hzY))]
    refine hno ⟨{w, w'},
      isDesirableSet_pair_of_sum_le hD hww' hwD hw'D (({w, w'} : Finset V) ∪ R) ?_⟩
    rw [Finset.sum_union hd_pair_R, Finset.sum_pair hww'.ne,
      pdVertexWeight_sub_eq_self_of_mem_right hD' (Or.inl rfl), hwwt,
      pdVertexWeight_sub_eq_of_mem_amberSet_of_mem_right hD' hw'A (Or.inr rfl)]
    dsimp only [S] at hRsum
    omega
  · have hTcard : 1 ≤ T.card := by rw [← setDegree_def G Y w']; omega
    have hTsum : 45 * T.card ≤ ∑ y ∈ T,
        (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
      refine mul_card_le_sum fun y hy ↦ ?_
      obtain ⟨hyY, hw'y⟩ := Finset.mem_filter.mp hy
      have hyA := (mem_amberBoundary.mp hyY).1
      have hyle := amberDegree_union_add_one_le_of_adj_mem
        (exists_isPerfectMatching_induce_pair hww') hw'y.symm hw'A (Or.inr rfl)
      have hy1 := (amberDegree_le_maxAmberDegreeAmber hyA).trans hΔA
      rw [pdVertexWeight_sub_eq_of_amberDegree_eq_zero hD' hyA ⟨w', Or.inr rfl, hw'y⟩ (by omega)]
    have hRsum : 18 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      obtain ⟨hwz, hzA⟩ := mem_amberNeighborFinset.mp (Finset.erase_subset w' _ hz)
      exact eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one hD' hzA ⟨w, Or.inl rfl, hwz⟩
        ((amberDegree_anti (G := G) (T := D ∪ S) Set.subset_union_left z).trans
          ((amberDegree_le_maxAmberDegreeAmber hzA).trans hΔA))
    refine hno ⟨{w, w'}, isDesirableSet_pair_of_sum_le hD hww' hwD hw'D
      (({w, w'} : Finset V) ∪ R ∪ T) ?_⟩
    rw [Finset.sum_union hd_cl_T, Finset.sum_union hd_pair_R, Finset.sum_pair hww'.ne,
      pdVertexWeight_sub_eq_self_of_mem_right hD' (Or.inl rfl), hwwt,
      pdVertexWeight_sub_eq_of_mem_amberSet_of_mem_right hD' hw'A (Or.inr rfl)]
    dsimp only [S] at hRsum hTsum
    omega

/-! ### Claim 9: No Beige Vertex Bridges $P_1$- and $P_2$-Components of $G[A]$ -/

/-- **Claim 9**: when `G[D]` admits a perfect matching and `G` contains no $D$-desirable set, no
beige vertex `w` has both a neighbor `w₁` in a $P_1$-component of `amberGraph G D` and a neighbor
`w₂` in a $P_2$-component of `amberGraph G D`. -/
theorem not_adj_pathGraph_one_and_two_of_mem_beigeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S)
    {w w₁ w₂ : V} (hw : w ∈ beigeSet G D)
    (hw₁ : w₁ ∈ amberSet G D) (hw₂ : w₂ ∈ amberSet G D)
    (hadj₁ : G.Adj w w₁) (hadj₂ : G.Adj w w₂)
    (hP1 : Nonempty (((amberGraph G D).connectedComponentMk ⟨w₁, hw₁⟩).toSimpleGraph ≃g
      pathGraph 1))
    (hP2 : Nonempty (((amberGraph G D).connectedComponentMk ⟨w₂, hw₂⟩).toSimpleGraph ≃g
      pathGraph 2)) :
    False := by
  classical
  have hw₁deg0 : amberDegree G D w₁ = 0 :=
    (nonempty_iso_pathGraph_one_iff_amberDegree_eq_zero hw₁).mp hP1
  obtain ⟨e₂⟩ := hP2
  obtain ⟨v, hvinj, hvA, hvsupp, hvadj, hvnbhd⟩ := exists_amber_path_of_iso_pathGraph e₂
  obtain ⟨i, rfl⟩ := (hvsupp w₂).mp ⟨hw₂, rfl⟩
  have hvdeg1 : ∀ j : Fin 2, amberDegree G D (v j) = 1 :=
    amberDegree_eq_one_of_amber_path_two hvnbhd
  have hw₁_ne : ∀ j : Fin 2, w₁ ≠ v j := fun j h ↦ by
    have := h ▸ hw₁deg0
    rw [hvdeg1 j] at this
    omega
  have hwD : w ∉ D := notMem_of_mem_beigeSet hw
  have hviD : v i ∉ D := notMem_of_mem_amberSet hD hw₂
  let S : Set V := {w, v i}
  have hD' := exists_isPerfectMatching_union_pair hD hadj₂ hwD hviD
  let U : Finset V := {w₁, v 0, v 1}
  have hUcard : U.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (v_ne_of_val_ne hvinj (by simp))]
    simp [hw₁_ne 0, hw₁_ne 1]
  have hUsub : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx_w | hx0
    · subst x
      exact ⟨hw₁, (G.mem_setNeighborSet S w₁).mpr ⟨w, Or.inl rfl, hadj₁⟩⟩
    · rcases Finset.mem_insert.mp hx0 with rfl | hx1
      · refine ⟨hvA 0, (G.mem_setNeighborSet S (v 0)).mpr ?_⟩
        fin_cases i
        · exact ⟨w, Or.inl rfl, hadj₂⟩
        · exact ⟨v 1, Or.inr rfl, (hvadj 1 0).mpr (Or.inr rfl)⟩
      · rw [Finset.mem_singleton.mp hx1]
        refine ⟨hvA 1, (G.mem_setNeighborSet S (v 1)).mpr ?_⟩
        fin_cases i
        · exact ⟨v 0, Or.inr rfl, (hvadj 0 1).mpr (Or.inl rfl)⟩
        · exact ⟨w, Or.inl rfl, hadj₂⟩
  have hUcl : ∀ x ∈ U, x ∈ S ∨ amberNeighborFinset G D x ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx_w | hx0
    · subst x
      right
      have hempty : amberNeighborFinset G D w₁ = ∅ :=
        Finset.card_eq_zero.mp (amberDegree_def G D w₁ ▸ hw₁deg0)
      rw [hempty]
      exact Finset.empty_subset U
    · rcases Finset.mem_insert.mp hx0 with rfl | hx1
      · right
        rw [amberNeighborFinset_zero_of_amber_path_two hvnbhd]
        exact Finset.singleton_subset_iff.mpr (by simp [U])
      · rw [Finset.mem_singleton.mp hx1]
        right
        rw [amberNeighborFinset_one_of_amber_path_two hvnbhd]
        exact Finset.singleton_subset_iff.mpr (by simp [U])
  have hUdrop := sum_pdVertexWeight_sub_eq_fortyFive_mul_card hD' hUsub hUcl
  have hwdrop : 29 ≤ pdVertexWeight G D w - pdVertexWeight G (D ∪ S) w := by
    rw [pdVertexWeight_sub_eq_self_of_mem_right hD' (Or.inl rfl)]
    exact twentyNine_le_pdVertexWeight_of_adj_pair hD hw hw₁ hw₂ hadj₁ hadj₂ (hw₁_ne i)
  have hwnotU : w ∉ U := fun h ↦ notMem_amberSet_of_mem_beigeSet hw (hUsub h).1
  refine hno ⟨{w, v i}, isDesirableSet_pair_of_sum_le hD hadj₂ hwD hviD (insert w U) ?_⟩
  rw [Finset.sum_insert hwnotU, hUdrop, hUcard]
  dsimp only [S] at hwdrop
  omega

/-- Degree-form of **Claim 9**: under the hypotheses of Claims 6–8, no beige vertex has both an
amber neighbor of amber-degree `0` and an amber neighbor of amber-degree `1`. -/
theorem not_adj_amberDegree_zero_and_one_of_mem_beigeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S)
    {w w₁ w₂ : V} (hw : w ∈ beigeSet G D)
    (hw₁ : w₁ ∈ amberNeighborFinset G D w) (hw₂ : w₂ ∈ amberNeighborFinset G D w)
    (hdeg₁ : amberDegree G D w₁ = 0) :
    amberDegree G D w₂ ≠ 1 := by
  intro hdeg₂
  obtain ⟨hadj₁, hw₁A⟩ := mem_amberNeighborFinset.mp hw₁
  obtain ⟨hadj₂, hw₂A⟩ := mem_amberNeighborFinset.mp hw₂
  have hΔ := maxAmberDegreeAmber_le_one hδ hindep hD hno
  exact not_adj_pathGraph_one_and_two_of_mem_beigeSet hD hno hw hw₁A hw₂A hadj₁ hadj₂
    ((nonempty_iso_pathGraph_one_iff_amberDegree_eq_zero hw₁A).mpr hdeg₁)
    ((nonempty_iso_pathGraph_two_iff_amberDegree_eq_one hΔ hw₂A).mpr hdeg₂)

/-! ### Claim 10: Elimination of $B_1$ and Type-1 / Type-2 Component Dichotomy -/

/-- **Claim 10**: when `4 ≤ G.minDegree`, `{v | 5 ≤ G.degree v}` is independent in `G`, `G[D]`
admits a perfect matching, and `G` contains no $D$-desirable set, $B_1 = \emptyset$
(`beigeOfDeg G D 1 = ∅`). -/
theorem beigeOfDeg_one_eq_empty {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) :
    beigeOfDeg G D 1 = ∅ := by
  classical
  have hΔA := maxAmberDegreeAmber_le_one hδ hindep hD hno
  have hΔB := maxAmberDegreeBeige_le_two hδ hindep hD hno
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz1
  obtain ⟨hzB, hzdeg1⟩ := mem_beigeOfDeg.mp hz1
  have hzD : z ∉ D := notMem_of_mem_beigeSet hzB
  obtain ⟨z', hz'eq⟩ := Finset.card_eq_one.mp (amberDegree_def G D z ▸ hzdeg1)
  have hz'mem : z' ∈ amberNeighborFinset G D z := hz'eq ▸ Finset.mem_singleton_self z'
  obtain ⟨hzz', hz'A⟩ := mem_amberNeighborFinset.mp hz'mem
  have hz'D : z' ∉ D := notMem_of_mem_amberSet hD hz'A
  have hz'le1 : amberDegree G D z' ≤ 1 := (amberDegree_le_maxAmberDegreeAmber hz'A).trans hΔA
  obtain hz'deg0 | hz'deg1 : amberDegree G D z' = 0 ∨ amberDegree G D z' = 1 := by omega
  · -- Case 1: `z'` belongs to a `P_1`-component (`amberDegree D z' = 0`)
    have hz'Bdeg4 : 4 ≤ beigeDegree G D z' := by
      have hge := sub_amberDegree_le_beigeDegree hδ hD hz'A
      omega
    by_cases hallB1 : beigeNeighborFinset G D z' ⊆ beigeOfDeg G D 1
    · -- Subcase 1a: every beige neighbor of `z'` belongs to `B_1`; set `S = {z, z'}`
      let S : Set V := {z, z'}
      have hD' := exists_isPerfectMatching_union_pair hD hzz' hzD hz'D
      have hNBsum : 27 * (beigeNeighborFinset G D z').card ≤
          ∑ y ∈ beigeNeighborFinset G D z',
            (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
        refine mul_card_le_sum fun y hy ↦ ?_
        have hyz' := ((mem_beigeNeighborFinset_of_mem_amberSet hz'A).mp hy).1.symm
        rw [pdVertexWeight_sub_eq_of_mem_beigeOfDeg_one hD' (hallB1 hy) hz'A hyz'
          ⟨z, Or.inl rfl, hzz'⟩]
      have hz'notNB : z' ∉ beigeNeighborFinset G D z' := fun h ↦
        notMem_amberSet_of_mem_beigeSet ((mem_beigeNeighborFinset_of_mem_amberSet hz'A).mp h).2 hz'A
      refine hno ⟨{z, z'}, isDesirableSet_pair_of_sum_le hD hzz' hzD hz'D
        (insert z' (beigeNeighborFinset G D z')) ?_⟩
      rw [Finset.sum_insert hz'notNB,
        pdVertexWeight_sub_eq_of_mem_amberSet_of_mem_right hD' hz'A (Or.inr rfl)]
      rw [beigeDegree_def] at hz'Bdeg4
      change 153 ≤ 45 + ∑ y ∈ beigeNeighborFinset G D z',
        (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)
      omega
    · -- Subcase 1b: some beige neighbor `z₂` of `z'` belongs to `B_2`; set `S = {z', z₂}`
      obtain ⟨z₂, hz₂nbhd, hz₂not1⟩ := Finset.not_subset.mp hallB1
      obtain ⟨hz'z₂, hz₂B⟩ := (mem_beigeNeighborFinset_of_mem_amberSet hz'A).mp hz₂nbhd
      have hz₂deg2 : amberDegree G D z₂ = 2 := by
        have h1 := one_le_amberDegree_of_mem_beigeSet hD hz₂B
        have h2 := (amberDegree_le_maxAmberDegreeBeige hz₂B).trans hΔB
        have hne1 : amberDegree G D z₂ ≠ 1 := fun h ↦ hz₂not1 (mem_beigeOfDeg.mpr ⟨hz₂B, h⟩)
        omega
      have hzz₂_ne : z ≠ z₂ := fun h ↦ by rw [h, hz₂deg2] at hzdeg1; omega
      have hz'in_z₂ : z' ∈ amberNeighborFinset G D z₂ :=
        mem_amberNeighborFinset.mpr ⟨hz'z₂.symm, hz'A⟩
      have her_card : ((amberNeighborFinset G D z₂).erase z').card = 1 := by
        have hc := Finset.card_erase_add_one hz'in_z₂
        rw [← amberDegree_def, hz₂deg2] at hc
        omega
      obtain ⟨z₂', hz₂'eq⟩ := Finset.card_eq_one.mp her_card
      have hz₂'er : z₂' ∈ (amberNeighborFinset G D z₂).erase z' :=
        hz₂'eq ▸ Finset.mem_singleton_self z₂'
      obtain ⟨hz₂'ne, hz₂'mem⟩ := Finset.mem_erase.mp hz₂'er
      obtain ⟨hz₂z₂', hz₂'A⟩ := mem_amberNeighborFinset.mp hz₂'mem
      have hz₂'deg0 : amberDegree G D z₂' = 0 := by
        have hne1 := not_adj_amberDegree_zero_and_one_of_mem_beigeSet hδ hindep hD hno hz₂B
          hz'in_z₂ hz₂'mem hz'deg0
        have hle1 := (amberDegree_le_maxAmberDegreeAmber hz₂'A).trans hΔA
        omega
      have hz₂'Bdeg4 : 4 ≤ beigeDegree G D z₂' := by
        have hge := sub_amberDegree_le_beigeDegree hδ hD hz₂'A
        omega
      have hz₂D : z₂ ∉ D := notMem_of_mem_beigeSet hz₂B
      let S : Set V := {z', z₂}
      have hD' := exists_isPerfectMatching_union_pair hD hz'z₂ hz'D hz₂D
      let U : Finset V := {z', z₂'}
      have hUsub : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
        intro u hu
        rcases Finset.mem_insert.mp hu with hu1 | hu'
        · subst u
          exact ⟨hz'A, (G.mem_setNeighborSet S z').mpr ⟨z₂, Or.inr rfl, hz'z₂.symm⟩⟩
        · rw [Finset.mem_singleton.mp hu']
          exact ⟨hz₂'A, (G.mem_setNeighborSet S z₂').mpr ⟨z₂, Or.inr rfl, hz₂z₂'⟩⟩
      have hUcl : ∀ u ∈ U, u ∈ S ∨ amberNeighborFinset G D u ⊆ U := by
        intro u hu
        rcases Finset.mem_insert.mp hu with hu1 | hu'
        · subst u; exact Or.inl (Or.inl rfl)
        · rw [Finset.mem_singleton.mp hu']
          right
          have hempty : amberNeighborFinset G D z₂' = ∅ :=
            Finset.card_eq_zero.mp (amberDegree_def G D z₂' ▸ hz₂'deg0)
          rw [hempty]
          exact Finset.empty_subset U
      have hUdrop := sum_pdVertexWeight_sub_eq_fortyFive_mul_card hD' hUsub hUcl
      have hUcard : U.card = 2 := Finset.card_pair hz₂'ne.symm
      let B₀ : Finset V := ((beigeFinset G D).erase z).erase z₂
      have hBeq : beigeFinset G D = ({z} : Finset V) ∪ (({z₂} : Finset V) ∪ B₀) := by
        ext b
        simp only [Finset.mem_union, Finset.mem_singleton, B₀, Finset.mem_erase, mem_beigeFinset]
        refine ⟨fun hb ↦ ?_, fun h ↦ ?_⟩
        · by_cases hbz : b = z
          · exact Or.inl hbz
          · by_cases hbz₂ : b = z₂
            · exact Or.inr (Or.inl hbz₂)
            · exact Or.inr (Or.inr ⟨hbz₂, hbz, hb⟩)
        · rcases h with rfl | rfl | ⟨-, -, hb⟩
          · exact hzB
          · exact hz₂B
          · exact hb
      have hd_z : Disjoint ({z} : Finset V) (({z₂} : Finset V) ∪ B₀) := by
        simp [B₀, hzz₂_ne]
      have hd_z₂ : Disjoint ({z₂} : Finset V) B₀ :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase z₂ _)
      have hz'_B₀ : 2 ≤ setDegree G B₀ z' := by
        have htot := hz'Bdeg4
        rw [← setDegree_beigeFinset_of_mem_amberSet hz'A, hBeq, setDegree_union hd_z,
          setDegree_union hd_z₂] at htot
        have h1 := setDegree_singleton_le_one G z' z
        have h2 := setDegree_singleton_le_one G z' z₂
        omega
      have hz₂'_B₀ : 3 ≤ setDegree G B₀ z₂' := by
        have htot := hz₂'Bdeg4
        have hz0 : setDegree G {z} z₂' = 0 := setDegree_eq_zero_iff.mpr fun y hy hadj ↦ by
          rw [Finset.mem_singleton.mp hy] at hadj
          have hmem : z₂' ∈ amberNeighborFinset G D z :=
            mem_amberNeighborFinset.mpr ⟨hadj.symm, hz₂'A⟩
          exact hz₂'ne (Finset.mem_singleton.mp (hz'eq ▸ hmem))
        rw [← setDegree_beigeFinset_of_mem_amberSet hz₂'A, hBeq, setDegree_union hd_z,
          setDegree_union hd_z₂, hz0] at htot
        have h2 := setDegree_singleton_le_one G z₂' z₂
        omega
      have hB₀_sub : B₀ ⊆ beigeFinset G D :=
        (Finset.erase_subset z₂ _).trans (Finset.erase_subset z _)
      have hBdrop : 2 * ∑ u ∈ U, setDegree G B₀ u ≤
          ∑ b ∈ B₀, (pdVertexWeight G D b - pdVertexWeight G (D ∪ S) b) :=
        two_mul_sum_setDegree_le_sum_pdVertexWeight_sub hD hD' (hΔB.trans (by omega)) hUsub hB₀_sub
      have hUsum_B₀ : 5 ≤ ∑ u ∈ U, setDegree G B₀ u := by
        rw [Finset.sum_pair hz₂'ne.symm]
        omega
      have hzdrop : pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z = 27 :=
        pdVertexWeight_sub_eq_of_mem_beigeOfDeg_one hD' hz1 hz'A hzz'
          ⟨z₂, Or.inr rfl, hz'z₂.symm⟩
      have hz₂drop : pdVertexWeight G D z₂ - pdVertexWeight G (D ∪ S) z₂ = 29 := by
        rw [pdVertexWeight_sub_eq_self_of_mem_right hD' (Or.inr rfl)]
        exact pdVertexWeight_of_mem_beigeOfDeg_two (mem_beigeOfDeg.mpr ⟨hz₂B, hz₂deg2⟩)
      have hd_pair_B₀ : Disjoint ({z, z₂} : Finset V) B₀ := by
        rw [Finset.disjoint_left]
        intro x hx hxB₀
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (Finset.mem_erase.mp (Finset.erase_subset z₂ _ hxB₀)).1 rfl
        · rw [Finset.mem_singleton.mp hx'] at hxB₀
          exact Finset.notMem_erase z₂ _ hxB₀
      have hd_U_B : Disjoint U (({z, z₂} : Finset V) ∪ B₀) :=
        disjoint_of_subset_amberSet_of_subset_beigeFinset (fun u hu ↦ (hUsub hu).1)
          (Finset.union_subset
            (Finset.insert_subset_iff.mpr ⟨mem_beigeFinset.mpr hzB,
              Finset.singleton_subset_iff.mpr (mem_beigeFinset.mpr hz₂B)⟩) hB₀_sub)
      refine hno ⟨{z', z₂}, isDesirableSet_pair_of_sum_le hD hz'z₂ hz'D hz₂D
        (U ∪ (({z, z₂} : Finset V) ∪ B₀)) ?_⟩
      rw [Finset.sum_union hd_U_B, Finset.sum_union hd_pair_B₀, Finset.sum_pair hzz₂_ne,
        hUdrop, hUcard, hzdrop, hz₂drop]
      dsimp only [S] at hBdrop
      omega
  · -- Case 2: `z'` belongs to a `P_2`-component (`amberDegree D z' = 1`)
    obtain ⟨z₂, hz₁nbhd⟩ := Finset.card_eq_one.mp (amberDegree_def G D z' ▸ hz'deg1)
    have hz₂mem : z₂ ∈ amberNeighborFinset G D z' := hz₁nbhd ▸ Finset.mem_singleton_self z₂
    obtain ⟨hz₁z₂, hz₂A⟩ := mem_amberNeighborFinset.mp hz₂mem
    have hz₂D : z₂ ∉ D := notMem_of_mem_amberSet hD hz₂A
    have hz₁_in_z₂ : z' ∈ amberNeighborFinset G D z₂ :=
      mem_amberNeighborFinset.mpr ⟨hz₁z₂.symm, hz'A⟩
    have hz₂deg1 : amberDegree G D z₂ = 1 := by
      have hge1 : 1 ≤ amberDegree G D z₂ :=
        (amberDegree_def G D z₂).symm ▸ Finset.one_le_card.mpr ⟨z', hz₁_in_z₂⟩
      have hle1 := (amberDegree_le_maxAmberDegreeAmber hz₂A).trans hΔA
      omega
    have hz₂nbhd : amberNeighborFinset G D z₂ = {z'} := by
      obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp (amberDegree_def G D z₂ ▸ hz₂deg1)
      have heq : z' = w₀ := Finset.mem_singleton.mp (hw₀ ▸ hz₁_in_z₂)
      exact heq ▸ hw₀
    let U : Finset V := {z', z₂}
    have hUcard : U.card = 2 := Finset.card_pair hz₁z₂.ne
    let B_U : Finset V := (beigeFinset G D).filter (fun y ↦ 1 ≤ setDegree G U y)
    by_cases hbridge : ∃ w ∈ B_U, ¬ amberNeighborFinset G D w ⊆ U
    · -- Subcase 2a: some `w ∈ B` bridges `{z', z₂}` to `u ∈ A \ {z', z₂}`
      obtain ⟨w, hwBU, hwnot⟩ := hbridge
      obtain ⟨hwBF, hwdeg_pos⟩ := Finset.mem_filter.mp hwBU
      obtain ⟨zi, hziU, hwzi⟩ := one_le_setDegree_iff.mp hwdeg_pos
      have hwB : w ∈ beigeSet G D := mem_beigeFinset.mp hwBF
      obtain ⟨u, humem, hunotU⟩ := Finset.not_subset.mp hwnot
      obtain ⟨hwu, huA⟩ := mem_amberNeighborFinset.mp humem
      have hw_ne_z : w ≠ z := fun h ↦ hwnot (by
        rw [h, hz'eq]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self z' {z₂}))
      have hwD : w ∉ D := notMem_of_mem_beigeSet hwB
      have hziA : zi ∈ amberSet G D := by
        rcases Finset.mem_insert.mp hziU with h1 | h2
        · exact h1 ▸ hz'A
        · exact (Finset.mem_singleton.mp h2) ▸ hz₂A
      have hziD : zi ∉ D := notMem_of_mem_amberSet hD hziA
      let S : Set V := {w, zi}
      have hD' := exists_isPerfectMatching_union_pair hD hwzi hwD hziD
      have hUsub : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hx1 | hx2
        · subst x
          refine ⟨hz'A, (G.mem_setNeighborSet S z').mpr ?_⟩
          rcases Finset.mem_insert.mp hziU with h1 | h2
          · subst zi; exact ⟨w, Or.inl rfl, hwzi⟩
          · have hzi2 := Finset.mem_singleton.mp h2; subst zi
            exact ⟨z₂, Or.inr rfl, hz₁z₂.symm⟩
        · rw [Finset.mem_singleton.mp hx2]
          refine ⟨hz₂A, (G.mem_setNeighborSet S z₂).mpr ?_⟩
          rcases Finset.mem_insert.mp hziU with h1 | h2
          · subst zi; exact ⟨z', Or.inr rfl, hz₁z₂⟩
          · have hzi2 := Finset.mem_singleton.mp h2; subst zi
            exact ⟨w, Or.inl rfl, hwzi⟩
      have hUcl : ∀ x ∈ U, x ∈ S ∨ amberNeighborFinset G D x ⊆ U := by
        intro x hx
        right
        rcases Finset.mem_insert.mp hx with hx1 | hx2
        · subst x; rw [hz₁nbhd]; exact Finset.singleton_subset_iff.mpr (by simp [U])
        · rw [Finset.mem_singleton.mp hx2, hz₂nbhd]
          exact Finset.singleton_subset_iff.mpr (by simp [U])
      have hUdrop := sum_pdVertexWeight_sub_eq_fortyFive_mul_card hD' hUsub hUcl
      have hudrop : 18 ≤ pdVertexWeight G D u - pdVertexWeight G (D ∪ S) u :=
        eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one hD' huA ⟨w, Or.inl rfl, hwu⟩
          ((amberDegree_anti (G := G) (T := D ∪ S) Set.subset_union_left u).trans
            ((amberDegree_le_maxAmberDegreeAmber huA).trans hΔA))
      have hwdrop : 29 ≤ pdVertexWeight G D w - pdVertexWeight G (D ∪ S) w := by
        rw [pdVertexWeight_sub_eq_self_of_mem_right hD' (Or.inl rfl)]
        exact twentyNine_le_pdVertexWeight_of_adj_pair hD hwB hziA huA hwzi hwu
          (fun h ↦ hunotU (h ▸ hziU))
      have hzdrop : pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z = 27 :=
        pdVertexWeight_sub_eq_of_mem_beigeOfDeg_one hD' hz1 hz'A hzz'
          ((G.mem_setNeighborSet S z').mp (hUsub (Finset.mem_insert_self z' {z₂})).2)
      have hd_AB : Disjoint (insert u U) ({w, z} : Finset V) :=
        disjoint_of_subset_amberSet_of_subset_beigeFinset
          (fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ huA) fun h ↦ (hUsub h).1)
          (Finset.insert_subset_iff.mpr
            ⟨hwBF, Finset.singleton_subset_iff.mpr (mem_beigeFinset.mpr hzB)⟩)
      refine hno ⟨{w, zi}, isDesirableSet_pair_of_sum_le hD hwzi hwD hziD
        (insert u U ∪ {w, z}) ?_⟩
      rw [Finset.sum_union hd_AB, Finset.sum_insert hunotU, Finset.sum_pair hw_ne_z,
        hUdrop, hUcard, hzdrop]
      dsimp only [S] at hudrop hwdrop
      omega
    · -- Subcase 2b: all beige neighbors of `{z', z₂}` have amber neighbors only in `{z', z₂}`
      push Not at hbridge
      let S : Set V := {z', z₂}
      have hD' := exists_isPerfectMatching_union_pair hD hz₁z₂ hz'D hz₂D
      have hUsub : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hx1 | hx2
        · subst x
          exact ⟨hz'A, (G.mem_setNeighborSet S z').mpr ⟨z₂, Or.inr rfl, hz₁z₂.symm⟩⟩
        · rw [Finset.mem_singleton.mp hx2]
          exact ⟨hz₂A, (G.mem_setNeighborSet S z₂).mpr ⟨z', Or.inl rfl, hz₁z₂⟩⟩
      have hUdrop : ∑ x ∈ U, (pdVertexWeight G D x - pdVertexWeight G (D ∪ S) x) = 45 * U.card :=
        sum_pdVertexWeight_sub_eq_fortyFive_mul_card hD' hUsub fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with hx1 | hx2
          · subst x; exact Or.inl (Or.inl rfl)
          · rw [Finset.mem_singleton.mp hx2]; exact Or.inl (Or.inr rfl)
      have hBdeg_sum : 6 ≤ ∑ x ∈ U, beigeDegree G D x := by
        rw [Finset.sum_pair hz₁z₂.ne]
        have h1 := sub_amberDegree_le_beigeDegree hδ hD hz'A
        have h2 := sub_amberDegree_le_beigeDegree hδ hD hz₂A
        omega
      have hBdrop : 29 * ∑ x ∈ U, beigeDegree G D x ≤
          2 * ∑ y ∈ B_U, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) :=
        mul_sum_beigeDegree_le_mul_sum_pdVertexWeight_sub hD' hUsub hbridge fun y hy ↦ by
          have hyB := mem_beigeFinset.mp (Finset.mem_filter.mp hy).1
          have h1 := one_le_amberDegree_of_mem_beigeSet hD hyB
          have h2 := (amberDegree_le_maxAmberDegreeBeige hyB).trans hΔB
          rw [pdVertexWeight_of_mem_beigeSet hD hyB]
          omega
      have hdisj := disjoint_of_subset_amberSet_of_subset_beigeFinset (B₀ := B_U)
        (fun x hx ↦ (hUsub hx).1) (Finset.filter_subset _ _)
      refine hno ⟨{z', z₂}, isDesirableSet_pair_of_sum_le hD hz₁z₂ hz'D hz₂D (U ∪ B_U) ?_⟩
      rw [Finset.sum_union hdisj]
      dsimp only [S] at hUdrop hBdrop
      rw [hUdrop, hUcard]
      dsimp only [B_U] at hBdrop ⊢
      omega

/-- Consequence of Claims 8 and 10: under the hypotheses of Claims 6–10, every beige vertex belongs
to $B_2$ (`beigeFinset G D = beigeOfDeg G D 2`). -/
theorem beigeFinset_eq_beigeOfDeg_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) :
    beigeFinset G D = beigeOfDeg G D 2 := by
  classical
  rw [beigeFinset_eq_of_maxAmberDegreeBeige_le_two hD
      (maxAmberDegreeBeige_le_two hδ hindep hD hno),
    beigeOfDeg_one_eq_empty hδ hindep hD hno, Finset.union_empty]

/-- **Post-Claim-10 component dichotomy**: when `4 ≤ G.minDegree`, `{v | 5 ≤ G.degree v}` is
independent in `G`, `G[D]` admits a perfect matching, and `G` contains no $D$-desirable set, every
connected component of `activeColoredGraph G D` is either a type-1 component or a type-2
component. -/
theorem isTypeOneComponent_or_isTypeTwoComponent_of_no_desirableSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S)
    (Q : (activeColoredGraph G D).ConnectedComponent) :
    IsTypeOneComponent G D Q ∨ IsTypeTwoComponent G D Q :=
  isTypeOneComponent_or_isTypeTwoComponent hD
    (maxAmberDegreeAmber_le_one hδ hindep hD hno)
    (maxAmberDegreeBeige_le_two hδ hindep hD hno)
    (beigeOfDeg_one_eq_empty hδ hindep hD hno)
    (fun _ hw _ hu₁ _ hu₂ ↦
      not_adj_amberDegree_zero_and_one_of_mem_beigeSet hδ hindep hD hno hw hu₁ hu₂)
    Q

end Papers.arxiv_2505_01815
