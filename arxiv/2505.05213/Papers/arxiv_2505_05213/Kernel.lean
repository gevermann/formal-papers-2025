module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.RealizeAssign

/-!
# Reduction Rules and Kernel Size Bounds (`arXiv:2505.05213`, Section 3)

This module formalizes the reduction rules and combinatorial kernelization bounds of Section 3 of
Bentert, Drange, and Haugen, *"Overlapping Biclustering"* (`arXiv:2505.05213`):

* **Induced bipartite subgraphs** (`induceBipartite`) and monotonicity of yes-instances under vertex
  deletion (`isYesInstance_induceBipartite_of_yes`), plus the trivial-yes bound when `|E(G)| ≤ k`
  (`isYesInstance_of_card_edges_le`).
* **Reduction rule 1 (`\label{red:1}`, `main.tex:525-528`)**: removing isolated nodes and isolated
  edges from the critical independent set quotient graph (`isIsolatedCIS`, `isIsolatedEdgeCIS`,
  `survivesRule1`, `rule1Graph`, `rule1_safe`, `rule1Graph_survivesRule1`).
* **Reduction rule 2 (`\label{red:2}`, `main.tex:533-536`)**: deleting excess vertices from any
  critical independent set of size strictly greater than `k + 1`, both one vertex at a time
  (`rule2_step_left_safe`, `rule2_step_right_safe`) and via simultaneous truncation
  (`rule2_truncate_safe`).
* **Kernel size and biclique count bounds (`main.tex:552-574, 634-637`)**: in a reduced yes-instance
  where Reduction rule 1 does not apply, there is a CIS-uniform biclique assignment using at most
  `2 * k` bicliques (`exists_cisUniform_assign_fin_two_mul`), the quotient graph has at most `6 * k`
  critical independent sets (`card_cis_le_six_mul`), and if Reduction rule 2 also does not apply,
  the graph has at most `6 * k * (k + 1)` vertices (`card_verts_le_six_mul`).
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph

private theorem not_adj_inl {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hbip : IsBipartitePartition G) (u₁ u₂ : V₁) : ¬G.Adj (.inl u₁) (.inl u₂) := fun h =>
  (isBipartitePartition_iff_isLeft_ne.mp hbip) _ _ h rfl

private theorem not_adj_inr {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hbip : IsBipartitePartition G) (v₁ v₂ : V₂) : ¬G.Adj (.inr v₁) (.inr v₂) := fun h =>
  (isBipartitePartition_iff_isLeft_ne.mp hbip) _ _ h rfl

private theorem sum_eq_sum_subtype_of_zero {α : Type*} [Fintype α] (S : Set α) [Fintype S]
    (f : α → ℕ) (h0 : ∀ a : α, a ∉ S → f a = 0) :
    (∑ a : α, f a) = ∑ a : S, f a.1 := by
  classical
  symm
  rw [← Finset.sum_image (f := f) (g := Subtype.val) (fun _ _ _ _ h => Subtype.ext h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ hna => h0 a fun ha => hna ?_
  exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩

/-! ### Induced Bipartite Subgraphs -/

section InducedBipartite

variable {V₁ V₂ : Type*}

/-- Induced bipartite graph on subsets `S₁ ⊆ V₁` and `S₂ ⊆ V₂`. -/
@[expose] def induceBipartite (G : SimpleGraph (V₁ ⊕ V₂)) (S₁ : Set V₁) (S₂ : Set V₂) :
    SimpleGraph (S₁ ⊕ S₂) :=
  G.comap (Sum.map Subtype.val Subtype.val)

/-- Adjacency in `induceBipartite G S₁ S₂` agrees with adjacency in `G`. -/
@[simp] theorem induceBipartite_adj (G : SimpleGraph (V₁ ⊕ V₂)) (S₁ : Set V₁) (S₂ : Set V₂)
    (x y : S₁ ⊕ S₂) :
    (induceBipartite G S₁ S₂).Adj x y ↔
      G.Adj (Sum.map Subtype.val Subtype.val x) (Sum.map Subtype.val Subtype.val y) :=
  Iff.rfl

/-- `induceBipartite` preserves bipartiteness with respect to `S₁ ⊎ S₂`. -/
theorem induceBipartite_isBipartitePartition {G : SimpleGraph (V₁ ⊕ V₂)}
    (hbip : IsBipartitePartition G) (S₁ : Set V₁) (S₂ : Set V₂) :
    IsBipartitePartition (induceBipartite G S₁ S₂) := by
  rw [isBipartitePartition_iff_isLeft_ne] at hbip ⊢
  intro x y hxy
  have hne := hbip _ _ hxy
  cases x <;> cases y <;> simp_all

/-- Restricting a `BicliqueAssign` to subsets `S₁ ⊆ V₁` and `S₂ ⊆ V₂`. -/
@[expose] def BicliqueAssign.restrict {ι : Type*} (A : BicliqueAssign V₁ V₂ ι)
    (S₁ : Set V₁) (S₂ : Set V₂) : BicliqueAssign S₁ S₂ ι where
  leftSets u := A.leftSets u.1
  rightSets v := A.rightSets v.1
  left_nonempty u := A.left_nonempty u.1
  right_nonempty v := A.right_nonempty v.1

/-- Restriction preserves `RespectsMode`. -/
theorem BicliqueAssign.restrict_respectsMode {ι : Type*} {mode : SplitMode}
    {A : BicliqueAssign V₁ V₂ ι} (hmode : A.RespectsMode mode) (S₁ : Set V₁) (S₂ : Set V₂) :
    (A.restrict S₁ S₂).RespectsMode mode :=
  fun hm v => hmode hm v.1

/-- Restriction does not increase `assignCost`. -/
theorem assignCost_restrict_le [Fintype V₁] [Fintype V₂] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι) (S₁ : Set V₁) (S₂ : Set V₂)
    [Fintype S₁] [Fintype S₂] :
    assignCost (induceBipartite G S₁ S₂) (A.restrict S₁ S₂) ≤ assignCost G A := by
  classical
  have hsubL : ∀ f : V₁ → ℕ, (∑ u : S₁, f u.1) ≤ ∑ u : V₁, f u := fun f => by
    rw [← Finset.sum_image (f := f) (g := Subtype.val)
      (fun _ _ _ _ h => Subtype.ext h)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsubR : ∀ f : V₂ → ℕ, (∑ v : S₂, f v.1) ≤ ∑ v : V₂, f v := fun f => by
    rw [← Finset.sum_image (f := f) (g := Subtype.val)
      (fun _ _ _ _ h => Subtype.ext h)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h1 : splitCostLeft (A.restrict S₁ S₂) ≤ splitCostLeft A :=
    hsubL fun u => (A.leftSets u).card - 1
  have h2 : splitCostRight (A.restrict S₁ S₂) ≤ splitCostRight A :=
    hsubR fun v => (A.rightSets v).card - 1
  have h3 : edgeCost (induceBipartite G S₁ S₂) (A.restrict S₁ S₂) ≤ edgeCost G A := by
    rw [edgeCost_eq_sum, edgeCost_eq_sum]
    refine (Finset.sum_le_sum fun u _ => hsubR fun v =>
      if needsEdgeEdit G A u.1 v then 1 else 0).trans ?_
    exact hsubL fun u => ∑ v : V₂, if needsEdgeEdit G A u v then 1 else 0
  rw [assignCost_eq_add, assignCost_eq_add]
  omega

/-- Deleting vertices from a finite yes-instance of BEVS or BEOVS yields a yes-instance. -/
theorem isYesInstance_induceBipartite_of_yes [Finite V₁] [Finite V₂]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G)
    (S₁ : Set V₁) (S₂ : Set V₂) {k : ℕ} (hyes : IsYesInstance mode G k) :
    IsYesInstance mode (induceBipartite G S₁ S₂) k := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let _ : Fintype S₁ := Fintype.ofFinite S₁
  let _ : Fintype S₂ := Fintype.ofFinite S₂
  obtain ⟨ι, hfin, hdec, A, hmode, hcost⟩ := exists_assign_of_yes hbip hyes
  exact (isYesInstance_iff_exists_assign (induceBipartite_isBipartitePartition hbip S₁ S₂) k).mpr
    ⟨ι, hfin, hdec, A.restrict S₁ S₂, A.restrict_respectsMode hmode S₁ S₂,
      (assignCost_restrict_le G A S₁ S₂).trans hcost⟩

/-- If a bipartite graph has at most `k` edges, it is trivially a yes-instance of BEVS and BEOVS
(by deleting all edges to obtain an edgeless bicluster graph). -/
theorem isYesInstance_of_card_edges_le [Fintype V₁] [Fintype V₂]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G) {k : ℕ}
    (hE : (∑ u : V₁, ∑ v : V₂, by classical exact if G.Adj (.inl u) (.inr v) then 1 else 0) ≤ k) :
    IsYesInstance mode G k := by
  classical
  let A : BicliqueAssign V₁ V₂ (Fin 2) :=
    { leftSets := fun _ => {0}
      rightSets := fun _ => {1}
      left_nonempty := fun _ => Finset.singleton_nonempty 0
      right_nonempty := fun _ => Finset.singleton_nonempty 1 }
  have hmode : A.RespectsMode mode := fun _ _ => Finset.card_singleton 1
  have hcost : assignCost G A ≤ k := by
    have hsL : splitCostLeft A = 0 := by rw [splitCostLeft_eq_sum]; simp [A]
    have hsR : splitCostRight A = 0 := by rw [splitCostRight_eq_sum]; simp [A]
    have he : edgeCost G A =
        ∑ u : V₁, ∑ v : V₂, if G.Adj (.inl u) (.inr v) then 1 else 0 := by
      rw [edgeCost_eq_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hdisj : ¬(A.leftSets u ∩ A.rightSets v).Nonempty := by
        simp [A]
      have hne : needsEdgeEdit G A u v ↔ G.Adj (.inl u) (.inr v) := by
        simp [needsEdgeEdit_iff, hdisj]
      by_cases h : G.Adj (.inl u) (.inr v)
      · rw [ite_eq_left (hne.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hne.mp h), ite_eq_right h]
    rw [assignCost_eq_add, hsL, hsR, he]
    simpa using hE
  exact (isYesInstance_iff_exists_assign hbip k).mpr ⟨Fin 2, inferInstance, inferInstance, A,
    hmode, hcost⟩

end InducedBipartite

/-! ### Reduction Rule 1 (`\label{red:1}`, `main.tex:525-528`) -/

section ReductionRule1

variable {V V₁ V₂ : Type*}

/-- A critical independent set `c` is an *isolated node* of `cisQuotient G` if it has no neighbors
in `cisQuotient G` (`main.tex:526`). -/
@[expose] def isIsolatedCIS (G : SimpleGraph V) (c : CIS G) : Prop :=
  ∀ c' : CIS G, ¬(cisQuotient G).Adj c c'

/-- A critical independent set `c` belongs to an *isolated edge* of `cisQuotient G` if it has a
unique neighbor `c'` whose unique neighbor is `c` (`main.tex:526`). -/
@[expose] def isIsolatedEdgeCIS (G : SimpleGraph V) (c : CIS G) : Prop :=
  ∃ c' : CIS G, (cisQuotient G).Adj c c' ∧
    (∀ d : CIS G, (cisQuotient G).Adj c d → d = c') ∧
    (∀ d : CIS G, (cisQuotient G).Adj c' d → d = c)

/-- A critical independent set survives Reduction rule 1 iff it is neither an isolated node nor
part of an isolated edge in `cisQuotient G` (`main.tex:525-528`). -/
@[expose] def survivesRule1 (G : SimpleGraph V) (c : CIS G) : Prop :=
  ¬isIsolatedCIS G c ∧ ¬isIsolatedEdgeCIS G c

/-- Being part of an isolated edge is preserved across the edge. -/
theorem isIsolatedEdgeCIS_of_adj {G : SimpleGraph V} {c c' : CIS G}
    (h : isIsolatedEdgeCIS G c) (hadj : (cisQuotient G).Adj c c') :
    isIsolatedEdgeCIS G c' := by
  obtain ⟨c₁, hcc₁, huniq₁, huniq₂⟩ := h
  have heq : c' = c₁ := huniq₁ c' hadj
  subst heq
  exact ⟨c, hcc₁.symm, huniq₂, huniq₁⟩

/-- Survival under Reduction rule 1 is closed under adjacency in `cisQuotient G`. -/
theorem survivesRule1_of_adj {G : SimpleGraph V} {c c' : CIS G}
    (h : survivesRule1 G c) (hadj : (cisQuotient G).Adj c c') :
    survivesRule1 G c' :=
  ⟨fun hiso => hiso c hadj.symm, fun hedge => h.2 (isIsolatedEdgeCIS_of_adj hedge hadj.symm)⟩

/-- Left vertices surviving Reduction rule 1. -/
@[expose] def rule1Left (G : SimpleGraph (V₁ ⊕ V₂)) : Set V₁ :=
  {u : V₁ | survivesRule1 G (toCIS G (.inl u))}

/-- Right vertices surviving Reduction rule 1. -/
@[expose] def rule1Right (G : SimpleGraph (V₁ ⊕ V₂)) : Set V₂ :=
  {v : V₂ | survivesRule1 G (toCIS G (.inr v))}

/-- The bipartite graph obtained by applying Reduction rule 1 (`\label{red:1}`, `main.tex:525-528`):
removing all vertices in isolated nodes and isolated edges of the CIS quotient graph. -/
@[expose] def rule1Graph (G : SimpleGraph (V₁ ⊕ V₂)) : SimpleGraph (rule1Left G ⊕ rule1Right G) :=
  induceBipartite G (rule1Left G) (rule1Right G)

/-- Every neighbor of a vertex surviving Reduction rule 1 also survives Reduction rule 1. -/
theorem rule1_adj_mem {G : SimpleGraph (V₁ ⊕ V₂)} {u : V₁} {v : V₂}
    (hadj : G.Adj (.inl u) (.inr v)) :
    u ∈ rule1Left G ↔ v ∈ rule1Right G :=
  ⟨fun hu => survivesRule1_of_adj hu hadj, fun hv => survivesRule1_of_adj hv hadj.symm⟩

/-- Two vertices in `rule1Graph G` have the same open neighborhood in `rule1Graph G` iff they have
the same open neighborhood in `G`. -/
theorem rule1Graph_neighborSet_eq_iff {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G)
    (x y : rule1Left G ⊕ rule1Right G) :
    (rule1Graph G).neighborSet x = (rule1Graph G).neighborSet y ↔
      G.neighborSet (Sum.map Subtype.val Subtype.val x) =
        G.neighborSet (Sum.map Subtype.val Subtype.val y) := by
  have hnb : ∀ (a : rule1Left G ⊕ rule1Right G) (z : V₁ ⊕ V₂),
      G.Adj (Sum.map Subtype.val Subtype.val a) z →
        ∃ b : rule1Left G ⊕ rule1Right G, Sum.map Subtype.val Subtype.val b = z := by
    intro a z haz
    cases a with
    | inl u =>
      cases z with
      | inl u' => exact absurd haz (not_adj_inl hbip u.1 u')
      | inr v => exact ⟨.inr ⟨v, (rule1_adj_mem haz).mp u.2⟩, rfl⟩
    | inr v =>
      cases z with
      | inl u => exact ⟨.inl ⟨u, (rule1_adj_mem haz.symm).mpr v.2⟩, rfl⟩
      | inr v' => exact absurd haz (not_adj_inr hbip v.1 v')
  constructor
  · intro h
    ext z
    simp only [SimpleGraph.mem_neighborSet]
    constructor
    · intro hxz
      obtain ⟨b, rfl⟩ := hnb x z hxz
      have : b ∈ (rule1Graph G).neighborSet x := hxz
      rw [h] at this
      exact this
    · intro hyz
      obtain ⟨b, rfl⟩ := hnb y z hyz
      have : b ∈ (rule1Graph G).neighborSet y := hyz
      rw [← h] at this
      exact this
  · intro h
    ext b
    simp only [SimpleGraph.mem_neighborSet, rule1Graph, induceBipartite_adj]
    have := Set.ext_iff.mp h (Sum.map Subtype.val Subtype.val b)
    simpa only [SimpleGraph.mem_neighborSet] using this

/-- **Idempotence of Reduction rule 1**: in `rule1Graph G`, no critical independent set is an
isolated node or part of an isolated edge. -/
theorem rule1Graph_survivesRule1 {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G)
    (c : CIS (rule1Graph G)) : survivesRule1 (rule1Graph G) c := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  have hx : survivesRule1 G (toCIS G (Sum.map Subtype.val Subtype.val x)) := by
    cases x with
    | inl u => exact u.2
    | inr v => exact v.2
  have hlift : ∀ z : V₁ ⊕ V₂, survivesRule1 G (toCIS G z) →
      ∃ y : rule1Left G ⊕ rule1Right G, Sum.map Subtype.val Subtype.val y = z := by
    intro z hz
    cases z with
    | inl u => exact ⟨.inl ⟨u, hz⟩, rfl⟩
    | inr v => exact ⟨.inr ⟨v, hz⟩, rfl⟩
  have hproj_eq : ∀ y₁ y₂ : rule1Left G ⊕ rule1Right G,
      toCIS (rule1Graph G) y₁ = toCIS (rule1Graph G) y₂ ↔
        toCIS G (Sum.map Subtype.val Subtype.val y₁) =
          toCIS G (Sum.map Subtype.val Subtype.val y₂) := by
    intro y₁ y₂
    rw [toCIS_eq_iff, toCIS_eq_iff]
    exact rule1Graph_neighborSet_eq_iff hbip y₁ y₂
  refine ⟨?_, ?_⟩
  · intro hiso
    apply hx.1
    intro c' hc'
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c'
    have hz : survivesRule1 G (toCIS G z) := survivesRule1_of_adj hx hc'
    obtain ⟨y, rfl⟩ := hlift z hz
    exact hiso (toCIS (rule1Graph G) y) hc'
  · rintro ⟨c', hcc', huniq₁, huniq₂⟩
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c'
    apply hx.2
    refine ⟨toCIS G (Sum.map Subtype.val Subtype.val y), hcc', ?_, ?_⟩
    · intro d hd
      obtain ⟨z, rfl⟩ := Quotient.exists_rep d
      have hz : survivesRule1 G (toCIS G z) := survivesRule1_of_adj hx hd
      obtain ⟨w, rfl⟩ := hlift z hz
      exact (hproj_eq w y).mp (huniq₁ (toCIS (rule1Graph G) w) hd)
    · intro d hd
      obtain ⟨z, rfl⟩ := Quotient.exists_rep d
      have hy : survivesRule1 G (toCIS G (Sum.map Subtype.val Subtype.val y)) :=
        survivesRule1_of_adj hx hcc'
      have hz : survivesRule1 G (toCIS G z) := survivesRule1_of_adj hy hd
      obtain ⟨w, rfl⟩ := hlift z hz
      exact (hproj_eq w x).mp (huniq₂ (toCIS (rule1Graph G) w) hd)

/-- **Safeness of Reduction rule 1 (`\label{red:1}`, `main.tex:525-528`)**: removing all critical
independent sets corresponding to isolated nodes or isolated edges of `cisQuotient G` yields an
equivalent instance of BEVS or BEOVS. -/
theorem rule1_safe [Finite V₁] [Finite V₂] {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hbip : IsBipartitePartition G) (k : ℕ) :
    IsYesInstance mode (rule1Graph G) k ↔ IsYesInstance mode G k := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let _ : Fintype (rule1Left G) := Fintype.ofFinite _
  let _ : Fintype (rule1Right G) := Fintype.ofFinite _
  let _ : Fintype (CIS G) := Fintype.ofFinite _
  constructor
  · intro hyes'
    obtain ⟨ι, hfin, _, A', hmode', hcost'⟩ :=
      exists_assign_of_yes (induceBipartite_isBipartitePartition hbip _ _) hyes'
    let eCIS : CIS G ≃ Fin (Fintype.card (CIS G)) := Fintype.equivFin (CIS G)
    let ι' : Type := ι ⊕ Fin (Fintype.card (CIS G)) ⊕ Bool
    let leftSets : V₁ → Finset ι' := fun u =>
      if hu : u ∈ rule1Left G then
        (A'.leftSets ⟨u, hu⟩).image Sum.inl
      else if isIsolatedEdgeCIS G (toCIS G (.inl u)) then
        {Sum.inr (Sum.inl (eCIS (toCIS G (.inl u))))}
      else
        {Sum.inr (Sum.inr false)}
    let rightSets : V₂ → Finset ι' := fun v =>
      if hv : v ∈ rule1Right G then
        (A'.rightSets ⟨v, hv⟩).image Sum.inl
      else if hedge : isIsolatedEdgeCIS G (toCIS G (.inr v)) then
        {Sum.inr (Sum.inl (eCIS hedge.choose))}
      else
        {Sum.inr (Sum.inr true)}
    let A : BicliqueAssign V₁ V₂ ι' :=
      { leftSets := leftSets
        rightSets := rightSets
        left_nonempty := fun u => by
          dsimp only [leftSets]
          split_ifs with hu hedge
          · exact (A'.left_nonempty ⟨u, hu⟩).image Sum.inl
          · exact Finset.singleton_nonempty _
          · exact Finset.singleton_nonempty _
        right_nonempty := fun v => by
          dsimp only [rightSets]
          split_ifs with hv hedge
          · exact (A'.right_nonempty ⟨v, hv⟩).image Sum.inl
          · exact Finset.singleton_nonempty _
          · exact Finset.singleton_nonempty _ }
    have hmode : A.RespectsMode mode := by
      intro hm v
      dsimp only [A, rightSets]
      split_ifs with hv hedge
      · rw [Finset.card_image_of_injective _ Sum.inl_injective]
        exact hmode' hm ⟨v, hv⟩
      · exact Finset.card_singleton _
      · exact Finset.card_singleton _
    have hsL : splitCostLeft A = splitCostLeft A' := by
      rw [splitCostLeft_eq_sum, splitCostLeft_eq_sum]
      rw [sum_eq_sum_subtype_of_zero (rule1Left G)]
      · refine Finset.sum_congr rfl fun u _ => ?_
        simp [A, leftSets, u.2, Finset.card_image_of_injective _ Sum.inl_injective]
      · intro u hu
        dsimp only [A, leftSets]
        rw [dite_eq_right hu]
        split_ifs <;> simp
    have hsR : splitCostRight A = splitCostRight A' := by
      rw [splitCostRight_eq_sum, splitCostRight_eq_sum]
      rw [sum_eq_sum_subtype_of_zero (rule1Right G)]
      · refine Finset.sum_congr rfl fun v _ => ?_
        simp [A, rightSets, v.2, Finset.card_image_of_injective _ Sum.inl_injective]
      · intro v hv
        dsimp only [A, rightSets]
        rw [dite_eq_right hv]
        split_ifs <;> simp
    have hneed_out : ∀ (u : V₁) (v : V₂),
        (u ∉ rule1Left G ∨ v ∉ rule1Right G) → ¬needsEdgeEdit G A u v := by
      intro u v hout
      have hiff : G.Adj (.inl u) (.inr v) ↔ (A.leftSets u ∩ A.rightSets v).Nonempty := by
        by_cases hu : u ∈ rule1Left G
        · have hv : v ∉ rule1Right G := hout.resolve_left (not_not.mpr hu)
          have hnad : ¬G.Adj (.inl u) (.inr v) := fun h => hv ((rule1_adj_mem h).mp hu)
          have hdisj : ¬(A.leftSets u ∩ A.rightSets v).Nonempty := by
            rintro ⟨x, hx⟩
            rw [Finset.mem_inter] at hx
            dsimp only [A, leftSets, rightSets] at hx
            rw [dite_eq_left hu, dite_eq_right hv] at hx
            rcases Finset.mem_image.mp hx.1 with ⟨_, _, rfl⟩
            split_ifs at hx <;> simp at hx
          exact iff_of_false hnad hdisj
        · by_cases hv : v ∈ rule1Right G
          · have hnad : ¬G.Adj (.inl u) (.inr v) := fun h => hu ((rule1_adj_mem h).mpr hv)
            have hdisj : ¬(A.leftSets u ∩ A.rightSets v).Nonempty := by
              rintro ⟨x, hx⟩
              rw [Finset.mem_inter] at hx
              dsimp only [A, leftSets, rightSets] at hx
              rw [dite_eq_right hu, dite_eq_left hv] at hx
              rcases Finset.mem_image.mp hx.2 with ⟨_, _, rfl⟩
              split_ifs at hx <;> simp at hx
            exact iff_of_false hnad hdisj
          · by_cases heu : isIsolatedEdgeCIS G (toCIS G (.inl u))
            · by_cases hev : isIsolatedEdgeCIS G (toCIS G (.inr v))
              · have hspec := hev.choose_spec
                have hinter : (A.leftSets u ∩ A.rightSets v).Nonempty ↔
                    toCIS G (.inl u) = hev.choose := by
                  dsimp only [A, leftSets, rightSets]
                  rw [dite_eq_right hu, dite_eq_right hv, ite_eq_left heu, dite_eq_left hev]
                  simp only [Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton]
                  constructor
                  · rintro ⟨_, rfl, h2⟩
                    exact eCIS.injective (Sum.inl.inj (Sum.inr.inj h2))
                  · intro h
                    exact ⟨_, rfl, by rw [h]⟩
                rw [hinter]
                constructor
                · intro hadj
                  exact hspec.2.1 (toCIS G (.inl u)) hadj.symm
                · intro heq
                  have hq : (cisQuotient G).Adj (toCIS G (.inr v)) (toCIS G (.inl u)) :=
                    heq.symm ▸ hspec.1
                  exact hq.symm
              · have hiso_v : isIsolatedCIS G (toCIS G (.inr v)) := by
                  by_contra hni; exact hv ⟨hni, hev⟩
                have hnad : ¬G.Adj (.inl u) (.inr v) := fun h => hiso_v (toCIS G (.inl u)) h.symm
                have hdisj : ¬(A.leftSets u ∩ A.rightSets v).Nonempty := by
                  dsimp only [A, leftSets, rightSets]
                  rw [dite_eq_right hu, dite_eq_right hv, ite_eq_left heu, dite_eq_right hev]
                  simp
                exact iff_of_false hnad hdisj
            · have hiso_u : isIsolatedCIS G (toCIS G (.inl u)) := by
                by_contra hni; exact hu ⟨hni, heu⟩
              have hnad : ¬G.Adj (.inl u) (.inr v) := fun h => hiso_u (toCIS G (.inr v)) h
              have hdisj : ¬(A.leftSets u ∩ A.rightSets v).Nonempty := by
                dsimp only [A, leftSets, rightSets]
                rw [dite_eq_right hu, dite_eq_right hv, ite_eq_right heu]
                split_ifs <;> simp
              exact iff_of_false hnad hdisj
      exact not_not.mpr hiff
    have he : edgeCost G A = edgeCost (rule1Graph G) A' := by
      rw [edgeCost_eq_sum, edgeCost_eq_sum]
      rw [sum_eq_sum_subtype_of_zero (rule1Left G)]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [sum_eq_sum_subtype_of_zero (rule1Right G)]
        · refine Finset.sum_congr rfl fun v _ => ?_
          have hne_eq : needsEdgeEdit G A u.1 v.1 ↔ needsEdgeEdit (rule1Graph G) A' u v := by
            simp only [needsEdgeEdit_iff, rule1Graph, induceBipartite_adj, Sum.map_inl,
              Sum.map_inr]
            have hinter_eq : (A.leftSets u.1 ∩ A.rightSets v.1).Nonempty ↔
                (A'.leftSets u ∩ A'.rightSets v).Nonempty := by
              dsimp only [A, leftSets, rightSets]
              rw [dite_eq_left u.2, dite_eq_left v.2]
              constructor
              · rintro ⟨x, hx⟩
                rw [Finset.mem_inter] at hx
                rcases Finset.mem_image.mp hx.1 with ⟨j₁, hj₁, rfl⟩
                rcases Finset.mem_image.mp hx.2 with ⟨j₂, hj₂, heq⟩
                cases Sum.inl.inj heq
                exact ⟨j₁, Finset.mem_inter.mpr ⟨hj₁, hj₂⟩⟩
              · rintro ⟨j, hj⟩
                rw [Finset.mem_inter] at hj
                exact ⟨Sum.inl j, Finset.mem_inter.mpr
                  ⟨Finset.mem_image_of_mem _ hj.1, Finset.mem_image_of_mem _ hj.2⟩⟩
            rw [hinter_eq]
          by_cases h : needsEdgeEdit G A u.1 v.1
          · rw [ite_eq_left h, ite_eq_left (hne_eq.mp h)]
          · rw [ite_eq_right h, ite_eq_right (mt hne_eq.mpr h)]
        · intro v hv
          exact ite_eq_right (hneed_out u.1 v (Or.inr hv))
      · intro u hu
        exact Finset.sum_eq_zero fun v _ => ite_eq_right (hneed_out u v (Or.inl hu))
    have hcost : assignCost G A ≤ k := by
      rw [assignCost_eq_add, hsL, hsR, he, ← assignCost_eq_add]
      exact hcost'
    exact (isYesInstance_iff_exists_assign hbip k).mpr
      ⟨ι', inferInstance, inferInstance, A, hmode, hcost⟩
  · exact isYesInstance_induceBipartite_of_yes hbip (rule1Left G) (rule1Right G)

end ReductionRule1

/-! ### Reduction Rule 2 (`\label{red:2}`, `main.tex:533-536`) -/

section ReductionRule2

variable {V₁ V₂ : Type*}

/-- **Simultaneous safeness of Reduction rule 2 (`\label{red:2}`, `main.tex:533-536`)**: if subsets
`S₁ ⊆ V₁` and `S₂ ⊆ V₂` retain at least `k + 1` vertices from any critical independent set from
which a vertex is removed, then `induceBipartite G S₁ S₂` is an equivalent instance of BEVS or
BEOVS. -/
theorem rule2_truncate_safe [Finite V₁] [Finite V₂] {mode : SplitMode}
    {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G)
    (S₁ : Set V₁) (S₂ : Set V₂) (k : ℕ)
    (hL : ∀ u : V₁, u ∈ S₁ ∨
      k + 1 ≤ Nat.card {u' : S₁ // G.neighborSet (.inl u'.1) = G.neighborSet (.inl u)})
    (hR : ∀ v : V₂, v ∈ S₂ ∨
      k + 1 ≤ Nat.card {v' : S₂ // G.neighborSet (.inr v'.1) = G.neighborSet (.inr v)}) :
    IsYesInstance mode (induceBipartite G S₁ S₂) k ↔ IsYesInstance mode G k := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let _ : Fintype S₁ := Fintype.ofFinite S₁
  let _ : Fintype S₂ := Fintype.ofFinite S₂
  constructor
  · intro hyes'
    let G' := induceBipartite G S₁ S₂
    obtain ⟨ι, hfin, _, A', hmode', hcost'⟩ :=
      exists_assign_of_yes (induceBipartite_isBipartitePartition hbip S₁ S₂) hyes'
    have hcostG' : assignCost G' A' ≤ k := hcost'
    have hexL : ∀ u : V₁, u ∉ S₁ → ∃ r : S₁,
        G.neighborSet (.inl r.1) = G.neighborSet (.inl u) ∧ vertexCostLeft G' A' r = 0 := by
      intro u hu
      let T : Finset S₁ := Finset.univ.filter fun u' : S₁ =>
        G.neighborSet (.inl u'.1) = G.neighborSet (.inl u)
      have hcard : k + 1 ≤ T.card := by
        have h1 := (hL u).resolve_left hu
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
      by_contra hno
      push Not at hno
      have hsum_ge : T.card ≤ ∑ r ∈ T, vertexCostLeft G' A' r := by
        calc T.card = ∑ _ ∈ T, 1 := by simp
          _ ≤ ∑ r ∈ T, vertexCostLeft G' A' r :=
            Finset.sum_le_sum fun r hr => Nat.pos_of_ne_zero (hno r (Finset.mem_filter.mp hr).2)
      have hsum_le : ∑ r ∈ T, vertexCostLeft G' A' r ≤ assignCost G' A' := by
        rw [assignCost_eq_left_sum]
        exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans
          (Nat.le_add_left _ _)
      omega
    have hexR : ∀ v : V₂, v ∉ S₂ → ∃ r : S₂,
        G.neighborSet (.inr r.1) = G.neighborSet (.inr v) ∧ vertexCostRight G' A' r = 0 := by
      intro v hv
      let T : Finset S₂ := Finset.univ.filter fun v' : S₂ =>
        G.neighborSet (.inr v'.1) = G.neighborSet (.inr v)
      have hcard : k + 1 ≤ T.card := by
        have h1 := (hR v).resolve_left hv
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
      by_contra hno
      push Not at hno
      have hsum_ge : T.card ≤ ∑ r ∈ T, vertexCostRight G' A' r := by
        calc T.card = ∑ _ ∈ T, 1 := by simp
          _ ≤ ∑ r ∈ T, vertexCostRight G' A' r :=
            Finset.sum_le_sum fun r hr => Nat.pos_of_ne_zero (hno r (Finset.mem_filter.mp hr).2)
      have hsum_le : ∑ r ∈ T, vertexCostRight G' A' r ≤ assignCost G' A' := by
        rw [assignCost_eq_right_sum]
        exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans
          (Nat.le_add_left _ _)
      omega
    let repL : V₁ → S₁ := fun u =>
      if hu : u ∈ S₁ then ⟨u, hu⟩ else (hexL u hu).choose
    let repR : V₂ → S₂ := fun v =>
      if hv : v ∈ S₂ then ⟨v, hv⟩ else (hexR v hv).choose
    have hrepL_nb : ∀ u : V₁, G.neighborSet (.inl (repL u).1) = G.neighborSet (.inl u) :=
      fun u => by
        dsimp only [repL]
        split_ifs with hu
        · rfl
        · exact (hexL u hu).choose_spec.1
    have hrepR_nb : ∀ v : V₂, G.neighborSet (.inr (repR v).1) = G.neighborSet (.inr v) :=
      fun v => by
        dsimp only [repR]
        split_ifs with hv
        · rfl
        · exact (hexR v hv).choose_spec.1
    have hrepL_zero : ∀ u : V₁, u ∉ S₁ → vertexCostLeft G' A' (repL u) = 0 := fun u hu => by
      dsimp only [repL]
      rw [dite_eq_right hu]
      exact (hexL u hu).choose_spec.2
    have hrepR_zero : ∀ v : V₂, v ∉ S₂ → vertexCostRight G' A' (repR v) = 0 := fun v hv => by
      dsimp only [repR]
      rw [dite_eq_right hv]
      exact (hexR v hv).choose_spec.2
    let A : BicliqueAssign V₁ V₂ ι :=
      { leftSets := fun u => A'.leftSets (repL u)
        rightSets := fun v => A'.rightSets (repR v)
        left_nonempty := fun u => A'.left_nonempty (repL u)
        right_nonempty := fun v => A'.right_nonempty (repR v) }
    have hmode : A.RespectsMode mode := fun hm v => hmode' hm (repR v)
    have hneed_eq : ∀ (u : V₁) (v : V₂),
        needsEdgeEdit G A u v ↔ needsEdgeEdit G' A' (repL u) (repR v) := by
      intro u v
      have hadj1 : G.Adj (.inl u) (.inr v) ↔ G.Adj (.inl (repL u).1) (.inr v) := by
        have := Set.ext_iff.mp (hrepL_nb u) (.inr v)
        simpa only [SimpleGraph.mem_neighborSet] using this.symm
      have hadj2 : G.Adj (.inl (repL u).1) (.inr v) ↔
          G.Adj (.inl (repL u).1) (.inr (repR v).1) := by
        have h := Set.ext_iff.mp (hrepR_nb v) (.inl (repL u).1)
        exact ⟨fun hab => (h.mpr hab.symm).symm, fun hab => (h.mp hab.symm).symm⟩
      have hadj : G.Adj (.inl u) (.inr v) ↔ G'.Adj (.inl (repL u)) (.inr (repR v)) :=
        hadj1.trans hadj2
      rw [needsEdgeEdit_iff, needsEdgeEdit_iff]
      exact not_congr (iff_congr hadj Iff.rfl)
    have hneed_out : ∀ (u : V₁) (v : V₂), (u ∉ S₁ ∨ v ∉ S₂) → ¬needsEdgeEdit G A u v := by
      intro u v hout
      rw [hneed_eq]
      rcases hout with hu | hv
      · have hz := hrepL_zero u hu
        rw [vertexCostLeft_eq_add, Nat.add_eq_zero_iff] at hz
        have hterm := Finset.sum_eq_zero_iff.mp hz.2 (repR v) (Finset.mem_univ _)
        intro h; simp [h] at hterm
      · have hz := hrepR_zero v hv
        rw [vertexCostRight_eq_add, Nat.add_eq_zero_iff] at hz
        have hterm := Finset.sum_eq_zero_iff.mp hz.2 (repL u) (Finset.mem_univ _)
        intro h; simp [h] at hterm
    have hsL : splitCostLeft A = splitCostLeft A' := by
      rw [splitCostLeft_eq_sum, splitCostLeft_eq_sum]
      rw [sum_eq_sum_subtype_of_zero S₁]
      · refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [A, repL]
        rw [dite_eq_left u.2]
      · intro u hu
        have hz := hrepL_zero u hu
        rw [vertexCostLeft_eq_add, Nat.add_eq_zero_iff] at hz
        exact hz.1
    have hsR : splitCostRight A = splitCostRight A' := by
      rw [splitCostRight_eq_sum, splitCostRight_eq_sum]
      rw [sum_eq_sum_subtype_of_zero S₂]
      · refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [A, repR]
        rw [dite_eq_left v.2]
      · intro v hv
        have hz := hrepR_zero v hv
        rw [vertexCostRight_eq_add, Nat.add_eq_zero_iff] at hz
        exact hz.1
    have he : edgeCost G A = edgeCost G' A' := by
      rw [edgeCost_eq_sum, edgeCost_eq_sum]
      rw [sum_eq_sum_subtype_of_zero S₁]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [sum_eq_sum_subtype_of_zero S₂]
        · refine Finset.sum_congr rfl fun v _ => ?_
          have hne := hneed_eq u.1 v.1
          simp only [repL, repR, dite_eq_left u.2, dite_eq_left v.2] at hne
          by_cases h : needsEdgeEdit G A u.1 v.1
          · rw [ite_eq_left h, ite_eq_left (hne.mp h)]
          · rw [ite_eq_right h, ite_eq_right (mt hne.mpr h)]
        · intro v hv
          exact ite_eq_right (hneed_out u.1 v (Or.inr hv))
      · intro u hu
        exact Finset.sum_eq_zero fun v _ => ite_eq_right (hneed_out u v (Or.inl hu))
    have hcost : assignCost G A ≤ k := by
      rw [assignCost_eq_add, hsL, hsR, he, ← assignCost_eq_add]
      exact hcost'
    exact (isYesInstance_iff_exists_assign hbip k).mpr ⟨ι, hfin, inferInstance, A, hmode, hcost⟩
  · exact isYesInstance_induceBipartite_of_yes hbip S₁ S₂

/-- **Single-vertex safeness of Reduction rule 2 on `V₁` (`\label{red:2}`, `main.tex:533-536`)**:
if a left vertex `u₀` belongs to a critical independent set containing strictly more than `k + 1`
left vertices, removing `u₀` yields an equivalent instance. -/
theorem rule2_step_left_safe [Finite V₁] [Finite V₂] {mode : SplitMode}
    {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G) (u₀ : V₁) (k : ℕ)
    (hbig : k + 1 < Nat.card {u : V₁ // G.neighborSet (.inl u) = G.neighborSet (.inl u₀)}) :
    IsYesInstance mode (induceBipartite G {u | u ≠ u₀} Set.univ) k ↔ IsYesInstance mode G k := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  refine rule2_truncate_safe hbip {u | u ≠ u₀} Set.univ k (fun u => ?_) (fun _ => Or.inl trivial)
  by_cases hu : u = u₀
  · rw [hu]
    refine Or.inr ?_
    let S := (Finset.univ.filter fun u : V₁ => G.neighborSet (.inl u) = G.neighborSet (.inl u₀))
    have hbig' : k + 1 < S.card := by
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hbig
    have hu₀_mem : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hsub : k + 1 ≤ (S.erase u₀).card := by
      rw [Finset.card_erase_of_mem hu₀_mem]; omega
    have hcard_eq : Nat.card
        {u' : ({u : V₁ | u ≠ u₀} : Set V₁) //
          G.neighborSet (.inl u'.1) = G.neighborSet (.inl u₀)} =
        (S.erase u₀).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun u' =>
        (⟨u'.1.1, Finset.mem_erase.mpr ⟨u'.1.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u'.2⟩⟩⟩ : ↥(S.erase u₀))) ⟨?_, ?_⟩
      · intro a b hab
        exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(S.erase u₀) → V₁) hab))
      · rintro ⟨x, hx⟩
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
        exact ⟨⟨⟨x, hne⟩, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
    omega
  · exact Or.inl hu

/-- **Single-vertex safeness of Reduction rule 2 on `V₂` (`\label{red:2}`, `main.tex:533-536`)**:
if a right vertex `v₀` belongs to a critical independent set containing strictly more than `k + 1`
right vertices, removing `v₀` yields an equivalent instance. -/
theorem rule2_step_right_safe [Finite V₁] [Finite V₂] {mode : SplitMode}
    {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G) (v₀ : V₂) (k : ℕ)
    (hbig : k + 1 < Nat.card {v : V₂ // G.neighborSet (.inr v) = G.neighborSet (.inr v₀)}) :
    IsYesInstance mode (induceBipartite G Set.univ {v | v ≠ v₀}) k ↔ IsYesInstance mode G k := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  refine rule2_truncate_safe hbip Set.univ {v | v ≠ v₀} k (fun _ => Or.inl trivial) (fun v => ?_)
  by_cases hv : v = v₀
  · rw [hv]
    refine Or.inr ?_
    let S := (Finset.univ.filter fun v : V₂ => G.neighborSet (.inr v) = G.neighborSet (.inr v₀))
    have hbig' : k + 1 < S.card := by
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hbig
    have hv₀_mem : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hsub : k + 1 ≤ (S.erase v₀).card := by
      rw [Finset.card_erase_of_mem hv₀_mem]; omega
    have hcard_eq : Nat.card
        {v' : ({v : V₂ | v ≠ v₀} : Set V₂) //
          G.neighborSet (.inr v'.1) = G.neighborSet (.inr v₀)} =
        (S.erase v₀).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun v' =>
        (⟨v'.1.1, Finset.mem_erase.mpr ⟨v'.1.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v'.2⟩⟩⟩ : ↥(S.erase v₀))) ⟨?_, ?_⟩
      · intro a b hab
        exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(S.erase v₀) → V₂) hab))
      · rintro ⟨x, hx⟩
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
        exact ⟨⟨⟨x, hne⟩, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
    omega
  · exact Or.inl hv

/-- If `S₁ ⊆ V₁` and `S₂ ⊆ V₂` meet every critical independent set on their respective sides, then
open-neighborhood equality is preserved in `induceBipartite G S₁ S₂`. -/
theorem truncate_neighborSet_eq_iff {G : SimpleGraph (V₁ ⊕ V₂)}
    (S₁ : Set V₁) (S₂ : Set V₂)
    (hrepL : ∀ u : V₁, ∃ u' ∈ S₁, G.neighborSet (.inl u') = G.neighborSet (.inl u))
    (hrepR : ∀ v : V₂, ∃ v' ∈ S₂, G.neighborSet (.inr v') = G.neighborSet (.inr v))
    (x y : S₁ ⊕ S₂) :
    (induceBipartite G S₁ S₂).neighborSet x = (induceBipartite G S₁ S₂).neighborSet y ↔
      G.neighborSet (Sum.map Subtype.val Subtype.val x) =
        G.neighborSet (Sum.map Subtype.val Subtype.val y) := by
  constructor
  · intro h
    ext z
    simp only [SimpleGraph.mem_neighborSet]
    cases z with
    | inl u =>
      obtain ⟨u', hu', hNu⟩ := hrepL u
      have h1 : G.Adj (Sum.map Subtype.val Subtype.val x) (.inl u) ↔
          G.Adj (Sum.map Subtype.val Subtype.val x) (.inl u') := by
        have h' := Set.ext_iff.mp hNu (Sum.map Subtype.val Subtype.val x)
        exact ⟨fun hab => (h'.mpr hab.symm).symm, fun hab => (h'.mp hab.symm).symm⟩
      have h2 : G.Adj (Sum.map Subtype.val Subtype.val y) (.inl u) ↔
          G.Adj (Sum.map Subtype.val Subtype.val y) (.inl u') := by
        have h' := Set.ext_iff.mp hNu (Sum.map Subtype.val Subtype.val y)
        exact ⟨fun hab => (h'.mpr hab.symm).symm, fun hab => (h'.mp hab.symm).symm⟩
      have h3 : (induceBipartite G S₁ S₂).Adj x (.inl ⟨u', hu'⟩) ↔
          (induceBipartite G S₁ S₂).Adj y (.inl ⟨u', hu'⟩) := by
        have := Set.ext_iff.mp h (.inl ⟨u', hu'⟩)
        simpa only [SimpleGraph.mem_neighborSet] using this
      exact h1.trans (h3.trans h2.symm)
    | inr v =>
      obtain ⟨v', hv', hNv⟩ := hrepR v
      have h1 : G.Adj (Sum.map Subtype.val Subtype.val x) (.inr v) ↔
          G.Adj (Sum.map Subtype.val Subtype.val x) (.inr v') := by
        have h' := Set.ext_iff.mp hNv (Sum.map Subtype.val Subtype.val x)
        exact ⟨fun hab => (h'.mpr hab.symm).symm, fun hab => (h'.mp hab.symm).symm⟩
      have h2 : G.Adj (Sum.map Subtype.val Subtype.val y) (.inr v) ↔
          G.Adj (Sum.map Subtype.val Subtype.val y) (.inr v') := by
        have h' := Set.ext_iff.mp hNv (Sum.map Subtype.val Subtype.val y)
        exact ⟨fun hab => (h'.mpr hab.symm).symm, fun hab => (h'.mp hab.symm).symm⟩
      have h3 : (induceBipartite G S₁ S₂).Adj x (.inr ⟨v', hv'⟩) ↔
          (induceBipartite G S₁ S₂).Adj y (.inr ⟨v', hv'⟩) := by
        have := Set.ext_iff.mp h (.inr ⟨v', hv'⟩)
        simpa only [SimpleGraph.mem_neighborSet] using this
      exact h1.trans (h3.trans h2.symm)
  · intro h
    ext b
    simp only [SimpleGraph.mem_neighborSet, induceBipartite_adj]
    have := Set.ext_iff.mp h (Sum.map Subtype.val Subtype.val b)
    simpa only [SimpleGraph.mem_neighborSet] using this

end ReductionRule2

/-! ### Kernel Size Bounds (`6k` CISs, `6k(k+1)` Vertices) & `≤ 2k` Bicliques -/

section KernelBounds

variable {V₁ V₂ : Type*}

/-- Core structural counting lemma on a Rule-1-reduced bipartite graph: given any biclique
assignment `A` of cost `≤ k`, the active biclique indices touched by nonzero-cost vertices have
cardinality `≤ 2 * assignCost G A`, and every untouched vertex's unique biclique lies in this
active set (`main.tex:552-574, 634-637`). -/
private theorem active_bicliques_spec [Fintype V₁] [Fintype V₂]
    {ι : Type*} [DecidableEq ι] {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G)
    (hrr1 : ∀ c : CIS G, survivesRule1 G c) (A : BicliqueAssign V₁ V₂ ι) :
    let touchedL : Finset V₁ := Finset.univ.filter fun u => 0 < vertexCostLeft G A u
    let touchedR : Finset V₂ := Finset.univ.filter fun v => 0 < vertexCostRight G A v
    let activeIdx : Finset ι := (touchedL.biUnion A.leftSets) ∪ (touchedR.biUnion A.rightSets)
    activeIdx.card ≤ 2 * assignCost G A ∧
    touchedL.card + touchedR.card ≤ 2 * assignCost G A ∧
    (∀ u : V₁, A.leftSets u ⊆ activeIdx) ∧
    (∀ v : V₂, A.rightSets v ⊆ activeIdx) := by
  classical
  intro touchedL touchedR activeIdx
  have hsumL : (∑ u ∈ touchedL, (A.leftSets u).card) ≤
      2 * splitCostLeft A + edgeCost G A := by
    have hpt : ∀ u ∈ touchedL, (A.leftSets u).card ≤
        2 * ((A.leftSets u).card - 1) +
          ∑ v : V₂, if needsEdgeEdit G A u v then 1 else 0 := by
      intro u hu
      have hpos : 0 < vertexCostLeft G A u := (Finset.mem_filter.mp hu).2
      have hne : 1 ≤ (A.leftSets u).card := Finset.card_pos.mpr (A.left_nonempty u)
      rw [vertexCostLeft_eq_add] at hpos
      omega
    calc (∑ u ∈ touchedL, (A.leftSets u).card)
        ≤ ∑ u ∈ touchedL, (2 * ((A.leftSets u).card - 1) +
            ∑ v : V₂, if needsEdgeEdit G A u v then 1 else 0) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ u : V₁, (2 * ((A.leftSets u).card - 1) +
            ∑ v : V₂, if needsEdgeEdit G A u v then 1 else 0) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 2 * splitCostLeft A + edgeCost G A := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
  have hsumR : (∑ v ∈ touchedR, (A.rightSets v).card) ≤
      2 * splitCostRight A + edgeCost G A := by
    have hpt : ∀ v ∈ touchedR, (A.rightSets v).card ≤
        2 * ((A.rightSets v).card - 1) +
          ∑ u : V₁, if needsEdgeEdit G A u v then 1 else 0 := by
      intro v hv
      have hpos : 0 < vertexCostRight G A v := (Finset.mem_filter.mp hv).2
      have hne : 1 ≤ (A.rightSets v).card := Finset.card_pos.mpr (A.right_nonempty v)
      rw [vertexCostRight_eq_add] at hpos
      omega
    calc (∑ v ∈ touchedR, (A.rightSets v).card)
        ≤ ∑ v ∈ touchedR, (2 * ((A.rightSets v).card - 1) +
            ∑ u : V₁, if needsEdgeEdit G A u v then 1 else 0) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ v : V₂, (2 * ((A.rightSets v).card - 1) +
            ∑ u : V₁, if needsEdgeEdit G A u v then 1 else 0) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 2 * splitCostRight A + edgeCost G A := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          rfl
  have hactive_card : activeIdx.card ≤ 2 * assignCost G A := by
    calc activeIdx.card
        ≤ (touchedL.biUnion A.leftSets).card + (touchedR.biUnion A.rightSets).card :=
          Finset.card_union_le _ _
      _ ≤ (∑ u ∈ touchedL, (A.leftSets u).card) + (∑ v ∈ touchedR, (A.rightSets v).card) :=
          Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ ≤ (2 * splitCostLeft A + edgeCost G A) + (2 * splitCostRight A + edgeCost G A) :=
          Nat.add_le_add hsumL hsumR
      _ = 2 * assignCost G A := by rw [assignCost_eq_add]; omega
  have htouched_card : touchedL.card + touchedR.card ≤ 2 * assignCost G A := by
    have hL1 : touchedL.card ≤ ∑ u ∈ touchedL, (A.leftSets u).card := by
      calc touchedL.card = ∑ _ ∈ touchedL, 1 := by simp
        _ ≤ ∑ u ∈ touchedL, (A.leftSets u).card :=
          Finset.sum_le_sum fun u _ => Finset.card_pos.mpr (A.left_nonempty u)
    have hR1 : touchedR.card ≤ ∑ v ∈ touchedR, (A.rightSets v).card := by
      calc touchedR.card = ∑ _ ∈ touchedR, 1 := by simp
        _ ≤ ∑ v ∈ touchedR, (A.rightSets v).card :=
          Finset.sum_le_sum fun v _ => Finset.card_pos.mpr (A.right_nonempty v)
    rw [assignCost_eq_add]
    omega
  have huntL : ∀ u : V₁, u ∉ touchedL →
      ∃ j, A.leftSets u = {j} ∧ ∀ v : V₂, G.Adj (.inl u) (.inr v) ↔ j ∈ A.rightSets v := by
    intro u hu
    have hz : vertexCostLeft G A u = 0 := by
      by_contra hne
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
    rw [vertexCostLeft_eq_add, Nat.add_eq_zero_iff] at hz
    have hcard1 : (A.leftSets u).card = 1 := by
      have := Finset.card_pos.mpr (A.left_nonempty u); omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨j, hj, fun v => ?_⟩
    have h0 := Finset.sum_eq_zero_iff.mp hz.2 v (Finset.mem_univ _)
    have hne : ¬needsEdgeEdit G A u v := by intro h; simp [h] at h0
    have hiff : G.Adj (.inl u) (.inr v) ↔ (A.leftSets u ∩ A.rightSets v).Nonempty :=
      not_not.mp hne
    rw [hiff, hj]
    simp [Finset.Nonempty]
  have huntR : ∀ v : V₂, v ∉ touchedR →
      ∃ j, A.rightSets v = {j} ∧ ∀ u : V₁, G.Adj (.inl u) (.inr v) ↔ j ∈ A.leftSets u := by
    intro v hv
    have hz : vertexCostRight G A v = 0 := by
      by_contra hne
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
    rw [vertexCostRight_eq_add, Nat.add_eq_zero_iff] at hz
    have hcard1 : (A.rightSets v).card = 1 := by
      have := Finset.card_pos.mpr (A.right_nonempty v); omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨j, hj, fun u => ?_⟩
    have h0 := Finset.sum_eq_zero_iff.mp hz.2 u (Finset.mem_univ _)
    have hne : ¬needsEdgeEdit G A u v := by intro h; simp [h] at h0
    have hiff : G.Adj (.inl u) (.inr v) ↔ (A.leftSets u ∩ A.rightSets v).Nonempty :=
      not_not.mp hne
    rw [hiff, hj]
    simp [Finset.Nonempty]
  have hsubL : ∀ u : V₁, A.leftSets u ⊆ activeIdx := by
    intro u j hj
    by_cases hu : u ∈ touchedL
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, hu, hj⟩)
    · by_contra hna
      obtain ⟨j₀, hj₀, hGu⟩ := huntL u hu
      have hj_eq : j = j₀ := by rw [hj₀, Finset.mem_singleton] at hj; exact hj
      subst hj_eq
      have hnot_iso : ¬isIsolatedCIS G (toCIS G (.inl u)) := (hrr1 (toCIS G (.inl u))).1
      have hex_v : ∃ v₀ : V₂, G.Adj (.inl u) (.inr v₀) := by
        by_contra hno
        push Not at hno
        apply hnot_iso
        intro c' hc'
        obtain ⟨w, rfl⟩ := Quotient.exists_rep c'
        cases w with
        | inl u' => exact not_adj_inl hbip u u' hc'
        | inr v' => exact hno v' hc'
      obtain ⟨v₀, hv₀⟩ := hex_v
      have hj_v₀ : j ∈ A.rightSets v₀ := (hGu v₀).mp hv₀
      have hR_unt : ∀ v : V₂, j ∈ A.rightSets v → v ∉ touchedR := fun v hjv htr =>
        hna (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, htr, hjv⟩))
      have hL_unt : ∀ u' : V₁, j ∈ A.leftSets u' → u' ∉ touchedL := fun u' hju' htl =>
        hna (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u', htl, hju'⟩))
      have hedge : isIsolatedEdgeCIS G (toCIS G (.inl u)) := by
        refine ⟨toCIS G (.inr v₀), hv₀, ?_, ?_⟩
        · intro d hd
          obtain ⟨w, rfl⟩ := Quotient.exists_rep d
          cases w with
          | inl u' => exact absurd hd (not_adj_inl hbip u u')
          | inr v =>
            have hjv : j ∈ A.rightSets v := (hGu v).mp hd
            obtain ⟨jv, hjv_eq, hGv⟩ := huntR v (hR_unt v hjv)
            obtain ⟨jv₀, hjv₀_eq, hGv₀⟩ := huntR v₀ (hR_unt v₀ hj_v₀)
            have hj1 : j = jv := by rw [hjv_eq, Finset.mem_singleton] at hjv; exact hjv
            have hj2 : j = jv₀ := by rw [hjv₀_eq, Finset.mem_singleton] at hj_v₀; exact hj_v₀
            change toCIS G (.inr v) = toCIS G (.inr v₀)
            rw [toCIS_eq_iff]
            ext z
            simp only [SimpleGraph.mem_neighborSet]
            cases z with
            | inl u' =>
              rw [G.adj_comm, G.adj_comm (v := .inl u'), hGv u', hGv₀ u', ← hj1, ← hj2]
            | inr v' =>
              exact iff_of_false (not_adj_inr hbip v v') (not_adj_inr hbip v₀ v')
        · intro d hd
          obtain ⟨w, rfl⟩ := Quotient.exists_rep d
          cases w with
          | inr v' => exact absurd hd (not_adj_inr hbip v₀ v')
          | inl u' =>
            obtain ⟨jv₀, hjv₀_eq, hGv₀⟩ := huntR v₀ (hR_unt v₀ hj_v₀)
            have hj2 : j = jv₀ := by rw [hjv₀_eq, Finset.mem_singleton] at hj_v₀; exact hj_v₀
            have hju' : j ∈ A.leftSets u' := by rw [hj2]; exact (hGv₀ u').mp hd.symm
            obtain ⟨ju', hju'_eq, hGu'⟩ := huntL u' (hL_unt u' hju')
            have hj3 : j = ju' := by rw [hju'_eq, Finset.mem_singleton] at hju'; exact hju'
            change toCIS G (.inl u') = toCIS G (.inl u)
            rw [toCIS_eq_iff]
            ext z
            simp only [SimpleGraph.mem_neighborSet]
            cases z with
            | inl u'' =>
              exact iff_of_false (not_adj_inl hbip u' u'') (not_adj_inl hbip u u'')
            | inr v =>
              rw [hGu' v, hGu v, ← hj3]
      exact (hrr1 (toCIS G (.inl u))).2 hedge
  have hsubR : ∀ v : V₂, A.rightSets v ⊆ activeIdx := by
    intro v j hj
    by_cases hv : v ∈ touchedR
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, hj⟩)
    · by_contra hna
      obtain ⟨j₀, hj₀, hGv⟩ := huntR v hv
      have hj_eq : j = j₀ := by rw [hj₀, Finset.mem_singleton] at hj; exact hj
      subst hj_eq
      have hnot_iso : ¬isIsolatedCIS G (toCIS G (.inr v)) := (hrr1 (toCIS G (.inr v))).1
      have hex_u : ∃ u₀ : V₁, G.Adj (.inl u₀) (.inr v) := by
        by_contra hno
        push Not at hno
        apply hnot_iso
        intro c' hc'
        obtain ⟨w, rfl⟩ := Quotient.exists_rep c'
        cases w with
        | inr v' => exact not_adj_inr hbip v v' hc'
        | inl u' => exact hno u' hc'.symm
      obtain ⟨u₀, hu₀⟩ := hex_u
      have hj_u₀ : j ∈ A.leftSets u₀ := (hGv u₀).mp hu₀
      have hR_unt : ∀ v' : V₂, j ∈ A.rightSets v' → v' ∉ touchedR := fun v' hjv' htr =>
        hna (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v', htr, hjv'⟩))
      have hL_unt : ∀ u : V₁, j ∈ A.leftSets u → u ∉ touchedL := fun u hju htl =>
        hna (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, htl, hju⟩))
      have hedge : isIsolatedEdgeCIS G (toCIS G (.inr v)) := by
        refine ⟨toCIS G (.inl u₀), hu₀.symm, ?_, ?_⟩
        · intro d hd
          obtain ⟨w, rfl⟩ := Quotient.exists_rep d
          cases w with
          | inr v' => exact absurd hd (not_adj_inr hbip v v')
          | inl u =>
            have hju : j ∈ A.leftSets u := (hGv u).mp hd.symm
            obtain ⟨ju, hju_eq, hGu⟩ := huntL u (hL_unt u hju)
            obtain ⟨ju₀, hju₀_eq, hGu₀⟩ := huntL u₀ (hL_unt u₀ hj_u₀)
            have hj1 : j = ju := by rw [hju_eq, Finset.mem_singleton] at hju; exact hju
            have hj2 : j = ju₀ := by rw [hju₀_eq, Finset.mem_singleton] at hj_u₀; exact hj_u₀
            change toCIS G (.inl u) = toCIS G (.inl u₀)
            rw [toCIS_eq_iff]
            ext z
            simp only [SimpleGraph.mem_neighborSet]
            cases z with
            | inr v' =>
              rw [hGu v', hGu₀ v', ← hj1, ← hj2]
            | inl u' =>
              exact iff_of_false (not_adj_inl hbip u u') (not_adj_inl hbip u₀ u')
        · intro d hd
          obtain ⟨w, rfl⟩ := Quotient.exists_rep d
          cases w with
          | inl u' => exact absurd hd (not_adj_inl hbip u₀ u')
          | inr v' =>
            obtain ⟨ju₀, hju₀_eq, hGu₀⟩ := huntL u₀ (hL_unt u₀ hj_u₀)
            have hj2 : j = ju₀ := by rw [hju₀_eq, Finset.mem_singleton] at hj_u₀; exact hj_u₀
            have hjv' : j ∈ A.rightSets v' := by rw [hj2]; exact (hGu₀ v').mp hd
            obtain ⟨jv', hjv'_eq, hGv'⟩ := huntR v' (hR_unt v' hjv')
            have hj3 : j = jv' := by rw [hjv'_eq, Finset.mem_singleton] at hjv'; exact hjv'
            change toCIS G (.inr v') = toCIS G (.inr v)
            rw [toCIS_eq_iff]
            ext z
            simp only [SimpleGraph.mem_neighborSet]
            cases z with
            | inr v'' =>
              exact iff_of_false (not_adj_inr hbip v' v'') (not_adj_inr hbip v v'')
            | inl u =>
              rw [G.adj_comm, G.adj_comm (v := .inl u), hGv' u, hGv u, ← hj3]
      exact (hrr1 (toCIS G (.inr v))).2 hedge
  exact ⟨hactive_card, htouched_card, hsubL, hsubR⟩

/-- **At most `2k` bicliques (`main.tex:634-637`)**: in a finite Rule-1-reduced yes-instance
`(G, k)` of BEVS or BEOVS, there exists a CIS-uniform biclique assignment indexed by `Fin (2 * k)`
respecting `mode` with cost at most `k`. -/
theorem exists_cisUniform_assign_fin_two_mul [Fintype V₁] [Fintype V₂]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G)
    (hrr1 : ∀ c : CIS G, survivesRule1 G c) {k : ℕ} (hyes : IsYesInstance mode G k) :
    ∃ A : BicliqueAssign V₁ V₂ (Fin (2 * k)),
      A.IsCISUniform G ∧ A.RespectsMode mode ∧ assignCost G A ≤ k := by
  classical
  obtain ⟨ι, _, _, A₀, hmode₀, hcost₀⟩ := exists_assign_of_yes hbip hyes
  obtain ⟨A, hcis, hmode, hcostA⟩ := exists_cisUniform_assign_le G A₀ hmode₀
  have hcost : assignCost G A ≤ k := hcostA.trans hcost₀
  obtain ⟨hactive_card, _, hsubL, hsubR⟩ := active_bicliques_spec hbip hrr1 A
  let activeIdx : Finset ι :=
    ((Finset.univ.filter fun u : V₁ => 0 < vertexCostLeft G A u).biUnion A.leftSets) ∪
    ((Finset.univ.filter fun v : V₂ => 0 < vertexCostRight G A v).biUnion A.rightSets)
  have hcard_le : activeIdx.card ≤ 2 * k := hactive_card.trans (Nat.mul_le_mul_left 2 hcost)
  let e : activeIdx ≃ Fin activeIdx.card := activeIdx.equivFin
  let emb : activeIdx → Fin (2 * k) := fun x => Fin.castLE hcard_le (e x)
  have hemb_inj : Function.Injective emb :=
    (Fin.castLE_injective hcard_le).comp e.injective
  let mapSet : (S : Finset ι) → S ⊆ activeIdx → Finset (Fin (2 * k)) := fun S hS =>
    S.attach.image fun x => emb ⟨x.1, hS x.2⟩
  have hmap_card : ∀ (S : Finset ι) (hS : S ⊆ activeIdx), (mapSet S hS).card = S.card := by
    intro S hS
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      exact Subtype.ext (congrArg (Subtype.val : activeIdx → ι) (hemb_inj hxy))
  have hmap_inter : ∀ (S₁ S₂ : Finset ι) (h₁ : S₁ ⊆ activeIdx) (h₂ : S₂ ⊆ activeIdx),
      (mapSet S₁ h₁ ∩ mapSet S₂ h₂).Nonempty ↔ (S₁ ∩ S₂).Nonempty := by
    intro S₁ S₂ h₁ h₂
    constructor
    · rintro ⟨j, hj⟩
      rw [Finset.mem_inter] at hj
      rcases Finset.mem_image.mp hj.1 with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hj.2 with ⟨x₂, _, heq⟩
      have hx : x₁.1 = x₂.1 := congrArg (Subtype.val : activeIdx → ι) (hemb_inj heq.symm)
      exact ⟨x₁.1, Finset.mem_inter.mpr ⟨x₁.2, hx ▸ x₂.2⟩⟩
    · rintro ⟨j, hj⟩
      rw [Finset.mem_inter] at hj
      refine ⟨emb ⟨j, h₁ hj.1⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨⟨j, hj.1⟩, Finset.mem_attach _ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨j, hj.2⟩, Finset.mem_attach _ _, rfl⟩
  let A' : BicliqueAssign V₁ V₂ (Fin (2 * k)) :=
    { leftSets := fun u => mapSet (A.leftSets u) (hsubL u)
      rightSets := fun v => mapSet (A.rightSets v) (hsubR v)
      left_nonempty := fun u => by
        rw [← Finset.card_pos, hmap_card]
        exact Finset.card_pos.mpr (A.left_nonempty u)
      right_nonempty := fun v => by
        rw [← Finset.card_pos, hmap_card]
        exact Finset.card_pos.mpr (A.right_nonempty v) }
  have hcis' : A'.IsCISUniform G := by
    refine ⟨fun u₁ u₂ hN => ?_, fun v₁ v₂ hN => ?_⟩
    · have hS := hcis.1 u₁ u₂ hN
      ext j
      simp only [A', mapSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, hS ▸ ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, hS.symm ▸ ha, rfl⟩
    · have hS := hcis.2 v₁ v₂ hN
      ext j
      simp only [A', mapSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, hS ▸ ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, hS.symm ▸ ha, rfl⟩
  have hmode' : A'.RespectsMode mode := fun hm v => by
    dsimp only [A']
    rw [hmap_card]
    exact hmode hm v
  have hcost' : assignCost G A' = assignCost G A := by
    have hsL : splitCostLeft A' = splitCostLeft A := by
      rw [splitCostLeft_eq_sum, splitCostLeft_eq_sum]
      simp only [A', hmap_card]
    have hsR : splitCostRight A' = splitCostRight A := by
      rw [splitCostRight_eq_sum, splitCostRight_eq_sum]
      simp only [A', hmap_card]
    have he : edgeCost G A' = edgeCost G A := by
      rw [edgeCost_eq_sum, edgeCost_eq_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hne : needsEdgeEdit G A' u v ↔ needsEdgeEdit G A u v := by
        simp only [needsEdgeEdit_iff, A', hmap_inter]
      by_cases h : needsEdgeEdit G A' u v
      · rw [ite_eq_left h, ite_eq_left (hne.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hne.mpr h)]
    rw [assignCost_eq_add, assignCost_eq_add, hsL, hsR, he]
  exact ⟨A', hcis', hmode', hcost'.le.trans hcost⟩

/-- **CIS count bound (`main.tex:552-574`)**: if Reduction rule 1 does not apply to a finite
yes-instance `(G, k)` of BEVS or BEOVS, then `G` has at most `6 * k` critical independent sets. -/
theorem card_cis_le_six_mul [Finite V₁] [Finite V₂]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G)
    (hrr1 : ∀ c : CIS G, survivesRule1 G c) {k : ℕ} (hyes : IsYesInstance mode G k) :
    Nat.card (CIS G) ≤ 6 * k := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let _ : Fintype (CIS G) := Fintype.ofFinite (CIS G)
  rw [Nat.card_eq_fintype_card]
  obtain ⟨ι, _, _, A₀, hmode₀, hcost₀⟩ := exists_assign_of_yes hbip hyes
  obtain ⟨A, _, _, hcostA⟩ := exists_cisUniform_assign_le G A₀ hmode₀
  have hcost : assignCost G A ≤ k := hcostA.trans hcost₀
  obtain ⟨hactive_card, htouched_card, hsubL, hsubR⟩ := active_bicliques_spec hbip hrr1 A
  let touchedL : Finset V₁ := Finset.univ.filter fun u => 0 < vertexCostLeft G A u
  let touchedR : Finset V₂ := Finset.univ.filter fun v => 0 < vertexCostRight G A v
  let activeIdx : Finset ι := (touchedL.biUnion A.leftSets) ∪ (touchedR.biUnion A.rightSets)
  let touchedCIS : Finset (CIS G) :=
    (touchedL.image fun u => toCIS G (.inl u)) ∪ (touchedR.image fun v => toCIS G (.inr v))
  let untLeftCIS : Finset (CIS G) :=
    Finset.univ.filter fun c => c ∉ touchedCIS ∧ ∀ w ∈ c.carrier, w.isLeft = true
  let untRightCIS : Finset (CIS G) :=
    Finset.univ.filter fun c => c ∉ touchedCIS ∧ ∀ w ∈ c.carrier, w.isLeft = false
  have hcover : (Finset.univ : Finset (CIS G)) ⊆ touchedCIS ∪ untLeftCIS ∪ untRightCIS := by
    intro c _
    by_cases ht : c ∈ touchedCIS
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ht)
    · have hnoniso : ∃ c', (cisQuotient G).Adj c c' := by
        by_contra hno
        push Not at hno
        exact (hrr1 c).1 hno
      rcases c.side_const_of_nonisolated hbip hnoniso with hL | hR
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hL⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hR⟩)
  have h1 : touchedCIS.card ≤ 2 * k := by
    calc touchedCIS.card
        ≤ (touchedL.image fun u => toCIS G (.inl u)).card +
            (touchedR.image fun v => toCIS G (.inr v)).card := Finset.card_union_le _ _
      _ ≤ touchedL.card + touchedR.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 * assignCost G A := htouched_card
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 hcost
  have h2 : untLeftCIS.card ≤ 2 * k := by
    have hmap : ∀ c ∈ untLeftCIS, ∃ j ∈ activeIdx, ∃ u : V₁, .inl u ∈ c.carrier ∧
        ∀ v : V₂, G.Adj (.inl u) (.inr v) ↔ j ∈ A.rightSets v := by
      intro c hc
      obtain ⟨_, hnt, hL⟩ := Finset.mem_filter.mp hc
      obtain ⟨w₀, hw₀⟩ := c.carrier_nonempty
      cases hw : w₀ with
      | inr v => have := hL w₀ hw₀; simp [hw] at this
      | inl u₀ =>
        have hu₀_nt : u₀ ∉ touchedL := fun h =>
          hnt (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u₀, h, hw ▸ hw₀⟩))
        have hz : vertexCostLeft G A u₀ = 0 := by
          by_contra hne
          exact hu₀_nt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
        rw [vertexCostLeft_eq_add, Nat.add_eq_zero_iff] at hz
        have hcard1 : (A.leftSets u₀).card = 1 := by
          have := Finset.card_pos.mpr (A.left_nonempty u₀); omega
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
        have hj_act : j ∈ activeIdx := hsubL u₀ (hj ▸ Finset.mem_singleton_self j)
        refine ⟨j, hj_act, u₀, hw ▸ hw₀, fun v => ?_⟩
        have h0 := Finset.sum_eq_zero_iff.mp hz.2 v (Finset.mem_univ _)
        have hne : ¬needsEdgeEdit G A u₀ v := by intro h; simp [h] at h0
        have hiff : G.Adj (.inl u₀) (.inr v) ↔ (A.leftSets u₀ ∩ A.rightSets v).Nonempty :=
          not_not.mp hne
        rw [hiff, hj]
        simp [Finset.Nonempty]
    let f : CIS G → Option ι := fun c =>
      if hc : c ∈ untLeftCIS then some (hmap c hc).choose else none
    have hinj : Set.InjOn f untLeftCIS := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hc₁' : c₁ ∈ untLeftCIS := Finset.mem_coe.mp hc₁
      have hc₂' : c₂ ∈ untLeftCIS := Finset.mem_coe.mp hc₂
      have hj_eq : (hmap c₁ hc₁').choose = (hmap c₂ hc₂').choose := by
        dsimp only [f] at heq
        rw [dite_eq_left hc₁', dite_eq_left hc₂'] at heq
        exact Option.some.inj heq
      obtain ⟨_, u₁, hu₁, hGu₁⟩ := (hmap c₁ hc₁').choose_spec
      obtain ⟨_, u₂, hu₂, hGu₂⟩ := (hmap c₂ hc₂').choose_spec
      have hN : G.neighborSet (.inl u₁) = G.neighborSet (.inl u₂) := by
        ext z
        simp only [SimpleGraph.mem_neighborSet]
        cases z with
        | inl u' => exact iff_of_false (not_adj_inl hbip u₁ u') (not_adj_inl hbip u₂ u')
        | inr v => rw [hGu₁ v, hGu₂ v, hj_eq]
      have hcis_eq : toCIS G (.inl u₁) = toCIS G (.inl u₂) := (toCIS_eq_iff G _ _).mpr hN
      exact hu₁.symm.trans (hcis_eq.trans hu₂)
    have himg : untLeftCIS.image f ⊆ activeIdx.image some := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
      dsimp only [f]
      rw [dite_eq_left hc]
      exact Finset.mem_image_of_mem some (hmap c hc).choose_spec.1
    calc untLeftCIS.card = (untLeftCIS.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (activeIdx.image some).card := Finset.card_le_card himg
      _ ≤ activeIdx.card := Finset.card_image_le
      _ ≤ 2 * assignCost G A := hactive_card
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 hcost
  have h3 : untRightCIS.card ≤ 2 * k := by
    have hmap : ∀ c ∈ untRightCIS, ∃ j ∈ activeIdx, ∃ v : V₂, .inr v ∈ c.carrier ∧
        ∀ u : V₁, G.Adj (.inl u) (.inr v) ↔ j ∈ A.leftSets u := by
      intro c hc
      obtain ⟨_, hnt, hR⟩ := Finset.mem_filter.mp hc
      obtain ⟨w₀, hw₀⟩ := c.carrier_nonempty
      cases hw : w₀ with
      | inl u => have := hR w₀ hw₀; simp [hw] at this
      | inr v₀ =>
        have hv₀_nt : v₀ ∉ touchedR := fun h =>
          hnt (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v₀, h, hw ▸ hw₀⟩))
        have hz : vertexCostRight G A v₀ = 0 := by
          by_contra hne
          exact hv₀_nt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
        rw [vertexCostRight_eq_add, Nat.add_eq_zero_iff] at hz
        have hcard1 : (A.rightSets v₀).card = 1 := by
          have := Finset.card_pos.mpr (A.right_nonempty v₀); omega
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
        have hj_act : j ∈ activeIdx := hsubR v₀ (hj ▸ Finset.mem_singleton_self j)
        refine ⟨j, hj_act, v₀, hw ▸ hw₀, fun u => ?_⟩
        have h0 := Finset.sum_eq_zero_iff.mp hz.2 u (Finset.mem_univ _)
        have hne : ¬needsEdgeEdit G A u v₀ := by intro h; simp [h] at h0
        have hiff : G.Adj (.inl u) (.inr v₀) ↔ (A.leftSets u ∩ A.rightSets v₀).Nonempty :=
          not_not.mp hne
        rw [hiff, hj]
        simp [Finset.Nonempty]
    let f : CIS G → Option ι := fun c =>
      if hc : c ∈ untRightCIS then some (hmap c hc).choose else none
    have hinj : Set.InjOn f untRightCIS := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hc₁' : c₁ ∈ untRightCIS := Finset.mem_coe.mp hc₁
      have hc₂' : c₂ ∈ untRightCIS := Finset.mem_coe.mp hc₂
      have hj_eq : (hmap c₁ hc₁').choose = (hmap c₂ hc₂').choose := by
        dsimp only [f] at heq
        rw [dite_eq_left hc₁', dite_eq_left hc₂'] at heq
        exact Option.some.inj heq
      obtain ⟨_, v₁, hv₁, hGv₁⟩ := (hmap c₁ hc₁').choose_spec
      obtain ⟨_, v₂, hv₂, hGv₂⟩ := (hmap c₂ hc₂').choose_spec
      have hN : G.neighborSet (.inr v₁) = G.neighborSet (.inr v₂) := by
        ext z
        simp only [SimpleGraph.mem_neighborSet]
        cases z with
        | inr v' => exact iff_of_false (not_adj_inr hbip v₁ v') (not_adj_inr hbip v₂ v')
        | inl u => rw [G.adj_comm, G.adj_comm (v := .inl u), hGv₁ u, hGv₂ u, hj_eq]
      have hcis_eq : toCIS G (.inr v₁) = toCIS G (.inr v₂) := (toCIS_eq_iff G _ _).mpr hN
      exact hv₁.symm.trans (hcis_eq.trans hv₂)
    have himg : untRightCIS.image f ⊆ activeIdx.image some := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
      dsimp only [f]
      rw [dite_eq_left hc]
      exact Finset.mem_image_of_mem some (hmap c hc).choose_spec.1
    calc untRightCIS.card = (untRightCIS.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (activeIdx.image some).card := Finset.card_le_card himg
      _ ≤ activeIdx.card := Finset.card_image_le
      _ ≤ 2 * assignCost G A := hactive_card
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 hcost
  calc Fintype.card (CIS G)
      = (Finset.univ : Finset (CIS G)).card := rfl
    _ ≤ (touchedCIS ∪ untLeftCIS ∪ untRightCIS).card := Finset.card_le_card hcover
    _ ≤ (touchedCIS ∪ untLeftCIS).card + untRightCIS.card := Finset.card_union_le _ _
    _ ≤ touchedCIS.card + untLeftCIS.card + untRightCIS.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 * k + 2 * k + 2 * k := by omega
    _ = 6 * k := by omega

/-- **Vertex count bound (`main.tex:570-574`)**: if neither Reduction rule 1 nor Reduction rule 2
applies to a finite yes-instance `(G, k)` of BEVS or BEOVS, then `G` has at most `6 * k * (k + 1)`
vertices. -/
theorem card_verts_le_six_mul [Finite V₁] [Finite V₂]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G) {k : ℕ}
    (hrr1 : ∀ c : CIS G, survivesRule1 G c)
    (hrr2 : ∀ c : CIS G, Nat.card c.carrier ≤ k + 1)
    (hyes : IsYesInstance mode G k) :
    Nat.card (V₁ ⊕ V₂) ≤ 6 * k * (k + 1) := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let _ : Fintype (CIS G) := Fintype.ofFinite (CIS G)
  have hcis : Fintype.card (CIS G) ≤ 6 * k := by
    have := card_cis_le_six_mul hbip hrr1 hyes
    rwa [Nat.card_eq_fintype_card] at this
  rw [Nat.card_eq_fintype_card]
  have hpart : Fintype.card (V₁ ⊕ V₂) =
      ∑ c : CIS G, (Finset.univ.filter fun w : V₁ ⊕ V₂ => toCIS G w = c).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun w _ => Finset.mem_univ (toCIS G w)
  rw [hpart]
  have hterm : ∀ c : CIS G,
      (Finset.univ.filter fun w : V₁ ⊕ V₂ => toCIS G w = c).card ≤ k + 1 := by
    intro c
    have hc := hrr2 c
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    have heq : (Finset.univ.filter fun w : V₁ ⊕ V₂ => toCIS G w = c) =
        Finset.univ.filter (fun x : V₁ ⊕ V₂ => x ∈ c.carrier) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
    rwa [heq]
  calc (∑ c : CIS G, (Finset.univ.filter fun w : V₁ ⊕ V₂ => toCIS G w = c).card)
      ≤ ∑ _ : CIS G, (k + 1) := Finset.sum_le_sum fun c _ => hterm c
    _ = Fintype.card (CIS G) * (k + 1) := by simp
    _ ≤ 6 * k * (k + 1) := Nat.mul_le_mul_right (k + 1) hcis

end KernelBounds

end Papers.arxiv_2505_05213
