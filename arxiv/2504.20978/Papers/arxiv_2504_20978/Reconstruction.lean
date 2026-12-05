module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20978.ReconstructionAnalysis

/-!
# Surplus Coloring Reconstruction and Link Equivalence

This module proves the link-vertex equivalence (`lem:link-equivalence`:
`isAbstractLinkVertex_iff_isLinkColoring`, `abstractLinkVertexEquivLinkColoring`) and surplus
reconstruction (`thm:reconstruction`: `alg1SucceedsAt_recoloringGraph_of_isLinkColoring`,
`alg1SucceedsAt_recoloringGraph_imp`, `reconstruction_unique`) from Shamil Asgarli, Sara Krehbiel,
and Howard W. Levinson, "Coloring graphs as complete graph invariants" (`arXiv:2504.20978`),
establishing that Algorithm 1 faithfully reconstructs any finite graph `G` and palette size
`k > χ(G)` from `G.recoloringGraph (Fin k)` and identifies its abstract link vertices with link
`k`-colorings.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

/-! ### Part 3: Surplus Coloring Case, Link Equivalence, and Reconstruction -/

section SurplusReconstruction

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

theorem exists_isLinkColoring (hk : G.chromaticNumber < (k : ℕ∞)) :
    ∃ α : G.Coloring (Fin k), IsLinkColoring α := by
  classical
  have hcomp_lt : ∀ c : G.ConnectedComponent, c.toSimpleGraph.chromaticNumber < (k : ℕ∞) := by
    intro c
    exact (chromaticNumber_mono_of_hom c.toSimpleGraph_hom).trans_lt hk
  have hcol : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.Colorable (ENat.toNat c.toSimpleGraph.chromaticNumber) :=
    fun c ↦ colorable_of_chromaticNumber_ne_top (hcomp_lt c).ne_top
  have htoNat_lt : ∀ c : G.ConnectedComponent,
      ENat.toNat c.toSimpleGraph.chromaticNumber < k := by
    intro c
    have hne := (hcomp_lt c).ne_top
    have hcoe : (ENat.toNat c.toSimpleGraph.chromaticNumber : ℕ∞) =
        c.toSimpleGraph.chromaticNumber := ENat.natCast_toNat hne
    exact Nat.cast_lt.mp (hcoe.symm ▸ hcomp_lt c)
  let colComp : ∀ c : G.ConnectedComponent, c.toSimpleGraph.Coloring (Fin k) :=
    fun c ↦ c.toSimpleGraph.recolorOfEmbedding (Fin.castLEEmb (htoNat_lt c).le) (hcol c).some
  let α : G.Coloring (Fin k) :=
    G.homOfConnectedComponents colComp
  refine ⟨α, ?_⟩
  rw [isLinkColoring_iff]
  intro c
  refine le_antisymm ?_ (chromaticNumber_component_le_card_compColorImage α c)
  have hsub : compColorImage α c ⊆
      Finset.univ.image (Fin.castLE (htoNat_lt c).le) := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_compColorImage.mp ha
    have hv' : G.connectedComponentMk v = c := hv
    have heq : α v = colComp c ⟨v, hv⟩ := by
      change (colComp (G.connectedComponentMk v)) ⟨v, rfl⟩ = colComp c ⟨v, hv⟩
      cases hv'
      rfl
    rw [heq]
    exact Finset.mem_image.mpr ⟨((hcol c).some ⟨v, hv⟩), Finset.mem_univ _, rfl⟩
  have hcard : (compColorImage α c).card ≤ ENat.toNat c.toSimpleGraph.chromaticNumber := by
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_image_le).trans ?_
    simp
  have hne := (hcomp_lt c).ne_top
  rw [← ENat.natCast_toNat hne]
  exact Nat.cast_le.mpr hcard

theorem compl_compColorImage_subset_freeColors (α : G.Coloring (Fin k))
    (c : G.ConnectedComponent) {v : V} (hv : v ∈ c) :
    (compColorImage α c)ᶜ ⊆ freeColors G k α v := by
  intro a ha
  rw [Finset.mem_compl, mem_compColorImage] at ha
  refine mem_freeColors.mpr ⟨fun heq ↦ ha ⟨v, hv, heq.symm⟩, fun u hu heq ↦ ha ⟨u, ?_, heq⟩⟩
  exact (ConnectedComponent.mem_supp_congr_adj c hu).mpr hv

theorem card_compColorImage_lt_of_isLinkColoring {α : G.Coloring (Fin k)}
    (hα : IsLinkColoring α) (hk : G.chromaticNumber < (k : ℕ∞)) (c : G.ConnectedComponent) :
    (compColorImage α c).card < k := by
  have hlt : c.toSimpleGraph.chromaticNumber < (k : ℕ∞) :=
    (chromaticNumber_mono_of_hom c.toSimpleGraph_hom).trans_lt hk
  rw [← isLinkColoring_iff.mp hα c] at hlt
  exact Nat.cast_lt.mp hlt

theorem freeColors_nonempty_of_isLinkColoring {α : G.Coloring (Fin k)}
    (hα : IsLinkColoring α) (hk : G.chromaticNumber < (k : ℕ∞)) (v : V) :
    (freeColors G k α v).Nonempty := by
  let c := G.connectedComponentMk v
  have hcard := card_compColorImage_lt_of_isLinkColoring hα hk c
  have hne : ((compColorImage α c)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    omega
  exact hne.mono (compl_compColorImage_subset_freeColors α c rfl)

theorem alg1N_recoloringGraph [Fintype V] (hk : G.chromaticNumber < (k : ℕ∞)) :
    alg1N (G.recoloringGraph (Fin k)) = Fintype.card V := by
  rw [alg1N_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨α₀, _⟩ := exists_isLinkColoring hk
    refine csSup_le ⟨_, ⟨α₀, (step1Set_recoloringGraph G k ▸ Set.mem_univ α₀), rfl⟩⟩ ?_
    rintro _ ⟨α, _, rfl⟩
    dsimp only
    rw [Nat.card_congr (neighborCliqueEquivFreeColors G k α), Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  · obtain ⟨α₀, hα₀⟩ := exists_isLinkColoring hk
    have hcard : Nat.card (NeighborClique (G.recoloringGraph (Fin k)) α₀) = Fintype.card V := by
      rw [Nat.card_congr (neighborCliqueEquivFreeColors G k α₀), Nat.card_eq_fintype_card]
      refine Fintype.card_congr (Equiv.subtypeUnivEquiv ?_)
      exact freeColors_nonempty_of_isLinkColoring hα₀ hk
    refine le_csSup ⟨Fintype.card V, ?_⟩ ?_
    · rintro _ ⟨α, _, rfl⟩
      dsimp only
      rw [Nat.card_congr (neighborCliqueEquivFreeColors G k α), Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    · exact ⟨α₀, step1Set_recoloringGraph G k ▸ Set.mem_univ α₀, hcard⟩

theorem mem_step2Set_recoloringGraph_iff [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (α : G.Coloring (Fin k)) :
    α ∈ step2Set (G.recoloringGraph (Fin k)) ↔ ∀ v : V, (freeColors G k α v).Nonempty := by
  let _ := Fintype.ofFinite V
  rw [mem_step2Set, alg1N_recoloringGraph hk,
    Nat.card_congr (neighborCliqueEquivFreeColors G k α), Nat.card_eq_fintype_card]
  simp only [isCliqueNeighborhood_recoloringGraph, true_and]
  constructor
  · intro hcard v
    have hsurj : Function.Surjective
        (Subtype.val : {v : V // (freeColors G k α v).Nonempty} → V) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard⟩ |>.2
    obtain ⟨⟨w, hw⟩, rfl⟩ := hsurj v
    exact hw
  · intro hfree
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv hfree)

/-- Vertex bijection `NeighborClique (G.recoloringGraph (Fin k)) α ≃ V` when every vertex of `G`
has at least one free color at `α`. -/
noncomputable def step2VertexEquiv (α : G.Coloring (Fin k))
    (hfree : ∀ v : V, (freeColors G k α v).Nonempty) :
    NeighborClique (G.recoloringGraph (Fin k)) α ≃ V :=
  (neighborCliqueEquivFreeColors G k α).trans (Equiv.subtypeUnivEquiv hfree)

@[simp]
theorem step2VertexEquiv_apply (α : G.Coloring (Fin k))
    (hfree : ∀ v : V, (freeColors G k α v).Nonempty)
    (i : NeighborClique (G.recoloringGraph (Fin k)) α) :
    step2VertexEquiv α hfree i = (neighborCliqueEquivFreeColors G k α i).1 := by
  rfl

@[simp]
theorem step2VertexEquiv_symm_apply (α : G.Coloring (Fin k))
    (hfree : ∀ v : V, (freeColors G k α v).Nonempty) (v : V) :
    (neighborCliqueEquivFreeColors G k α ((step2VertexEquiv α hfree).symm v)).1 = v := by
  have h := (step2VertexEquiv α hfree).apply_symm_apply v
  simpa only [step2VertexEquiv_apply] using h

/-- Isomorphism `reconstructedGraphAt (G.recoloringGraph (Fin k)) α ≃g G` whenever every vertex of
`G` has a free color and every adjacent pair in `G` shares a common free color at `α`. -/
noncomputable def reconstructedGraphAtIsoOfCommonFree (α : G.Coloring (Fin k))
    (hfree : ∀ v : V, (freeColors G k α v).Nonempty)
    (hcommon : ∀ u v : V, G.Adj u v → (freeColors G k α u ∩ freeColors G k α v).Nonempty) :
    reconstructedGraphAt (G.recoloringGraph (Fin k)) α ≃g G where
  toEquiv := step2VertexEquiv α hfree
  map_rel_iff' {i j} := by
    rw [reconstructedGraphAt_recoloringGraph_adj]
    simp only [step2VertexEquiv_apply]
    exact ⟨fun h ↦ ⟨h, hcommon _ _ h⟩, fun h ↦ h.1⟩

@[simp]
theorem reconstructedGraphAtIsoOfCommonFree_apply (α : G.Coloring (Fin k))
    (hfree : ∀ v : V, (freeColors G k α v).Nonempty)
    (hcommon : ∀ u v : V, G.Adj u v → (freeColors G k α u ∩ freeColors G k α v).Nonempty)
    (i : NeighborClique (G.recoloringGraph (Fin k)) α) :
    reconstructedGraphAtIsoOfCommonFree α hfree hcommon i =
      (neighborCliqueEquivFreeColors G k α i).1 := by
  rfl

@[simp]
theorem reconstructedGraphAtIsoOfCommonFree_symm_apply (α : G.Coloring (Fin k))
    (hfree : ∀ v : V, (freeColors G k α v).Nonempty)
    (hcommon : ∀ u v : V, G.Adj u v → (freeColors G k α u ∩ freeColors G k α v).Nonempty)
    (v : V) :
    (neighborCliqueEquivFreeColors G k α
      ((reconstructedGraphAtIsoOfCommonFree α hfree hcommon).symm v)).1 = v := by
  exact step2VertexEquiv_symm_apply α hfree v

/-- Isomorphism `reconstructedGraphAt (G.recoloringGraph (Fin k)) α ≃g G` for any link
`k`-coloring `α` when `G.chromaticNumber < k`. -/
noncomputable def reconstructedGraphAt_iso_of_isLinkColoring (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    reconstructedGraphAt (G.recoloringGraph (Fin k)) α ≃g G :=
  reconstructedGraphAtIsoOfCommonFree α (freeColors_nonempty_of_isLinkColoring hα hk)
    fun u v huv ↦ by
      let c := G.connectedComponentMk u
      have hcard := card_compColorImage_lt_of_isLinkColoring hα hk c
      have hne : ((compColorImage α c)ᶜ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
        omega
      refine hne.mono (Finset.subset_inter ?_ ?_)
      · exact compl_compColorImage_subset_freeColors α c rfl
      · exact compl_compColorImage_subset_freeColors α c
          (ConnectedComponent.sound huv.reachable).symm

@[simp]
theorem reconstructedGraphAt_iso_of_isLinkColoring_apply (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (i : NeighborClique (G.recoloringGraph (Fin k)) α) :
    reconstructedGraphAt_iso_of_isLinkColoring hk hα i =
      (neighborCliqueEquivFreeColors G k α i).1 := by
  rfl

@[simp]
theorem reconstructedGraphAt_iso_of_isLinkColoring_symm_apply (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (v : V) :
    (neighborCliqueEquivFreeColors G k α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).symm v)).1 = v := by
  exact reconstructedGraphAtIsoOfCommonFree_symm_apply α _ _ v

theorem alg1M_le_card_edgeSet [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : α ∈ step2Set (G.recoloringGraph (Fin k))) :
    alg1M (G.recoloringGraph (Fin k)) α ≤ Nat.card G.edgeSet := by
  classical
  let _ := Fintype.ofFinite V
  have hfree := (mem_step2Set_recoloringGraph_iff hk α).mp hα
  let e := step2VertexEquiv α hfree
  let hom : reconstructedGraphAt (G.recoloringGraph (Fin k)) α →g G :=
    ⟨e, fun {i j} hadj ↦ ((reconstructedGraphAt_recoloringGraph_adj α i j).mp hadj).1⟩
  rw [alg1M_def]
  have hinj : Function.Injective hom.mapEdgeSet := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
    apply Subtype.ext
    exact Sym2.map.injective e.injective (congrArg Subtype.val heq)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ hinj

theorem alg1MMax_recoloringGraph [Finite V] (hk : G.chromaticNumber < (k : ℕ∞)) :
    alg1MMax (G.recoloringGraph (Fin k)) = Nat.card G.edgeSet := by
  rw [alg1MMax_def]
  obtain ⟨α₀, hα₀⟩ := exists_isLinkColoring hk
  have hα₀_s2 : α₀ ∈ step2Set (G.recoloringGraph (Fin k)) :=
    (mem_step2Set_recoloringGraph_iff hk α₀).mpr (freeColors_nonempty_of_isLinkColoring hα₀ hk)
  have hα₀_m : alg1M (G.recoloringGraph (Fin k)) α₀ = Nat.card G.edgeSet := by
    rw [alg1M_def]
    exact Nat.card_congr (reconstructedGraphAt_iso_of_isLinkColoring hk hα₀).mapEdgeSet
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨α₀, hα₀_s2, rfl⟩⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    exact alg1M_le_card_edgeSet hk hα
  · refine le_csSup ⟨Nat.card G.edgeSet, ?_⟩ ⟨α₀, hα₀_s2, hα₀_m⟩
    rintro _ ⟨α, hα, rfl⟩
    exact alg1M_le_card_edgeSet hk hα

theorem mem_step3Set_recoloringGraph_iff [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (α : G.Coloring (Fin k)) :
    α ∈ step3Set (G.recoloringGraph (Fin k)) ↔
      (∀ v : V, (freeColors G k α v).Nonempty) ∧
        ∀ u v : V, G.Adj u v → (freeColors G k α u ∩ freeColors G k α v).Nonempty := by
  classical
  let _ := Fintype.ofFinite V
  rw [mem_step3Set, mem_step2Set_recoloringGraph_iff hk, alg1MMax_recoloringGraph hk]
  constructor
  · rintro ⟨hfree, hm⟩
    refine ⟨hfree, fun u v huv ↦ ?_⟩
    let e := step2VertexEquiv α hfree
    let hom : reconstructedGraphAt (G.recoloringGraph (Fin k)) α →g G :=
      ⟨e, fun {i j} hadj ↦ ((reconstructedGraphAt_recoloringGraph_adj α i j).mp hadj).1⟩
    have hinj : Function.Injective hom.mapEdgeSet := fun ⟨_, _⟩ ⟨_, _⟩ heq ↦
      Subtype.ext (Sym2.map.injective e.injective (congrArg Subtype.val heq))
    rw [alg1M_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
    have hsurj : Function.Surjective hom.mapEdgeSet :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hm⟩ |>.2
    obtain ⟨⟨s, hs⟩, hseq⟩ := hsurj ⟨s(u, v), huv⟩
    induction s using Sym2.ind with
    | _ i j =>
      have hadj : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).Adj i j := hs
      have heq_sym : s(e i, e j) = s(u, v) := congrArg Subtype.val hseq
      have hcomm := ((reconstructedGraphAt_recoloringGraph_adj α i j).mp hadj).2
      have hei : e i = (neighborCliqueEquivFreeColors G k α i).1 :=
        step2VertexEquiv_apply α hfree i
      have hej : e j = (neighborCliqueEquivFreeColors G k α j).1 :=
        step2VertexEquiv_apply α hfree j
      rcases Sym2.eq_iff.mp heq_sym with ⟨hiu, hjv⟩ | ⟨hiv, hju⟩
      · rw [hei] at hiu
        rw [hej] at hjv
        rw [← hiu, ← hjv]
        exact hcomm
      · rw [hei] at hiv
        rw [hej] at hju
        rw [← hiv, ← hju, Finset.inter_comm]
        exact hcomm
  · rintro ⟨hfree, hcomm⟩
    refine ⟨hfree, ?_⟩
    rw [alg1M_def]
    exact Nat.card_congr (reconstructedGraphAtIsoOfCommonFree α hfree hcomm).mapEdgeSet

/-- Isomorphism `reconstructedGraphAt (G.recoloringGraph (Fin k)) α ≃g G` for any vertex `α` in
`step3Set (G.recoloringGraph (Fin k))`. -/
noncomputable def reconstructedGraphAt_iso_of_mem_step3Set [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)}
    (hα : α ∈ step3Set (G.recoloringGraph (Fin k))) :
    reconstructedGraphAt (G.recoloringGraph (Fin k)) α ≃g G :=
  let h := (mem_step3Set_recoloringGraph_iff hk α).mp hα
  reconstructedGraphAtIsoOfCommonFree α h.1 h.2

@[simp]
theorem reconstructedGraphAt_iso_of_mem_step3Set_apply [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)}
    (hα : α ∈ step3Set (G.recoloringGraph (Fin k)))
    (i : NeighborClique (G.recoloringGraph (Fin k)) α) :
    reconstructedGraphAt_iso_of_mem_step3Set hk hα i =
      (neighborCliqueEquivFreeColors G k α i).1 := by
  rfl

@[simp]
theorem reconstructedGraphAt_iso_of_mem_step3Set_symm_apply [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)}
    (hα : α ∈ step3Set (G.recoloringGraph (Fin k))) (v : V) :
    (neighborCliqueEquivFreeColors G k α
      ((reconstructedGraphAt_iso_of_mem_step3Set hk hα).symm v)).1 = v := by
  have h := (mem_step3Set_recoloringGraph_iff hk α).mp hα
  exact reconstructedGraphAtIsoOfCommonFree_symm_apply α h.1 h.2 v

theorem reconstructedGraphAt_iso_of_mem_step3Set_eq [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)}
    (hα : IsLinkColoring α) (hα3 : α ∈ step3Set (G.recoloringGraph (Fin k))) :
    reconstructedGraphAt_iso_of_mem_step3Set hk hα3 =
      reconstructedGraphAt_iso_of_isLinkColoring hk hα := by
  rfl

private lemma validColorSelection_color_notMem_compColorImage [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)}
    (hα : α ∈ step3Set (G.recoloringGraph (Fin k)))
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp) :
    ∃ a : Fin k, a ∈ (compColorImage α
        ((reconstructedGraphAt_iso_of_mem_step3Set hk hα).connectedComponentEquiv comp))ᶜ ∧
      ∀ u : ↥comp, (cliqueColorEquiv G k α u.1 (s.1 u)).1 = a := by
  let eα := reconstructedGraphAt_iso_of_mem_step3Set hk hα
  let c := eα.connectedComponentEquiv comp
  obtain ⟨a, ha⟩ := validColorSelection_const_color s
  refine ⟨a, ?_, ha⟩
  rw [Finset.mem_compl, mem_compColorImage]
  rintro ⟨v, hv, rfl⟩
  have hv_mem : eα.symm v ∈ comp.supp :=
    ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hv
  let u : ↥comp := ⟨eα.symm v, hv_mem⟩
  have hfree : α v ∈ freeColors G k α (neighborCliqueEquivFreeColors G k α u.1).1 := by
    rw [← ha u]
    exact (cliqueColorEquiv G k α u.1 (s.1 u)).2
  have heq_v : (neighborCliqueEquivFreeColors G k α u.1).1 = v := by
    exact reconstructedGraphAt_iso_of_mem_step3Set_symm_apply hk hα v
  rw [heq_v, mem_freeColors] at hfree
  exact hfree.1 rfl

private noncomputable def validColorSelectionOfFreeColor [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)}
    (hα : α ∈ step3Set (G.recoloringGraph (Fin k)))
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (a : Fin k)
    (ha : a ∈ (compColorImage α
      ((reconstructedGraphAt_iso_of_mem_step3Set hk hα).connectedComponentEquiv comp))ᶜ) :
    ValidColorSelection (G.recoloringGraph (Fin k)) α comp := by
  let eα := reconstructedGraphAt_iso_of_mem_step3Set hk hα
  let c := eα.connectedComponentEquiv comp
  have hfree : ∀ u : ↥comp,
      a ∈ freeColors G k α (neighborCliqueEquivFreeColors G k α u.1).1 := by
    intro u
    have hu : eα u.1 ∈ c := ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u.2
    exact compl_compColorImage_subset_freeColors α c hu ha
  refine ⟨fun u ↦ (cliqueColorEquiv G k α u.1).symm ⟨a, hfree u⟩, fun u₁ u₂ hadj ↦ ?_⟩
  have hne : u₁.1 ≠ u₂.1 := hadj.ne
  rw [exists_isSpanningSquare_iff hne]
  push Not
  have he := ((reconstructedGraphAt_recoloringGraph_adj α u₁.1 u₂.1).mp hadj).1
  refine ⟨he, ?_⟩
  simp only [Equiv.apply_symm_apply]

theorem alg1FComp_eq_of_mem_step3Set [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : α ∈ step3Set (G.recoloringGraph (Fin k)))
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent) :
    alg1FComp (G.recoloringGraph (Fin k)) α comp =
      k - (compColorImage α
        ((reconstructedGraphAt_iso_of_mem_step3Set hk hα).connectedComponentEquiv
          comp)).card := by
  let eα := reconstructedGraphAt_iso_of_mem_step3Set hk hα
  let c := eα.connectedComponentEquiv comp
  rw [alg1FComp_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, ⟨Fin.elim0, ?_⟩⟩ ?_
    · rw [isDisjointSelectionFamily_def]
      exact fun a ↦ a.elim0
    rintro r ⟨F, hF⟩
    rw [isDisjointSelectionFamily_def] at hF
    let u₀ : ↥comp := ⟨comp.out, comp.out_eq⟩
    let colOf : Fin r → ((compColorImage α c)ᶜ : Finset (Fin k)) := fun i ↦
      ⟨(validColorSelection_color_notMem_compColorImage hk hα comp (F i)).choose,
       (validColorSelection_color_notMem_compColorImage hk hα comp (F i)).choose_spec.1⟩
    have hinj : Function.Injective colOf := by
      intro i j hij
      by_contra hne
      have hi := (validColorSelection_color_notMem_compColorImage hk hα comp
        (F i)).choose_spec.2 u₀
      have hj := (validColorSelection_color_notMem_compColorImage hk hα comp
        (F j)).choose_spec.2 u₀
      have heq : (F i).1 u₀ = (F j).1 u₀ := by
        apply (cliqueColorEquiv G k α u₀.1).injective
        apply Subtype.ext
        exact hi.trans ((congrArg Subtype.val hij).trans hj.symm)
      exact hF i j hne u₀ heq
    change r ≤ k - (compColorImage α c).card
    have hcard := Fintype.card_le_of_injective colOf hinj
    simpa [Finset.card_compl, Fintype.card_fin] using hcard
  · let S : Finset (Fin k) := (compColorImage α c)ᶜ
    have hScard : S.card = k - (compColorImage α c).card := by
      simp [S, Finset.card_compl]
    let eqS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    let F : Fin S.card → ValidColorSelection (G.recoloringGraph (Fin k)) α comp :=
      fun i ↦ validColorSelectionOfFreeColor hk hα comp (eqS i).1 (eqS i).2
    have hF : IsDisjointSelectionFamily (G.recoloringGraph (Fin k)) α comp F := by
      rw [isDisjointSelectionFamily_def]
      intro i j hij u heq
      apply hij
      apply eqS.injective
      apply Subtype.ext
      have hval := congrArg (fun z : ↥u.1 ↦ (cliqueColorEquiv G k α u.1 z).1) heq
      simpa [F, validColorSelectionOfFreeColor] using hval
    rw [← hScard]
    exact le_csSup (alg1FComp_bddAbove comp) ⟨F, hF⟩

theorem alg1FComp_eq_of_isLinkColoring [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent) :
    alg1FComp (G.recoloringGraph (Fin k)) α comp =
      k - ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv
        comp).toSimpleGraph.chromaticNumber.toNat := by
  have hα3 : α ∈ step3Set (G.recoloringGraph (Fin k)) := by
    rw [mem_step3Set_recoloringGraph_iff hk]
    refine ⟨freeColors_nonempty_of_isLinkColoring hα hk, fun u v huv ↦ ?_⟩
    let c := G.connectedComponentMk u
    have hcard := card_compColorImage_lt_of_isLinkColoring hα hk c
    have hne : ((compColorImage α c)ᶜ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
      omega
    exact hne.mono (Finset.subset_inter (compl_compColorImage_subset_freeColors α c rfl)
      (compl_compColorImage_subset_freeColors α c
        (ConnectedComponent.sound huv.reachable).symm))
  rw [alg1FComp_eq_of_mem_step3Set hk hα3 comp,
    reconstructedGraphAt_iso_of_mem_step3Set_eq hk hα hα3]
  congr 1
  let c := (reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv comp
  have hchr := isLinkColoring_iff.mp hα c
  exact congrArg ENat.toNat hchr

theorem alg1FAt_le_of_mem_step3Set [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : α ∈ step3Set (G.recoloringGraph (Fin k))) :
    alg1FAt (G.recoloringGraph (Fin k)) α ≤
      ∑ᶠ c : G.ConnectedComponent, (k - c.toSimpleGraph.chromaticNumber.toNat) := by
  classical
  let _ := Fintype.ofFinite V
  let eα := reconstructedGraphAt_iso_of_mem_step3Set hk hα
  rw [alg1FAt_def]
  simp_rw [alg1FComp_eq_of_mem_step3Set hk hα]
  rw [finsum_comp_equiv eα.connectedComponentEquiv (f := fun c ↦ k - (compColorImage α c).card),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hle := chromaticNumber_component_le_card_compColorImage α c
  have hne : c.toSimpleGraph.chromaticNumber ≠ ⊤ :=
    ((chromaticNumber_mono_of_hom c.toSimpleGraph_hom).trans_lt hk).ne_top
  have hle_nat : c.toSimpleGraph.chromaticNumber.toNat ≤ (compColorImage α c).card := by
    rw [← ENat.natCast_toNat hne] at hle
    exact Nat.cast_le.mp hle
  exact Nat.sub_le_sub_left hle_nat k

theorem alg1FAt_eq_of_isLinkColoring [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    alg1FAt (G.recoloringGraph (Fin k)) α =
      ∑ᶠ c : G.ConnectedComponent, (k - c.toSimpleGraph.chromaticNumber.toNat) := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  rw [alg1FAt_def]
  simp_rw [alg1FComp_eq_of_isLinkColoring hk hα]
  exact finsum_comp_equiv eα.connectedComponentEquiv
    (f := fun c ↦ k - c.toSimpleGraph.chromaticNumber.toNat)

private lemma isLinkColoring_mem_step3Set [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    α ∈ step3Set (G.recoloringGraph (Fin k)) := by
  rw [mem_step3Set_recoloringGraph_iff hk]
  refine ⟨freeColors_nonempty_of_isLinkColoring hα hk, fun u v huv ↦ ?_⟩
  let c := G.connectedComponentMk u
  have hcard := card_compColorImage_lt_of_isLinkColoring hα hk c
  have hne : ((compColorImage α c)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    omega
  exact hne.mono (Finset.subset_inter (compl_compColorImage_subset_freeColors α c rfl)
    (compl_compColorImage_subset_freeColors α c
      (ConnectedComponent.sound huv.reachable).symm))

theorem alg1F_recoloringGraph [Finite V] (hk : G.chromaticNumber < (k : ℕ∞)) :
    alg1F (G.recoloringGraph (Fin k)) =
      ∑ᶠ c : G.ConnectedComponent, (k - c.toSimpleGraph.chromaticNumber.toNat) := by
  rw [alg1F_def]
  obtain ⟨α₀, hα₀⟩ := exists_isLinkColoring hk
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨α₀, isLinkColoring_mem_step3Set hk hα₀, rfl⟩⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    exact alg1FAt_le_of_mem_step3Set hk hα
  · refine le_csSup
      ⟨∑ᶠ c : G.ConnectedComponent, (k - c.toSimpleGraph.chromaticNumber.toNat), ?_⟩ ?_
    · rintro _ ⟨α, hα, rfl⟩
      exact alg1FAt_le_of_mem_step3Set hk hα
    · exact ⟨α₀, isLinkColoring_mem_step3Set hk hα₀, alg1FAt_eq_of_isLinkColoring hk hα₀⟩

theorem mem_step6Set_recoloringGraph_iff [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (α : G.Coloring (Fin k)) :
    α ∈ step6Set (G.recoloringGraph (Fin k)) ↔ IsLinkColoring α := by
  classical
  let _ := Fintype.ofFinite V
  rw [mem_step6Set, alg1F_recoloringGraph hk]
  constructor
  · rintro ⟨hα3, hfat⟩
    let eα := reconstructedGraphAt_iso_of_mem_step3Set hk hα3
    rw [alg1FAt_def] at hfat
    simp_rw [alg1FComp_eq_of_mem_step3Set hk hα3] at hfat
    rw [finsum_comp_equiv eα.connectedComponentEquiv (f := fun c ↦ k - (compColorImage α c).card),
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hfat
    have hle : ∀ c : G.ConnectedComponent,
        k - (compColorImage α c).card ≤ k - c.toSimpleGraph.chromaticNumber.toNat := by
      intro c
      have hne : c.toSimpleGraph.chromaticNumber ≠ ⊤ :=
        ((chromaticNumber_mono_of_hom c.toSimpleGraph_hom).trans_lt hk).ne_top
      have hc := chromaticNumber_component_le_card_compColorImage α c
      rw [← ENat.natCast_toNat hne, Nat.cast_le] at hc
      exact Nat.sub_le_sub_left hc k
    have heach : ∀ c ∈ (Finset.univ : Finset G.ConnectedComponent),
        k - (compColorImage α c).card = k - c.toSimpleGraph.chromaticNumber.toNat :=
      (Finset.sum_eq_sum_iff_of_le (fun c _ ↦ hle c)).mp hfat
    rw [isLinkColoring_iff]
    intro c
    have hc_eq := heach c (Finset.mem_univ c)
    have hcomp_lt : c.toSimpleGraph.chromaticNumber < (k : ℕ∞) :=
      (chromaticNumber_mono_of_hom c.toSimpleGraph_hom).trans_lt hk
    have hne : c.toSimpleGraph.chromaticNumber ≠ ⊤ := hcomp_lt.ne_top
    have hnat_lt : c.toSimpleGraph.chromaticNumber.toNat < k := by
      rw [← ENat.natCast_toNat hne, Nat.cast_lt] at hcomp_lt
      exact hcomp_lt
    have hle_k : (compColorImage α c).card ≤ k := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (compColorImage α c)
    have hc_ge := chromaticNumber_component_le_card_compColorImage α c
    rw [← ENat.natCast_toNat hne, Nat.cast_le] at hc_ge
    have hcard_eq : (compColorImage α c).card = c.toSimpleGraph.chromaticNumber.toNat := by
      omega
    rw [hcard_eq, ENat.natCast_toNat hne]
  · intro hα
    exact ⟨isLinkColoring_mem_step3Set hk hα, alg1FAt_eq_of_isLinkColoring hk hα⟩

/-- Steps 7-8 of Algorithm 1 succeed at any link `k`-coloring `α₀` when `G.chromaticNumber < k`.
-/
theorem alg1SucceedsAt_recoloringGraph_of_isLinkColoring [Finite V] [Nonempty V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α₀ : G.Coloring (Fin k)} (hα₀ : IsLinkColoring α₀) :
    Alg1SucceedsAt (G.recoloringGraph (Fin k)) α₀ k := by
  classical
  let _ := Fintype.ofFinite V
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα₀
  rw [alg1SucceedsAt_def, mem_step6Set_recoloringGraph_iff hk, alg1F_recoloringGraph hk]
  refine ⟨hα₀, ?_, ?_, ⟨recoloringGraphIso eα.symm (Equiv.refl (Fin k))⟩⟩
  · rw [Nat.card_congr eα.connectedComponentEquiv, Nat.card_pos_iff]
    exact ⟨inferInstance, inferInstance⟩
  · have hcongr : ∀ c : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α₀).ConnectedComponent,
        c.toSimpleGraph ≃g (eα.connectedComponentEquiv c).toSimpleGraph := fun c ↦
      eα.induce (by
        refine ⟨fun v hv ↦ ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hv,
          eα.injective.injOn, fun w hw ↦ ⟨eα.symm w, ?_, eα.apply_symm_apply w⟩⟩
        exact ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hw)
    refine ⟨fun c ↦ c.toSimpleGraph.chromaticNumber.toNat, fun c ↦ ?_, ?_⟩
    · have hne : c.toSimpleGraph.chromaticNumber ≠ ⊤ := by
        rw [chromaticNumber_congr (hcongr c)]
        exact ((chromaticNumber_mono_of_hom
          (eα.connectedComponentEquiv c).toSimpleGraph_hom).trans_lt hk).ne_top
      exact (ENat.natCast_toNat hne).symm
    · rw [Nat.card_congr eα.connectedComponentEquiv, Nat.card_eq_fintype_card,
        ← finsum_comp_equiv eα.connectedComponentEquiv.symm
          (f := fun c ↦ c.toSimpleGraph.chromaticNumber.toNat),
        finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
      have hsum : ∀ c : G.ConnectedComponent,
          (k - c.toSimpleGraph.chromaticNumber.toNat) +
            (eα.connectedComponentEquiv.symm c).toSimpleGraph.chromaticNumber.toNat = k := by
        intro c
        rw [chromaticNumber_congr (hcongr (eα.connectedComponentEquiv.symm c)),
          Equiv.apply_symm_apply]
        have hlt := (chromaticNumber_mono_of_hom c.toSimpleGraph_hom).trans_lt hk
        have hnat : c.toSimpleGraph.chromaticNumber.toNat < k := by
          rw [← ENat.natCast_toNat hlt.ne_top, Nat.cast_lt] at hlt
          exact hlt
        omega
      simp_rw [hsum]
      simp [Finset.sum_const, smul_eq_mul]

/-- Link-vertex equivalence (`lem:link-equivalence`): When `G.chromaticNumber < k`, abstract link
vertices of `G.recoloringGraph (Fin k)` are precisely the link `k`-colorings of `G`. -/
theorem isAbstractLinkVertex_iff_isLinkColoring [Finite V] [Nonempty V]
    (hk : G.chromaticNumber < (k : ℕ∞)) (α : G.Coloring (Fin k)) :
    IsAbstractLinkVertex (G.recoloringGraph (Fin k)) α ↔ IsLinkColoring α := by
  rw [isAbstractLinkVertex_iff, mem_step6Set_recoloringGraph_iff hk]
  constructor
  · exact fun h ↦ h.1
  · intro hα
    exact ⟨hα, ⟨α, k, alg1SucceedsAt_recoloringGraph_of_isLinkColoring hk hα⟩⟩

/-- Natural bijection between abstract link vertices of `G.recoloringGraph (Fin k)` and link
`k`-colorings of `G` when `G.chromaticNumber < k`. -/
noncomputable def abstractLinkVertexEquivLinkColoring [Finite V] [Nonempty V]
    (hk : G.chromaticNumber < (k : ℕ∞)) :
    {α : G.Coloring (Fin k) // IsAbstractLinkVertex (G.recoloringGraph (Fin k)) α} ≃
      {α : G.Coloring (Fin k) // IsLinkColoring α} :=
  Equiv.subtypeEquivRight (isAbstractLinkVertex_iff_isLinkColoring hk)

/-- Any pair `(β, k')` accepted by Steps 7-8 of Algorithm 1 on `G.recoloringGraph (Fin k)`
reconstructs `G` up to isomorphism and recovers `k' = k`. -/
theorem alg1SucceedsAt_recoloringGraph_imp [Finite V] [Nonempty V]
    (hk : G.chromaticNumber < (k : ℕ∞)) {β : G.Coloring (Fin k)} {k' : ℕ}
    (hβ : Alg1SucceedsAt (G.recoloringGraph (Fin k)) β k') :
    Nonempty (reconstructedGraphAt (G.recoloringGraph (Fin k)) β ≃g G) ∧ k' = k := by
  have hβ_link : IsLinkColoring β :=
    (mem_step6Set_recoloringGraph_iff hk β).mp (alg1SucceedsAt_def _ _ _ ▸ hβ).1
  refine ⟨⟨reconstructedGraphAt_iso_of_isLinkColoring hk hβ_link⟩, ?_⟩
  have hβ_k := alg1SucceedsAt_recoloringGraph_of_isLinkColoring hk hβ_link
  rw [alg1SucceedsAt_def] at hβ hβ_k
  rcases hβ with ⟨_, hd_pos, ⟨χs', hχ', hsum'⟩, _⟩
  rcases hβ_k with ⟨_, _, ⟨χs, hχ, hsum⟩, _⟩
  have hχ_eq : χs' = χs := by
    funext c
    have hc := (hχ' c).symm.trans (hχ c)
    exact Nat.cast_injective hc
  subst hχ_eq
  have hmul :
      Nat.card (reconstructedGraphAt (G.recoloringGraph (Fin k)) β).ConnectedComponent * k' =
      Nat.card (reconstructedGraphAt (G.recoloringGraph (Fin k)) β).ConnectedComponent * k :=
    hsum'.trans hsum.symm
  exact Nat.eq_of_mul_eq_mul_left hd_pos hmul

/-- Surplus coloring reconstruction (`thm:reconstruction`): If two finite graphs `G₁` and `G₂`
with `G₁` nonempty, `G₁.chromaticNumber < k₁`, and `G₂.chromaticNumber < k₂` have isomorphic
recoloring graphs, then `G₁ ≃g G₂` and `k₁ = k₂`. -/
theorem reconstruction_unique {V₁ V₂ : Type*} [Finite V₁] [Nonempty V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k₁ k₂ : ℕ}
    (hk₁ : G₁.chromaticNumber < (k₁ : ℕ∞)) (hk₂ : G₂.chromaticNumber < (k₂ : ℕ∞))
    (hiso : Nonempty (G₁.recoloringGraph (Fin k₁) ≃g G₂.recoloringGraph (Fin k₂))) :
    Nonempty (G₁ ≃g G₂) ∧ k₁ = k₂ := by
  rcases hiso with ⟨e⟩
  obtain ⟨α₁, hα₁⟩ := exists_isLinkColoring hk₁
  have : Nonempty V₂ := by
    by_contra hV₂
    rw [not_nonempty_iff] at hV₂
    obtain ⟨v₁⟩ := ‹Nonempty V₁›
    obtain ⟨c, hc⟩ := freeColors_nonempty_of_isLinkColoring hα₁ hk₁ v₁
    have hadj := recolorVertex_mem_neighborSet hc
    exact (e.map_rel_iff.mpr hadj).ne (DFunLike.ext _ _ fun v₂ ↦ isEmptyElim v₂)
  have h1 : Alg1SucceedsAt (G₁.recoloringGraph (Fin k₁)) α₁ k₁ :=
    alg1SucceedsAt_recoloringGraph_of_isLinkColoring hk₁ hα₁
  have h2 : Alg1SucceedsAt (G₂.recoloringGraph (Fin k₂)) (e α₁) k₁ :=
    (alg1SucceedsAt_iso_iff e α₁ k₁).mpr h1
  obtain ⟨⟨e₂⟩, hk_eq⟩ := alg1SucceedsAt_recoloringGraph_imp hk₂ h2
  have e₁ := reconstructedGraphAt_iso_of_isLinkColoring hk₁ hα₁
  have eR := reconstructedGraphAtIso e α₁
  exact ⟨⟨(e₁.symm.trans eR).trans e₂⟩, hk_eq⟩

end SurplusReconstruction

end Papers.arxiv_2504_20978
