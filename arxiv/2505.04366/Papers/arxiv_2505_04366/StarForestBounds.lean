module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2505_04366.StarForestRecurrence

/-!
# Stable-Tree Product Bounds for Rooted Star-Forests

Formalization of the forest-to-tree product inequality and its
two-vertex non-isolated refinement in Section 5 of Ferenc Bencs and
Guus Regts, *Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free
graphs* (`arXiv:2505.04366v2`, `SubmissionCTrervision.tex`).

All proofs hold under standard Lean axioms.

## Main declarations

- **Forest-to-tree product inequality**:
  `finsum_isStarForestOn_le_prod_stableRootedTreeGenFun`.
- **Two-vertex refined product inequality (`SubmissionCTrervision.tex:1032`)**:
  `finsum_isStarForestOn_pair_nontrivial_right_le`.

## Source correspondence

- `\label{eq:Forest-to-tree}` (`SubmissionCTrervision.tex:922-925`):
  `finsum_isStarForestOn_le_prod_stableRootedTreeGenFun`.
- Two-vertex refined product bound (`SubmissionCTrervision.tex:1032`):
  `finsum_isStarForestOn_pair_nontrivial_right_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph


section ProductBounds

variable {V : Type*}

private lemma walk_reachable_mem_supp' {H : SimpleGraph V} {a b z : V} (p : H.Walk a b)
    (hz : z ∈ p.support) : H.Reachable a z := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; rfl
  | cons hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ Reachable.refl _) fun h ↦ hadj.reachable.trans (ih h)

private lemma walk_length_induce' {H : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (p : H.Walk a b) (h : ∀ z ∈ p.support, z ∈ S), (p.induce S h).length = p.length
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ q, h =>
      congrArg (· + 1) (walk_length_induce' q fun z hz ↦ h z (List.mem_cons_of_mem _ hz))

private lemma induce_rootedTreeVerts_dist_eq {v : V} {T : Set (Sym2 V)}
    (x y : rootedTreeVerts v T) :
    ((SimpleGraph.fromEdgeSet T).induce (rootedTreeVerts v T)).dist x y =
      (SimpleGraph.fromEdgeSet T).dist x.1 y.1 := by
  let S := rootedTreeVerts v T
  have hr : ((SimpleGraph.fromEdgeSet T).induce S).Reachable x y ↔
      (SimpleGraph.fromEdgeSet T).Reachable x.1 y.1 :=
    ⟨fun ⟨p⟩ ↦ ⟨p.map (Embedding.induce S).toHom⟩,
      fun ⟨p⟩ ↦ ⟨p.induce S fun z hz ↦ x.2.trans (walk_reachable_mem_supp' p hz)⟩⟩
  by_cases hxy : (SimpleGraph.fromEdgeSet T).Reachable x.1 y.1
  · have hxy' := hr.mpr hxy
    apply le_antisymm
    · obtain ⟨p, _, hp⟩ := hxy.exists_path_of_dist
      exact (dist_le (p.induce S fun z hz ↦ x.2.trans (walk_reachable_mem_supp' p hz))).trans_eq
        ((walk_length_induce' p _).trans hp)
    · obtain ⟨q, _, hq⟩ := hxy'.exists_path_of_dist
      exact (dist_le (q.map (Embedding.induce S).toHom)).trans_eq ((q.length_map _).trans hq)
  · have hxy' : ¬ ((SimpleGraph.fromEdgeSet T).induce S).Reachable x y := fun hc ↦ hxy (hr.mp hc)
    rw [dist_eq_zero_of_not_reachable hxy', dist_eq_zero_of_not_reachable hxy]


private noncomputable def stableSpanningFinset [Fintype V] (G : SimpleGraph V)
    (s : V) (B : Finset V) : Finset {T : Set (Sym2 V) // IsStableRootedTreeAt G s T} :=
  by classical exact Finset.univ.filter fun T ↦ rootedTreeVerts s T.1 = (B : Set V)

private lemma sum_stableSpanningFinset_singleton [Fintype V] (G : SimpleGraph V)
    (s : V) (y : ℝ) :
    (∑ T ∈ stableSpanningFinset G s {s}, y ^ T.1.ncard) = 1 := by
  classical
  have heq : stableSpanningFinset G s {s} = {⟨∅, isStableRootedTreeAt_empty G s⟩} := by
    ext ⟨T, hT⟩
    simp only [stableSpanningFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.coe_singleton, Finset.mem_singleton, Subtype.mk.injEq]
    refine ⟨fun hverts ↦ ?_, fun h ↦ by subst h; simp⟩
    have hcard := hT.isRootedTreeAt.ncard_rootedTreeVerts
    rw [hverts, Set.ncard_singleton] at hcard
    exact (Set.ncard_eq_zero (Set.toFinite T)).mp (by omega)
  rw [heq, Finset.sum_singleton]; simp

private lemma uniqueSourceAOCount_mul_pow_le_sum_stableSpanning [Fintype V]
    (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) {s : V} {B : Finset V} (hs : s ∈ B)
    (m : (B : Set V)) {y : ℝ} (hy : 0 ≤ y) :
    ((G.induce (B : Set V)).uniqueSourceAOCount m : ℝ) * y ^ (B.card - 1) ≤
      ∑ T ∈ stableSpanningFinset G s B, y ^ T.1.ncard := by
  classical
  let s₀ : (B : Set V) := ⟨s, hs⟩
  rw [(G.induce (B : Set V)).uniqueSourceAOCount_eq m s₀]
  let ordB := comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ (B : Set V)))
  let AOB := {ρ : (G.induce (B : Set V)).AcyclicOrientation // ρ.HasUniqueSource s₀}
  let _ : Fintype AOB := Fintype.ofFinite _
  have hpush : ∀ ρ : AOB,
      let T₀ := aoToStableTree ordB ρ.1 s₀
      IsStableRootedTreeAt G s (Sym2.map Subtype.val '' T₀) ∧
        rootedTreeVerts s (Sym2.map Subtype.val '' T₀) = (B : Set V) ∧
        (Sym2.map Subtype.val '' T₀).ncard = B.card - 1 := by
    intro ρ T₀
    obtain ⟨hst₀, hspan₀, hcard₀, hdist₀⟩ := aoToStableTree_isStableRootedTreeAt ordB ρ.2
    let T := Sym2.map Subtype.val '' T₀
    have hsub : T ⊆ G.edgeSet := by
      rintro _ ⟨e, he, rfl⟩; induction e using Sym2.ind with | _ a b =>
      exact G.mem_edgeSet.mpr ((G.induce (B : Set V)).mem_edgeSet.mp
        (hst₀.isRootedTreeAt.subset_edgeSet he))
    have hpre : {e : Sym2 (B : Set V) | Sym2.map Subtype.val e ∈ T} = T₀ := by
      ext e; simp only [Set.mem_ofPred_eq, T, Set.mem_image]
      exact ⟨fun ⟨e', he', hmap⟩ ↦ (Sym2.map.injective Subtype.val_injective hmap) ▸ he',
        fun he ↦ ⟨e, he, rfl⟩⟩
    have hstay : ∀ {a b : V}, (SimpleGraph.fromEdgeSet T).Walk a b → a ∈ (B : Set V) →
        b ∈ (B : Set V) := by
      intro a b p ha; induction p with
      | nil => exact ha
      | @cons u w z hadj q ih =>
        obtain ⟨e', -, hmap⟩ := hadj.1
        induction e' using Sym2.ind with | _ x y =>
        have hw : w ∈ (B : Set V) := by
          rcases Sym2.eq_iff.mp hmap with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact y.2
          · exact x.2
        exact ih hw
    let homT₀ : SimpleGraph.fromEdgeSet T₀ →g SimpleGraph.fromEdgeSet T :=
      ⟨Subtype.val, fun {a b} hab ↦ ⟨⟨s(a, b), hab.1, rfl⟩, Subtype.coe_ne_coe.mpr hab.2⟩⟩
    have hverts : rootedTreeVerts s T = (B : Set V) := by
      ext x; constructor
      · rintro ⟨p⟩; exact hstay p hs
      · intro hx
        have hr₀ : (SimpleGraph.fromEdgeSet T₀).Reachable s₀ ⟨x, hx⟩ := by
          rw [← mem_rootedTreeVerts_iff, hspan₀]; exact Set.mem_univ _
        obtain ⟨q⟩ := hr₀
        exact ⟨q.map homT₀⟩
    let φ_B : SimpleGraph.fromEdgeSet T₀ ≃g
        (SimpleGraph.fromEdgeSet T).induce (rootedTreeVerts s T) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨x.1, hverts.symm ▸ x.2⟩
            invFun := fun y ↦ ⟨y.1, hverts ▸ y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := fun {a b} ↦ by
          simp only [Equiv.coe_fn_mk, induce_adj, fromEdgeSet_adj, Subtype.coe_ne_coe]
          refine and_congr_left fun _ ↦ ?_
          change Sym2.map Subtype.val s(a, b) ∈ T ↔ s(a, b) ∈ T₀
          rw [← hpre]; rfl }
    have hmap_ind : ∀ {a b : V} (p : (SimpleGraph.fromEdgeSet T).Walk a b)
        (hm : ∀ z ∈ p.support, z ∈ rootedTreeVerts s T),
        (p.induce (rootedTreeVerts s T) hm).map
          (Embedding.induce (rootedTreeVerts s T)).toHom = p := by
      intro a b p hm; induction p with
      | nil => rfl
      | cons hadj q ih =>
        exact congrArg (Walk.cons hadj) (ih fun z hz ↦ hm z (List.mem_cons_of_mem _ hz))
    have hacyc : (SimpleGraph.fromEdgeSet T).IsAcyclic := by
      intro a c hc
      have haB : a ∈ (B : Set V) := by
        cases c with
        | nil => exact (hc.ne_nil rfl).elim
        | @cons _ w _ hadj _ =>
          obtain ⟨e', -, hmap⟩ := hadj.1
          induction e' using Sym2.ind with | _ x y =>
          rcases Sym2.eq_iff.mp hmap with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact x.2
          · exact y.2
      have hm : ∀ z ∈ c.support, z ∈ rootedTreeVerts s T := fun z hz ↦ by
        rw [hverts]; exact hstay (c.takeUntil z hz) haB
      have hcind : (c.induce (rootedTreeVerts s T) hm).IsCycle :=
        (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp
          ((hmap_ind c hm).symm ▸ hc)
      exact (φ_B.symm.isAcyclic_iff.mpr hst₀.isRootedTreeAt.isAcyclic) _ hcind
    have hrt : IsRootedTreeAt G s T := by
      rw [isRootedTreeAt_iff]
      refine ⟨hsub, hacyc, ?_⟩
      rintro _ ⟨e, -, rfl⟩
      induction e using Sym2.ind with | _ a b =>
      exact ⟨a.1, Sym2.mem_mk_left a.1 b.1, by
        rw [← mem_rootedTreeVerts_iff, hverts]; exact a.2⟩
    have hdist_eq : ∀ x : (B : Set V),
        (SimpleGraph.fromEdgeSet T).dist s x.1 =
          (SimpleGraph.fromEdgeSet T₀).dist s₀ x := fun x ↦ by
      have hd1 := φ_B.dist_eq s₀ x
      have hd2 := induce_rootedTreeVerts_dist_eq ⟨s, self_mem_rootedTreeVerts s T⟩
        ⟨x.1, hverts.symm ▸ x.2⟩
      exact hd2.symm.trans hd1
    have hst : IsStableRootedTreeAt G s T := by
      rw [isStableRootedTreeAt_iff]
      refine ⟨hrt, fun k x hx y hy hxy hadj ↦ ?_⟩
      let xB : (B : Set V) := ⟨x, hverts ▸ hx.1⟩
      let yB : (B : Set V) := ⟨y, hverts ▸ hy.1⟩
      exact hst₀.2 s₀ (Set.mem_singleton s₀) k
        ⟨by rw [← mem_rootedTreeVerts_iff, hspan₀]; exact Set.mem_univ xB,
          (hdist_eq xB).symm.trans hx.2⟩
        ⟨by rw [← mem_rootedTreeVerts_iff, hspan₀]; exact Set.mem_univ yB,
          (hdist_eq yB).symm.trans hy.2⟩
        (Subtype.coe_ne_coe.mp hxy) hadj
    have hncard : T.ncard = B.card - 1 := by
      rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      change T₀.ncard + 1 = _ at hcard₀
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcard₀
      omega
    exact ⟨hst, hverts, hncard⟩
  let emb : AOB ↪ {T : Set (Sym2 V) // IsStableRootedTreeAt G s T} :=
    ⟨fun ρ ↦ ⟨Sym2.map Subtype.val '' aoToStableTree ordB ρ.1 s₀, (hpush ρ).1⟩,
      fun ρ₁ ρ₂ h ↦ aoToStableTree_injective (G.induce (B : Set V)) ordB s₀
        (Set.image_injective.mpr (Sym2.map.injective Subtype.val_injective)
          (congrArg Subtype.val h))⟩
  have hsub_fin : Finset.univ.map emb ⊆ stableSpanningFinset G s B := by
    intro T hT
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_map.mp hT
    simp only [stableSpanningFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hpush ρ).2.1
  rw [uniqueSourceAOCount_def, Nat.card_eq_fintype_card]
  calc (Fintype.card AOB : ℝ) * y ^ (B.card - 1)
      = ∑ ρ : AOB, y ^ (emb ρ).1.ncard := by
          have hconst : ∀ ρ : AOB, y ^ (emb ρ).1.ncard = y ^ (B.card - 1) :=
            fun ρ ↦ congrArg (y ^ ·) (hpush ρ).2.2
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ T ∈ Finset.univ.map emb, y ^ T.1.ncard :=
          (Finset.sum_map Finset.univ emb fun T ↦ y ^ T.1.ncard).symm
    _ ≤ ∑ T ∈ stableSpanningFinset G s B, y ^ T.1.ncard :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ pow_nonneg hy _

private lemma stableRootedTreeGenFun_eq_sum_stableSpanning [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V) (y : ℝ) :
    stableRootedTreeGenFun G s y =
      ∑ B : {B : Finset V // s ∈ B}, ∑ T ∈ stableSpanningFinset G s B.1, y ^ T.1.ncard := by
  classical
  let _ : Fintype {T : Set (Sym2 V) // IsStableRootedTreeAt G s T} := Fintype.ofFinite _
  rw [stableRootedTreeGenFun_def, finsum_eq_sum_of_fintype]
  have hunion : (Finset.univ : Finset {B : Finset V // s ∈ B}).biUnion
      (fun B ↦ stableSpanningFinset G s B.1) = Finset.univ := by
    ext T
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, stableSpanningFinset,
      Finset.mem_filter]
    exact ⟨⟨(rootedTreeVerts s T.1).toFinset,
      Set.mem_toFinset.mpr (self_mem_rootedTreeVerts s T.1)⟩, (Set.coe_toFinset _).symm⟩
  let univB : Finset {B : Finset V // s ∈ B} := Finset.univ
  have hdisj : (univB : Set {B : Finset V // s ∈ B}).PairwiseDisjoint
      (fun B ↦ stableSpanningFinset G s B.1) := by
    intro B₁ _ B₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro T h₁ h₂
    simp only [stableSpanningFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (Subtype.ext (Finset.coe_injective (h₁.symm.trans h₂)))
  rw [← hunion, Finset.sum_biUnion hdisj]

private lemma stableRootedTreeGenFun_sub_one_eq_sum_stableSpanning [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V) (y : ℝ) :
    stableRootedTreeGenFun G s y - 1 =
      ∑ B : {B : Finset V // s ∈ B ∧ 2 ≤ B.card},
        ∑ T ∈ stableSpanningFinset G s B.1, y ^ T.1.ncard := by
  classical
  rw [stableRootedTreeGenFun_eq_sum_stableSpanning G s y]
  let b₀ : {B : Finset V // s ∈ B} := ⟨{s}, Finset.mem_singleton_self s⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀),
    show (∑ T ∈ stableSpanningFinset G s b₀.1, y ^ T.1.ncard) = 1 from
      sum_stableSpanningFinset_singleton G s y, add_sub_cancel_left]
  let eqv : (Finset.univ.erase b₀) ≃ {B : Finset V // s ∈ B ∧ 2 ≤ B.card} :=
    { toFun := fun B ↦ ⟨B.1.1, B.1.2, by
        have hne : B.1.1 ≠ {s} := fun h ↦ (Finset.mem_erase.mp B.2).1 (Subtype.ext h)
        obtain ⟨z, hzB, hzs⟩ : ∃ z ∈ B.1.1, z ≠ s := by
          by_contra! hall
          exact hne (Finset.Subset.antisymm (fun z hz ↦ Finset.mem_singleton.mpr (hall z hz))
            (Finset.singleton_subset_iff.mpr B.1.2))
        exact Finset.one_lt_card.mpr ⟨z, hzB, s, B.1.2, hzs⟩⟩
      invFun := fun B ↦ ⟨⟨B.1, B.2.1⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ by
            have hb : B.1 = {s} := congrArg Subtype.val h
            have hc := B.2.2; rw [hb, Finset.card_singleton] at hc; omega,
          Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_attach (Finset.univ.erase b₀), Finset.attach_eq_univ, ← eqv.sum_comp]
  rfl

private lemma finpartition_eq_of_part_eq [Fintype V] [DecidableEq V]
    {π₁ π₂ : Finpartition (Finset.univ : Finset V)} (h : ∀ x : V, π₁.part x = π₂.part x) :
    π₁ = π₂ := by
  refine Finpartition.ext_iff.mpr ?_
  ext S; refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨x, hx⟩ := π₁.nonempty_of_mem_parts hS
    exact π₁.part_eq_of_mem hS hx ▸ h x ▸ π₂.part_mem.mpr (Finset.mem_univ x)
  · obtain ⟨x, hx⟩ := π₂.nonempty_of_mem_parts hS
    exact π₂.part_eq_of_mem hS hx ▸ (h x).symm ▸ π₁.part_mem.mpr (Finset.mem_univ x)

private lemma isStarForestOn_starForestOfFam_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {linV : LinearOrder V} {ord : LinearOrder (Sym2 V)} {U : Set V}
    (π : Finpartition (Finset.univ : Finset V))
    (fam : ∀ B : π.parts, starForestBlockAO G linV π B) :
    IsStarForestOn G linV ord U (starForestOfFam G linV ord π fam) ↔
      ∀ B ∈ π.parts, B.card ≤ 1 ∨ ((B : Set V) ∩ U).Nonempty := by
  have hsf : IsStarForest G linV ord (starForestOfFam G linV ord π fam) := by
    rw [← coe_starForestSigmaEquiv G linV ord ⟨π, fam⟩]
    exact (starForestSigmaEquiv G linV ord ⟨π, fam⟩).2
  rw [isStarForestOn_iff]
  refine (and_iff_right hsf).trans ?_
  constructor
  · intro hC B hB
    obtain ⟨x, hxB⟩ := π.nonempty_of_mem_parts hB
    let C := (SimpleGraph.fromEdgeSet (starForestOfFam G linV ord π fam)).connectedComponentMk x
    have hsupp : C.supp = (B : Set V) := by
      ext z; change _ = _ ↔ z ∈ B
      rw [ConnectedComponent.eq, reachable_starForestOfFam_iff π fam z x,
        ← π.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ x),
        π.part_eq_of_mem hB hxB]
    rcases hC C with hsub | hne
    · rw [hsupp] at hsub
      exact Or.inl (Finset.card_le_one.mpr fun a ha b hb ↦ hsub ha hb)
    · rw [hsupp] at hne; exact Or.inr hne
  · intro hB C
    obtain ⟨x, hxC⟩ := C.nonempty_supp
    let B := π.part x
    have hBm : B ∈ π.parts := π.part_mem.mpr (Finset.mem_univ x)
    have hsupp : C.supp = (B : Set V) := by
      ext z; rw [← hxC]
      change _ = _ ↔ z ∈ π.part x
      rw [ConnectedComponent.eq, reachable_starForestOfFam_iff π fam z x]
      exact (π.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ x)).symm
    rw [hsupp]
    rcases hB B hBm with hle | hne
    · exact Or.inl fun a ha b hb ↦ Finset.card_le_one.mp hle a ha b hb
    · exact Or.inr hne

private lemma exists_adj_starForestOfFam_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {linV : LinearOrder V} {ord : LinearOrder (Sym2 V)}
    (π : Finpartition (Finset.univ : Finset V))
    (fam : ∀ B : π.parts, starForestBlockAO G linV π B) (u : V) :
    (∃ w, (SimpleGraph.fromEdgeSet (starForestOfFam G linV ord π fam)).Adj u w) ↔
      2 ≤ (π.part u).card := by
  refine ⟨fun ⟨w, hadj⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · have hw : w ∈ π.part u := by
      rw [π.mem_part_iff_part_eq_part (Finset.mem_univ w) (Finset.mem_univ u),
        ← reachable_starForestOfFam_iff π fam w u]
      exact hadj.symm.reachable
    exact Finset.one_lt_card.mpr ⟨u, π.mem_part (Finset.mem_univ u), w, hw, hadj.ne⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    obtain ⟨z, hz, hzu⟩ : ∃ z ∈ π.part u, z ≠ u := by
      by_cases hau : a = u
      · exact ⟨b, hb, fun hbu ↦ hab (hau.trans hbu.symm)⟩
      · exact ⟨a, ha, hau⟩
    have hrz : (SimpleGraph.fromEdgeSet (starForestOfFam G linV ord π fam)).Reachable u z := by
      rw [reachable_starForestOfFam_iff π fam u z]
      exact (π.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ u)).mp hz |>.symm
    obtain ⟨p⟩ := hrz
    cases p with
    | nil => exact (hzu rfl).elim
    | @cons _ w _ hadj _ => exact ⟨w, hadj⟩

private lemma sum_ite_eq_finsum_subtype {α : Type*} [Fintype α] (Q : α → Prop) [DecidablePred Q]
    (g : α → ℝ) :
    (∑ a : α, if Q a then g a else 0) = ∑ᶠ a : {a : α // Q a}, g a.1 := by
  classical
  let _ : Fintype {a : α // Q a} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  let e : {a : α // Q a} ≃ Finset.univ.filter Q :=
    { toFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩⟩
      invFun := fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort (Finset.univ.filter Q)]
  exact (e.sum_comp fun x ↦ g x.1).symm

private lemma finsum_le_sum_of_injective {α β : Type*} [Finite α] [Fintype β]
    {f : α → ℝ} {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) (emb : α → β) (hinj : Function.Injective emb)
    (hle : ∀ a, f a ≤ g (emb a)) :
    (∑ᶠ a : α, f a) ≤ ∑ b : β, g b := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype]
  calc (∑ a : α, f a)
      ≤ ∑ a : α, g (emb a) := Finset.sum_le_sum fun a _ ↦ hle a
    _ = ∑ b ∈ Finset.univ.map ⟨emb, hinj⟩, g b :=
          (Finset.sum_map Finset.univ ⟨emb, hinj⟩ g).symm
    _ ≤ ∑ b : β, g b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ ↦ hg b

private lemma finsum_starForest_filter_eq_sum_finpartition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (linV : LinearOrder V) (ord : LinearOrder (Sym2 V))
    (P : Set (Sym2 V) → Prop) (hP_sf : ∀ ⦃F⦄, P F → IsStarForest G linV ord F)
    (Q : Finpartition (Finset.univ : Finset V) → Prop)
    (hPQ : ∀ (π : Finpartition (Finset.univ : Finset V))
      (fam : ∀ B : π.parts, starForestBlockAO G linV π B),
      P (starForestOfFam G linV ord π fam) ↔ Q π)
    (y : ℝ) :
    (∑ᶠ F : {F : Set (Sym2 V) // P F}, y ^ F.1.ncard) =
      ∑ᶠ π : {π : Finpartition (Finset.univ : Finset V) // Q π},
        ∏ B ∈ π.1.parts.attach,
          ((G.induce (B.1 : Set V)).uniqueSourceAOCount
            ⟨@Finset.min' V linV B.1 (π.1.nonempty_of_mem_parts B.2),
              @Finset.min'_mem V linV B.1 (π.1.nonempty_of_mem_parts B.2)⟩ : ℝ) *
            y ^ (B.1.card - 1) := by
  classical
  let _ : Fintype {F : Set (Sym2 V) // P F} := Fintype.ofFinite _
  let _ : Fintype {F : Set (Sym2 V) // IsStarForest G linV ord F} := Fintype.ofFinite _
  let _ (π : Finpartition (Finset.univ : Finset V)) (B : π.parts) :
      Fintype (starForestBlockAO G linV π B) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hsum_sub : (∑ F : {F : Set (Sym2 V) // P F}, y ^ F.1.ncard) =
      ∑ F : {F : Set (Sym2 V) // IsStarForest G linV ord F},
        if P F.1 then y ^ F.1.ncard else 0 := by
    let filt := Finset.univ.filter (fun F : {F : Set (Sym2 V) // IsStarForest G linV ord F} ↦ P F.1)
    let eqvSub : {F : Set (Sym2 V) // P F} ≃ filt :=
      { toFun := fun F ↦ ⟨⟨F.1, hP_sf F.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.2⟩⟩
        invFun := fun F ↦ ⟨F.1.1, (Finset.mem_filter.mp F.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_filter, ← Finset.sum_coe_sort filt]
    exact eqvSub.sum_comp fun x ↦ y ^ x.1.1.ncard
  rw [hsum_sub, ← (starForestSigmaEquiv G linV ord).sum_comp, Fintype.sum_sigma,
    ← sum_ite_eq_finsum_subtype Q (fun π : Finpartition (Finset.univ : Finset V) ↦
      ∏ B ∈ π.parts.attach,
        ((G.induce (B.1 : Set V)).uniqueSourceAOCount
          ⟨@Finset.min' V linV B.1 (π.nonempty_of_mem_parts B.2),
            @Finset.min'_mem V linV B.1 (π.nonempty_of_mem_parts B.2)⟩ : ℝ) *
          y ^ (B.1.card - 1))]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hiff : ∀ fam : ∀ B : π.parts, starForestBlockAO G linV π B,
      (if P ((starForestSigmaEquiv G linV ord ⟨π, fam⟩).1) then
        y ^ ((starForestSigmaEquiv G linV ord ⟨π, fam⟩).1).ncard else 0) =
        if Q π then y ^ (∑ B ∈ π.parts, (B.card - 1)) else 0 := fun fam ↦ by
    rw [coe_starForestSigmaEquiv, hPQ π fam, ncard_starForestOfFam π fam]
  simp_rw [hiff]
  split_ifs with hQ
  · simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.sum_attach π.parts fun B ↦ B.card - 1]
    congr 1
    rw [Nat.cast_prod, Finset.attach_eq_univ]
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    rw [uniqueSourceAOCount_def, Nat.card_eq_fintype_card]
  · simp

private lemma block_factor_eq_one_of_card_le_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (linV : LinearOrder V) (π : Finpartition (Finset.univ : Finset V)) (B : π.parts)
    (hle : B.1.card ≤ 1) (y : ℝ) :
    ((G.induce (B.1 : Set V)).uniqueSourceAOCount
        ⟨@Finset.min' V linV B.1 (π.nonempty_of_mem_parts B.2),
          @Finset.min'_mem V linV B.1 (π.nonempty_of_mem_parts B.2)⟩ : ℝ) *
      y ^ (B.1.card - 1) = 1 := by
  let _ : Subsingleton (B.1 : Set V) :=
    ⟨fun a b ↦ Subtype.ext (Finset.card_le_one.mp hle a.1 a.2 b.1 b.2)⟩
  rw [uniqueSourceAOCount_of_subsingleton, show B.1.card - 1 = 0 by omega]; simp

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hgt : 0 ≤ ∏ i ∈ t, g i :=
      (Finset.prod_nonneg hft).trans (ih hft hfgt)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (hfa.trans hfga)

private lemma prod_subset_one_le_real {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) {f : ι → ℝ}
    (hf0 : ∀ i ∈ t, 0 ≤ f i) (hf1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  classical
  have hrew : (∏ i ∈ s, f i) = ∏ i ∈ t, if i ∈ s then f i else 1 := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hst]
  rw [hrew]
  refine prod_le_prod_real t (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · split_ifs
    · exact hf0 i hi
    · exact zero_le_one
  · split_ifs with his
    · exact le_rfl
    · exact hf1 i hi his

private def validStarPart [Fintype V] [DecidableEq V] (S : Finset V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ B ∈ π.parts, B.card ≤ 1 ∨ (B ∩ S).Nonempty

private noncomputable def assignStarBlock [Fintype V] [DecidableEq V] (linV : LinearOrder V)
    (S : Finset V) (π : {π : Finpartition (Finset.univ : Finset V) // validStarPart S π}) :
    (s : S) → {B : Finset V // s.1 ∈ B} := fun s ↦
  if (@Finset.min' V linV (π.1.part s.1 ∩ S)
      ⟨s.1, Finset.mem_inter.mpr ⟨π.1.mem_part (Finset.mem_univ s.1), s.2⟩⟩) = s.1
  then ⟨π.1.part s.1, π.1.mem_part (Finset.mem_univ s.1)⟩
  else ⟨{s.1}, Finset.mem_singleton_self s.1⟩

private lemma assignStarBlock_injective [Fintype V] [DecidableEq V] (linV : LinearOrder V)
    (S : Finset V) :
    Function.Injective (assignStarBlock linV S) := by
  classical
  have hrec : ∀ (π : {π : Finpartition (Finset.univ : Finset V) // validStarPart S π})
      (x z : V),
      π.1.part x = π.1.part z ↔
        x = z ∨ ∃ s : S, x ∈ (assignStarBlock linV S π s).1 ∧
          z ∈ (assignStarBlock linV S π s).1 := by
    intro π x z; constructor
    · intro hxz
      by_cases heq : x = z
      · exact Or.inl heq
      · refine Or.inr ?_
        let B := π.1.part x
        have hBm : B ∈ π.1.parts := π.1.part_mem.mpr (Finset.mem_univ x)
        have hxB : x ∈ B := π.1.mem_part (Finset.mem_univ x)
        have hzB : z ∈ B := by dsimp [B]; rw [hxz]; exact π.1.mem_part (Finset.mem_univ z)
        have h2 : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨x, hxB, z, hzB, heq⟩
        have hne_inter : (B ∩ S).Nonempty := (π.2 B hBm).resolve_left (by omega)
        let r := @Finset.min' V linV (B ∩ S) hne_inter
        have hr_mem : r ∈ B ∩ S := @Finset.min'_mem V linV (B ∩ S) hne_inter
        obtain ⟨hrB, hrS⟩ := Finset.mem_inter.mp hr_mem
        have hpart_r : π.1.part r = B := π.1.part_eq_of_mem hBm hrB
        refine ⟨⟨r, hrS⟩, ?_⟩
        have hassign_r : (assignStarBlock linV S π ⟨r, hrS⟩).1 = B := by
          have hne_r : (π.1.part r ∩ S).Nonempty :=
            ⟨r, Finset.mem_inter.mpr ⟨π.1.mem_part (Finset.mem_univ r), hrS⟩⟩
          have hmin_eq : @Finset.min' V linV (π.1.part r ∩ S) hne_r = r := by
            apply @le_antisymm V linV.toPartialOrder
            · exact @Finset.min'_le V linV (π.1.part r ∩ S) r
                (Finset.mem_inter.mpr ⟨π.1.mem_part (Finset.mem_univ r), hrS⟩)
            · exact @Finset.min'_le V linV (B ∩ S)
                (@Finset.min' V linV (π.1.part r ∩ S) hne_r)
                (by rw [← hpart_r]; exact @Finset.min'_mem V linV _ hne_r)
          dsimp only [assignStarBlock]
          split_ifs with hif
          · exact hpart_r
          · exact absurd hmin_eq hif
        rw [hassign_r]; exact ⟨hxB, hzB⟩
    · rintro (rfl | ⟨s, hxs, hzs⟩)
      · rfl
      · dsimp only [assignStarBlock] at hxs hzs
        split_ifs at hxs hzs
        · have hx' :=
            (π.1.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ s.1)).mp hxs
          exact hx'.trans
            ((π.1.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ s.1)).mp hzs).symm
        · rw [Finset.mem_singleton.mp hxs, Finset.mem_singleton.mp hzs]
  intro π₁ π₂ heq
  apply Subtype.ext; refine finpartition_eq_of_part_eq fun x ↦ ?_
  ext z
  rw [π₁.1.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ x),
    π₂.1.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ x),
    hrec π₁ z x, hrec π₂ z x, heq]

private lemma partition_prod_le_assignStarBlock [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) (S : Finset V) {y : ℝ} (hy : 0 ≤ y)
    (π : {π : Finpartition (Finset.univ : Finset V) // validStarPart S π}) :
    (∏ B ∈ π.1.parts.attach,
      ((G.induce (B.1 : Set V)).uniqueSourceAOCount
        ⟨@Finset.min' V linV B.1 (π.1.nonempty_of_mem_parts B.2),
          @Finset.min'_mem V linV B.1 (π.1.nonempty_of_mem_parts B.2)⟩ : ℝ) *
        y ^ (B.1.card - 1)) ≤
      ∏ s : S, ∑ T ∈ stableSpanningFinset G s.1 (assignStarBlock linV S π s).1,
        y ^ T.1.ncard := by
  classical
  have hv : validStarPart S π.1 := π.2
  let fB (B : π.1.parts) : ℝ :=
    ((G.induce (B.1 : Set V)).uniqueSourceAOCount
      ⟨@Finset.min' V linV B.1 (π.1.nonempty_of_mem_parts B.2),
        @Finset.min'_mem V linV B.1 (π.1.nonempty_of_mem_parts B.2)⟩ : ℝ) *
      y ^ (B.1.card - 1)
  let gS (s : S) : ℝ :=
    ∑ T ∈ stableSpanningFinset G s.1 (assignStarBlock linV S π s).1, y ^ T.1.ncard
  let bigParts : Finset π.1.parts := Finset.univ.filter fun B : π.1.parts ↦ 2 ≤ B.1.card
  have hprod_big : (∏ B ∈ π.1.parts.attach, fB B) = ∏ B ∈ bigParts, fB B := by
    rw [Finset.attach_eq_univ]
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun B _ hnot ↦ ?_
    have hle1 : B.1.card ≤ 1 := by
      simp only [bigParts, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; omega
    exact block_factor_eq_one_of_card_le_one G linV π.1 B hle1 y
  rw [hprod_big]
  let toS : {B : π.1.parts // B ∈ bigParts} → S := fun B ↦
    have hne_i : (B.1.1 ∩ S).Nonempty :=
      (hv B.1.1 B.1.2).resolve_left (by have := (Finset.mem_filter.mp B.2).2; omega)
    ⟨@Finset.min' V linV (B.1.1 ∩ S) hne_i,
      (Finset.mem_inter.mp (@Finset.min'_mem V linV (B.1.1 ∩ S) hne_i)).2⟩
  have htoS_part : ∀ B : {B : π.1.parts // B ∈ bigParts}, π.1.part (toS B).1 = B.1.1 := fun B ↦ by
    have hne_i : (B.1.1 ∩ S).Nonempty :=
      (hv B.1.1 B.1.2).resolve_left (by have := (Finset.mem_filter.mp B.2).2; omega)
    exact π.1.part_eq_of_mem B.1.2
      (Finset.mem_inter.mp (@Finset.min'_mem V linV (B.1.1 ∩ S) hne_i)).1
  have htoS_assign : ∀ B : {B : π.1.parts // B ∈ bigParts},
      (assignStarBlock linV S π (toS B)).1 = B.1.1 := by
    intro B
    have hne_toS : (π.1.part (toS B).1 ∩ S).Nonempty :=
      ⟨(toS B).1, Finset.mem_inter.mpr ⟨π.1.mem_part (Finset.mem_univ _), (toS B).2⟩⟩
    have hmin_eq : @Finset.min' V linV (π.1.part (toS B).1 ∩ S) hne_toS = (toS B).1 := by
      apply @le_antisymm V linV.toPartialOrder
      · exact @Finset.min'_le V linV (π.1.part (toS B).1 ∩ S) (toS B).1
          (Finset.mem_inter.mpr ⟨π.1.mem_part (Finset.mem_univ _), (toS B).2⟩)
      · exact @Finset.min'_le V linV (B.1.1 ∩ S)
          (@Finset.min' V linV (π.1.part (toS B).1 ∩ S) hne_toS)
          (by rw [← htoS_part B]; exact @Finset.min'_mem V linV _ hne_toS)
    dsimp only [assignStarBlock]
    split_ifs with hif
    · exact htoS_part B
    · exact absurd hmin_eq hif
  have htoS_inj : Function.Injective toS := fun B₁ B₂ h ↦ by
    apply Subtype.ext; apply Subtype.ext
    rw [← htoS_part B₁, ← htoS_part B₂, h]
  let embS : {B : π.1.parts // B ∈ bigParts} ↪ S := ⟨toS, htoS_inj⟩
  have h1_le_gS : ∀ s : S, s ∉ Finset.univ.map embS → 1 ≤ gS s := fun s hs_not ↦ by
    by_cases hmin_s : @Finset.min' V linV (π.1.part s.1 ∩ S)
        ⟨s.1, Finset.mem_inter.mpr ⟨π.1.mem_part (Finset.mem_univ s.1), s.2⟩⟩ = s.1
    · have hcard_le1 : (π.1.part s.1).card ≤ 1 := by
        by_contra! hgt1
        let Bp : π.1.parts := ⟨π.1.part s.1, π.1.part_mem.mpr (Finset.mem_univ s.1)⟩
        have hBp_big : Bp ∈ bigParts := Finset.mem_filter.mpr ⟨Finset.mem_univ Bp, hgt1⟩
        refine hs_not (Finset.mem_map.mpr ⟨⟨Bp, hBp_big⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
        exact hmin_s
      have hsing : π.1.part s.1 = {s.1} :=
        Finset.Subset.antisymm
          (fun z hz ↦ Finset.mem_singleton.mpr
            (Finset.card_le_one.mp hcard_le1 z hz s.1 (π.1.mem_part (Finset.mem_univ s.1))))
          (Finset.singleton_subset_iff.mpr (π.1.mem_part (Finset.mem_univ s.1)))
      have hass : (assignStarBlock linV S π s).1 = {s.1} := by
        dsimp only [assignStarBlock]; split_ifs with hif
        · exact hsing
        · exact absurd hmin_s hif
      dsimp only [gS]; rw [hass, sum_stableSpanningFinset_singleton]
    · have hass : (assignStarBlock linV S π s).1 = {s.1} := by
        dsimp only [assignStarBlock]; split_ifs with hif
        · exact absurd hif hmin_s
        · rfl
      dsimp only [gS]; rw [hass, sum_stableSpanningFinset_singleton]
  calc ∏ B ∈ bigParts, fB B
      = ∏ B : {B : π.1.parts // B ∈ bigParts}, fB B.1 := by
          rw [← Finset.prod_coe_sort bigParts fB]
    _ ≤ ∏ B : {B : π.1.parts // B ∈ bigParts}, gS (embS B) := by
          refine prod_le_prod_real Finset.univ
            (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _)) fun B _ ↦ ?_
          change fB B.1 ≤ gS (toS B)
          dsimp only [fB, gS]
          rw [htoS_assign B]
          exact uniqueSourceAOCount_mul_pow_le_sum_stableSpanning G ord
            (htoS_part B ▸ π.1.mem_part (Finset.mem_univ (toS B).1)) _ hy
    _ = ∏ s ∈ Finset.univ.map embS, gS s := (Finset.prod_map Finset.univ embS gS).symm
    _ ≤ ∏ s : S, gS s :=
          prod_subset_one_le_real (Finset.subset_univ _)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hy _)
            fun s _ hs_not ↦ h1_le_gS s hs_not

/-- Rooted $\star$-forest-to-stable-tree product inequality: for every finite vertex subset
`S : Finset V` and `0 ≤ y`,
$\sum_{F \in \mathcal{F}^\star_{G, S}} y^{|F|} \le \prod_{s \in S} S_{G, s}(y)$. -/
theorem finsum_isStarForestOn_le_prod_stableRootedTreeGenFun [Finite V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) (S : Finset V) {y : ℝ} (hy : 0 ≤ y) :
    (∑ᶠ F : {F : Set (Sym2 V) // IsStarForestOn G linV ord (S : Set V) F}, y ^ F.1.ncard) ≤
      ∏ s ∈ S, stableRootedTreeGenFun G s y := by
  cases nonempty_fintype V; classical
  have hfilter := finsum_starForest_filter_eq_sum_finpartition G linV ord
    (IsStarForestOn G linV ord (S : Set V)) (fun _ h ↦ h.1) (validStarPart S)
    (fun π fam ↦ (isStarForestOn_starForestOfFam_iff π fam).trans <|
      forall₂_congr fun B _ ↦ or_congr_right <| by
        rw [← Finset.coe_inter, Finset.coe_nonempty]) y
  have hrhs : (∏ s ∈ S, stableRootedTreeGenFun G s y) =
      ∑ A : ((s : S) → {B : Finset V // s.1 ∈ B}),
        ∏ s : S, ∑ T ∈ stableSpanningFinset G s.1 (A s).1, y ^ T.1.ncard := by
    rw [← Finset.prod_coe_sort S fun s ↦ stableRootedTreeGenFun G s y]
    simp_rw [stableRootedTreeGenFun_eq_sum_stableSpanning]
    exact Fintype.prod_sum fun (s : S) (B : {B : Finset V // s.1 ∈ B}) ↦
      ∑ T ∈ stableSpanningFinset G s.1 B.1, y ^ T.1.ncard
  rw [hfilter, hrhs]
  exact finsum_le_sum_of_injective
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hy _)
    (assignStarBlock linV S) (assignStarBlock_injective linV S)
    (partition_prod_le_assignStarBlock G linV ord S hy)

private def validPairPart [Fintype V] [DecidableEq V] (u₁ u₂ : V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  (∀ B ∈ π.parts, B.card ≤ 1 ∨ ((B : Set V) ∩ {u₁, u₂}).Nonempty) ∧
    2 ≤ (π.part u₂).card

private noncomputable def assignPairBlock [Fintype V] [DecidableEq V] (u₁ u₂ : V)
    (π : {π : Finpartition (Finset.univ : Finset V) // validPairPart u₁ u₂ π}) :
    {A₁ : Finset V // u₁ ∈ A₁} × {A₂ : Finset V // u₂ ∈ A₂ ∧ 2 ≤ A₂.card} :=
  by classical exact
    (if u₂ ∈ π.1.part u₁ then ⟨{u₁}, Finset.mem_singleton_self u₁⟩
      else ⟨π.1.part u₁, π.1.mem_part (Finset.mem_univ u₁)⟩,
     ⟨π.1.part u₂, π.1.mem_part (Finset.mem_univ u₂), π.2.2⟩)

private lemma assignPairBlock_injective [Fintype V] [DecidableEq V] (u₁ u₂ : V) :
    Function.Injective (assignPairBlock u₁ u₂) := by
  classical
  have hrec₂ : ∀ (π : {π : Finpartition (Finset.univ : Finset V) // validPairPart u₁ u₂ π})
      (x z : V),
      π.1.part x = π.1.part z ↔
        x = z ∨ (x ∈ (assignPairBlock u₁ u₂ π).1.1 ∧ z ∈ (assignPairBlock u₁ u₂ π).1.1) ∨
          (x ∈ (assignPairBlock u₁ u₂ π).2.1 ∧ z ∈ (assignPairBlock u₁ u₂ π).2.1) := by
    intro π x z; constructor
    · intro hxz
      by_cases heq : x = z
      · exact Or.inl heq
      · refine Or.inr ?_
        let B := π.1.part x
        have hBm : B ∈ π.1.parts := π.1.part_mem.mpr (Finset.mem_univ x)
        have hxB : x ∈ B := π.1.mem_part (Finset.mem_univ x)
        have hzB : z ∈ B := by dsimp [B]; rw [hxz]; exact π.1.mem_part (Finset.mem_univ z)
        have h2 : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨x, hxB, z, hzB, heq⟩
        obtain ⟨w, hwB, hwU⟩ := (π.2.1 B hBm).resolve_left (by omega)
        rcases hwU with hw₁ | hw₂
        · rw [hw₁] at hwB
          have hpart₁ : π.1.part u₁ = B := π.1.part_eq_of_mem hBm hwB
          by_cases hu₂_in : u₂ ∈ π.1.part u₁
          · have hpart₂ : π.1.part u₂ = B :=
              π.1.part_eq_of_mem hBm (hpart₁ ▸ hu₂_in)
            exact Or.inr (show x ∈ π.1.part u₂ ∧ z ∈ π.1.part u₂ from
              ⟨hpart₂.symm ▸ hxB, hpart₂.symm ▸ hzB⟩)
          · refine Or.inl ?_
            dsimp only [assignPairBlock]
            split_ifs
            dsimp only
            rw [hpart₁]
            exact ⟨hxB, hzB⟩
        · rw [Set.mem_singleton_iff.mp hw₂] at hwB
          have hpart₂ : π.1.part u₂ = B := π.1.part_eq_of_mem hBm hwB
          exact Or.inr (show x ∈ π.1.part u₂ ∧ z ∈ π.1.part u₂ from
            ⟨hpart₂.symm ▸ hxB, hpart₂.symm ▸ hzB⟩)
    · rintro (rfl | ⟨hx₁, hz₁⟩ | ⟨hx₂, hz₂⟩)
      · rfl
      · dsimp only [assignPairBlock] at hx₁ hz₁
        split_ifs at hx₁ hz₁
        · rw [Finset.mem_singleton.mp hx₁, Finset.mem_singleton.mp hz₁]
        · have hx₁' :=
            (π.1.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ u₁)).mp hx₁
          exact hx₁'.trans
            ((π.1.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ u₁)).mp hz₁).symm
      · have hx₂' :=
          (π.1.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ u₂)).mp hx₂
        exact hx₂'.trans
          ((π.1.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ u₂)).mp hz₂).symm
  intro π₁ π₂ heq
  apply Subtype.ext; refine finpartition_eq_of_part_eq fun x ↦ ?_
  ext z
  rw [π₁.1.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ x),
    π₂.1.mem_part_iff_part_eq_part (Finset.mem_univ z) (Finset.mem_univ x),
    hrec₂ π₁ z x, hrec₂ π₂ z x, heq]

private lemma partition_prod_le_assignPairBlock [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) (u₁ u₂ : V) {y : ℝ} (hy : 0 ≤ y)
    (π : {π : Finpartition (Finset.univ : Finset V) // validPairPart u₁ u₂ π}) :
    (∏ B ∈ π.1.parts.attach,
      ((G.induce (B.1 : Set V)).uniqueSourceAOCount
        ⟨@Finset.min' V linV B.1 (π.1.nonempty_of_mem_parts B.2),
          @Finset.min'_mem V linV B.1 (π.1.nonempty_of_mem_parts B.2)⟩ : ℝ) *
        y ^ (B.1.card - 1)) ≤
      (∑ T ∈ stableSpanningFinset G u₁ (assignPairBlock u₁ u₂ π).1.1, y ^ T.1.ncard) *
        (∑ T ∈ stableSpanningFinset G u₂ (assignPairBlock u₁ u₂ π).2.1, y ^ T.1.ncard) := by
  classical
  have hv_parts := π.2.1
  let fB (B : π.1.parts) : ℝ :=
    ((G.induce (B.1 : Set V)).uniqueSourceAOCount
      ⟨@Finset.min' V linV B.1 (π.1.nonempty_of_mem_parts B.2),
        @Finset.min'_mem V linV B.1 (π.1.nonempty_of_mem_parts B.2)⟩ : ℝ) *
      y ^ (B.1.card - 1)
  let B₂ : π.1.parts := ⟨π.1.part u₂, π.1.part_mem.mpr (Finset.mem_univ u₂)⟩
  by_cases hu₂_in : u₂ ∈ π.1.part u₁
  · have hpart_eq : π.1.part u₁ = π.1.part u₂ :=
      (π.1.mem_part_iff_part_eq_part (Finset.mem_univ u₂) (Finset.mem_univ u₁)).mp hu₂_in |>.symm
    have hprod_single : (∏ B ∈ π.1.parts.attach, fB B) = fB B₂ := by
      rw [Finset.attach_eq_univ]
      refine Finset.prod_eq_single B₂ (fun B _ hneB₂ ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ B₂)).elim)
      have hle1 : B.1.card ≤ 1 := by
        rcases hv_parts B.1 B.2 with hle | ⟨w, hwB, hwU⟩
        · exact hle
        · exfalso; refine hneB₂ (Subtype.ext ?_)
          rcases hwU with rfl | rfl
          · exact (π.1.part_eq_of_mem B.2 hwB).symm.trans hpart_eq
          · exact (π.1.part_eq_of_mem B.2 hwB).symm
      exact block_factor_eq_one_of_card_le_one G linV π.1 B hle1 y
    rw [hprod_single]
    have hass₁ : (assignPairBlock u₁ u₂ π).1.1 = {u₁} := by
      dsimp only [assignPairBlock]; split_ifs; rfl
    rw [hass₁, sum_stableSpanningFinset_singleton, one_mul]
    exact uniqueSourceAOCount_mul_pow_le_sum_stableSpanning G ord
      (π.1.mem_part (Finset.mem_univ u₂)) _ hy
  · let B₁ : π.1.parts := ⟨π.1.part u₁, π.1.part_mem.mpr (Finset.mem_univ u₁)⟩
    have hB₁₂_ne : B₁ ≠ B₂ := fun h ↦ by
      have hval : π.1.part u₁ = π.1.part u₂ := congrArg Subtype.val h
      exact hu₂_in (hval.symm ▸ π.1.mem_part (Finset.mem_univ u₂))
    have hprod_pair : (∏ B ∈ π.1.parts.attach, fB B) = fB B₁ * fB B₂ := by
      rw [Finset.attach_eq_univ, ← Finset.prod_pair hB₁₂_ne]
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun B _ hnot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hle1 : B.1.card ≤ 1 := by
        rcases hv_parts B.1 B.2 with hle | ⟨w, hwB, hwU⟩
        · exact hle
        · exfalso
          rcases hwU with hw₁ | hw₂
          · rw [hw₁] at hwB
            exact hnot.1 (Subtype.ext (π.1.part_eq_of_mem B.2 hwB).symm)
          · rw [Set.mem_singleton_iff.mp hw₂] at hwB
            exact hnot.2 (Subtype.ext (π.1.part_eq_of_mem B.2 hwB).symm)
      exact block_factor_eq_one_of_card_le_one G linV π.1 B hle1 y
    rw [hprod_pair]
    have hass₁ : (assignPairBlock u₁ u₂ π).1.1 = π.1.part u₁ := by
      dsimp only [assignPairBlock]; split_ifs; rfl
    rw [hass₁]
    exact mul_le_mul
      (uniqueSourceAOCount_mul_pow_le_sum_stableSpanning G ord
        (π.1.mem_part (Finset.mem_univ u₁)) _ hy)
      (uniqueSourceAOCount_mul_pow_le_sum_stableSpanning G ord
        (π.1.mem_part (Finset.mem_univ u₂)) _ hy)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _))
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hy _)

/-- Two-vertex refined product inequality: for `u₁ ≠ u₂` and `0 ≤ y`, summing `y ^ F.ncard` over
rooted $\star$-forests `F` on `{u₁, u₂}` in which `u₂` has at least one incident edge in `F` is at
most $S_{G, u_1}(y) \cdot (S_{G, u_2}(y) - 1)$ (covering both disjoint components and single merged
components containing `{u₁, u₂}`). -/
theorem finsum_isStarForestOn_pair_nontrivial_right_le [Finite V] (G : SimpleGraph V)
    (linV : LinearOrder V) (ord : LinearOrder (Sym2 V)) {u₁ u₂ : V} (_hne : u₁ ≠ u₂)
    {y : ℝ} (hy : 0 ≤ y) :
    (∑ᶠ F : {F : Set (Sym2 V) // IsStarForestOn G linV ord {u₁, u₂} F ∧
        ∃ w, (SimpleGraph.fromEdgeSet F).Adj u₂ w}, y ^ F.1.ncard) ≤
      stableRootedTreeGenFun G u₁ y * (stableRootedTreeGenFun G u₂ y - 1) := by
  cases nonempty_fintype V; classical
  have hfilter := finsum_starForest_filter_eq_sum_finpartition G linV ord
    (fun F ↦ IsStarForestOn G linV ord {u₁, u₂} F ∧ ∃ w, (SimpleGraph.fromEdgeSet F).Adj u₂ w)
    (fun _ h ↦ h.1.1) (validPairPart u₁ u₂)
    (fun π fam ↦ and_congr (isStarForestOn_starForestOfFam_iff π fam)
      (exists_adj_starForestOfFam_iff π fam u₂)) y
  rw [hfilter, stableRootedTreeGenFun_eq_sum_stableSpanning G u₁ y,
    stableRootedTreeGenFun_sub_one_eq_sum_stableSpanning G u₂ y, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type'
      (fun (a : {A₁ : Finset V // u₁ ∈ A₁}) (b : {A₂ : Finset V // u₂ ∈ A₂ ∧ 2 ≤ A₂.card}) ↦
        (∑ T ∈ stableSpanningFinset G u₁ a.1, y ^ T.1.ncard) *
          (∑ T ∈ stableSpanningFinset G u₂ b.1, y ^ T.1.ncard))]
  exact finsum_le_sum_of_injective
    (fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hy _)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hy _))
    (assignPairBlock u₁ u₂) (assignPairBlock_injective u₁ u₂)
    (partition_prod_le_assignPairBlock G linV ord u₁ u₂ hy)

end ProductBounds

end Papers.arxiv_2505_04366
