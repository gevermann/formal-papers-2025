module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bonnie Jacob, "Well-failed graphs",
   arXiv:2501.19357, https://arxiv.org/abs/2501.19357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19357.Basic

/-!
# Leafy Graphs, Pendent Paths, and Generalized Star Colorings

Formalization of Section 3 (Part 1a) of Bonnie C. Jacob, *Well-failed graphs*
(`arXiv:2501.19357v1`):

1. **Leafy graphs**: `IsLeafy`, isomorphism invariance, `IsLeafy.isWellFailed`, and
   `IsLeafy.isWellForced`.
2. **High-degree vertices, pendent paths, and generalized stars**: `IsHighDegree`,
   `IsGeneralizedStar`, `IsPendentPath`, `legStandardWhiteSet`, `standardTwoLegWhiteSet`,
   `isMinimalFort_standardTwoLegWhiteSet`, `adjustedGenStarWhiteSet`, and
   `IsGeneralizedStar.isMinimalFort_adjustedGenStarWhiteSet`.

All results are proved under standard Lean axioms.

## Source correspondence

`arXiv:2501.19357v1` (`notes_on_well_failed_15.tex`, Section 3, lines 263–338):
- Definition 3.1 & Theorem 3.2 (`\label{thm:leafy}`, lines 267–310): `IsLeafy`,
  `IsLeafy.isWellFailed`, `IsLeafy.isWellForced`.
- Generalized stars & Propositions 3.3–3.4 (`\label{lem:standardgenstar}`,
  lines 314–338): `IsHighDegree`, `IsGeneralizedStar`, `IsPendentPath`, `standardTwoLegWhiteSet`,
  `isMinimalFort_standardTwoLegWhiteSet`, `adjustedGenStarWhiteSet`,
  `IsGeneralizedStar.isMinimalFort_adjustedGenStarWhiteSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_19357

open SimpleGraph

/-! ### 1. Leafy Graphs -/

section Leafy

variable {V W : Type*}

/-- A graph `G` is **leafy** if every non-leaf vertex of `G` has a double pendant (at least two
distinct leaf neighbors). -/
def IsLeafy (G : SimpleGraph V) : Prop := ∀ v : V, ¬ G.IsLeaf v → HasDoublePendant G v

lemma isLeafy_def (G : SimpleGraph V) :
    IsLeafy G = ∀ v : V, ¬ G.IsLeaf v → HasDoublePendant G v := rfl

@[simp, grind =] lemma isLeafy_iff (G : SimpleGraph V) :
    IsLeafy G ↔ ∀ v : V, ¬ G.IsLeaf v → HasDoublePendant G v := Iff.rfl

/-- Graph isomorphisms preserve the `IsLeafy` property. -/
theorem isLeafy_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsLeafy G ↔ IsLeafy H := by
  refine ⟨fun hG w hnw ↦ ?_, fun hH v hnv ↦ ?_⟩
  · have hns : ¬ G.IsLeaf (e.symm w) := fun hl ↦ hnw (by simpa using (e.isLeaf_iff _).mp hl)
    simpa using (hasDoublePendant_iff_of_iso e (e.symm w)).mp (hG (e.symm w) hns)
  · exact (hasDoublePendant_iff_of_iso e v).mpr (hH (e v) (mt (e.isLeaf_iff v).mpr hnv))
/-- If a leaf `a` is adjacent to a vertex `v` in a fort `W`, then `a ∈ W`. -/
lemma mem_of_isLeaf_of_adj_mem_of_isFort {G : SimpleGraph V} {W : Set V}
    (hW : IsFort G W) {a v : V} (ha : G.IsLeaf a) (hav : G.Adj a v) (hv : v ∈ W) : a ∈ W :=
  by_contra fun haW ↦ hW.2 a haW ⟨v, ⟨hav, hv⟩, fun _ ⟨hau, _⟩ ↦ ha.eq_of_adj hau hav⟩
private lemma not_mem_of_hasDoublePendant_of_isMinimalFort {G : SimpleGraph V} {W : Set V}
    (hW : IsMinimalFort G W) {v : V} (hv : HasDoublePendant G v) : v ∉ W := by
  intro hvW; obtain ⟨a, b, hab, ⟨hva, ha⟩, ⟨hvb, hb⟩⟩ := hv
  have hdp : AreDoublePendants G a b := ⟨hab, ha, hb, ⟨v, hva, hvb⟩⟩
  rcases ((hdp.eq_pair_of_isMinimalFort hW
    (mem_of_isLeaf_of_adj_mem_of_isFort hW.isFort ha hva.symm hvW)
    (mem_of_isLeaf_of_adj_mem_of_isFort hW.isFort hb hvb.symm hvW)) ▸ hvW :
    v ∈ ({a, b} : Set V)) with rfl | rfl
  exacts [G.ne_of_adj hva rfl, G.ne_of_adj hvb rfl]
private lemma isFort_pair_of_isLeaf_adj {G : SimpleGraph V} {x y : V}
    (hx : G.IsLeaf x) (hy : G.IsLeaf y) (hxy : G.Adj x y) : IsFort G ({x, y} : Set V) :=
  ⟨Set.insert_nonempty x {y}, fun _ hu ⟨_, ⟨huz, hz⟩, _⟩ ↦ hz.elim
    (fun h ↦ hu (Or.inr (hx.eq_of_adj (h ▸ huz.symm) hxy)))
    (fun h ↦ hu (Or.inl (hy.eq_of_adj (h ▸ huz.symm) hxy.symm)))⟩
private lemma ncard_eq_two_of_isMinimalFort_of_isLeafy {G : SimpleGraph V}
    (hG : IsLeafy G) {W : Set V} (hW : IsMinimalFort G W) : W.ncard = 2 := by
  obtain ⟨w, hwW⟩ := hW.nonempty; have hleaf_w : G.IsLeaf w := by_contra fun hnl ↦
    not_mem_of_hasDoublePendant_of_isMinimalFort hW (hG w hnl) hwW
  obtain ⟨v, hwv, huniq_w⟩ := hleaf_w; by_cases hleaf_v : G.IsLeaf v
  · have hvW := mem_of_isLeaf_of_adj_mem_of_isFort hW.isFort hleaf_v hwv.symm hwW
    rw [← hW.eq_of_isFort_subset (isFort_pair_of_isLeaf_adj hleaf_v ⟨v, hwv, huniq_w⟩ hwv.symm)
      (Set.pair_subset hvW hwW), Set.ncard_pair (G.ne_of_adj hwv).symm]
  · have hvW := not_mem_of_hasDoublePendant_of_isMinimalFort hW (hG v hleaf_v)
    obtain ⟨x, hxW, hxw, hvx⟩ := hW.isFort.exists_ne_adj_mem_of_adj hvW hwW hwv.symm
    have hleaf_x : G.IsLeaf x := by_contra fun hnl ↦
      not_mem_of_hasDoublePendant_of_isMinimalFort hW (hG x hnl) hxW
    have hdp : AreDoublePendants G w x := ⟨hxw.symm, ⟨v, hwv, huniq_w⟩, hleaf_x, ⟨v, hwv.symm, hvx⟩⟩
    rw [hdp.eq_pair_of_isMinimalFort hW hwW hxW, Set.ncard_pair hxw.symm]

/-- **Theorem 3.2 (`thm:leafy`)**: Every finite leafy graph is well-failed. -/
theorem IsLeafy.isWellFailed [Finite V] {G : SimpleGraph V} (hG : IsLeafy G) : IsWellFailed G := by
  rw [isWellFailed_iff_forall_isMinimalFort_ncard_eq]; intro W₁ W₂ h₁ h₂
  rw [ncard_eq_two_of_isMinimalFort_of_isLeafy hG h₁,
    ncard_eq_two_of_isMinimalFort_of_isLeafy hG h₂]
private lemma isWellForced_iff_forall_isMinimalZeroForcingSet_ncard_eq [Finite V]
    {G : SimpleGraph V} : IsWellForced G ↔ ∀ S₁ S₂,
      G.IsMinimalZeroForcingSet S₁ → G.IsMinimalZeroForcingSet S₂ → S₁.ncard = S₂.ncard := by
  rw [isWellForced_iff]
  refine ⟨fun h S₁ S₂ h₁ h₂ ↦ le_antisymm ((h S₁ h₁).2 S₂ h₂.1) ((h S₂ h₂).2 S₁ h₁.1),
    fun h S hS ↦ ⟨hS.1, fun T hT ↦ ?_⟩⟩
  obtain ⟨T', hT'T, hT'⟩ := exists_subset_isMinimalZeroForcingSet hT
  exact (h S T' hS hT').trans_le (Set.ncard_le_ncard hT'T (Set.toFinite T))
private lemma inter_nonempty_of_isZeroForcingSet_of_isFort {G : SimpleGraph V} {S W : Set V}
    (hS : G.IsZeroForcingSet S) (hW : IsFort G W) : (S ∩ W).Nonempty := by
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hdisj
  have hsub : ∀ n : ℕ, (G.zeroForcingStep)^[n] S ⊆ Wᶜ := fun n ↦ by
    induction n with
    | zero => exact hdisj.subset_compl_right
    | succ n ih =>
      rw [Function.iterate_succ_apply']; intro v hv hvW
      rcases (G.mem_zeroForcingStep _ v).mp hv with hv' | ⟨u, hu, _, huv, huniq⟩
      · exact ih hv' hvW
      · exact hW.2 u (ih hu) ⟨v, ⟨huv, hvW⟩, fun w ⟨huw, hwW⟩ ↦ huniq w huw fun hw' ↦ ih hw' hwW⟩
  obtain ⟨w, hwW⟩ := hW.nonempty
  obtain ⟨n, hn⟩ := (G.mem_zeroForcingClosure S w).mp (hS ▸ Set.mem_univ w); exact hsub n hn hwW
private lemma isZeroForcingSet_sdiff_of_isLeaf [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsZeroForcingSet S) {x v : V} (hxS : x ∈ S) (hxv_ne : x ≠ v)
    (hlx : G.IsLeaf x) (hxv : G.Adj x v) : G.IsZeroForcingSet (S \ {v}) := by
  have hv_step : v ∈ G.zeroForcingStep (S \ {v}) :=
    (G.mem_zeroForcingStep _ v).mpr (Or.inr ⟨x, ⟨hxS, hxv_ne⟩, fun h ↦ h.2 rfl, hxv,
      fun w hxw _ ↦ hlx.eq_of_adj hxw hxv⟩)
  have hsub : S ⊆ G.zeroForcingStep (S \ {v}) := fun z hz ↦ by
    by_cases hzv : z = v; exacts [hzv ▸ hv_step, G.subset_zeroForcingStep _ ⟨hz, hzv⟩]
  have hcl := (G.zeroForcingClosure_mono hsub).trans
    (G.zeroForcingClosure_mono (G.zeroForcingStep_subset_zeroForcingClosure _))
  rw [G.zeroForcingClosure_idem, hS] at hcl; exact Set.eq_univ_of_univ_subset hcl
private lemma not_mem_of_hasDoublePendant_of_isMinimalZeroForcingSet [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsMinimalZeroForcingSet S)
    {v : V} (hv : HasDoublePendant G v) : v ∉ S := by
  intro hvS; obtain ⟨a, b, hab, ⟨hva, ha⟩, ⟨hvb, hb⟩⟩ := hv
  have hdp : AreDoublePendants G a b := ⟨hab, ha, hb, ⟨v, hva, hvb⟩⟩
  obtain ⟨x, hxS, hxab⟩ := inter_nonempty_of_isZeroForcingSet_of_isFort hS.1 hdp.isFort_pair
  rcases (hxab : x = a ∨ x = b) with rfl | rfl
  · exact (isMinimalZeroForcingSet_iff_sdiff_singleton G S).mp hS |>.2 v hvS
      (isZeroForcingSet_sdiff_of_isLeaf hS.1 hxS (G.ne_of_adj hva).symm ha hva.symm)
  · exact (isMinimalZeroForcingSet_iff_sdiff_singleton G S).mp hS |>.2 v hvS
      (isZeroForcingSet_sdiff_of_isLeaf hS.1 hxS (G.ne_of_adj hvb).symm hb hvb.symm)
private lemma ncard_diff_add_ncard_inter_eq [Finite V] (A B : Set V) :
    (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
  have heq : A \ (A ∩ B) = A \ B := by ext x; simp
  have hs := Set.ncard_sdiff (Set.inter_subset_left : A ∩ B ⊆ A) (Set.toFinite _)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left : A ∩ B ⊆ A) (Set.toFinite _)
  rw [heq] at hs; omega
private lemma leafNeighbors_sdiff_subsingleton {G : SimpleGraph V} {S : Set V}
    (hS : G.IsZeroForcingSet S) (u : V) : (G.leafNeighbors u \ S).Subsingleton := by
  intro x ⟨⟨hux, hx⟩, hxS⟩ y ⟨⟨huy, hy⟩, hyS⟩; by_contra hxy
  have hdp : AreDoublePendants G x y := ⟨hxy, hx, hy, ⟨u, hux, huy⟩⟩
  obtain ⟨z, hzS, hzab⟩ := inter_nonempty_of_isZeroForcingSet_of_isFort hS hdp.isFort_pair
  rcases (hzab : z = x ∨ z = y) with rfl | rfl <;> contradiction
private lemma leafNeighbors_inter_ncard_of_isLeafy_of_isMinimalZeroForcingSet [Finite V]
    {G : SimpleGraph V} (hG : IsLeafy G) {S : Set V} (hS : G.IsMinimalZeroForcingSet S)
    {v : V} (hv : ¬ G.IsLeaf v) :
    (G.leafNeighbors v ∩ S).ncard = (G.leafNeighbors v).ncard - 1 := by
  have hsubsing := leafNeighbors_sdiff_subsingleton hS.1 v
  have hnot_sub : ¬ G.leafNeighbors v ⊆ S := by
    intro hsub; obtain ⟨a, _, _, ha_mem, _⟩ := hG v hv; let S' : Set V := S \ {a}
    have hstep1 : ∀ u : V, ¬ G.IsLeaf u → u ∈ G.zeroForcingStep S' := by
      intro u hu; have h2 := hasDoublePendant_iff_two_le_ncard_leafNeighbors.mp (hG u hu)
      obtain ⟨b, hb_mem, hba, hbS⟩ : ∃ b ∈ G.leafNeighbors u, b ≠ a ∧ b ∈ S := by
        by_cases huv : u = v
        · subst huv; obtain ⟨b, hb_mem, hba⟩ := (Set.one_lt_ncard_iff_nontrivial.mp
            (by omega : 1 < (G.leafNeighbors u).ncard)).exists_ne a
          exact ⟨b, hb_mem, hba, hsub hb_mem⟩
        · have hle : (G.leafNeighbors u \ S).ncard ≤ 1 := by
            rcases (leafNeighbors_sdiff_subsingleton hS.1 u).eq_empty_or_singleton with
              h | ⟨x, h⟩ <;> simp [h]
          have hdiff := ncard_diff_add_ncard_inter_eq (G.leafNeighbors u) S
          obtain ⟨b, hb_mem, hbS⟩ :=
            (Set.ncard_pos (Set.toFinite (G.leafNeighbors u ∩ S))).mp (by omega)
          exact ⟨b, hb_mem, fun hba ↦ Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne huv)
            hb_mem (hba ▸ ha_mem), hbS⟩
      refine (G.mem_zeroForcingStep S' u).mpr (Or.inr ⟨b, ⟨hbS, hba⟩,
        fun huS' ↦ not_mem_of_hasDoublePendant_of_isMinimalZeroForcingSet hS (hG u hu) huS'.1,
        hb_mem.1.symm, fun w hbw _ ↦ hb_mem.2.eq_of_adj hbw hb_mem.1.symm⟩)
    have hstep2 : G.zeroForcingStep (G.zeroForcingStep S') = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_; by_cases hlw : G.IsLeaf w
      · obtain ⟨u, hwu, huniq_w⟩ := hlw; have hlw' : G.IsLeaf w := ⟨u, hwu, huniq_w⟩
        by_cases hlu : G.IsLeaf u
        · obtain ⟨z, hzS, hzwu⟩ := inter_nonempty_of_isZeroForcingSet_of_isFort hS.1
            (isFort_pair_of_isLeaf_adj hlw' hlu hwu)
          have hza : z ≠ a := by
            rintro rfl; rcases hzwu with rfl | rfl
            exacts [hv (ha_mem.2.eq_of_adj ha_mem.1.symm hwu ▸ hlu),
              hv (ha_mem.2.eq_of_adj ha_mem.1.symm hwu.symm ▸ hlw')]
          rcases (hzwu : z = w ∨ z = u) with rfl | rfl
          · exact G.subset_zeroForcingStep _ (G.subset_zeroForcingStep S' ⟨hzS, hza⟩)
          · by_cases hwS' : w ∈ S'
            · exact G.subset_zeroForcingStep _ (G.subset_zeroForcingStep S' hwS')
            · exact G.subset_zeroForcingStep _ ((G.mem_zeroForcingStep S' w).mpr
                (Or.inr ⟨z, ⟨hzS, hza⟩, hwS', hwu.symm, fun q hzq _ ↦ hlu.eq_of_adj hzq hwu.symm⟩))
        · by_cases hwS' : w ∈ S'
          · exact G.subset_zeroForcingStep _ (G.subset_zeroForcingStep _ hwS')
          · refine (G.mem_zeroForcingStep _ w).mpr (Or.inr ⟨u, hstep1 u hlu,
              fun hw1 ↦ hwS' ?_, hwu.symm, fun z huz hz1 ↦ ?_⟩)
            · rcases (G.mem_zeroForcingStep S' w).mp hw1 with h | ⟨q, hqS', _, hqw, _⟩
              · exact h
              · exact absurd (hlw'.eq_of_adj hqw.symm hwu ▸ hqS'.1)
                  (not_mem_of_hasDoublePendant_of_isMinimalZeroForcingSet hS (hG u hlu))
            · have hlz : G.IsLeaf z := by_contra fun hnlz ↦ hz1 (hstep1 z hnlz)
              have hz_not_S' : z ∉ S' := fun hzS' ↦ hz1 (G.subset_zeroForcingStep S' hzS')
              by_cases huv : u = v
              · subst huv; by_cases hza : z = a
                · by_cases hwa : w = a; exacts [hza.trans hwa.symm,
                    absurd ⟨hsub ⟨hwu.symm, hlw'⟩, hwa⟩ hwS']
                · exact absurd ⟨hsub ⟨huz, hlz⟩, hza⟩ hz_not_S'
              · exact leafNeighbors_sdiff_subsingleton hS.1 u
                  ⟨⟨huz, hlz⟩, fun hzS ↦ hz_not_S' ⟨hzS, fun hza ↦ huv
                    (hlz.eq_of_adj huz.symm (hza ▸ ha_mem.1.symm))⟩⟩
                  ⟨⟨hwu.symm, hlw'⟩, fun hwS ↦ hwS' ⟨hwS, fun hwa ↦ huv
                    (hlw'.eq_of_adj hwu (hwa ▸ ha_mem.1.symm))⟩⟩
      · exact G.subset_zeroForcingStep _ (hstep1 w hlw)
    exact (isMinimalZeroForcingSet_iff_sdiff_singleton G S).mp hS |>.2 a (hsub ha_mem)
      (Set.eq_univ_iff_forall.mpr fun w ↦
        (G.mem_zeroForcingClosure S' w).mpr ⟨2, by simp [Function.iterate_succ_apply', hstep2]⟩)
  have hdiff := ncard_diff_add_ncard_inter_eq (G.leafNeighbors v) S
  have hle : (G.leafNeighbors v \ S).ncard ≤ 1 := by
    rcases hsubsing.eq_empty_or_singleton with h | ⟨x, h⟩ <;> simp [h]
  have hpos : 1 ≤ (G.leafNeighbors v \ S).ncard := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Set.ncard_eq_zero (Set.toFinite _), Set.sdiff_eq_empty]
    exact hnot_sub
  omega

/-- Every finite leafy graph is well-forced: all minimal zero forcing sets have equal
cardinality. -/
theorem IsLeafy.isWellForced [Finite V] {G : SimpleGraph V} (hG : IsLeafy G) : IsWellForced G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isWellForced_iff_forall_isMinimalZeroForcingSet_ncard_eq]; intro S₁ S₂ h₁ h₂
  let N : Set V := {v : V | ¬ G.IsLeaf v}
  let E : Set V := {w : V | G.IsLeaf w ∧ ∀ v, G.Adj w v → G.IsLeaf v}
  have hcard_S : ∀ {S : Set V}, G.IsMinimalZeroForcingSet S →
      2 * S.ncard = 2 * (∑ v ∈ N.toFinset, ((G.leafNeighbors v).ncard - 1)) + E.ncard := by
    intro S hS; have hpart : S = (⋃ v ∈ N, G.leafNeighbors v ∩ S) ∪ (E ∩ S) := by
      ext w; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, mem_leafNeighbors_iff,
        N, E, Set.mem_ofPred_eq]
      refine ⟨fun hwS ↦ ?_, fun h ↦ by rcases h with ⟨_, _, _, hwS⟩ | ⟨_, hwS⟩ <;> exact hwS⟩
      have hlw : G.IsLeaf w := by_contra fun hnl ↦
        not_mem_of_hasDoublePendant_of_isMinimalZeroForcingSet hS (hG w hnl) hwS
      obtain ⟨v, hwv, huniq_w⟩ := hlw; have hlw' : G.IsLeaf w := ⟨v, hwv, huniq_w⟩
      by_cases hlv : G.IsLeaf v
      exacts [Or.inr ⟨⟨hlw', fun u hwu ↦ hlw'.eq_of_adj hwu hwv ▸ hlv⟩, hwS⟩,
        Or.inl ⟨v, hlv, ⟨hwv.symm, hlw'⟩, hwS⟩]
    have hdisj_NE : Disjoint (⋃ v ∈ N, G.leafNeighbors v ∩ S) (E ∩ S) := by
      rw [Set.disjoint_left]; rintro w hw1 ⟨⟨_, hall⟩, _⟩
      simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_leafNeighbors_iff] at hw1
      obtain ⟨v, _, ⟨hvw, _⟩, _⟩ := hw1; exact ‹¬ G.IsLeaf v› (hall v hvw.symm)
    have hsum_N : (⋃ v ∈ N, G.leafNeighbors v ∩ S).ncard =
        ∑ v ∈ N.toFinset, ((G.leafNeighbors v).ncard - 1) := by
      have hcoe : (⋃ v ∈ N, G.leafNeighbors v ∩ S) =
          (N.toFinset.biUnion fun v ↦ (G.leafNeighbors v ∩ S).toFinset : Finset V) := by ext w; simp
      rw [hcoe, Set.ncard_coe_finset, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        exact leafNeighbors_inter_ncard_of_isLeafy_of_isMinimalZeroForcingSet hG hS
          (Set.mem_toFinset.mp hv)
      · exact fun u _ v _ huv ↦ Set.disjoint_toFinset.mpr
          ((disjoint_leafNeighbors_of_ne huv).mono Set.inter_subset_left Set.inter_subset_left)
    have hES_double : 2 * (E ∩ S).ncard = E.ncard := by
      have hex_nbr : ∀ w ∈ E, ∃ u ∈ E, G.Adj w u ∧ (w ∈ S ↔ u ∉ S) := by
        intro w ⟨hlw, hall⟩; obtain ⟨u, hwu, huniq_w⟩ := hlw
        have hlw' : G.IsLeaf w := ⟨u, hwu, huniq_w⟩; have hlu : G.IsLeaf u := hall u hwu
        refine ⟨u, ⟨hlu, fun z huz ↦ hlu.eq_of_adj huz hwu.symm ▸ hlw'⟩, hwu,
          ⟨fun hwS huS ↦ (isMinimalZeroForcingSet_iff_sdiff_singleton G S).mp hS |>.2 w hwS
            (isZeroForcingSet_sdiff_of_isLeaf hS.1 huS (G.ne_of_adj hwu).symm hlu hwu.symm),
          fun huS ↦ ?_⟩⟩
        obtain ⟨z, hzS, hzwu⟩ := inter_nonempty_of_isZeroForcingSet_of_isFort hS.1
          (isFort_pair_of_isLeaf_adj hlw' hlu hwu)
        rcases (hzwu : z = w ∨ z = u) with rfl | rfl; exacts [hzS, absurd hzS huS]
      choose f hfE hfadj hfiff using fun w : E ↦ hex_nbr w.1 w.2
      let g : E → E := fun w ↦ ⟨f w, hfE w⟩; have hfinv : ∀ w : E, g (g w) = w := fun w ↦
        Subtype.ext ((g w).2.1.eq_of_adj (hfadj (g w)) (hfadj w).symm)
      let e : E ≃ E := ⟨g, g, hfinv, hfinv⟩
      have he_img : e '' {w : E | w.1 ∈ S} = {w : E | w.1 ∉ S} := by
        ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, e, Equiv.coe_fn_mk]
        exact ⟨fun ⟨z, hzS, hzw⟩ ↦ hzw ▸ (hfiff z).mp hzS,
          fun hw ↦ ⟨g w, by_contra fun h ↦ hw ((hfiff w).mpr h), hfinv w⟩⟩
      have hnc1 : (E ∩ S).ncard = ({w : E | w.1 ∈ S} : Set E).ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext x; simp [and_comm]
      have hnc2 : (E \ S).ncard = ({w : E | w.1 ∉ S} : Set E).ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext x; simp [and_comm]
      have hdiff_ES := ncard_diff_add_ncard_inter_eq E S
      rw [hnc1, hnc2, ← he_img, Set.ncard_image_of_injective _ e.injective] at hdiff_ES; omega
    rw [hpart, Set.ncard_union_eq hdisj_NE (Set.toFinite _) (Set.toFinite _), hsum_N]; omega
  have hc1 := hcard_S h₁; have hc2 := hcard_S h₂; omega

end Leafy

/-! ### 2. High-Degree Vertices, Generalized Stars, and Standard / Adjusted Colorings -/

section GeneralizedStars

variable {V W : Type*}

/-- A vertex `v` in `G` has **high degree** if it has at least three distinct neighbors
($\deg(v) \ge 3$). -/
def IsHighDegree (G : SimpleGraph V) (v : V) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c

lemma isHighDegree_def (G : SimpleGraph V) (v : V) :
    IsHighDegree G v = (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) := rfl

@[simp, grind =] lemma isHighDegree_iff (G : SimpleGraph V) (v : V) :
    IsHighDegree G v ↔ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c := Iff.rfl

lemma IsHighDegree.isNonLeaf {G : SimpleGraph V} {v : V} (hv : IsHighDegree G v) :
    G.IsNonLeaf v :=
  let ⟨a, b, _, hab, _, _, hva, hvb, _⟩ := hv; ⟨a, hva, b, hvb, hab⟩

lemma IsHighDegree.not_isLeaf {G : SimpleGraph V} {v : V} (hv : IsHighDegree G v) :
    ¬ G.IsLeaf v :=
  hv.isNonLeaf.not_isLeaf

/-- On a finite graph, `IsHighDegree G v` holds iff `3 ≤ (G.neighborSet v).ncard`. -/
theorem isHighDegree_iff_three_le_ncard_neighborSet [Finite V] (G : SimpleGraph V) (v : V) :
    IsHighDegree G v ↔ 3 ≤ (G.neighborSet v).ncard := by
  refine ⟨fun ⟨a, b, c, hab, hac, hbc, hva, hvb, hvc⟩ ↦ ?_, fun h3 ↦ ?_⟩
  · have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet v := by
      rintro x (rfl | rfl | rfl) <;> assumption
    have hcard3 : ({a, b, c} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
    exact hcard3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  · obtain ⟨a, ha⟩ := (Set.ncard_pos (Set.toFinite (G.neighborSet v))).mp (by omega)
    have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha) (Set.toFinite _)
    rw [Set.ncard_singleton] at hsdiff; obtain ⟨b, hb, c, hc, hbc⟩ :=
      Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (G.neighborSet v \ {a}).ncard)
    exact ⟨a, b, c, Ne.symm hb.2, Ne.symm hc.2, hbc, ha, hb.1, hc.1⟩

/-- Graph isomorphisms preserve high-degree vertices. -/
theorem isHighDegree_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    IsHighDegree G v ↔ IsHighDegree H (e v) := by
  refine ⟨fun ⟨a, b, c, hab, hac, hbc, hva, hvb, hvc⟩ ↦
      ⟨e a, e b, e c, e.injective.ne hab, e.injective.ne hac, e.injective.ne hbc,
        e.map_adj_iff.mpr hva, e.map_adj_iff.mpr hvb, e.map_adj_iff.mpr hvc⟩,
    fun ⟨a, b, c, hab, hac, hbc, hva, hvb, hvc⟩ ↦
      ⟨e.symm a, e.symm b, e.symm c, e.symm.injective.ne hab, e.symm.injective.ne hac,
        e.symm.injective.ne hbc, by simpa using e.symm.map_adj_iff.mpr hva,
        by simpa using e.symm.map_adj_iff.mpr hvb, by simpa using e.symm.map_adj_iff.mpr hvc⟩⟩

/-- A graph `G` is a **generalized star** if it is a tree with a unique high-degree vertex (its
center). -/
def IsGeneralizedStar (G : SimpleGraph V) : Prop := G.IsTree ∧ ∃! c : V, IsHighDegree G c

lemma isGeneralizedStar_def (G : SimpleGraph V) :
    IsGeneralizedStar G = (G.IsTree ∧ ∃! c : V, IsHighDegree G c) := rfl

@[simp, grind =] lemma isGeneralizedStar_iff (G : SimpleGraph V) :
    IsGeneralizedStar G ↔ G.IsTree ∧ ∃! c : V, IsHighDegree G c := Iff.rfl

/-- Graph isomorphisms preserve the `IsGeneralizedStar` property. -/
theorem isGeneralizedStar_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsGeneralizedStar G ↔ IsGeneralizedStar H := by
  refine and_congr e.isTree_iff ⟨fun ⟨c, hc, huniq⟩ ↦
      ⟨e c, (isHighDegree_iff_of_iso e c).mp hc, fun w hw ↦ ?_⟩,
    fun ⟨c, hc, huniq⟩ ↦
      ⟨e.symm c, (isHighDegree_iff_of_iso e (e.symm c)).mpr (by simpa using hc), fun v hv ↦ ?_⟩⟩
  · have h1 := (isHighDegree_iff_of_iso e (e.symm w)).mpr (by simpa using hw)
    have : e.symm w = c := huniq (e.symm w) h1; simp [← this]
  · have : e v = c := huniq (e v) ((isHighDegree_iff_of_iso e v).mp hv); simp [← this]

/-- A nonempty vertex list `L` is a **pendent path** (leg) from `v` in `G` if `L` is a simple
path starting at a neighbor `L[0]` of `v`, avoiding `v`, whose internal vertices have degree two
and whose last vertex is a leaf of `G`. -/
def IsPendentPath (G : SimpleGraph V) (v : V) (L : List V) : Prop :=
  ∃ (hL : 0 < L.length), L.Nodup ∧ v ∉ L ∧ G.Adj v L[0] ∧
    (∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) ∧
    (∀ w, G.Adj L[0] w → w = v ∨ ∃ (h1 : 1 < L.length), w = L[1]) ∧
    (∀ i (hi1 : 1 ≤ i) (hi2 : i < L.length), ∀ w, G.Adj L[i] w →
      w = L[i - 1] ∨ ∃ (hnext : i + 1 < L.length), w = L[i + 1])

lemma isPendentPath_def (G : SimpleGraph V) (v : V) (L : List V) :
    IsPendentPath G v L =
      (∃ (hL : 0 < L.length), L.Nodup ∧ v ∉ L ∧ G.Adj v L[0] ∧
        (∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) ∧
        (∀ w, G.Adj L[0] w → w = v ∨ ∃ (h1 : 1 < L.length), w = L[1]) ∧
        (∀ i (hi1 : 1 ≤ i) (hi2 : i < L.length), ∀ w, G.Adj L[i] w →
          w = L[i - 1] ∨ ∃ (hnext : i + 1 < L.length), w = L[i + 1])) := rfl
/-- The terminal vertex of a pendent path is a leaf of `G`. -/
lemma IsPendentPath.isLeaf_last {G : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath G v L) :
      have : 0 < L.length := hL.1; G.IsLeaf L[L.length - 1] := by
  obtain ⟨hlen, _, _, hv0, hadj, hnbr0, hnbri⟩ := hL; by_cases h1 : L.length = 1
  · have heq : L[L.length - 1] = L[0] := by congr 1; omega
    exact ⟨v, by rw [heq]; exact hv0.symm, fun w hw ↦
      (hnbr0 w (by rwa [← heq])).resolve_right fun ⟨hlt, _⟩ ↦ by omega⟩
  · refine ⟨L[L.length - 2], ?_, fun w hw ↦
      (hnbri (L.length - 1) (by omega) (by omega) w hw).resolve_right fun ⟨hlt, _⟩ ↦ by omega⟩
    have hidx : (L.length - 2) + 1 = L.length - 1 := by omega
    simpa [hidx] using (hadj (L.length - 2) (by omega)).symm
/-- No vertex lying on a pendent path has high degree. -/
lemma IsPendentPath.not_isHighDegree_of_mem {G : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath G v L) {x : V} (hx : x ∈ L) : ¬ IsHighDegree G x := by
  obtain ⟨_, _, _, _, _, hnbr0, hnbri⟩ := hL; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rintro ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩; by_cases hi0 : i = 0
  · subst hi0; rcases hnbr0 a ha with rfl | ⟨_, rfl⟩ <;>
    rcases hnbr0 b hb with h2 | ⟨_, rfl⟩ <;> rcases hnbr0 c hc with h3 | ⟨_, rfl⟩ <;> simp_all
  · have h1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
    rcases hnbri i h1 hi a ha with rfl | ⟨_, rfl⟩ <;>
    rcases hnbri i h1 hi b hb with h2 | ⟨_, rfl⟩ <;>
    rcases hnbri i h1 hi c hc with h3 | ⟨_, rfl⟩ <;> simp_all
private lemma not_length_lt_of_prefix {G : SimpleGraph V} {v : V} {L₁ L₂ : List V}
    (hL₁ : IsPendentPath G v L₁) (hL₂ : IsPendentPath G v L₂)
    (hprefix : ∀ k (hk1 : k < L₁.length) (hk2 : k < L₂.length), L₁[k] = L₂[k]) :
    ¬ L₁.length < L₂.length := by
  intro hlt; obtain ⟨hlen1, _, _, _, _, hnbr0_1, hnbri_1⟩ := hL₁
  obtain ⟨_, hnod2, hv2, _, hadj2, _, _⟩ := hL₂
  have hprev := hprefix (L₁.length - 1) (by omega) (by omega)
  have hadj_a : G.Adj L₁[L₁.length - 1] L₂[L₁.length] := by
    have hidx : (L₁.length - 1) + 1 = L₁.length := by omega
    simpa [hprev, hidx] using hadj2 (L₁.length - 1) (by omega)
  by_cases h1 : L₁.length = 1
  · have h0' : L₁[0] = L₁[L₁.length - 1] := by congr 1; omega
    rcases hnbr0_1 L₂[1] (by simpa [h1, h0'] using hadj_a) with heq | ⟨hlt', _⟩
    exacts [absurd (heq ▸ List.getElem_mem (by omega : 1 < L₂.length)) hv2, by omega]
  · rcases hnbri_1 (L₁.length - 1) (by omega) (by omega) L₂[L₁.length] hadj_a with
      heq | ⟨hlt', _⟩
    · have heq' : L₂[L₁.length] = L₂[L₁.length - 2] :=
        heq.trans (hprefix (L₁.length - 2) (by omega) (by omega))
      have hidx := (List.nodup_iff_injective_getElem.mp hnod2)
        (a₁ := ⟨L₁.length, hlt⟩) (a₂ := ⟨L₁.length - 2, by omega⟩) heq'
      simp at hidx; omega
    · omega
/-- Two pendent paths from `v` with the same initial vertex are identical. -/
lemma IsPendentPath.eq_of_getElem_zero_eq {G : SimpleGraph V} {v : V} {L₁ L₂ : List V}
    (hL₁ : IsPendentPath G v L₁) (hL₂ : IsPendentPath G v L₂)
    (h0 : L₁[0]'hL₁.1 = L₂[0]'hL₂.1) : L₁ = L₂ := by
  have hprefix : ∀ k (hk1 : k < L₁.length) (hk2 : k < L₂.length), L₁[k] = L₂[k] := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hk2; cases k with
      | zero => exact h0
      | succ k =>
        have hadj_a : G.Adj L₂[k] L₁[k + 1] :=
          (ih k (by omega) (by omega) (by omega)) ▸ hL₁.2.2.2.2.1 k hk1
        by_cases hk0 : k = 0
        · subst hk0; rcases hL₂.2.2.2.2.2.1 L₁[1] hadj_a with heq | ⟨_, heq⟩
          exacts [absurd (heq ▸ List.getElem_mem hk1) hL₁.2.2.1, heq]
        · rcases hL₂.2.2.2.2.2.2 k (by omega) (by omega) L₁[k + 1] hadj_a with heq | ⟨_, heq⟩
          · have heq' : L₁[k + 1] = L₁[k - 1] :=
              heq.trans (ih (k - 1) (by omega) (by omega) (by omega)).symm
            have hidx := (List.nodup_iff_injective_getElem.mp hL₁.2.1)
              (a₁ := ⟨k + 1, hk1⟩) (a₂ := ⟨k - 1, by omega⟩) heq'
            simp at hidx; omega
          · exact heq
  exact List.ext_getElem (le_antisymm
    (le_of_not_gt fun hgt ↦
      not_length_lt_of_prefix hL₂ hL₁ (fun k h1 h2 ↦ (hprefix k h2 h1).symm) hgt)
    (le_of_not_gt (not_length_lt_of_prefix hL₁ hL₂ hprefix))) fun i hi1 hi2 ↦ hprefix i hi1 hi2
/-- Any neighbor of the initial vertex `L[0]` of a pendent path from `v` is `v` or `L[1]`. -/
lemma IsPendentPath.adj_zero_or {G : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath G v L) {w : V} :
      have : 0 < L.length := hL.1
    G.Adj L[0] w → w = v ∨ ∃ (h1 : 1 < L.length), w = L[1] := hL.2.2.2.2.2.1 w
/-- Any neighbor of `L[i]` (`1 ≤ i`) on a pendent path is `L[i - 1]` or `L[i + 1]`. -/
lemma IsPendentPath.adj_succ_or {G : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath G v L) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < L.length) {w : V}
    (hw : G.Adj L[i] w) : w = L[i - 1] ∨ ∃ (hnext : i + 1 < L.length), w = L[i + 1] :=
  hL.2.2.2.2.2.2 i hi1 hi2 w hw

/-- The **standard white set** on a single leg `L`: vertices at even 0-based indices `i` together
with the leaf endpoint `i = L.length - 1`. -/
def legStandardWhiteSet (L : List V) : Set V :=
  {x : V | ∃ (i : ℕ) (hi : i < L.length), L[i] = x ∧ (i % 2 = 0 ∨ i + 1 = L.length)}

lemma legStandardWhiteSet_def (L : List V) :
    legStandardWhiteSet L =
      {x : V | ∃ (i : ℕ) (hi : i < L.length), L[i] = x ∧ (i % 2 = 0 ∨ i + 1 = L.length)} := rfl
/-- Every vertex in `legStandardWhiteSet L` belongs to `L`. -/
lemma legStandardWhiteSet_subset_mem {L : List V} {x : V}
    (hx : x ∈ legStandardWhiteSet L) : x ∈ L := by
  obtain ⟨i, hi, rfl, _⟩ := hx; exact List.getElem_mem hi
/-- Cardinality of `legStandardWhiteSet L` on a nodup nonempty leg `L`. -/
lemma ncard_legStandardWhiteSet {L : List V} (hnod : L.Nodup) (hlen : 0 < L.length) :
    (legStandardWhiteSet L).ncard = L.length / 2 + 1 := by
  let f : Fin L.length → V := fun i ↦ L[i]
  have hfinj : Function.Injective f := fun i j hij ↦ (List.nodup_iff_injective_getElem.mp hnod) hij
  have himg : f '' pathStandardWhiteSet L.length = legStandardWhiteSet L := by
    ext x; simp only [Set.mem_image, mem_pathStandardWhiteSet_iff, mem_pathStandardBlueSet_iff,
      legStandardWhiteSet, Set.mem_ofPred_eq, f]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, hi⟩, hnot, rfl⟩; dsimp at hnot; exact ⟨i, hi, rfl, by omega⟩
    · rintro ⟨i, hi, rfl, hor⟩; exact ⟨⟨i, hi⟩, by dsimp; omega, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hfinj, ncard_pathStandardWhiteSet hlen]

/-- The **standard coloring white set** of a tree on two pendent paths `L₁` and `L₂` from a
common high-degree vertex. -/
def standardTwoLegWhiteSet (L₁ L₂ : List V) : Set V :=
  legStandardWhiteSet L₁ ∪ legStandardWhiteSet L₂

lemma standardTwoLegWhiteSet_def (L₁ L₂ : List V) :
    standardTwoLegWhiteSet L₁ L₂ = legStandardWhiteSet L₁ ∪ legStandardWhiteSet L₂ := rfl
/-- In a tree, the graph distance between `a` and `b` equals the length of any simple path
from `a` to `b`. -/
lemma dist_eq_length_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {a b : V}
    {p : T.Walk a b} (hp : p.IsPath) : T.dist a b = p.length := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist a b
  rw [← hq, (hT.existsUnique_path a b).unique (q.isPath_of_length_eq_dist hq) hp]
/-- Prefix of a pendent path from `v` to `L[k]` forms a simple path of length `k + 1`. -/
lemma IsPendentPath.exists_isPath {G : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath G v L) : ∀ (k : ℕ) (hk : k < L.length),
    ∃ p : G.Walk v L[k], p.IsPath ∧ p.length = k + 1 ∧
      ∀ z ∈ p.support, z = v ∨ ∃ (j : ℕ) (hj : j ≤ k), L[j]'(by omega) = z := by
  intro k; induction k with
  | zero =>
    intro _; refine ⟨.cons hL.2.2.2.1 .nil, Walk.IsPath.cons Walk.IsPath.nil
      (by simp [G.ne_of_adj hL.2.2.2.1]), rfl, fun z hz ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact hz.elim Or.inl fun h ↦ Or.inr ⟨0, le_rfl, h.symm⟩
  | succ k ih =>
    intro hk; obtain ⟨p, hp, hlen, hsupp⟩ := ih (by omega)
    refine ⟨p.concat (hL.2.2.2.2.1 k hk), hp.concat (fun hmem ↦ ?_) (hL.2.2.2.2.1 k hk),
      by simp [hlen], fun z hz ↦ ?_⟩
    · rcases hsupp L[k + 1] hmem with heq | ⟨j, hj, heq⟩
      · exact hL.2.2.1 (heq ▸ List.getElem_mem hk)
      · have hidx := (List.nodup_iff_injective_getElem.mp hL.2.1)
          (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k + 1, hk⟩) heq
        simp at hidx; omega
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · rcases hsupp z hz with rfl | ⟨j, hj, rfl⟩
        exacts [Or.inl rfl, Or.inr ⟨j, by omega, rfl⟩]
      · exact Or.inr ⟨k + 1, le_rfl, rfl⟩
/-- In a tree, the distance from `v` to `L[k]` along a pendent path `L` is `k + 1`. -/
lemma IsPendentPath.dist_eq {T : SimpleGraph V} (hT : T.IsTree) {v : V} {L : List V}
    (hL : IsPendentPath T v L) {k : ℕ} (hk : k < L.length) : T.dist v L[k] = k + 1 := by
  obtain ⟨p, hp, hlen, _⟩ := hL.exists_isPath k hk
  exact (dist_eq_length_of_isPath hT hp).trans hlen
/-- Distinct pendent paths from `v` in a tree are vertex-disjoint. -/
lemma IsPendentPath.disjoint_of_ne {T : SimpleGraph V} (hT : T.IsTree) {v : V}
    {L₁ L₂ : List V} (hL₁ : IsPendentPath T v L₁) (hL₂ : IsPendentPath T v L₂)
    (hne : L₁ ≠ L₂) : Disjoint {x : V | x ∈ L₁} {x : V | x ∈ L₂} := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx1; obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hx2
  have hij : i = j := by
    have hd1 := hL₁.dist_eq hT hi; have hd2 := hL₂.dist_eq hT hj; rw [heq] at hd2; omega
  subst hij; clear hx1 hx2
  suffices h0 : L₁[0]'hL₁.1 = L₂[0]'hL₂.1 from hne (hL₁.eq_of_getElem_zero_eq hL₂ h0)
  induction i with
  | zero => exact heq.symm
  | succ m ih =>
    have hadj : T.Adj L₂[m + 1] L₁[m] := heq ▸ (hL₁.2.2.2.2.1 m hi).symm
    rcases hL₂.adj_succ_or (by omega) hj hadj with hprev | ⟨hnext, hnxt⟩
    · exact ih (by omega) (by omega) (by simpa using hprev.symm)
    · have hd1 := hL₁.dist_eq hT (by omega : m < L₁.length)
      have hd2 := hL₂.dist_eq hT hnext; rw [hnxt] at hd1; omega
/-- Any vertex on `L` outside a superset `W` of `legStandardWhiteSet L` has two distinct
neighbors in `W`. -/
lemma isFort_leg_step {T : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath T v L) {W : Set V}
    (hsup : legStandardWhiteSet L ⊆ W) {x : V} (hxW : x ∉ W) (hxL : x ∈ L) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∈ W ∧ w₂ ∈ W ∧ T.Adj x w₁ ∧ T.Adj x w₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
  have hnot_std : ¬ (i % 2 = 0 ∨ i + 1 = L.length) := fun hor ↦ hxW (hsup ⟨i, hi, rfl, hor⟩)
  have hi_next : i + 1 < L.length := by omega
  refine ⟨L[i - 1], L[i + 1], fun heq ↦ ?_, hsup ⟨i - 1, by omega, rfl, Or.inl (by omega)⟩,
    hsup ⟨i + 1, hi_next, rfl, Or.inl (by omega)⟩, ?_, hL.2.2.2.2.1 i hi_next⟩
  · have hidx := (List.nodup_iff_injective_getElem.mp hL.2.1)
      (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, hi_next⟩) heq
    simp at hidx
  · have hidx : (i - 1) + 1 = i := by omega
    simpa [hidx] using (hL.2.2.2.2.1 (i - 1) (by omega)).symm
/-- Propagation along a pendent path `L` from `v ∉ U` in a fort `U`. -/
lemma leg_fort_pull_and_push {T : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath T v L) {U : Set V} (hU : IsFort T U) (hvU : v ∉ U)
    (hsub : U ∩ {x | x ∈ L} ⊆ legStandardWhiteSet L) :
    ((∃ x ∈ L, x ∈ U) → L[0]'hL.1 ∈ U) ∧ (L[0]'hL.1 ∈ U → legStandardWhiteSet L ⊆ U) := by
  have hmemU : ∀ {k} (hk : k < L.length), L[k] ∈ U → k % 2 = 0 ∨ k + 1 = L.length := by
    intro k hk hkU; obtain ⟨j, hj, heq, hor⟩ := hsub ⟨hkU, List.getElem_mem hk⟩
    have hidx := (List.nodup_iff_injective_getElem.mp hL.2.1) (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hk⟩) heq
    simp only [Fin.mk.injEq] at hidx; subst hidx; exact hor
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxL, hxU⟩; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL; clear hxL
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact hxU
      | succ k =>
        by_cases hk0 : k = 0
        · subst hk0; by_contra h0U
          obtain ⟨w, hwU, hwne, hadj⟩ := hU.exists_ne_adj_mem_of_adj h0U hxU (hL.2.2.2.2.1 0 hk)
          rcases hL.adj_zero_or hadj with rfl | ⟨_, rfl⟩; exacts [hvU hwU, hwne rfl]
        · by_cases hkU' : L[k] ∈ U
          · exact ih k (by omega) (by omega) hkU'
          · obtain ⟨w, hwU, hwne, hadj⟩ := hU.exists_ne_adj_mem_of_adj hkU' hxU (hL.2.2.2.2.1 k hk)
            rcases hL.adj_succ_or (by omega) (by omega) hadj with hprev | ⟨_, rfl⟩
            · subst hprev; exact ih (k - 1) (by omega) (by omega) hwU
            · exact absurd rfl hwne
  · rintro h0U x ⟨k, hk, rfl, hor⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact h0U
      | succ k =>
        by_cases hk_even : (k + 1) % 2 = 0
        · have hk_prev : L[k - 1] ∈ U := ih (k - 1) (by omega) (by omega) (Or.inl (by omega))
          have hk_not_U : L[k] ∉ U := fun hkU' ↦ by
            have := hmemU (by omega : k < L.length) hkU'; omega
          obtain ⟨w, hwU, hwne, hadj⟩ := hU.exists_ne_adj_mem_of_adj hk_not_U hk_prev
            (by have hidx : (k - 1) + 1 = k := by omega
                simpa [hidx] using (hL.2.2.2.2.1 (k - 1) (by omega)).symm)
          rcases hL.adj_succ_or (by omega) (by omega) hadj with rfl | ⟨_, rfl⟩
          exacts [absurd rfl hwne, hwU]
        · have hk_prev : L[k] ∈ U := ih k (by omega) (by omega) (Or.inl (by omega))
          by_contra hk1U; obtain ⟨w, hwU, hwne, hadj⟩ :=
            hU.exists_ne_adj_mem_of_adj hk1U hk_prev (hL.2.2.2.2.1 k hk).symm
          rcases hL.adj_succ_or (by omega) hk hadj with rfl | ⟨hlt, _⟩; exacts [hwne rfl, by omega]

/-- **Proposition 3.3 (`lem:standardgenstar`)**: If `L₁` and `L₂` are distinct pendent paths from
the same high-degree vertex `v` of a tree `T`, the white vertices of the standard coloring on `L₁`
and `L₂` form a minimal fort of `T`. -/
theorem isMinimalFort_standardTwoLegWhiteSet {T : SimpleGraph V} (hT : T.IsTree)
    {v : V} {L₁ L₂ : List V} (hL₁ : IsPendentPath T v L₁) (hL₂ : IsPendentPath T v L₂)
    (hne : L₁ ≠ L₂) : IsMinimalFort T (standardTwoLegWhiteSet L₁ L₂) := by
  have hdisj := hL₁.disjoint_of_ne hT hL₂ hne
  have hv_not_W : v ∉ standardTwoLegWhiteSet L₁ L₂ := by
    rintro (h1 | h2); exacts [hL₁.2.2.1 (legStandardWhiteSet_subset_mem h1),
      hL₂.2.2.1 (legStandardWhiteSet_subset_mem h2)]
  have hfort : IsFort T (standardTwoLegWhiteSet L₁ L₂) := by
    refine ⟨⟨L₁[0]'hL₁.1, Or.inl ⟨0, hL₁.1, rfl, Or.inl rfl⟩⟩,
      fun x hxW ⟨w, ⟨hxw, hwW⟩, huniq⟩ ↦ ?_⟩
    by_cases hxv : x = v
    · subst hxv
      have h0_1 : L₁[0]'hL₁.1 ∈ standardTwoLegWhiteSet L₁ L₂ := Or.inl ⟨0, hL₁.1, rfl, Or.inl rfl⟩
      have h0_2 : L₂[0]'hL₂.1 ∈ standardTwoLegWhiteSet L₁ L₂ := Or.inr ⟨0, hL₂.1, rfl, Or.inl rfl⟩
      exact (fun heq ↦ hne (hL₁.eq_of_getElem_zero_eq hL₂ heq))
        ((huniq _ ⟨hL₁.2.2.2.1, h0_1⟩).trans (huniq _ ⟨hL₂.2.2.2.1, h0_2⟩).symm)
    · by_cases hx1 : x ∈ L₁
      · obtain ⟨w₁, w₂, hw12, hw1W, hw2W, hxw1, hxw2⟩ :=
          isFort_leg_step hL₁ Set.subset_union_left hxW hx1
        exact hw12 ((huniq w₁ ⟨hxw1, hw1W⟩).trans (huniq w₂ ⟨hxw2, hw2W⟩).symm)
      · by_cases hx2 : x ∈ L₂
        · obtain ⟨w₁, w₂, hw12, hw1W, hw2W, hxw1, hxw2⟩ :=
            isFort_leg_step hL₂ Set.subset_union_right hxW hx2
          exact hw12 ((huniq w₁ ⟨hxw1, hw1W⟩).trans (huniq w₂ ⟨hxw2, hw2W⟩).symm)
        · have hwL : ∀ L, IsPendentPath T v L → x ∉ L → w ∈ L → False := by
            intro L hL hxL hwL; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwL; by_cases hi0 : i = 0
            · subst hi0; rcases hL.adj_zero_or hxw.symm with rfl | ⟨h1, rfl⟩
              exacts [hxv rfl, hxL (List.getElem_mem h1)]
            · rcases hL.adj_succ_or (by omega) hi hxw.symm with rfl | ⟨hnext, rfl⟩
              exacts [hxL (List.getElem_mem (by omega)), hxL (List.getElem_mem hnext)]
          rcases hwW with hw1 | hw2; exacts [hwL L₁ hL₁ hx1 (legStandardWhiteSet_subset_mem hw1),
            hwL L₂ hL₂ hx2 (legStandardWhiteSet_subset_mem hw2)]
  refine ⟨hfort, fun U hU hUfort ↦ hU.not_subset ?_⟩
  have hvU : v ∉ U := fun hvU ↦ hv_not_W (hU.subset hvU)
  have ⟨hpull1, hpush1⟩ := leg_fort_pull_and_push hL₁ hUfort hvU fun x ⟨hxU, hxL1⟩ ↦
    (hU.subset hxU).resolve_right fun hxL2 ↦
      Set.disjoint_left.mp hdisj hxL1 (legStandardWhiteSet_subset_mem hxL2)
  have ⟨hpull2, hpush2⟩ := leg_fort_pull_and_push hL₂ hUfort hvU fun x ⟨hxU, hxL2⟩ ↦
    (hU.subset hxU).resolve_left fun hxL1 ↦
      Set.disjoint_left.mp hdisj (legStandardWhiteSet_subset_mem hxL1) hxL2
  have hstep : ∀ {A B : List V} (hA : IsPendentPath T v A) (hB : IsPendentPath T v B),
      (∀ x ∈ U, x ∈ legStandardWhiteSet A ∨ x ∈ legStandardWhiteSet B) →
      A[0]'hA.1 ∈ U → B[0]'hB.1 ∈ U := by
    intro A B hA hB hsubAB h0A
    obtain ⟨w, hwU, hwne, hvw⟩ := hUfort.exists_ne_adj_mem_of_adj hvU h0A hA.2.2.2.1
    rcases hsubAB w hwU with hwA | hwB
    · obtain ⟨i, hi, rfl, _⟩ := hwA; by_cases hi0 : i = 0
      · subst hi0; exact absurd rfl hwne
      · rcases hA.adj_succ_or (by omega) hi hvw.symm with heq | ⟨_, heq⟩ <;>
          exact absurd (heq ▸ List.getElem_mem (by omega)) hA.2.2.1
    · obtain ⟨i, hi, rfl, _⟩ := hwB; by_cases hi0 : i = 0
      · subst hi0; exact hwU
      · rcases hB.adj_succ_or (by omega) hi hvw.symm with heq | ⟨_, heq⟩ <;>
          exact absurd (heq ▸ List.getElem_mem (by omega)) hB.2.2.1
  have h0_both : L₁[0]'hL₁.1 ∈ U ∧ L₂[0]'hL₂.1 ∈ U := by
    obtain ⟨x, hxU⟩ := hUfort.nonempty; rcases hU.subset hxU with hx1 | hx2
    · have h0_1 := hpull1 ⟨x, legStandardWhiteSet_subset_mem hx1, hxU⟩
      exact ⟨h0_1, hstep hL₁ hL₂ (fun z hz ↦ hU.subset hz) h0_1⟩
    · have h0_2 := hpull2 ⟨x, legStandardWhiteSet_subset_mem hx2, hxU⟩
      exact ⟨hstep hL₂ hL₁ (fun z hz ↦ (hU.subset hz).symm) h0_2, h0_2⟩
  exact Set.union_subset (hpush1 h0_both.1) (hpush2 h0_both.2)

/-- The **adjusted coloring white set** of a generalized star `T` with center `c` and no legs of
length one: `c` together with all vertices at even distance from `c` and all leaves. -/
def adjustedGenStarWhiteSet (T : SimpleGraph V) (c : V) : Set V :=
  {x : V | Even (T.dist c x) ∨ T.IsLeaf x}

lemma adjustedGenStarWhiteSet_def (T : SimpleGraph V) (c : V) :
    adjustedGenStarWhiteSet T c = {x : V | Even (T.dist c x) ∨ T.IsLeaf x} := rfl
/-- In a tree, any vertex `x ≠ v` is reached via a unique first neighbor `u` of `v` by a path
avoiding `v`. -/
lemma exists_first_step_of_ne {T : SimpleGraph V} (hT : T.IsTree) {v x : V} (hx : x ≠ v) :
    ∃ (u : V) (_ : T.Adj v u) (q : T.Walk u x), q.IsPath ∧ v ∉ q.support := by
  obtain ⟨p, hp⟩ := (hT.existsUnique_path v x).exists; cases p with
  | nil => exact absurd rfl hx
  | @cons _ u _ hvu q => rw [Walk.cons_isPath_iff] at hp; exact ⟨u, hvu, q, hp.1, hp.2⟩
/-- A single-edge walk `cons huv nil` is a simple path. -/
lemma isPath_cons_nil {T : SimpleGraph V} {u v : V} (huv : T.Adj u v) :
    (Walk.cons huv Walk.nil).IsPath :=
  (Walk.cons_isPath_iff huv Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [T.ne_of_adj huv]⟩
private lemma notMem_support_of_dist_eq_one_ne {T : SimpleGraph V} (hT : T.IsTree)
    {u w z : V} (huw : T.Adj u w) {q : T.Walk w z} (hq : q.IsPath) (hu_not : u ∉ q.support)
    {y : V} (hy : y ∈ q.support) (huy : T.Adj u y) : y = w := by
  classical
  have hd : T.dist w y = 0 := by
    have hu_mem : u ∉ (q.takeUntil y hy).support := fun hm ↦
      hu_not (Walk.support_takeUntil_subset_support q hy hm)
    have hd_uy := dist_eq_length_of_isPath hT (p := Walk.cons huw (q.takeUntil y hy))
      ((hq.takeUntil hy).cons hu_mem)
    have hd_wy := dist_eq_length_of_isPath hT (hq.takeUntil hy)
    have h1 := dist_eq_length_of_isPath hT (isPath_cons_nil huy)
    simp only [Walk.length_cons, Walk.length_nil] at hd_uy h1; omega
  exact ((T.dist_eq_zero_iff_eq_or_not_reachable.mp hd).resolve_right
    fun hnr ↦ hnr (hT.connected w y)).symm
private noncomputable def buildLeg (T : SimpleGraph V) : ℕ → V → V → List V
  | 0, _, curr => [curr]
  | n + 1, prev, curr =>
    let _ := Classical.propDecidable
    if h : ∃ w, T.Adj curr w ∧ w ≠ prev then curr :: buildLeg T n curr (Classical.choose h)
    else [curr]
private lemma buildLeg_succ_of_exists {T : SimpleGraph V} (n : ℕ) (prev curr : V)
    (h : ∃ w, T.Adj curr w ∧ w ≠ prev) :
      ∃ w₀, T.Adj curr w₀ ∧ w₀ ≠ prev ∧
      buildLeg T (n + 1) prev curr = curr :: buildLeg T n curr w₀ := by
  classical
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
  dsimp only [buildLeg]; split_ifs; rfl
private lemma buildLeg_succ_of_not_exists {T : SimpleGraph V} (n : ℕ) (prev curr : V)
    (h : ¬ ∃ w, T.Adj curr w ∧ w ≠ prev) : buildLeg T (n + 1) prev curr = [curr] := by
  classical
  dsimp only [buildLeg]; split_ifs; rfl
private def IsBuildLegSpec (T : SimpleGraph V) (n : ℕ) (prev curr : V) (L : List V) : Prop :=
  ∃ (hL : 0 < L.length), L[0] = curr ∧ (∀ i (hi : i < L.length), T.dist prev L[i] = i + 1) ∧
    (∀ i (hi : i + 1 < L.length), T.Adj L[i] L[i + 1]) ∧
    (1 ≤ n → ∀ w, T.Adj L[0] w → w = prev ∨ ∃ (h1 : 1 < L.length), w = L[1]) ∧
    (∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < L.length), ∀ w, T.Adj L[i] w → w = L[i - 1] ∨ w = L[i + 1]) ∧
    (L.length ≤ n → ∀ w, T.Adj L[L.length - 1] w →
      (L.length = 1 ∧ w = prev) ∨ (2 ≤ L.length ∧ w = L[L.length - 2]))
private lemma buildLeg_spec {T : SimpleGraph V} (hT : T.IsTree) :
    ∀ (n : ℕ) (prev curr : V) (_hadj : T.Adj prev curr)
      (_hno : ∀ z, (∃ p : T.Walk prev z, p.IsPath ∧ curr ∈ p.support) → ¬ IsHighDegree T z),
      IsBuildLegSpec T n prev curr (buildLeg T n prev curr) := by
  intro n; induction n with
  | zero =>
    intro prev curr hadj _; dsimp only [buildLeg, IsBuildLegSpec]
    refine ⟨Nat.zero_lt_one, rfl, fun i hi ↦ ?_, fun _ hi ↦ by simp at hi,
      fun hn ↦ by omega, fun _ _ hi2 ↦ by simp at hi2, fun hle ↦ by simp at hle⟩
    cases i with
    | zero => exact dist_eq_length_of_isPath hT (isPath_cons_nil hadj)
    | succ _ => simp at hi
  | succ n ih =>
    intro prev curr hadj hno
    classical
    by_cases hex : ∃ w, T.Adj curr w ∧ w ≠ prev
    · obtain ⟨w₀, hcw, hwne, hL_eq⟩ := buildLeg_succ_of_exists n prev curr hex
      rw [hL_eq]; dsimp only [IsBuildLegSpec]; have hcurr_nhd : ¬ IsHighDegree T curr :=
        hno curr ⟨.cons hadj .nil, isPath_cons_nil hadj, by simp⟩
      have hcurr_nbrs : ∀ w, T.Adj curr w → w = prev ∨ w = w₀ := fun w hcw' ↦
        by_contra fun hnot ↦ by
        push Not at hnot; exact hcurr_nhd
          ⟨prev, w₀, w, hwne.symm, Ne.symm hnot.1, Ne.symm hnot.2, hadj.symm, hcw, hcw'⟩
      have hno' : ∀ z, (∃ p : T.Walk curr z, p.IsPath ∧ w₀ ∈ p.support) → ¬ IsHighDegree T z := by
        rintro z ⟨q, hq, hw₀⟩; have hprev_not : prev ∉ q.support := fun hprev ↦ by
          have htake : q.takeUntil w₀ hw₀ = Walk.cons hcw Walk.nil :=
            (hT.existsUnique_path curr w₀).unique (hq.takeUntil hw₀) (isPath_cons_nil hcw)
          have hq_cons : Walk.cons hcw (q.dropUntil w₀ hw₀) = q := by
            have := Walk.take_spec q hw₀; rw [htake] at this; simpa using this
          have hcurr_not : curr ∉ (q.dropUntil w₀ hw₀).support := by
            have hq' := hq; rw [← hq_cons, Walk.cons_isPath_iff] at hq'; exact hq'.2
          have hprev' : prev ∈ (q.dropUntil w₀ hw₀).support := by
            rw [← hq_cons, Walk.support_cons, List.mem_cons] at hprev
            exact hprev.resolve_left (T.ne_of_adj hadj)
          exact hwne (@notMem_support_of_dist_eq_one_ne V T hT curr w₀ z hcw
            (q.dropUntil w₀ hw₀) (hq.dropUntil hw₀) hcurr_not prev hprev' hadj.symm).symm
        exact hno z ⟨.cons hadj q, hq.cons hprev_not, by simp⟩
      obtain ⟨hlen', h0', hdist', hadj', hnbr0', hnbri', hlast'⟩ := ih curr w₀ hcw hno'
      have hpath_i : ∀ i (hi : i < (buildLeg T n curr w₀).length),
          ∃ pw : T.Walk w₀ (buildLeg T n curr w₀)[i],
            pw.IsPath ∧ pw.length = i ∧ prev ∉ pw.support ∧ curr ∉ pw.support := by
        intro i; induction i with
        | zero =>
          intro _; have hz : ∀ x, x = w₀ → ∃ pw : T.Walk w₀ x,
              pw.IsPath ∧ pw.length = 0 ∧ prev ∉ pw.support ∧ curr ∉ pw.support := by
            rintro _ rfl
            exact ⟨Walk.nil, Walk.IsPath.nil, rfl, by simp [hwne.symm], by simp [T.ne_of_adj hcw]⟩
          exact hz _ h0'
        | succ m ihm =>
          intro hm; obtain ⟨pw, hpw, hlen_pw, hprev_pw, hcurr_pw⟩ := ihm (by omega)
          let y := (buildLeg T n curr w₀)[m + 1]
          have hy_dist : T.dist curr y = m + 2 := hdist' (m + 1) hm
          have hy_not : y ∉ pw.support := fun hym ↦ by
            have hd1 : T.dist curr y ≤ (Walk.cons hcw (pw.takeUntil y hym)).length :=
              T.dist_le (Walk.cons hcw (pw.takeUntil y hym))
            have hd2 := Walk.length_takeUntil_le_length pw hym
            simp only [Walk.length_cons] at hd1; omega
          have hy_prev : y ≠ prev := fun heq ↦ by
            have hd1 := dist_eq_length_of_isPath hT (isPath_cons_nil hadj.symm)
            simp only [Walk.length_cons, Walk.length_nil] at hd1; rw [heq] at hy_dist; omega
          have hy_curr : y ≠ curr := fun heq ↦ by rw [heq, T.dist_self] at hy_dist; omega
          refine ⟨pw.concat (hadj' m hm), hpw.concat hy_not (hadj' m hm), by simp [hlen_pw], ?_, ?_⟩
          · rw [Walk.support_concat, List.mem_append, List.mem_singleton]; push Not
            exact ⟨hprev_pw, hy_prev.symm⟩
          · rw [Walk.support_concat, List.mem_append, List.mem_singleton]; push Not
            exact ⟨hcurr_pw, hy_curr.symm⟩
      have hcons_ge : ∀ {l : List V} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k - 1 < l.length),
          (curr :: l)[k]'(by simp; omega) = l[k - 1]'hk2 := fun {l k} hk1 hk2 ↦ by
        have h1 : (curr :: l)[k]'(by simp; omega) = (curr :: l)[(k - 1) + 1]'(by simp; omega) := by
          congr 1; omega
        exact h1.trans (List.getElem_cons_succ _ _ _ (by simp; omega))
      refine ⟨Nat.succ_pos _, rfl, fun i hi ↦ ?_, fun i hi ↦ ?_,
        fun _ w hw ↦ (hcurr_nbrs w hw).imp_right fun h ↦
          ⟨by simp only [List.length_cons, lt_add_iff_pos_left]; exact hlen', h.trans h0'.symm⟩,
        fun i hi1 hi2 w hw ↦ ?_, fun hle w hw ↦ ?_⟩
      · cases i with
        | zero => exact dist_eq_length_of_isPath hT (isPath_cons_nil hadj)
        | succ i =>
          obtain ⟨pw, hpw, hlen_pw, hprev_pw, hcurr_pw⟩ := hpath_i i (by simpa using hi)
          have hp2 : (Walk.cons hadj (Walk.cons hcw pw)).IsPath :=
            (hpw.cons hcurr_pw).cons (by simp [T.ne_of_adj hadj, hprev_pw])
          simpa [List.getElem_cons_succ, hlen_pw] using dist_eq_length_of_isPath hT hp2
      · cases i with
        | zero => rw [List.getElem_cons_zero, List.getElem_cons_succ, h0']; exact hcw
        | succ i => exact hadj' i (by simpa using hi)
      · cases i with
        | zero => omega
        | succ i =>
          simp only [List.length_cons] at hi2; simp only [List.getElem_cons_succ]
          by_cases hi0 : i = 0
          · subst hi0
            have hn1 : 1 ≤ n := by cases n with | zero => simp [buildLeg] at hi2 | succ _ => omega
            rcases hnbr0' hn1 w hw with rfl | ⟨_, rfl⟩; exacts [Or.inl rfl, Or.inr rfl]
          · rcases hnbri' i (Nat.one_le_iff_ne_zero.mpr hi0) (by omega) w hw with rfl | rfl
            exacts [Or.inl (hcons_ge (by omega) (by omega)).symm, Or.inr rfl]
      · have hle' : (buildLeg T n curr w₀).length ≤ n := by simpa using hle
        have hlast_eq : (curr :: buildLeg T n curr w₀)[(curr :: buildLeg T n curr w₀).length - 1] =
            (buildLeg T n curr w₀)[(buildLeg T n curr w₀).length - 1] :=
          hcons_ge (by simp; omega) (by simp only [List.length_cons]; omega)
        rcases hlast' hle' w (hlast_eq ▸ hw) with ⟨hl1, hw_eq⟩ | ⟨hl2, hw_eq⟩
        · exact Or.inr ⟨by simp [hl1], by simp [hl1, hw_eq]⟩
        · refine Or.inr ⟨by simp only [List.length_cons]; omega, ?_⟩
          rw [hw_eq]
          have h1 : (curr :: buildLeg T n curr w₀)[(curr :: buildLeg T n curr w₀).length - 2] =
              (curr :: buildLeg T n curr w₀)[((buildLeg T n curr w₀).length - 2) + 1]'(by
                simp; omega) := by congr 1; simp; omega
          exact (List.getElem_cons_succ _ _ _ (by simp; omega)).symm.trans h1.symm
    · rw [buildLeg_succ_of_not_exists n prev curr hex]; dsimp only [IsBuildLegSpec]
      refine ⟨Nat.zero_lt_one, rfl, fun i hi ↦ ?_, fun _ hi ↦ by simp at hi,
        fun _ w hw ↦ Or.inl (by_contra fun hne ↦ hex ⟨w, hw, hne⟩),
        fun _ _ hi2 ↦ by simp at hi2,
        fun _ w hw ↦ Or.inl ⟨rfl, by_contra fun hne ↦ hex ⟨w, by simpa using hw, hne⟩⟩⟩
      cases i with
      | zero => exact dist_eq_length_of_isPath hT (isPath_cons_nil hadj)
      | succ _ => simp at hi
/-- In a finite tree, if no vertex reachable from `v` through `u` has high degree, then `u`
starts a pendent path from `v`. -/
lemma exists_isPendentPath_of_no_highDegree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v u : V} (hvu : T.Adj v u)
    (hno : ∀ z, (∃ p : T.Walk v z, p.IsPath ∧ u ∈ p.support) → ¬ IsHighDegree T z) :
    ∃ L, IsPendentPath T v L ∧ ∃ (hL : 0 < L.length), L[0] = u := by
  have : Fintype V := Fintype.ofFinite V
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨hlen, h0, hdist, hadj, hnbr0, hnbri, hlast⟩ :=
    buildLeg_spec hT (Fintype.card V) v u hvu hno
  have hnod : (buildLeg T (Fintype.card V) v u).Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro i j hij
    have hd1 := hdist i.1 i.2; have hd2 := hdist j.1 j.2; dsimp only at hij
    rw [hij] at hd1; ext; omega
  have hv_not : v ∉ buildLeg T (Fintype.card V) v u := by
    intro hvL; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hvL
    have hd := hdist i hi; rw [heq, T.dist_self] at hd; omega
  have hlen_le : (buildLeg T (Fintype.card V) v u).length ≤ Fintype.card V := hnod.length_le_card
  refine ⟨buildLeg T (Fintype.card V) v u,
    ⟨hlen, hnod, hv_not, by rw [h0]; exact hvu, hadj, hnbr0 hcard, fun i hi1 hi2 w hw ↦ ?_⟩,
    hlen, h0⟩
  by_cases hilast : i + 1 < (buildLeg T (Fintype.card V) v u).length
  · rcases hnbri i hi1 hilast w hw with rfl | rfl; exacts [Or.inl rfl, Or.inr ⟨hilast, rfl⟩]
  · have hieq : i = (buildLeg T (Fintype.card V) v u).length - 1 := by omega
    subst hieq; rcases hlast hlen_le w hw with ⟨hl1, _⟩ | ⟨hl2, rfl⟩; exacts [by omega, Or.inl rfl]
/-- Any vertex reached in a tree from `L[i]` without passing through `v` or `L[i - 1]` lies
in the pendent path `L`. -/
lemma mem_isPendentPath_of_walk_aux {T : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath T v L) : ∀ {y x : V} (q : T.Walk y x), q.IsPath → v ∉ q.support →
    ∀ {i : ℕ} (hi : i < L.length), y = L[i] →
    (∀ (hi1 : 1 ≤ i), L[i - 1] ∉ q.support) → x ∈ L := by
  intro y x q; induction q with
  | nil => intro _ _ i hi hy _; rw [hy]; exact List.getElem_mem hi
  | @cons a b c hadj q' ih =>
    intro hq hv i hi hy hprev; subst hy; rw [Walk.cons_isPath_iff] at hq
    simp only [Walk.support_cons, List.mem_cons, not_or] at hv; cases i with
    | zero =>
      rcases hL.adj_zero_or hadj with rfl | ⟨h1, rfl⟩
      exacts [absurd q'.start_mem_support hv.2, ih hq.1 hv.2 h1 rfl fun _ hmem ↦ hq.2 hmem]
    | succ m =>
      rcases hL.adj_succ_or (by omega) hi hadj with rfl | ⟨hnext, rfl⟩
      · exact absurd (List.mem_cons_of_mem _ q'.start_mem_support) (hprev (by omega))
      · exact ih hq.1 hv.2 hnext rfl fun _ hmem ↦ by
          have hidx : m + 1 + 1 - 1 = m + 1 := by omega
          exact hq.2 (by simpa [hidx] using hmem : L[m + 1] ∈ q'.support)
/-- Any vertex reached in a tree from `L[i]` without passing through `v` or `L[i - 1]` lies
in the pendent path `L`. -/
lemma mem_isPendentPath_of_walk {T : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath T v L) {i : ℕ} (hi : i < L.length) {x : V}
    (q : T.Walk L[i] x) (hq : q.IsPath) (hv : v ∉ q.support)
    (hprev : ∀ (hi1 : 1 ≤ i), L[i - 1] ∉ q.support) : x ∈ L :=
  mem_isPendentPath_of_walk_aux hL q hq hv hi rfl hprev
private lemma IsPendentPath.tail {G : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath G v L) (hl2 : 2 ≤ L.length) : IsPendentPath G (L[0]'hL.1) L.tail := by
  obtain ⟨hlen, hnod, _, _, hadj, _, hnbri⟩ := hL
  refine ⟨by simp; omega, hnod.sublist (List.tail_sublist L),
    fun hmem ↦ (List.nodup_cons.mp (by
      rw [← List.head_eq_getElem, List.cons_head_tail]
      exacts [hnod, fun h ↦ by simp [h] at hlen])).1 hmem,
    by simp only [List.getElem_tail, zero_add]; exact hadj 0 hl2,
    fun i hi ↦ by simp only [List.getElem_tail]; exact hadj (i + 1) (by simp at hi; omega),
    fun w hw ↦ ?_, fun i hi1 hi2 w hw ↦ ?_⟩
  · simp only [List.getElem_tail, Nat.zero_add] at hw
    rcases hnbri 1 (by omega) hl2 w hw with rfl | ⟨_, rfl⟩
    exacts [Or.inl rfl, Or.inr ⟨by simp; omega, by simp⟩]
  · simp only [List.getElem_tail] at hw ⊢
    rcases hnbri (i + 1) (by omega) (by simp at hi2; omega) w hw with rfl | ⟨_, rfl⟩
    exacts [Or.inl (by congr 1; omega), Or.inr ⟨by simp; omega, by simp⟩]
/-- Membership of `L[k]` in `adjustedGenStarWhiteSet T c` in terms of parity and the leaf
endpoint. -/
lemma mem_adjustedGenStarWhiteSet_leg_iff {T : SimpleGraph V} (hT : T.IsTree) {c : V}
    {L : List V} (hL : IsPendentPath T c L) {k : ℕ} (hk : k < L.length) :
    L[k] ∈ adjustedGenStarWhiteSet T c ↔ (k + 1) % 2 = 0 ∨ k + 1 = L.length := by
  simp only [adjustedGenStarWhiteSet, Set.mem_ofPred_eq, hL.dist_eq hT hk, Nat.even_iff]
  refine or_congr_right ⟨fun hleaf ↦ ?_, fun hlast ↦ ?_⟩
  · by_contra hne; have hnext : k + 1 < L.length := by omega
    have hadj1 := hL.2.2.2.2.1 k hnext; cases k with
    | zero => exact hL.2.2.1 (hleaf.eq_of_adj hL.2.2.2.1.symm hadj1 ▸ List.getElem_mem hnext)
    | succ m =>
      have hadj0 : T.Adj L[m + 1] L[m] := by simpa using (hL.2.2.2.2.1 m hk).symm
      have hidx := (List.nodup_iff_injective_getElem.mp hL.2.1)
        (a₁ := ⟨m, by omega⟩) (a₂ := ⟨m + 2, hnext⟩) (hleaf.eq_of_adj hadj0 hadj1)
      simp at hidx
  · have hidx : L.length - 1 = k := by omega
    exact hidx ▸ hL.isLeaf_last
/-- On a leg `L` of length at least `2`, `legStandardWhiteSet L.tail` equals the intersection of
`L` with `adjustedGenStarWhiteSet T c`. -/
lemma legStandardWhiteSet_tail_eq {T : SimpleGraph V} (hT : T.IsTree) {c : V}
    {L : List V} (hL : IsPendentPath T c L) (_hl2 : 2 ≤ L.length) :
    legStandardWhiteSet L.tail = {x | x ∈ L} ∩ adjustedGenStarWhiteSet T c := by
  ext x; simp only [legStandardWhiteSet, Set.mem_inter_iff, Set.mem_ofPred_eq, List.length_tail,
    List.getElem_tail]
  refine ⟨fun ⟨i, hi, hx, hor⟩ ↦ ⟨hx ▸ List.getElem_mem (by omega),
      hx ▸ (mem_adjustedGenStarWhiteSet_leg_iff hT hL (by omega)).mpr (by omega)⟩,
    fun ⟨hxL, hxW⟩ ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL
  have hor := (mem_adjustedGenStarWhiteSet_leg_iff hT hL hk).mp hxW; have hk1 : 1 ≤ k := by omega
  exact ⟨k - 1, by omega, by congr 1; omega, by omega⟩
/-- Propagation along a pendent path `L` of length at least `2` for the adjusted coloring. -/
lemma adjusted_leg_pull_and_push {T : SimpleGraph V} (hT : T.IsTree) {c : V}
    {L : List V} (hL : IsPendentPath T c L) (hl2 : 2 ≤ L.length) {U : Set V} (hU : IsFort T U)
    (hsub : U ∩ {x | x ∈ L} ⊆ {x | x ∈ L} ∩ adjustedGenStarWhiteSet T c) :
    ((∃ x ∈ L, x ∈ U) → c ∈ U) ∧ (c ∈ U → {x | x ∈ L} ∩ adjustedGenStarWhiteSet T c ⊆ U) := by
  have h0_not_U : L[0]'hL.1 ∉ U := fun h0U ↦ by
    have :=
      (mem_adjustedGenStarWhiteSet_leg_iff hT hL hL.1).mp (hsub ⟨h0U, List.getElem_mem hL.1⟩).2
    omega
  have hsub_tail : U ∩ {x | x ∈ L.tail} ⊆ legStandardWhiteSet L.tail := fun x ⟨hxU, hxt⟩ ↦ by
    rw [legStandardWhiteSet_tail_eq hT hL hl2]; exact hsub ⟨hxU, List.mem_of_mem_tail hxt⟩
  have ⟨hpull, hpush⟩ := leg_fort_pull_and_push (hL.tail hl2) hU h0_not_U hsub_tail
  have htail0 : (L.tail)[0]'(hL.tail hl2).1 = L[1] := by simp
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxL, hxU⟩
    have hxt : x ∈ L.tail := by
      have hcons := List.cons_head_tail (List.ne_nil_of_length_pos hL.1)
      rw [← hcons, List.mem_cons, List.head_eq_getElem] at hxL
      exact hxL.resolve_left fun h ↦ h0_not_U (h ▸ hxU)
    have h1U : L[1] ∈ U := htail0 ▸ hpull ⟨x, hxt, hxU⟩; by_contra hc_not_U
    obtain ⟨w, hwU, hwne, hadj⟩ := hU.exists_ne_adj_mem_of_adj h0_not_U h1U (hL.2.2.2.2.1 0 hl2)
    rcases hL.adj_zero_or hadj with rfl | ⟨_, rfl⟩; exacts [hc_not_U hwU, hwne rfl]
  · intro hcU
    have h1U : L[1] ∈ U := by
      obtain ⟨w, hwU, hwne, hadj⟩ := hU.exists_ne_adj_mem_of_adj h0_not_U hcU hL.2.2.2.1.symm
      rcases hL.adj_zero_or hadj with rfl | ⟨_, rfl⟩; exacts [absurd rfl hwne, hwU]
    rw [← legStandardWhiteSet_tail_eq hT hL hl2]; exact hpush (htail0.symm ▸ h1U)
/-- Any vertex on `L` outside `adjustedGenStarWhiteSet T c` has two distinct neighbors in
`insert c ({y | y ∈ L} ∩ adjustedGenStarWhiteSet T c)`. -/
lemma IsPendentPath.exists_two_nbrs_in_adjusted {T : SimpleGraph V} (hT : T.IsTree) {c : V}
    {L : List V} (hL : IsPendentPath T c L) (_hl2 : 2 ≤ L.length) {x : V} (hxL : x ∈ L)
    (hxW : x ∉ adjustedGenStarWhiteSet T c) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∈ insert c ({y | y ∈ L} ∩ adjustedGenStarWhiteSet T c) ∧
      w₂ ∈ insert c ({y | y ∈ L} ∩ adjustedGenStarWhiteSet T c) ∧
      T.Adj x w₁ ∧ T.Adj x w₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
  have hnot : ¬ ((i + 1) % 2 = 0 ∨ i + 1 = L.length) :=
    fun h ↦ hxW ((mem_adjustedGenStarWhiteSet_leg_iff hT hL hi).mpr h)
  have hi_next : i + 1 < L.length := by omega
  have hw2 : L[i + 1] ∈ insert c ({y | y ∈ L} ∩ adjustedGenStarWhiteSet T c) :=
    Or.inr ⟨List.getElem_mem hi_next,
      (mem_adjustedGenStarWhiteSet_leg_iff hT hL hi_next).mpr (Or.inl (by omega))⟩
  by_cases hi0 : i = 0
  · subst hi0
    exact ⟨c, L[1], fun h ↦ hL.2.2.1 (h ▸ List.getElem_mem hi_next), Or.inl rfl, hw2,
      hL.2.2.2.1.symm, hL.2.2.2.2.1 0 hi_next⟩
  · have hw1 : L[i - 1] ∈ insert c ({y | y ∈ L} ∩ adjustedGenStarWhiteSet T c) :=
      Or.inr ⟨List.getElem_mem (by omega),
        (mem_adjustedGenStarWhiteSet_leg_iff hT hL (by omega)).mpr (Or.inl (by omega))⟩
    have hne : L[i - 1] ≠ L[i + 1] := fun heq ↦ by
      have hidx := (List.nodup_iff_injective_getElem.mp hL.2.1)
        (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, hi_next⟩) heq
      simp at hidx
    have hadj1 : T.Adj L[i] L[i - 1] := by
      have hidx : (i - 1) + 1 = i := by omega
      simpa [hidx] using (hL.2.2.2.2.1 (i - 1) (by omega)).symm
    exact ⟨L[i - 1], L[i + 1], hne, hw1, hw2, hadj1, hL.2.2.2.2.1 i hi_next⟩

/-- **Proposition 3.4 (`lem:adjusted`)**: If `T` is a finite generalized star with center `c` and
no legs of length one, the white vertices of the adjusted coloring form a minimal fort of `T`. -/
theorem IsGeneralizedStar.isMinimalFort_adjustedGenStarWhiteSet [Finite V] {T : SimpleGraph V}
    (hT : IsGeneralizedStar T) {c : V} (hc : IsHighDegree T c)
    (hnoleaf : ∀ u, T.Adj c u → ¬ T.IsLeaf u) :
      IsMinimalFort T (adjustedGenStarWhiteSet T c) := by
  have huniq_c : ∀ z, IsHighDegree T z → z = c := fun z hz ↦ hT.2.unique hz hc
  have hleg_of_adj : ∀ u, T.Adj c u →
      ∃ L, IsPendentPath T c L ∧ 2 ≤ L.length ∧ ∃ (hL : 0 < L.length), L[0] = u := by
    intro u hcu; obtain ⟨L, hL, hlen, h0⟩ := exists_isPendentPath_of_no_highDegree hT.1 hcu
      fun z ⟨p, hp, hu⟩ hhz ↦ by
        have hzc : z = c := huniq_c z hhz; subst hzc; cases p with
        | nil => simp at hu; exact T.ne_of_adj hcu hu.symm
        | @cons _ b _ hzb q => exact (Walk.cons_isPath_iff hzb q |>.mp hp).2 q.end_mem_support
    refine ⟨L, hL, ?_, hlen, h0⟩; by_contra hlt2; have hidx : L.length - 1 = 0 := by omega
    have hleaf := hL.isLeaf_last; simp only [hidx, h0] at hleaf; exact hnoleaf u hcu hleaf
  have hmem_leg_of_ne : ∀ x, x ≠ c → ∃ L, IsPendentPath T c L ∧ 2 ≤ L.length ∧ x ∈ L := by
    intro x hxc; obtain ⟨u, hcu, q, hq, hc_not⟩ := exists_first_step_of_ne hT.1 hxc
    obtain ⟨L, hL, hl2, hlen, h0⟩ := hleg_of_adj u hcu
    obtain ⟨q', hq', hc_not'⟩ : ∃ q' : T.Walk L[0] x, q'.IsPath ∧ c ∉ q'.support := by
      rw [h0]; exact ⟨q, hq, hc_not⟩
    exact ⟨L, hL, hl2, mem_isPendentPath_of_walk hL hlen q' hq' hc_not' (by omega)⟩
  have hfort : IsFort T (adjustedGenStarWhiteSet T c) := by
    refine ⟨⟨c, Or.inl (by simp)⟩, fun x hxW ⟨w, ⟨hxw, hwW⟩, huniq⟩ ↦ ?_⟩
    have hxc : x ≠ c := fun h ↦ hxW (h ▸ Or.inl (by simp))
    obtain ⟨L, hL, hl2, hxL⟩ := hmem_leg_of_ne x hxc
    obtain ⟨w₁, w₂, hw12, hw1, hw2, hxw1, hxw2⟩ := hL.exists_two_nbrs_in_adjusted hT.1 hl2 hxL hxW
    have hsub_W : insert c ({y | y ∈ L} ∩ adjustedGenStarWhiteSet T c) ⊆
        adjustedGenStarWhiteSet T c := by rintro y (rfl | ⟨_, hy⟩); exacts [Or.inl (by simp), hy]
    exact hw12 ((huniq w₁ ⟨hxw1, hsub_W hw1⟩).trans (huniq w₂ ⟨hxw2, hsub_W hw2⟩).symm)
  refine ⟨hfort, fun U hU hUfort ↦ hU.not_subset ?_⟩
  have hsub : ∀ L : List V, U ∩ {x | x ∈ L} ⊆ {x | x ∈ L} ∩ adjustedGenStarWhiteSet T c :=
    fun L x hx ↦ ⟨hx.2, hU.subset hx.1⟩
  have hcU : c ∈ U := by
    obtain ⟨x, hxU⟩ := hUfort.nonempty; by_cases hxc : x = c
    · exact hxc ▸ hxU
    · obtain ⟨L, hL, hl2, hxL⟩ := hmem_leg_of_ne x hxc
      exact (adjusted_leg_pull_and_push hT.1 hL hl2 hUfort (hsub L)).1 ⟨x, hxL, hxU⟩
  intro x hxW; by_cases hxc : x = c
  · exact hxc ▸ hcU
  · obtain ⟨L, hL, hl2, hxL⟩ := hmem_leg_of_ne x hxc
    exact (adjusted_leg_pull_and_push hT.1 hL hl2 hUfort (hsub L)).2 hcU ⟨hxL, hxW⟩

end GeneralizedStars

end Papers.arxiv_2501_19357
