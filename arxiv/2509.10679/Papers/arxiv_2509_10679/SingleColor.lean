module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10679.GallaiEdmonds

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# $CA$-Transfer, $AD$-Completion, $D$-Isolation, and $D$-Merging

Formalizes the remainder of Section 2 from `arXiv:2509.10679v1` (`monomatch.tex:1127-1518`)
under standard Lean axioms:
- Algorithm 2 (`alg:CA:trans`, `caTransfer`) and Lemma 2.8 (`lem:CA:trans`, `lem_caTransfer`),
- Algorithm 3 (`alg:AD:comp`, `adCompleteOn`, `adComplete`), `IsADCompleteOn`/`IsADComplete`,
  Lemma 2.9 (`lem:D:flation`, `lem_dFlation`, `lem_dFlation_induce`), and Corollary 2.10
  (`cor:AD:comp`, `cor_adComplete`, `cor_adCompleteOn`),
- Subsection 2.3 (`sec:isolation`): `IsDCompleteOn`/`IsDComplete`, `IsScattered`, Algorithm 4
  (`alg:D:isol`, `dIsolate`), Lemma 2.11 (`lem:D:isol`, `lem_dIsolate`), and Lemma 2.12
  (`lem:K`, `lem_erase_comp`),
- Subsection 2.4 (`sec:merging`): Algorithm 5 (`alg:D:merge`, `dMerge`) and Lemma 2.13
  (`lem:D:merge`, `lem_dMerge`).
-/

public section

namespace Papers.arxiv_2509_10679

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*}

/-! ### 0. Internal Clique-Matching and Partition Helpers -/

private lemma isMatchingSet_of_le {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {M : Set (Sym2 V)} (hM : G₁.IsMatchingSet M) : G₂.IsMatchingSet M :=
  ⟨fun e he ↦ by induction e using Sym2.ind with | _ a b => exact hle (hM.1 he), hM.2⟩

private lemma subtype_map_eq {P : V → Prop} [DecidablePred P] (F : Finset V)
    (hF : ∀ x ∈ F, P x) : (F.subtype P).map (Function.Embedding.subtype P) = F :=
  ext fun x ↦ ⟨fun h ↦ let ⟨_, ha, hax⟩ := mem_map.mp h; hax ▸ mem_subtype.mp ha,
    fun hx ↦ mem_map.mpr ⟨⟨x, hF x hx⟩, mem_subtype.mpr hx, rfl⟩⟩

private lemma card_sdiff_inter_add [DecidableEq V] (A B : Finset V) :
    (A \ B).card + (B ∩ A).card = A.card := by
  rw [show A \ B = A \ (B ∩ A) by ext y; simp]
  exact card_sdiff_add_card_eq_card inter_subset_right

private noncomputable def embOfCardLe {α β : Type*} (A : Finset α) (B : Finset β)
    (h : A.card ≤ B.card) : A ↪ B where
  toFun a := B.equivFin.symm ⟨(A.equivFin a).1, (A.equivFin a).2.trans_le h⟩
  inj' _ _ he := A.equivFin.injective (Fin.ext (by
    simpa using congrArg Fin.val (B.equivFin.symm.injective he)))

private lemma isMatchingSet_insert [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {u v : V} (hadj : G.Adj u v)
    (hu : u ∉ edgeMatchingVerts M) (hv : v ∉ edgeMatchingVerts M) :
    G.IsMatchingSet ((insert s(u, v) M : Finset (Sym2 V)) : Set (Sym2 V)) ∧ s(u, v) ∉ M := by
  have hd {e} (he : e ∈ M) : Disjoint (s(u, v) : Set V) e := Set.disjoint_left.mpr fun _ h1 h2 ↦
    (Sym2.mem_iff.mp h1).elim (hu <| · ▸ mem_edgeMatchingVerts_iff.mpr ⟨e, he, h2⟩)
      (hv <| · ▸ mem_edgeMatchingVerts_iff.mpr ⟨e, he, h2⟩)
  refine ⟨⟨fun _ he ↦ (mem_insert.mp (mem_coe.mp he)).elim (· ▸ hadj) (hM.1 ·),
    fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, fun h ↦ hu (mem_edgeMatchingVerts_iff.mpr ⟨_, h, by simp⟩)⟩
  rcases mem_insert.mp (mem_coe.mp he₁) with rfl | h1 <;>
    rcases mem_insert.mp (mem_coe.mp he₂) with rfl | h2
  exacts [absurd rfl hne, hd h2, (hd h1).symm, hM.2 h1 h2 hne]

private lemma isMatchingSet_union_of_disjoint_verts [DecidableEq V] {G : SimpleGraph V}
    {M₁ M₂ : Finset (Sym2 V)} (hM₁ : G.IsMatchingSet (M₁ : Set (Sym2 V)))
    (hM₂ : G.IsMatchingSet (M₂ : Set (Sym2 V)))
    (hdisj : Disjoint (edgeMatchingVerts M₁) (edgeMatchingVerts M₂)) :
    G.IsMatchingSet ((M₁ ∪ M₂ : Finset (Sym2 V)) : Set (Sym2 V)) ∧ Disjoint M₁ M₂ ∧
      edgeMatchingVerts (M₁ ∪ M₂) = edgeMatchingVerts M₁ ∪ edgeMatchingVerts M₂ := by
  have hd {e₁ e₂} (h1 : e₁ ∈ M₁) (h2 : e₂ ∈ M₂) : Disjoint (e₁ : Set V) e₂ :=
    Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ Finset.disjoint_left.mp hdisj
      (mem_edgeMatchingVerts_iff.mpr ⟨_, h1, hw₁⟩) (mem_edgeMatchingVerts_iff.mpr ⟨_, h2, hw₂⟩)
  refine ⟨⟨fun _ he ↦ (mem_union.mp (mem_coe.mp he)).elim (hM₁.1 ·) (hM₂.1 ·),
    fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      induction e using Sym2.ind with | _ a b =>
      exact Set.disjoint_left.mp (hd h1 h2) (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b),
    ext fun _ ↦ by simp only [mem_edgeMatchingVerts_iff, mem_union, or_and_right, exists_or]⟩
  rcases mem_union.mp (mem_coe.mp he₁) with h1 | h1 <;>
    rcases mem_union.mp (mem_coe.mp he₂) with h2 | h2
  exacts [hM₁.2 h1 h2 hne, hd h1 h2, (hd h2 h1).symm, hM₂.2 h1 h2 hne]

private lemma isMatchingSet_biUnion_of_pairwiseDisjoint [DecidableEq V] {ι : Type*}
    {G : SimpleGraph V} (s : Finset ι) (M : ι → Finset (Sym2 V))
    (hM : ∀ i ∈ s, G.IsMatchingSet (M i : Set (Sym2 V)))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ edgeMatchingVerts (M i))) :
    G.IsMatchingSet ((s.biUnion M : Finset (Sym2 V)) : Set (Sym2 V)) ∧
      (s.biUnion M).card = ∑ i ∈ s, (M i).card ∧
      edgeMatchingVerts (s.biUnion M) = s.biUnion (fun i ↦ edgeMatchingVerts (M i)) := by
  classical
  have hMdisj : (s : Set ι).PairwiseDisjoint M := fun i hi j hj hij ↦
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      induction e using Sym2.ind with | _ a b =>
      exact Finset.disjoint_left.mp (hdisj hi hj hij)
        (mem_edgeMatchingVerts_iff.mpr ⟨_, h1, Sym2.mem_mk_left a b⟩)
        (mem_edgeMatchingVerts_iff.mpr ⟨_, h2, Sym2.mem_mk_left a b⟩)
  refine ⟨⟨fun _ he ↦ let ⟨i, hi, hei⟩ := mem_biUnion.mp (mem_coe.mp he); (hM i hi).1 hei,
    fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, card_biUnion hMdisj,
    ext fun _ ↦ by simp only [mem_edgeMatchingVerts_iff, mem_biUnion]; tauto⟩
  obtain ⟨i₁, hi₁, hei₁⟩ := mem_biUnion.mp (mem_coe.mp he₁)
  obtain ⟨i₂, hi₂, hei₂⟩ := mem_biUnion.mp (mem_coe.mp he₂)
  exact if hij : i₁ = i₂ then (hM i₁ hi₁).2 hei₁ (hij ▸ hei₂) hne
  else Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ Finset.disjoint_left.mp (hdisj hi₁ hi₂ hij)
    (mem_edgeMatchingVerts_iff.mpr ⟨_, hei₁, hw₁⟩) (mem_edgeMatchingVerts_iff.mpr ⟨_, hei₂, hw₂⟩)

private lemma exists_perfect_matching_on_clique [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hcliq : G.IsClique (S : Set V)) (heven : Even S.card) :
    ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧
      edgeMatchingVerts M = S ∧ 2 * M.card = S.card := by
  obtain ⟨k, hk⟩ := heven; have h2k : S.card = 2 * k := by omega
  clear hk; induction k generalizing S with
  | zero => exact ⟨∅, ⟨fun _ h ↦ by simp at h, by simp⟩,
      ext fun _ ↦ by simp [card_eq_zero.mp (by omega : S.card = 0), mem_edgeMatchingVerts_iff],
      by simp [card_eq_zero.mp (by omega : S.card = 0)]⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (S.erase a).card)
    have hS' : ((S.erase a).erase b).card = 2 * k := by
      rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega
    obtain ⟨M', hM', hV', _⟩ := ih
      (hcliq.subset (coe_subset.mpr ((erase_subset _ _).trans (erase_subset _ _)))) hS'
    obtain ⟨hins, hnot⟩ := isMatchingSet_insert hM'
      (hcliq ha (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm)
      (hV' ▸ fun h ↦ notMem_erase _ _ (erase_subset _ _ h)) (hV' ▸ notMem_erase _ _)
    refine ⟨insert s(a, b) M', hins, ext fun x ↦ ?_, by rw [card_insert_of_notMem hnot]; omega⟩
    simp only [mem_edgeMatchingVerts_iff, mem_insert]; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨_, rfl | he', hxe⟩
      exacts [(Sym2.mem_iff.mp hxe).elim (· ▸ ha) (· ▸ (mem_erase.mp hb).2),
        erase_subset _ _ (erase_subset _ _ (hV' ▸ mem_edgeMatchingVerts_iff.mpr ⟨_, he', hxe⟩))]
    · exact if hxa : x = a then ⟨_, Or.inl rfl, hxa ▸ Sym2.mem_mk_left a b⟩
      else if hxb : x = b then ⟨_, Or.inl rfl, hxb ▸ Sym2.mem_mk_right a b⟩
      else (mem_edgeMatchingVerts_iff.mp (hV'.symm ▸ mem_erase.mpr
        ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩)).elim fun e ⟨he', hxe⟩ ↦ ⟨e, Or.inr he', hxe⟩

private lemma exists_near_perfect_matching_on_clique [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hcliq : G.IsClique (S : Set V)) (hodd : Odd S.card) {v : V} (hv : v ∈ S) :
    ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧
      edgeMatchingVerts M = S.erase v ∧ 2 * M.card + 1 = S.card := by
  obtain ⟨k, _⟩ := hodd; have := card_erase_add_one hv
  obtain ⟨M, hM, hV, _⟩ := exists_perfect_matching_on_clique
    (hcliq.subset (coe_subset.mpr (erase_subset v S))) ⟨k, by omega⟩; exact ⟨M, hM, hV, by omega⟩

private lemma exists_matching_of_cliques_cross [DecidableEq V] {G : SimpleGraph V}
    {A D : Finset V} {comps : Finset (Finset V)} (hdisjAD : Disjoint A D)
    (hcomp_props : ∀ K ∈ comps, K.Nonempty ∧ Odd K.card ∧ G.IsClique (K : Set V))
    (hcomp_disj : (comps : Set (Finset V)).PairwiseDisjoint id) (hcomp_un : comps.biUnion id = D)
    (c : A ↪ comps) (pick : A → V) (hpick_mem : ∀ a : A, pick a ∈ (c a).1)
    (hpick_adj : ∀ a : A, G.Adj a.1 (pick a)) {K₀ : Finset V} (hK₀ : K₀ ∈ comps)
    (hK₀_miss : ∀ a : A, (c a).1 ≠ K₀) {v : V} (hvK₀ : v ∈ K₀) :
    ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧
      M.card = A.card + ∑ K ∈ comps, K.card / 2 ∧ v ∉ edgeMatchingVerts M := by
  have hpick_D (a : A) : pick a ∈ D := hcomp_un ▸ mem_biUnion.mpr ⟨(c a).1, (c a).2, hpick_mem a⟩
  let Mcross : Finset (Sym2 V) := univ.image fun a : A ↦ s(a.1, pick a)
  have hMcross_card : Mcross.card = A.card := by
    rw [card_image_of_injective _ fun a₁ a₂ h ↦ (Sym2.eq_iff.mp h).elim (Subtype.ext ·.1)
      fun h1 ↦ (Finset.disjoint_left.mp hdisjAD a₁.2 (h1.1 ▸ hpick_D a₂)).elim,
      card_univ, Fintype.card_coe]
  have hMcross_match : G.IsMatchingSet (Mcross : Set (Sym2 V)) :=
    ⟨fun _ he ↦ let ⟨a, _, heq⟩ := mem_image.mp (mem_coe.mp he); heq ▸ hpick_adj a,
     fun _ he₁ _ he₂ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ by
      obtain ⟨a₁, _, rfl⟩ := mem_image.mp (mem_coe.mp he₁)
      obtain ⟨a₂, _, rfl⟩ := mem_image.mp (mem_coe.mp he₂)
      have ha₁₂ : a₁ ≠ a₂ := (hne <| · ▸ rfl)
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h
      exacts [ha₁₂ (Subtype.ext h), Finset.disjoint_left.mp hdisjAD a₁.2 (h ▸ hpick_D a₂),
        Finset.disjoint_left.mp hdisjAD a₂.2 (h ▸ hpick_D a₁), ha₁₂ (c.injective (Subtype.ext
          (by_contra fun hcne ↦ Finset.disjoint_left.mp (hcomp_disj (c a₁).2 (c a₂).2 hcne)
            (hpick_mem a₁) (h ▸ hpick_mem a₂))))]⟩
  let missIn : ∀ K ∈ comps, V := fun K hK ↦ if K = K₀ then v
    else if hf : ∃ a : A, (c a).1 = K then pick hf.choose else (hcomp_props K hK).1.choose
  have hmiss_mem (K : Finset V) (hK : K ∈ comps) : missIn K hK ∈ K := by
    dsimp only [missIn]; split_ifs with h0 hf
    exacts [h0 ▸ hvK₀, (Finset.ext_iff.mp hf.choose_spec _).mp (hpick_mem hf.choose),
      (hcomp_props K hK).1.choose_spec]
  have hMK_ex (K : comps) := exists_near_perfect_matching_on_clique
    (hcomp_props K.1 K.2).2.2 (hcomp_props K.1 K.2).2.1 (hmiss_mem K.1 K.2)
  let MK : comps → Finset (Sym2 V) := fun K ↦ (hMK_ex K).choose
  have hMK_verts (K : comps) : edgeMatchingVerts (MK K) = K.1.erase (missIn K.1 K.2) :=
    (hMK_ex K).choose_spec.2.1
  obtain ⟨hMc_match, hMc_card, hMc_verts⟩ := isMatchingSet_biUnion_of_pairwiseDisjoint
    (univ : Finset comps) MK (fun K _ ↦ (hMK_ex K).choose_spec.1) fun K₁ _ K₂ _ hne ↦ by
      dsimp only [Function.onFun]; rw [hMK_verts K₁, hMK_verts K₂]
      exact (hcomp_disj K₁.2 K₂.2 (hne <| Subtype.ext ·)).mono
        (erase_subset _ _) (erase_subset _ _)
  obtain ⟨hM_match, hM_disj, hM_verts⟩ := isMatchingSet_union_of_disjoint_verts
    hMcross_match hMc_match (Finset.disjoint_left.mpr fun _ hw1 hw2 ↦ by
      obtain ⟨_, he₁, hw₁e⟩ := mem_edgeMatchingVerts_iff.mp hw1
      obtain ⟨a, _, rfl⟩ := mem_image.mp he₁
      obtain ⟨K, _, hw₂⟩ := mem_biUnion.mp (hMc_verts ▸ hw2); rw [hMK_verts K] at hw₂
      refine (Sym2.mem_iff.mp hw₁e).elim (fun h ↦ Finset.disjoint_left.mp hdisjAD a.2
        (h ▸ hcomp_un ▸ mem_biUnion.mpr ⟨K.1, K.2, erase_subset _ _ hw₂⟩)) fun h ↦ ?_
      have hKeq : (c a).1 = K.1 := by_contra fun hne ↦ Finset.disjoint_left.mp
        (hcomp_disj (c a).2 K.2 hne) (hpick_mem a) (h ▸ erase_subset _ _ hw₂)
      have hm : missIn K.1 K.2 = pick a := by
        dsimp only [missIn]; split_ifs with h0 hf
        exacts [absurd (hKeq.trans h0) (hK₀_miss a),
          congrArg pick (c.injective (Subtype.ext (hf.choose_spec.trans hKeq.symm))),
          absurd ⟨a, hKeq⟩ hf]
      exact (mem_erase.mp (h ▸ hw₂)).1 hm.symm)
  refine ⟨_, hM_match, ?_, fun hv ↦ ?_⟩
  · have hpt (K : comps) : (MK K).card = K.1.card / 2 := by
      have := (hMK_ex K).choose_spec.2.2; dsimp only [MK]; omega
    rw [card_union_of_disjoint hM_disj, hMcross_card, hMc_card,
      sum_congr rfl (fun K _ ↦ hpt K), Finset.sum_coe_sort comps (fun K ↦ K.card / 2)]
  · rcases mem_union.mp (hM_verts ▸ hv) with hv1 | hv2
    · obtain ⟨_, he, hve⟩ := mem_edgeMatchingVerts_iff.mp hv1
      obtain ⟨a, _, rfl⟩ := mem_image.mp he; exact (Sym2.mem_iff.mp hve).elim
        (fun h ↦ Finset.disjoint_left.mp hdisjAD a.2
          (h ▸ hcomp_un ▸ mem_biUnion.mpr ⟨K₀, hK₀, hvK₀⟩))
        (fun h ↦ hK₀_miss a (by_contra fun hne ↦
          Finset.disjoint_left.mp (hcomp_disj (c a).2 hK₀ hne) (hpick_mem a) (h ▸ hvK₀)))
    · obtain ⟨K, _, hv2⟩ := mem_biUnion.mp (hMc_verts ▸ hv2); rw [hMK_verts K] at hv2
      have hKeq : K.1 = K₀ := by_contra fun hne ↦
        Finset.disjoint_left.mp (hcomp_disj K.2 hK₀ hne) (erase_subset _ _ hv2) hvK₀
      exact (mem_erase.mp hv2).1 (by dsimp only [missIn]; split_ifs; rfl)

private lemma geComps_eq_of_partition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : Finset V} {comps : Finset (Finset V)} (hD_eq : geD G = D)
    (hprops : ∀ K ∈ comps, K.Nonempty ∧ G.IsClique (K : Set V)) (hun : comps.biUnion id = D)
    (hclosed : ∀ K ∈ comps, ∀ u ∈ K, ∀ v ∈ D, G.Adj u v → v ∈ K) : geComps G = comps := by
  have hwalk {K : Finset V} (hK : K ∈ comps) {a b : ↥(D : Set V)}
      (q : (G.induce (D : Set V)).Walk a b) (haK : a.1 ∈ K) : b.1 ∈ K := by
    induction q with
    | nil => exact haK
    | @cons _ v _ _ _ ih => exact ih (hclosed _ hK _ haK _ v.2 ‹_›)
  have hreach {K : Finset V} (hK : K ∈ comps) {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
      ∃ (huD : u ∈ D) (hvD : v ∈ D), (G.induce (D : Set V)).Reachable ⟨u, huD⟩ ⟨v, hvD⟩ :=
    ⟨hun ▸ mem_biUnion.mpr ⟨_, hK, hu⟩, hun ▸ mem_biUnion.mpr ⟨_, hK, hv⟩,
      if huv : u = v then huv ▸ .refl _ else Adj.reachable ((hprops _ hK).2 hu hv huv)⟩
  ext K; rw [mem_geComps, hD_eq]; exact
    ⟨fun ⟨u, huD, hiff⟩ ↦ let ⟨K', hK', huK'⟩ := mem_biUnion.mp (hun ▸ huD)
      (ext fun v ↦ (hiff v).trans ⟨fun ⟨_, _, ⟨p⟩⟩ ↦ hwalk hK' p huK', hreach hK' huK'⟩) ▸ hK',
     fun hK ↦ let ⟨u, huK⟩ := (hprops K hK).1; ⟨u, hun ▸ mem_biUnion.mpr ⟨K, hK, huK⟩,
        fun v ↦ ⟨hreach hK huK, fun ⟨_, _, ⟨p⟩⟩ ↦ hwalk hK p huK⟩⟩⟩

private lemma subtype_injOn_of_pairwiseDisjoint {P : V → Prop} [DecidablePred P]
    {S : Finset (Finset V)} (hdisj : (S : Set (Finset V)).PairwiseDisjoint id)
    (hne : ∀ K ∈ S, (K.subtype P).Nonempty) :
    Set.InjOn (fun K : Finset V ↦ K.subtype P) (S : Set (Finset V)) := fun K₁ h₁ K₂ h₂ heq ↦ by
  classical obtain ⟨u, hu⟩ := hne K₁ h₁
  exact by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj h₁ h₂ hne)
    (mem_subtype.mp hu) (mem_subtype.mp ((Finset.ext_iff.mp heq u).mp hu))

private lemma subtype_pairwiseDisjoint_image [DecidableEq V] {P : V → Prop} [DecidablePred P]
    {S : Finset (Finset V)} (hdisj : (S : Set (Finset V)).PairwiseDisjoint id) :
    ((S.image (·.subtype P) : Finset (Finset {x : V // P x})) :
      Set (Finset {x : V // P x})).PairwiseDisjoint id :=
  fun _ h₁ _ h₂ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    obtain ⟨K₁, hK₁, rfl⟩ := mem_image.mp h₁; obtain ⟨K₂, hK₂, rfl⟩ := mem_image.mp h₂
    exact Finset.disjoint_left.mp (hdisj hK₁ hK₂ (fun h ↦ hne (congrArg (·.subtype P) h)))
      (mem_subtype.mp hx₁) (mem_subtype.mp hx₂)

private lemma subtype_map_sdiff [DecidableEq V] (K T : Finset V) :
    (K.subtype (· ∈ ((T : Set V)ᶜ))).map (Function.Embedding.subtype _) = K \ T := ext fun x ↦
  ⟨fun h ↦ let ⟨a, ha, hax⟩ := mem_map.mp h; hax ▸ mem_sdiff.mpr ⟨mem_subtype.mp ha, a.2⟩,
   fun hx ↦ mem_map.mpr ⟨⟨x, (mem_sdiff.mp hx).2⟩, mem_subtype.mpr (mem_sdiff.mp hx).1, rfl⟩⟩

private lemma geComps_induce_eq_mem [DecidableEq V] {G : SimpleGraph V} {S F : Finset V}
    (hFS : F ⊆ S) :
    F ∈ G.gallaiEdmondsComps S ↔
      F.subtype (· ∈ (S : Set V)) ∈ geComps (G.induce (S : Set V)) := by
  have himg := image_map_geComps_induce G S; have hsub := subtype_map_eq F hFS
  refine ⟨fun h ↦ let ⟨C, hC, hCeq⟩ := mem_image.mp (himg ▸ hsub.symm ▸ h)
      (Finset.map_injective (Function.Embedding.subtype _) hCeq : C = _) ▸ hC,
    fun h ↦ himg ▸ hsub ▸ mem_image_of_mem _ h⟩

private lemma odd_sum_card_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hodd : ∀ i ∈ s, Odd (f i)) : ∑ i ∈ s, f i = 2 * (∑ i ∈ s, f i / 2) + s.card := by
  rw [sum_congr rfl fun i hi ↦ (by obtain ⟨_, _⟩ := hodd i hi; omega : f i = 2 * (f i / 2) + 1),
    sum_add_distrib, sum_const, smul_eq_mul, mul_one, mul_sum]

private lemma mem_induce_of_map {s : Set V} {A : Finset V} {u : V} (hus : u ∈ s)
    {T : Finset ↥s} (hmap : T.map (Function.Embedding.subtype _) = A) (hu : u ∈ A) :
    ⟨u, hus⟩ ∈ T := by
  obtain ⟨⟨u', hu'⟩, hu'T, heq⟩ := mem_map.mp (hmap ▸ hu)
  exact (Subtype.ext heq : (⟨u', hu'⟩ : ↥s) = ⟨u, hus⟩) ▸ hu'T

/-! ### 1. Algorithm 2 (`alg:CA:trans`) and Lemma 2.8 (`lem:CA:trans`) -/

/-- Adds the single edge `{u, v}` to `G` (`CA`-transfer operation). -/
def caTransfer (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
theorem caTransfer_def (G : SimpleGraph V) (u v : V) :
    caTransfer G u v = G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by rw [caTransfer]
@[simp, grind =] theorem caTransfer_adj {G : SimpleGraph V} {u v x y : V} :
    (caTransfer G u v).Adj x y ↔
      G.Adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := by
  rw [caTransfer_def, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]; tauto
theorem le_caTransfer (G : SimpleGraph V) (u v : V) : G ≤ caTransfer G u v :=
  fun _ _ h ↦ caTransfer_adj.mpr (Or.inl h)

/-- $CA$-transfer on a $CAD$-complete graph empties $C$, moves `u` to $A$, preserving $\nu$. -/
theorem lem_caTransfer [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hcad : IsCADComplete G)
    {u v : V} (hu : u ∈ geC G) (hv : v ∈ geD G) :
    let G' := caTransfer G u v
    G ≤ G' ∧ geC G' = ∅ ∧ geA G' = insert u (geA G) ∧
      geD G' = geD G ∪ (geC G).erase u ∧ G'.maxMatchingSize = G.maxMatchingSize := by
  intro G'; have hle : G ≤ G' := le_caTransfer G u v
  have huv_ne : u ≠ v := fun h ↦ Finset.disjoint_left.mp (disjoint_geC_geD G) hu (h ▸ hv)
  have hmax_eq : G'.maxMatchingSize = G.maxMatchingSize :=
    lem_essential_add_edge (mem_union_left _ hu) v
  have hD_sub : geD G ⊆ geD G' := fun _ hw ↦
    let ⟨M, hM, hMcard, hwNot⟩ := mem_geD_iff_exists_isMatchingSet.mp hw
    mem_geD_iff_exists_isMatchingSet.mpr
      ⟨M, isMatchingSet_of_le hle hM, hMcard.trans hmax_eq.symm, hwNot⟩
  have hC_er_sub : (geC G).erase u ⊆ geD G' := fun z hz ↦ by
    obtain ⟨hzu, hzC⟩ := mem_erase.mp hz
    obtain ⟨M, hM, hMcard, hvNot⟩ := mem_geD_iff_exists_isMatchingSet.mp hv
    let MC := M.filter fun e ↦ e.toFinset ⊆ geC G
    have hMC_verts := ((thm_gallai_edmonds G).2.1 M hM hMcard).1
    have hMC_card : 2 * MC.card = (geC G).card := by
      rw [← hMC_verts, (hM.mono (coe_subset.mpr (filter_subset _ M))).card_edgeMatchingVerts]
    have := card_erase_add_one hu; have := card_erase_add_one (mem_erase.mpr ⟨hzu, hzC⟩)
    obtain ⟨k, _⟩ := even_card_geC G
    obtain ⟨Mrem, hMrem, hMrem_verts, _⟩ := exists_perfect_matching_on_clique
      (S := ((geC G).erase u).erase z) ((isCADComplete_iff_cliques.mp hcad).1.subset
        (coe_subset.mpr ((erase_subset _ _).trans (erase_subset _ _)))) ⟨k - 1, by omega⟩
    have hMrest_disj {x : V} (hx : x ∈ edgeMatchingVerts (M \ MC)) (hxC : x ∈ geC G) : False :=
      let ⟨_, he, hxe⟩ := mem_edgeMatchingVerts_iff.mp hx
      let ⟨_, he', hxe'⟩ := mem_edgeMatchingVerts_iff.mp (hMC_verts.symm ▸ hxC)
      (mem_sdiff.mp he).2
        ((hM.eq_of_mem (sdiff_subset he) (filter_subset _ M he') hxe hxe') ▸ he')
    obtain ⟨hM1, hdisj_M1, hM1_verts⟩ := isMatchingSet_union_of_disjoint_verts
      (hM.mono (coe_subset.mpr sdiff_subset)) hMrem (Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
        hMrest_disj hw₁ (erase_subset _ _ (erase_subset _ _ (hMrem_verts ▸ hw₂))))
    have hnot_uz {w : V} (hwC : w ∈ geC G) (hw_not : w ∉ ((geC G).erase u).erase z) :
        w ∉ edgeMatchingVerts ((M \ MC) ∪ Mrem) := fun h ↦
      (mem_union.mp (hM1_verts ▸ h)).elim (hMrest_disj · hwC) (fun h ↦ hw_not (hMrem_verts ▸ h))
    obtain ⟨hM2, hsuv_not⟩ := isMatchingSet_insert (isMatchingSet_of_le hle hM1)
      (caTransfer_adj.mpr (Or.inr ⟨huv_ne, Or.inl ⟨rfl, rfl⟩⟩))
      (hnot_uz hu fun h ↦ notMem_erase _ _ (erase_subset _ _ h)) fun h ↦
        (mem_union.mp (hM1_verts ▸ h)).elim
          (fun h ↦ (mem_edgeMatchingVerts_iff.mp h).elim fun _ ⟨he, hve⟩ ↦
            hvNot (mem_edgeMatchingVerts_iff.mpr ⟨_, sdiff_subset he, hve⟩))
          (fun h ↦ Finset.disjoint_left.mp (disjoint_geC_geD G)
            (erase_subset _ _ (erase_subset _ _ (hMrem_verts ▸ h))) hv)
    have hM2_card : (insert s(u, v) ((M \ MC) ∪ Mrem)).card = G'.maxMatchingSize := by
      have := card_sdiff_add_card_eq_card (filter_subset _ M : MC ⊆ M)
      rw [card_insert_of_notMem hsuv_not, card_union_of_disjoint hdisj_M1]
      dsimp only [MC] at *; omega
    refine mem_geD_iff_exists_isMatchingSet.mpr ⟨_, hM2, hM2_card, fun hz2 ↦ ?_⟩
    obtain ⟨e, he, hze⟩ := mem_edgeMatchingVerts_iff.mp hz2
    exact (mem_insert.mp he).elim (fun heq ↦ (Sym2.mem_iff.mp (heq ▸ hze)).elim hzu
        (fun h ↦ Finset.disjoint_left.mp (disjoint_geC_geD G) hzC (h ▸ hv)))
      fun he' ↦ hnot_uz hzC (notMem_erase _ _) (mem_edgeMatchingVerts_iff.mpr ⟨e, he', hze⟩)
  have hu_not_D' : u ∉ geD G' := fun huD' ↦ by
    obtain ⟨M', hM', hM'card, huNot⟩ := mem_geD_iff_exists_isMatchingSet.mp huD'
    refine (mem_geC.mp hu).1 (mem_geD_iff_exists_isMatchingSet.mpr ⟨M', ⟨fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      rcases caTransfer_adj.mp (hM'.1 he) with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [hG, (huNot (mem_edgeMatchingVerts_iff.mpr ⟨_, he, by simp⟩)).elim,
        (huNot (mem_edgeMatchingVerts_iff.mpr ⟨_, he, by simp⟩)).elim], hM'.2⟩,
      hM'card.trans hmax_eq, huNot⟩)
  have hA_not_D' (a : V) (ha : a ∈ geA G) (haD' : a ∈ geD G') : False := by
    obtain ⟨M', hM', hM'card, haNot⟩ := mem_geD_iff_exists_isMatchingSet.mp haD'
    have hCa := gallaiEdmondsC_erase_of_mem_gallaiEdmondsA (G := G) (S := univ) (geA_def G ▸ ha)
    have huC : u ∈ gallaiEdmondsC G (univ.erase a) := hCa.symm ▸ geC_def G ▸ hu
    have hEr := maxMatchedOn_sup_fromEdgeSet_of_notMem_D (G := G) (S := univ.erase a)
      (gallaiEdmondsC_subset G _ huC) (mem_gallaiEdmondsC.mp huC).2.1 (v := v)
    have hEr2 := maxMatchedOn_erase_of_mem_gallaiEdmondsA (G := G) (S := univ) (geA_def G ▸ ha)
    have hG'eq : (G ⊔ fromEdgeSet {s(u, v)}).maxMatchedOn (univ.erase a) =
        G'.maxMatchedOn (univ.erase a) := by rw [← caTransfer_def]
    obtain ⟨hm', hm'c⟩ := isMatchOn_matchOnOfMatchingSet (S := univ.erase a) hM'
      fun x hx ↦ mem_erase.mpr ⟨fun h ↦ haNot (h ▸ hx), mem_univ x⟩
    have := matchedOn_le_maxMatchedOn hm'
    have := maxMatchedOn_univ_eq_two_mul_maxMatchingSize G; omega
  have hD'_eq : geD G' = geD G ∪ (geC G).erase u := le_antisymm (fun x hxD' ↦
    if hxD : x ∈ geD G then mem_union_left _ hxD else if hxA : x ∈ geA G then
      (hA_not_D' x hxA hxD').elim else if hxu : x = u then (hu_not_D' (hxu ▸ hxD')).elim
      else mem_union_right _ (mem_erase.mpr ⟨hxu, mem_geC.mpr ⟨hxD, hxA⟩⟩))
    (union_subset hD_sub hC_er_sub)
  have hA'_eq : geA G' = insert u (geA G) := ext fun x ↦ by
    rw [mem_geA, hD'_eq]; simp only [mem_union, mem_erase, mem_insert]; refine ⟨fun ⟨hxNot, _⟩ ↦
      if hxu : x = u then Or.inl hxu else if hxA : x ∈ geA G then Or.inr hxA else
        (hxNot (Or.inr ⟨hxu, mem_geC.mpr ⟨fun h ↦ hxNot (Or.inl h), hxA⟩⟩)).elim, ?_⟩
    rintro (rfl | hxA)
    · exact ⟨fun h ↦ h.elim (Finset.disjoint_left.mp (disjoint_geC_geD G) hu) (·.1 rfl), v,
        Or.inl hv, caTransfer_adj.mpr (Or.inr ⟨huv_ne.symm, Or.inr ⟨rfl, rfl⟩⟩)⟩
    · obtain ⟨d, hdD, hadj⟩ := (mem_geA.mp hxA).2
      exact ⟨fun h ↦ h.elim (fun h ↦ Finset.disjoint_left.mp (disjoint_geD_geA G) h hxA)
        (fun h ↦ Finset.disjoint_left.mp (disjoint_geC_geA G) h.2 hxA), d, Or.inl hdD, hle hadj⟩
  exact ⟨hle, ext fun x ↦ by
    simp only [mem_geC, hD'_eq, hA'_eq, mem_union, mem_erase, mem_insert, notMem_empty, iff_false]
    rintro ⟨h1, h2⟩; exact h1 (if hxu : x = u then (h2 (Or.inl hxu)).elim else
      Or.inr ⟨hxu, ⟨fun h ↦ h1 (Or.inl h), fun h ↦ h2 (Or.inr h)⟩⟩), hA'_eq, hD'_eq, hmax_eq⟩

/-! ### 2. Algorithm 3 (`alg:AD:comp`), `IsADComplete`, and Partition Characterization -/

/-- Subset-parametric $AD$-completion of `G` on `S`. -/
noncomputable def adCompleteOn (G : SimpleGraph V) (S : Finset V) : SimpleGraph V := by
  classical exact let G₁ := cadCompleteOn G S
  if h : (gallaiEdmondsC G₁ S).Nonempty ∧ (G₁.gallaiEdmondsD S).Nonempty then
    cadCompleteOn (caTransfer G₁ h.1.choose h.2.choose) S else G₁

theorem adCompleteOn_def (G : SimpleGraph V) (S : Finset V) :
    adCompleteOn G S =
      let G₁ := cadCompleteOn G S
      @dite _ ((gallaiEdmondsC G₁ S).Nonempty ∧ (G₁.gallaiEdmondsD S).Nonempty) (Classical.dec _)
        (fun h ↦ cadCompleteOn (caTransfer G₁ h.1.choose h.2.choose) S) (fun _ ↦ G₁) := by
  classical rw [adCompleteOn]; dsimp only; congr!

theorem le_adCompleteOn (G : SimpleGraph V) (S : Finset V) : G ≤ adCompleteOn G S := by
  classical rw [adCompleteOn_def]; dsimp only; split_ifs
  exacts [(le_cadCompleteOn G S).trans ((le_caTransfer _ _ _).trans (le_cadCompleteOn _ S)),
    le_cadCompleteOn G S]

theorem adCompleteOn_adj_mem_of_adj_mem {G : SimpleGraph V} {S : Finset V}
    (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    ∀ ⦃u v : V⦄, (adCompleteOn G S).Adj u v → u ∈ S ∧ v ∈ S := by
  classical rw [adCompleteOn_def]; dsimp only; split_ifs with h
  · refine cadCompleteOn_adj_mem_of_adj_mem fun x y hxy ↦ ?_
    rcases caTransfer_adj.mp hxy with h1 | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [cadCompleteOn_adj_mem_of_adj_mem hiso h1,
      ⟨gallaiEdmondsC_subset _ S h.1.choose_spec, gallaiEdmondsD_subset _ S h.2.choose_spec⟩,
      ⟨gallaiEdmondsD_subset _ S h.2.choose_spec, gallaiEdmondsC_subset _ S h.1.choose_spec⟩]
  · exact cadCompleteOn_adj_mem_of_adj_mem hiso

/-- Full-graph $AD$-completion of `G`. -/
noncomputable def adComplete [Fintype V] (G : SimpleGraph V) : SimpleGraph V :=
  adCompleteOn G univ
theorem adComplete_def [Fintype V] (G : SimpleGraph V) :
    adComplete G = adCompleteOn G univ := by rw [adComplete]
theorem le_adComplete [Fintype V] (G : SimpleGraph V) : G ≤ adComplete G := le_adCompleteOn G univ

/-- Subset-parametric $AD$-completeness predicate: $CAD$-complete with $C(G, S) = \emptyset$. -/
def IsADCompleteOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsCADCompleteOn G S ∧ gallaiEdmondsC G S = ∅
theorem isADCompleteOn_def (G : SimpleGraph V) (S : Finset V) :
    IsADCompleteOn G S ↔ IsCADCompleteOn G S ∧ gallaiEdmondsC G S = ∅ := by rw [IsADCompleteOn]

/-- Full-graph $AD$-completeness predicate: $CAD$-complete with $C(G) = \emptyset$. -/
def IsADComplete [Fintype V] (G : SimpleGraph V) : Prop := IsCADComplete G ∧ geC G = ∅
theorem isADComplete_def [Fintype V] (G : SimpleGraph V) :
    IsADComplete G ↔ IsCADComplete G ∧ geC G = ∅ := by rw [IsADComplete]

theorem isADCompleteOn_iff_induce {G : SimpleGraph V} {S : Finset V} :
    IsADCompleteOn G S ↔ IsADComplete (G.induce (S : Set V)) := by
  have hA := map_geA_induce G S; have hC := map_geC_induce G S; have hK : ∀ [DecidableEq V],
      (geComps (G.induce (S : Set V))).image (Finset.map (Function.Embedding.subtype _)) =
        G.gallaiEdmondsComps S := fun [_] ↦ image_map_geComps_induce G S
  classical
  rw [isADCompleteOn_def, isADComplete_def, isCADCompleteOn_iff_cliques,
    isCADComplete_iff_cliques]
  constructor
  · rintro ⟨⟨_, hAadj, hKcliq⟩, hCempty⟩
    have hCind : geC (G.induce (S : Set V)) = ∅ := by simpa using hC.trans hCempty
    refine ⟨⟨by simp [hCind], fun a ha v hne ↦ hAadj a.1 (hA ▸ mem_map.mpr ⟨a, ha, rfl⟩)
      v.1 v.2 (fun h ↦ hne (Subtype.ext h)), fun K hK' u hu v hv hne ↦ hKcliq _
      (hK ▸ mem_image_of_mem _ hK') (mem_map.mpr ⟨u, hu, rfl⟩) (mem_map.mpr ⟨v, hv, rfl⟩)
      (fun h ↦ hne (Subtype.ext h))⟩, hCind⟩
  · rintro ⟨⟨_, hAadj, hKcliq⟩, hCind⟩
    have hCempty : gallaiEdmondsC G S = ∅ := by rw [← hC, hCind, map_empty]
    refine ⟨⟨by simp [hCempty], fun a ha v hv hne ↦ ?_, fun K hK' u hu v hv hne ↦ ?_⟩, hCempty⟩
    · exact hAadj _ (mem_induce_of_map (G.gallaiEdmondsA_subset S ha) hA ha) ⟨v, hv⟩
        (fun h ↦ hne (congrArg Subtype.val h))
    · obtain ⟨K₀, hK₀, rfl⟩ := mem_image.mp (hK ▸ hK')
      obtain ⟨u', hu', rfl⟩ := mem_map.mp hu; obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
      exact hKcliq K₀ hK₀ hu' hv' (fun h ↦ hne (congrArg Subtype.val h))

theorem isADCompleteOn_iff {G : SimpleGraph V} {S : Finset V} :
    IsADCompleteOn G S ↔ gallaiEdmondsC G S = ∅ ∧
      (∀ a ∈ G.gallaiEdmondsA S, ∀ v ∈ S, a ≠ v → G.Adj a v) ∧
      (∀ K ∈ G.gallaiEdmondsComps S, G.IsClique (K : Set V) ∧ Odd K.card) ∧
      (S.Nonempty → (G.gallaiEdmondsA S).card < (G.gallaiEdmondsComps S).card) := by
  rw [isADCompleteOn_def, isCADCompleteOn_iff_cliques]
  have hodd := (G.gallai_edmonds_structure S).1
  refine ⟨fun ⟨⟨_, hA, hK⟩, hC⟩ ↦ ⟨hC, hA, fun K hKm ↦ ⟨hK K hKm, hodd K hKm⟩, fun ⟨s, hs⟩ ↦ ?_⟩,
    fun ⟨hC, hA, hK, _⟩ ↦ ⟨⟨by simp [hC], hA, fun K hKm ↦ (hK K hKm).1⟩, hC⟩⟩
  have hDne : (G.gallaiEdmondsD S).Nonempty := by_contra fun hDempty ↦ by
    rw [not_nonempty_iff_eq_empty] at hDempty
    have hAempty : G.gallaiEdmondsA S = ∅ := by ext v; simp [mem_gallaiEdmondsA, hDempty]
    exact notMem_empty s (hC ▸ mem_gallaiEdmondsC.mpr ⟨hs, by simp [hDempty], by simp [hAempty]⟩)
  obtain ⟨v, hvD⟩ := hDne; obtain ⟨_, m, _, hmax, hmv⟩ := mem_gallaiEdmondsD.mp hvD
  have hlt : G.maxMatchedOn S < S.card := by
    rw [← hmax, matchedOn_def]; exact card_lt_card ⟨filter_subset _ S, fun hsub ↦ by
      have := hsub (G.gallaiEdmondsD_subset S hvD); simp [hmv] at this⟩
  have := (G.gallai_edmonds_structure S).2; omega

theorem isADComplete_iff [Fintype V] {G : SimpleGraph V} :
    IsADComplete G ↔ geC G = ∅ ∧ (∀ a ∈ geA G, ∀ v : V, a ≠ v → G.Adj a v) ∧
      (∀ K ∈ geComps G, G.IsClique (K : Set V) ∧ Odd K.card) ∧
      (Nonempty V → (geA G).card < (geComps G).card) := by
  rw [isADComplete_def, isCADComplete_iff_cliques]
  have heq := isADCompleteOn_iff (G := G) (S := (univ : Finset V))
  rw [isADCompleteOn_def, isCADCompleteOn_iff_cliques] at heq
  simpa only [geC_def, geA_def, geComps_def, mem_univ, forall_true_left, univ_nonempty_iff]
    using heq

/-- Converse partition characterization of $AD$-complete graphs and their matching number. -/
theorem isADComplete_of_partition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A D : Finset V} {comps : Finset (Finset V)}
    (hdisjAD : Disjoint A D) (hunAD : A ∪ D = univ)
    (hAadj : ∀ a ∈ A, ∀ v : V, a ≠ v → G.Adj a v)
    (hcomp_props : ∀ K ∈ comps, K.Nonempty ∧ Odd K.card ∧ G.IsClique (K : Set V))
    (hcomp_disj : (comps : Set (Finset V)).PairwiseDisjoint id) (hcomp_un : comps.biUnion id = D)
    (hcomp_closed : ∀ K ∈ comps, ∀ u ∈ K, ∀ v ∈ D, G.Adj u v → v ∈ K)
    (hlt : A.Nonempty → A.card < comps.card) :
    IsADComplete G ∧ geC G = ∅ ∧ geA G = A ∧ geD G = D ∧ geComps G = comps ∧
      G.maxMatchingSize = A.card + ∑ K ∈ comps, K.card / 2 := by
  let target : ℕ := A.card + ∑ K ∈ comps, K.card / 2
  have hD_card : D.card = ∑ K ∈ comps, K.card := by rw [← hcomp_un, card_biUnion hcomp_disj]; rfl
  have hK_sum := odd_sum_card_eq comps Finset.card fun K hK ↦ (hcomp_props K hK).2.1
  have hV_card : Fintype.card V = A.card + D.card := by
    rw [← card_univ, ← hunAD, card_union_of_disjoint hdisjAD]
  have h_upper {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
      M.card ≤ target ∧ (A.Nonempty → ∀ a ∈ A, a ∉ edgeMatchingVerts M → M.card < target) := by
    let outComps := comps.filter fun K ↦ ∃ u ∈ K, ∃ a ∈ A, s(u, a) ∈ M
    have hex_out (K : Finset V) (hK : K ∈ outComps) :
        ∃ a ∈ (edgeMatchingVerts M) ∩ A, ∃ u ∈ K, s(u, a) ∈ M :=
      let ⟨u, huK, a, haA, hua⟩ := (mem_filter.mp hK).2
      ⟨a, mem_inter.mpr ⟨mem_edgeMatchingVerts_iff.mpr ⟨_, hua, by simp⟩, haA⟩, u, huK, hua⟩
    have hout_le : outComps.card ≤ ((edgeMatchingVerts M) ∩ A).card := by
      rw [← Fintype.card_coe outComps, ← Fintype.card_coe ((edgeMatchingVerts M) ∩ A)]
      refine Fintype.card_le_of_injective (fun K ↦ ⟨(hex_out K.1 K.2).choose,
          (hex_out K.1 K.2).choose_spec.1⟩) fun K₁ K₂ heq ↦ Subtype.ext <| by
        obtain ⟨u₁, hu₁K, hua₁⟩ := (hex_out K₁.1 K₁.2).choose_spec.2
        obtain ⟨u₂, hu₂K, hua₂⟩ := (hex_out K₂.1 K₂.2).choose_spec.2
        rcases Sym2.eq_iff.mp (hM.eq_of_mem hua₁ hua₂ (Sym2.mem_mk_right u₁ _)
            (Subtype.mk.inj heq ▸ Sym2.mem_mk_right u₂ _)) with ⟨hu_eq, _⟩ | ⟨hu_eq, _⟩
        · exact by_contra fun hne ↦ Finset.disjoint_left.mp
            (hcomp_disj (mem_filter.mp K₁.2).1 (mem_filter.mp K₂.2).1 hne) hu₁K (hu_eq ▸ hu₂K)
        · exact (Finset.disjoint_left.mp hdisjAD (hu_eq ▸ (mem_inter.mp
            (hex_out K₂.1 K₂.2).choose_spec.1).2)
            (hcomp_un ▸ mem_biUnion.mpr ⟨K₁.1, (mem_filter.mp K₁.2).1, hu₁K⟩)).elim
    have hex_miss (K : Finset V) (hK : K ∈ comps \ outComps) :
        ∃ v ∈ D \ edgeMatchingVerts M, v ∈ K := by
      obtain ⟨hKcomps, hKnot⟩ := mem_sdiff.mp hK; by_contra hnone; push Not at hnone
      have hMK_verts : edgeMatchingVerts (M.filter fun e ↦ e.toFinset ⊆ K) = K := by
        ext u; simp only [mem_edgeMatchingVerts_iff, mem_filter]
        refine ⟨fun ⟨_, ⟨_, heK⟩, hue⟩ ↦ heK (Sym2.mem_toFinset.mpr hue), fun huK ↦ ?_⟩
        obtain ⟨e, heM, hue⟩ := mem_edgeMatchingVerts_iff.mp (by_contra fun hn ↦
          hnone u (mem_sdiff.mpr ⟨hcomp_un ▸ mem_biUnion.mpr ⟨K, hKcomps, huK⟩, hn⟩) huK)
        refine ⟨e, ⟨heM, fun w hw ↦ ?_⟩, hue⟩; induction e using Sym2.ind with | _ x y =>
        have hstep {z : V} (hadj : G.Adj u z) (hsu : s(u, z) ∈ M) : z ∈ K :=
          (mem_union.mp (hunAD.symm ▸ mem_univ z)).elim
            (fun hzA ↦ (hKnot (mem_filter.mpr ⟨hKcomps, u, huK, z, hzA, hsu⟩)).elim)
            (hcomp_closed K hKcomps u huK z · hadj)
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
          rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl
        exacts [huK, hstep (hM.1 heM) heM, hstep (hM.1 heM).symm (Sym2.eq_swap ▸ heM), huK]
      obtain ⟨_, _⟩ := (by rw [← hMK_verts, (hM.mono (coe_subset.mpr
        (filter_subset _ M))).card_edgeMatchingVerts]; exact ⟨_, by ring⟩ : Even K.card)
      obtain ⟨_, _⟩ := (hcomp_props K hKcomps).2.1; omega
    have hmiss : (comps \ outComps).card ≤ (D \ edgeMatchingVerts M).card := by
      rw [← Fintype.card_coe (comps \ outComps), ← Fintype.card_coe (D \ edgeMatchingVerts M)]
      refine Fintype.card_le_of_injective (fun K ↦ ⟨(hex_miss K.1 K.2).choose,
          (hex_miss K.1 K.2).choose_spec.1⟩) fun K₁ K₂ h ↦ Subtype.ext <| by_contra fun hne ↦
        Finset.disjoint_left.mp (hcomp_disj (mem_sdiff.mp K₁.2).1 (mem_sdiff.mp K₂.2).1 hne)
          (hex_miss K₁.1 K₁.2).choose_spec.2
          (Subtype.mk.inj h ▸ (hex_miss K₂.1 K₂.2).choose_spec.2)
    have hverts_le :
        (edgeMatchingVerts M).card + (D \ edgeMatchingVerts M).card ≤ Fintype.card V := by
      rw [← card_univ, ← card_union_of_disjoint disjoint_sdiff_self_right]
      exact card_le_card (subset_univ _)
    have := card_sdiff_add_card_eq_card (show outComps ⊆ comps from filter_subset _ comps)
    have := card_le_card (inter_subset_right : (edgeMatchingVerts M) ∩ A ⊆ A)
    have := hM.card_edgeMatchingVerts; refine ⟨by omega, fun _ a haA haNot ↦ ?_⟩
    have := card_lt_card ⟨inter_subset_right, fun h ↦ haNot (mem_inter.mp (h haA)).1⟩; omega
  have hex_miss (v : V) (hvD : v ∈ D) : ∃ M : Finset (Sym2 V),
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = target ∧ v ∉ edgeMatchingVerts M := by
    obtain ⟨K₀, hK₀, hvK₀⟩ := mem_biUnion.mp (hcomp_un ▸ hvD)
    have hAle : A.card ≤ (comps.erase K₀).card := by
      have := card_erase_add_one hK₀
      exact if hAne : A.Nonempty then by have := hlt hAne; omega
      else by rw [not_nonempty_iff_eq_empty.mp hAne]; simp
    let f := embOfCardLe A (comps.erase K₀) hAle
    let c : A ↪ comps := ⟨fun a ↦ ⟨(f a).1, erase_subset _ _ (f a).2⟩,
      fun _ _ h ↦ f.injective (Subtype.ext (Subtype.mk.inj h))⟩
    exact exists_matching_of_cliques_cross hdisjAD hcomp_props hcomp_disj hcomp_un c
      (fun a ↦ (hcomp_props (c a).1 (c a).2).1.choose)
      (fun a ↦ (hcomp_props (c a).1 (c a).2).1.choose_spec)
      (fun a ↦ hAadj a.1 a.2 _ fun h ↦ Finset.disjoint_left.mp hdisjAD a.2 (h ▸ hcomp_un ▸
        mem_biUnion.mpr ⟨(c a).1, (c a).2, (hcomp_props _ (c a).2).1.choose_spec⟩))
      hK₀ (fun a ↦ (mem_erase.mp (f a).2).1) hvK₀
  have hmax_eq : G.maxMatchingSize = target := by
    by_cases hDne : D.Nonempty
    · obtain ⟨v, hvD⟩ := hDne; obtain ⟨M₀, hM₀, hM₀card, _⟩ := hex_miss v hvD
      exact le_antisymm (maxMatchingSize_le_iff.mpr fun _ hM ↦ (h_upper hM).1)
        (hM₀card ▸ hM₀.card_le_maxMatchingSize)
    · rw [not_nonempty_iff_eq_empty] at hDne
      have hce : comps = ∅ := eq_empty_iff_forall_notMem.mpr fun K hK ↦ absurd
        (hcomp_un ▸ mem_biUnion.mpr ⟨K, hK, (hcomp_props K hK).1.choose_spec⟩) (by simp [hDne])
      have hAe : A = ∅ := by_contra fun hAne ↦ by
        have := hlt (nonempty_iff_ne_empty.mpr hAne); simp [hce] at this
      have : IsEmpty V := ⟨fun x ↦ by
        have hx : x ∈ A ∪ D := hunAD.symm ▸ mem_univ x; simp [hAe, hDne] at hx⟩
      have := G.two_mul_maxMatchingSize_le_card; simp [target, hAe, hce] at *; omega
  have hD_eq : geD G = D := ext fun v ↦
    ⟨fun hv ↦ (mem_union.mp (hunAD.symm ▸ mem_univ v)).elim (fun hvA ↦ by
        obtain ⟨M, hM, _, hvNot⟩ := mem_geD_iff_exists_isMatchingSet.mp hv
        have := (h_upper hM).2 ⟨v, hvA⟩ v hvA hvNot; omega) id,
     fun hv ↦ let ⟨M, hM, hMcard, hvNot⟩ := hex_miss v hv
       mem_geD_iff_exists_isMatchingSet.mpr ⟨M, hM, hMcard.trans hmax_eq.symm, hvNot⟩⟩
  have hA_eq : geA G = A := ext fun a ↦ by
    rw [mem_geA, hD_eq]; refine ⟨fun ⟨haD, _⟩ ↦
      (mem_union.mp (hunAD.symm ▸ mem_univ a)).resolve_right haD, fun haA ↦ ?_⟩
    obtain ⟨K, hK⟩ := card_pos.mp (by have := hlt ⟨a, haA⟩; omega : 0 < comps.card)
    obtain ⟨d, hdK⟩ := (hcomp_props K hK).1
    have hdD : d ∈ D := hcomp_un ▸ mem_biUnion.mpr ⟨K, hK, hdK⟩
    exact ⟨fun h ↦ Finset.disjoint_left.mp hdisjAD haA h, d, hdD,
      (hAadj a haA d fun h ↦ Finset.disjoint_left.mp hdisjAD haA (h ▸ hdD)).symm⟩
  have hC_eq : geC G = ∅ := ext fun x ↦ by
    rw [mem_geC, hD_eq, hA_eq]; simp only [notMem_empty, iff_false]
    exact (mem_union.mp (hunAD.symm ▸ mem_univ x)).elim
      (fun h ⟨_, hA⟩ ↦ hA h) (fun h ⟨hD, _⟩ ↦ hD h)
  have hcomps_eq : geComps G = comps := geComps_eq_of_partition hD_eq
    (fun K hK ↦ ⟨(hcomp_props K hK).1, (hcomp_props K hK).2.2⟩) hcomp_un hcomp_closed
  refine ⟨isADComplete_iff.mpr ⟨hC_eq, fun a ha ↦ hAadj a (hA_eq ▸ ha),
    fun K hK ↦ ⟨(hcomp_props K (hcomps_eq ▸ hK)).2.2, (hcomp_props K (hcomps_eq ▸ hK)).2.1⟩,
    fun ⟨x⟩ ↦ ?_⟩, hC_eq, hA_eq, hD_eq, hcomps_eq, hmax_eq⟩
  rw [hA_eq, hcomps_eq]; refine if hAne : A.Nonempty then hlt hAne else ?_
  rw [not_nonempty_iff_eq_empty.mp hAne, card_empty]
  obtain ⟨K, hK, _⟩ := mem_biUnion.mp (hcomp_un ▸ (mem_union.mp (hunAD.symm ▸ mem_univ x))
    |>.resolve_left (by simp [not_nonempty_iff_eq_empty.mp hAne]))
  exact card_pos.mpr ⟨K, hK⟩

/-- Matching number formula for an $AD$-complete graph. -/
theorem maxMatchingSize_eq_of_isADComplete [Fintype V] {G : SimpleGraph V}
    (hAD : IsADComplete G) :
    G.maxMatchingSize = (geA G).card + ∑ K ∈ geComps G, K.card / 2 := by
  classical
  have hcard := card_add_card_geA_eq G; have h1 := card_geC_add_geA_add_geD G
  rw [(isADComplete_def G).mp hAD |>.2, card_empty, zero_add] at h1
  have hprops := geComps_props G; have hD_card : (geD G).card = ∑ K ∈ geComps G, K.card := by
    rw [← hprops.2.2.2, card_biUnion hprops.2.2.1]; rfl
  have hK_sum := odd_sum_card_eq (geComps G) Finset.card
    fun K hK ↦ ((isADComplete_iff.mp hAD).2.2.1 K hK).2
  omega

/-- Graph obtained by replacing component `K` with a clique `K'` joined to `geA G`. -/
noncomputable def dFlationGraph [Fintype V] (G : SimpleGraph V) (K : Finset V) (K' : Type*) :
    SimpleGraph ({v : V // v ∉ K} ⊕ K') where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
    | Sum.inl x, Sum.inr _ => x.1 ∈ geA G
    | Sum.inr _, Sum.inl y => y.1 ∈ geA G
    | Sum.inr x, Sum.inr y => x ≠ y
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only at h ⊢ <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with | inl x => exact G.loopless.irrefl _ h | inr => exact h rfl⟩

theorem dFlationGraph_def [Fintype V] (G : SimpleGraph V) (K : Finset V) (K' : Type*) :
    (dFlationGraph G K K').Adj = fun x y ↦ match x, y with
      | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
      | Sum.inl x, Sum.inr _ => x.1 ∈ geA G
      | Sum.inr _, Sum.inl y => y.1 ∈ geA G
      | Sum.inr x, Sum.inr y => x ≠ y := by ext x y; cases x <;> cases y <;> rfl

@[simp, grind =] theorem dFlationGraph_adj_inl_inl [Fintype V] {G : SimpleGraph V}
    {K : Finset V} {K' : Type*} {x y : {v : V // v ∉ K}} :
    (dFlationGraph G K K').Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x.1 y.1 := by
  rw [dFlationGraph_def]
@[simp, grind =] theorem dFlationGraph_adj_inl_inr [Fintype V] {G : SimpleGraph V} {K : Finset V}
    {K' : Type*} {x : {v : V // v ∉ K}} {y : K'} :
    (dFlationGraph G K K').Adj (Sum.inl x) (Sum.inr y) ↔ x.1 ∈ geA G := by rw [dFlationGraph_def]
@[simp, grind =] theorem dFlationGraph_adj_inr_inl [Fintype V] {G : SimpleGraph V} {K : Finset V}
    {K' : Type*} {x : K'} {y : {v : V // v ∉ K}} :
    (dFlationGraph G K K').Adj (Sum.inr x) (Sum.inl y) ↔ y.1 ∈ geA G := by rw [dFlationGraph_def]
@[simp, grind =] theorem dFlationGraph_adj_inr_inr [Fintype V] {G : SimpleGraph V} {K : Finset V}
    {K' : Type*} {x y : K'} :
    (dFlationGraph G K K').Adj (Sum.inr x) (Sum.inr y) ↔ x ≠ y := by rw [dFlationGraph_def]

/-- Replacing odd component `K` by odd clique `K'` preserves $AD$-completeness. -/
theorem lem_dFlation [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hAD : IsADComplete G)
    {K : Finset V} (hK : K ∈ geComps G) {K' : Type*} [Fintype K'] [DecidableEq K']
    (hK'odd : Odd (Fintype.card K')) :
    let G' := dFlationGraph G K K'
    IsADComplete G' ∧ geC G' = ∅ ∧
      geA G' = ((geA G).subtype (· ∉ K)).map ⟨Sum.inl, Sum.inl_injective⟩ ∧
      geD G' = ((geD G \ K).subtype (· ∉ K)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        univ.map ⟨Sum.inr, Sum.inr_injective⟩ ∧
      (geComps G').card = (geComps G).card ∧
      2 * G'.maxMatchingSize + K.card = 2 * G.maxMatchingSize + Fintype.card K' := by
  classical
  intro G'; have hst := isADComplete_iff.mp hAD; have hprops := geComps_props G
  have hKA_disj : Disjoint K (geA G) := (disjoint_geD_geA G).mono_left (hprops.1 K hK).2.1
  let lift : Finset V → Finset ({v : V // v ∉ K} ⊕ K') :=
    fun F ↦ (F.subtype (· ∉ K)).map ⟨Sum.inl, Sum.inl_injective⟩
  have hli {F : Finset V} {v : {v : V // v ∉ K}} : Sum.inl v ∈ lift F ↔ v.1 ∈ F := by
    simp [lift, mem_subtype]
  have hlr {F : Finset V} {y : K'} : Sum.inr y ∉ lift F := by simp [lift]
  have hlc (F : Finset V) (hdisj : Disjoint F K) : (lift F).card = F.card := by
    rw [card_map, ← card_map (Function.Embedding.subtype (· ∉ K)),
      subtype_map_eq (P := (· ∉ K)) F fun _ hx h ↦ Finset.disjoint_left.mp hdisj hx h]
  let K'set : Finset ({v : V // v ∉ K} ⊕ K') := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let comps' := insert K'set (((geComps G).erase K).image lift)
  have hK'ne : K'set.Nonempty := let ⟨_, _⟩ := hK'odd
    let ⟨y⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card K')
    ⟨Sum.inr y, mem_map.mpr ⟨y, mem_univ y, rfl⟩⟩
  have hK'card : K'set.card = Fintype.card K' := by rw [card_map, card_univ]
  have hK'notMem : K'set ∉ ((geComps G).erase K).image lift := fun hmem ↦ by
    obtain ⟨_, _, hCeq⟩ := mem_image.mp hmem; obtain ⟨x, hx⟩ := hK'ne
    have hx' := hCeq ▸ hx; obtain ⟨_, _, rfl⟩ := mem_map.mp hx; exact hlr hx'
  have hlift_inj : Set.InjOn lift ((geComps G).erase K : Set (Finset V)) :=
    fun C₁ h₁ C₂ h₂ heq ↦ by
      obtain ⟨u, hu⟩ := (hprops.1 C₁ (mem_erase.mp h₁).2).1; have huK : u ∉ K := fun h ↦
        Finset.disjoint_left.mp (hprops.2.2.1 (mem_erase.mp h₁).2 hK (mem_erase.mp h₁).1) hu h
      exact by_contra fun hne ↦ Finset.disjoint_left.mp
        (hprops.2.2.1 (mem_erase.mp h₁).2 (mem_erase.mp h₂).2 hne) hu
        (hli.mp (heq ▸ hli.mpr hu : Sum.inl ⟨u, huK⟩ ∈ lift C₂))
  have hcomp_props' : ∀ C' ∈ comps', C'.Nonempty ∧ Odd C'.card ∧ G'.IsClique (C' : Set _) :=
    fun C' hC' ↦ (mem_insert.mp hC').elim (· ▸ ⟨hK'ne, hK'card ▸ hK'odd, fun _ hx _ hy hne ↦ by
      obtain ⟨_, _, rfl⟩ := mem_map.mp hx; obtain ⟨_, _, rfl⟩ := mem_map.mp hy
      exact dFlationGraph_adj_inr_inr.mpr (fun h ↦ hne (congrArg Sum.inr h))⟩) fun hCimg ↦ by
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hCimg; have hCin := mem_erase.mp hC
        have hCK := hprops.2.2.1 hCin.2 hK hCin.1; obtain ⟨u, hu⟩ := (hprops.1 C hCin.2).1
        exact ⟨⟨Sum.inl ⟨u, fun h ↦ Finset.disjoint_left.mp hCK hu h⟩, hli.mpr hu⟩,
          (hlc C hCK).symm ▸ (hst.2.2.1 C hCin.2).2, fun
            | Sum.inr _, hx, _, _, _ => (hlr hx).elim | _, _, Sum.inr _, hy, _ => (hlr hy).elim
            | Sum.inl x, hx, Sum.inl y, hy, hne => dFlationGraph_adj_inl_inl.mpr
                ((hst.2.2.1 C hCin.2).1 (hli.mp hx) (hli.mp hy)
                  (fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))))⟩
  have hcomps'_card : comps'.card = (geComps G).card := by
    rw [card_insert_of_notMem hK'notMem, card_image_of_injOn hlift_inj, card_erase_of_mem hK]
    have : 0 < (geComps G).card := card_pos.mpr ⟨K, hK⟩; omega
  have hcomp_closed' : ∀ C' ∈ comps', ∀ u ∈ C', ∀ v ∈ lift (geD G \ K) ∪ K'set,
      G'.Adj u v → v ∈ C' := fun C' hC' u hu v hvD' hadj ↦ by
    rcases mem_insert.mp hC' with rfl | hCimg
    · obtain ⟨_, _, rfl⟩ := mem_map.mp hu; rcases v with v | z
      · exact (mem_union.mp hvD').elim (fun h1 ↦ (Finset.disjoint_left.mp (disjoint_geD_geA G)
            (mem_sdiff.mp (hli.mp h1)).1 (dFlationGraph_adj_inr_inl.mp hadj)).elim)
          fun h2 ↦ False.elim (by simp [K'set] at h2)
      · exact mem_map.mpr ⟨z, mem_univ z, rfl⟩
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp hCimg; rcases u with u | _
      · rcases v with w | _
        · exact (mem_union.mp hvD').elim
            (fun h1 ↦ hli.mpr (hprops.2.1 C (mem_erase.mp hC).2 u.1 (hli.mp hu)
              w.1 (mem_sdiff.mp (hli.mp h1)).1 (dFlationGraph_adj_inl_inl.mp hadj)))
            fun h2 ↦ False.elim (by simp [K'set] at h2)
        · exact (Finset.disjoint_left.mp (disjoint_geD_geA G)
            ((hprops.1 C (mem_erase.mp hC).2).2.1 (hli.mp hu))
            (dFlationGraph_adj_inl_inr.mp hadj)).elim
      · exact (hlr hu).elim
  obtain ⟨hAD', hC', hA', hD', hcomps', _⟩ := isADComplete_of_partition (G := G')
    (A := lift (geA G)) (D := lift (geD G \ K) ∪ K'set) (Finset.disjoint_left.mpr fun
      | Sum.inr _, hxA, _ => hlr hxA
      | Sum.inl _, hxA, hxD => (mem_union.mp hxD).elim (fun h1 ↦ Finset.disjoint_left.mp
          (disjoint_geD_geA G) (mem_sdiff.mp (hli.mp h1)).1 (hli.mp hxA))
          (fun h2 ↦ False.elim (by simp [K'set] at h2)))
    (ext fun
      | Sum.inr _ => by simp [K'set]
      | Sum.inl v => by
        simp only [mem_union, mem_univ, iff_true]
        refine if hvA : v.1 ∈ geA G then Or.inl (hli.mpr hvA) else ?_
        have hvU := geC_union_geA_union_geD G ▸ mem_univ v.1
        rw [hst.1, empty_union, mem_union] at hvU
        exact Or.inr (Or.inl (hli.mpr (mem_sdiff.mpr ⟨hvU.resolve_left hvA, v.2⟩))))
    (fun
      | Sum.inr _, ha, _, _ => (hlr ha).elim
      | Sum.inl a, ha, Sum.inl v, hne => dFlationGraph_adj_inl_inl.mpr
          (hst.2.1 a.1 (hli.mp ha) v.1 (fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))))
      | Sum.inl _, ha, Sum.inr _, _ => dFlationGraph_adj_inl_inr.mpr (hli.mp ha))
    hcomp_props' (fun C₁ hC₁ C₂ hC₂ hne ↦ Finset.disjoint_left.mpr fun
      | Sum.inr y, hx₁, hx₂ => by
        rcases mem_insert.mp hC₁ with rfl | h1 <;> rcases mem_insert.mp hC₂ with rfl | h2
        · exact hne rfl
        · obtain ⟨_, h, rfl⟩ := mem_image.mp h2; exact hlr hx₂
        · obtain ⟨_, h, rfl⟩ := mem_image.mp h1; exact hlr hx₁
        · obtain ⟨_, _, rfl⟩ := mem_image.mp h1; exact hlr hx₁
      | Sum.inl v, hx₁, hx₂ => by
        rcases mem_insert.mp hC₁ with rfl | h1
        · obtain ⟨_, _, h⟩ := mem_map.mp hx₁; cases h
        · rcases mem_insert.mp hC₂ with rfl | h2
          · obtain ⟨_, _, h⟩ := mem_map.mp hx₂; cases h
          · obtain ⟨_, h1', rfl⟩ := mem_image.mp h1; obtain ⟨_, h2', rfl⟩ := mem_image.mp h2
            exact Finset.disjoint_left.mp
              (hprops.2.2.1 (mem_erase.mp h1').2 (mem_erase.mp h2').2
                (fun h ↦ hne (congrArg lift h))) (hli.mp hx₁) (hli.mp hx₂))
    (ext fun x ↦ ⟨fun hx ↦ let ⟨_, hC', hxC'⟩ := mem_biUnion.mp hx; (mem_insert.mp hC').elim
        (fun h ↦ mem_union_right _ (h ▸ hxC')) fun hCimg ↦ by
          obtain ⟨C, hC, rfl⟩ := mem_image.mp hCimg; cases x with
          | inr => exact (hlr hxC').elim
          | inl v => exact mem_union_left _ (hli.mpr
              (mem_sdiff.mpr ⟨(hprops.1 C (mem_erase.mp hC).2).2.1 (hli.mp hxC'), v.2⟩)),
      fun hx ↦ (mem_union.mp hx).elim (fun hxD' ↦ by
        cases x with
        | inr => exact (hlr hxD').elim
        | inl v =>
          obtain ⟨hvD, hvK⟩ := mem_sdiff.mp (hli.mp hxD')
          obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp (hprops.2.2.2 ▸ hvD)
          exact mem_biUnion.mpr ⟨lift C, mem_insert_of_mem (mem_image_of_mem _
            (mem_erase.mpr ⟨fun h ↦ hvK (h ▸ hvC), hC⟩)), hli.mpr hvC⟩)
        fun hxK' ↦ mem_biUnion.mpr ⟨K'set, mem_insert_self _ _, hxK'⟩⟩)
    hcomp_closed'
    fun | ⟨Sum.inl v, _⟩ => by rw [hlc (geA G) hKA_disj.symm, hcomps'_card]; exact hst.2.2.2 ⟨v.1⟩
        | ⟨Sum.inr _, hx⟩ => (hlr hx).elim
  have : ∑ C' ∈ comps', C'.card / 2 =
      Fintype.card K' / 2 + ∑ C ∈ (geComps G).erase K, C.card / 2 := by
    rw [sum_insert hK'notMem, hK'card, sum_image (fun _ h1 _ h2 ↦ hlift_inj h1 h2)]
    congr 1; exact sum_congr rfl fun C hC ↦
      congrArg (· / 2) (hlc C (hprops.2.2.1 (mem_erase.mp hC).2 hK (mem_erase.mp hC).1))
  have := hlc (geA G) hKA_disj.symm; have := maxMatchingSize_eq_of_isADComplete hAD
  have := (add_sum_erase (geComps G) (fun C ↦ C.card / 2) hK).symm
  obtain ⟨r₁, _⟩ := (hst.2.2.1 K hK).2; obtain ⟨r₂, _⟩ := hK'odd
  exact ⟨hAD', hC', hA', hD', hcomps' ▸ hcomps'_card, by omega⟩

/-- Deleting an even subset `T ∩ K` from component `K` of an $AD$-complete graph preserves
$AD$-completeness and shifts `maxMatchingSize` by `(T ∩ K).card / 2`. -/
theorem lem_dFlation_induce [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hAD : IsADComplete G) {K : Finset V} (hK : K ∈ geComps G) {T : Finset V}
    (heven : Even (T ∩ K).card) :
    let G' := G.induce ((T ∩ K : Finset V)ᶜ : Set V)
    IsADComplete G' ∧ geC G' = ∅ ∧ (geA G').map (Function.Embedding.subtype _) = geA G ∧
      (geComps G').card = (geComps G).card ∧
      G'.maxMatchingSize + (T ∩ K).card / 2 = G.maxMatchingSize := by
  classical
  intro G'; have hst := isADComplete_iff.mp hAD; have hprops := geComps_props G
  let emb : ↥((T ∩ K : Finset V)ᶜ : Set V) ↪ V := Function.Embedding.subtype _
  let lift : Finset V → Finset ↥((T ∩ K : Finset V)ᶜ : Set V) :=
    fun F ↦ F.subtype (· ∈ ((T ∩ K : Finset V)ᶜ : Set V))
  have hlift_map {F : Finset V} (hF : Disjoint F (T ∩ K)) : (lift F).map emb = F :=
    subtype_map_eq F fun _ hx h ↦ Finset.disjoint_left.mp hF hx h
  have hlift_card {F : Finset V} (hF : Disjoint F (T ∩ K)) : (lift F).card = F.card := by
    rw [← card_map emb, hlift_map hF]
  have hdisj_notK {C : Finset V} (hC : C ∈ geComps G) (hCK : C ≠ K) : Disjoint C (T ∩ K) :=
    (hprops.2.2.1 hC hK hCK).mono_right inter_subset_right
  have hdisj_A : Disjoint (geA G) (T ∩ K) :=
    (disjoint_geD_geA G).symm.mono_right (inter_subset_right.trans (hprops.1 K hK).2.1)
  have hKsub_card : (lift K).card + (T ∩ K).card = K.card := by
    rw [← card_map emb, subtype_map_sdiff K (T ∩ K)]
    exact card_sdiff_add_card_eq_card inter_subset_right
  have hK_odd : Odd (lift K).card := by
    obtain ⟨r, _⟩ := (hst.2.2.1 K hK).2; obtain ⟨q, _⟩ := heven; exact ⟨r - q, by omega⟩
  have hC_odd (C : Finset V) (hC : C ∈ geComps G) : Odd (lift C).card :=
    if hCK : C = K then hCK ▸ hK_odd
    else by rw [hlift_card (hdisj_notK hC hCK)]; exact (hst.2.2.1 C hC).2
  have hC_ne (C : Finset V) (hC : C ∈ geComps G) : (lift C).Nonempty :=
    let ⟨_, _⟩ := hC_odd C hC; card_pos.mp (by omega)
  have hinj := subtype_injOn_of_pairwiseDisjoint hprops.2.2.1 hC_ne
  have hpart := isADComplete_of_partition (G := G') (A := lift (geA G)) (D := lift (geD G))
    (comps := (geComps G).image lift)
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ Finset.disjoint_left.mp
      (disjoint_geD_geA G).symm (mem_subtype.mp h1) (mem_subtype.mp h2))
    (ext fun x ↦ ⟨fun _ ↦ mem_univ _, fun _ ↦ by
      have hxU := geC_union_geA_union_geD G ▸ mem_univ x.1
      rw [hst.1, empty_union, mem_union] at hxU
      exact hxU.elim (mem_union_left _ ∘ mem_subtype.mpr) (mem_union_right _ ∘ mem_subtype.mpr)⟩)
    (fun a ha v hne ↦ hst.2.1 a.1 (mem_subtype.mp ha) v.1 (fun h ↦ hne (Subtype.ext h)))
    (fun C' hC' ↦ let ⟨C, hC, h⟩ := mem_image.mp hC'; h ▸ ⟨hC_ne C hC, hC_odd C hC,
      fun _ ha _ hb hne ↦ (hst.2.2.1 C hC).1 (mem_subtype.mp ha) (mem_subtype.mp hb)
        (fun h ↦ hne (Subtype.ext h))⟩)
    (subtype_pairwiseDisjoint_image hprops.2.2.1) (ext fun x ↦ ⟨fun hx ↦ by
        obtain ⟨_, hC, hxC⟩ := mem_biUnion.mp hx; obtain ⟨C₀, _, rfl⟩ := mem_image.mp hC
        exact mem_subtype.mpr ((hprops.1 C₀ ‹_›).2.1 (mem_subtype.mp hxC)),
      fun hx ↦ let ⟨C, hC, hxC⟩ := mem_biUnion.mp (hprops.2.2.2 ▸ mem_subtype.mp hx)
        mem_biUnion.mpr ⟨lift C, mem_image_of_mem _ hC, mem_subtype.mpr hxC⟩⟩)
    (fun _ hC' u hu v _ hadj ↦ by
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hC'
      exact mem_subtype.mpr
        (hprops.2.1 C hC u.1 (mem_subtype.mp hu) v.1 (mem_subtype.mp ‹_›) hadj))
    (fun ⟨a, _⟩ ↦ by rw [hlift_card hdisj_A, card_image_of_injOn hinj]; exact hst.2.2.2 ⟨a.1⟩)
  have hsum_eq : ∑ C' ∈ (geComps G).image lift, C'.card / 2 + (T ∩ K).card / 2 =
      ∑ C ∈ geComps G, C.card / 2 := by
    rw [sum_image (fun _ h1 _ h2 ↦ hinj h1 h2),
      ← add_sum_erase (geComps G) (fun C ↦ (lift C).card / 2) hK,
      ← add_sum_erase (geComps G) (fun C ↦ C.card / 2) hK,
      sum_congr rfl fun C hC ↦ congrArg (· / 2) (hlift_card (hdisj_notK (mem_erase.mp hC).2
        (mem_erase.mp hC).1))]
    obtain ⟨r, _⟩ := (hst.2.2.1 K hK).2; obtain ⟨q, _⟩ := heven; omega
  have := maxMatchingSize_eq_of_isADComplete hAD
  have := hpart.2.2.2.2.2; have := hlift_card hdisj_A
  refine ⟨hpart.1, hpart.2.1, hpart.2.2.1 ▸ hlift_map hdisj_A, ?_, by omega⟩
  rw [hpart.2.2.2.2.1, card_image_of_injOn hinj]

/-- Subset-parametric $AD$-completion when `G.maxMatchedOn S < S.card`. -/
theorem cor_adCompleteOn {G : SimpleGraph V} {S : Finset V}
    (hlt : G.maxMatchedOn S < S.card) (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    G ≤ adCompleteOn G S ∧ (adCompleteOn G S).maxMatchedOn S = G.maxMatchedOn S ∧
      IsADCompleteOn (adCompleteOn G S) S ∧
      ∀ ⦃u v : V⦄, (adCompleteOn G S).Adj u v → u ∈ S ∧ v ∈ S := by
  classical
  have hres : (adCompleteOn G S).maxMatchedOn S = G.maxMatchedOn S ∧
      IsADCompleteOn (adCompleteOn G S) S := by
    rw [adCompleteOn_def]; dsimp only
    set G₁ := cadCompleteOn G S; obtain ⟨_, hC1, _, _, _, hm1, hCAD1⟩ := cor_cadCompleteOn G S
    have hG₁_ind_CAD : IsCADComplete (G₁.induce (S : Set V)) := by
      have hA := map_geA_induce G₁ S; have hC := map_geC_induce G₁ S
      have hK := image_map_geComps_induce G₁ S; have h1 := isCADCompleteOn_iff_cliques.mp hCAD1
      exact isCADComplete_iff_cliques.mpr
        ⟨fun x hx y hy hne ↦ h1.1 (hC ▸ mem_map.mpr ⟨x, hx, rfl⟩) (hC ▸ mem_map.mpr ⟨y, hy, rfl⟩)
            (fun h ↦ hne (Subtype.ext h)),
         fun a ha v hne ↦ h1.2.1 a.1 (hA ▸ mem_map.mpr ⟨a, ha, rfl⟩) v.1 v.2
            (fun h ↦ hne (Subtype.ext h)),
         fun K hKm x hx y hy hne ↦ h1.2.2 _ (hK ▸ mem_image_of_mem _ hKm)
            (mem_map.mpr ⟨x, hx, rfl⟩) (mem_map.mpr ⟨y, hy, rfl⟩) (fun h ↦ hne (Subtype.ext h))⟩
    split_ifs with h
    · set u := h.1.choose; set v := h.2.choose
      have huS := gallaiEdmondsC_subset _ S h.1.choose_spec
      have hvS := G₁.gallaiEdmondsD_subset S h.2.choose_spec
      have hca := lem_caTransfer hG₁_ind_CAD (mem_induce_of_map huS (map_geC_induce G₁ S)
        h.1.choose_spec) (mem_induce_of_map hvS (map_geD_induce G₁ S) h.2.choose_spec)
      set G₂ := caTransfer G₁ u v
      have hG₂_ind_eq :
          G₂.induce (S : Set V) = caTransfer (G₁.induce (S : Set V)) ⟨u, huS⟩ ⟨v, hvS⟩ := by
        ext x y; simp only [G₂, induce_adj, caTransfer_adj, Subtype.ext_iff, Subtype.coe_ne_coe]
      have hC₂ : gallaiEdmondsC G₂ S = ∅ := by
        rw [← map_geC_induce G₂ S, hG₂_ind_eq, hca.2.1, map_empty]
      have hm₂ : G₂.maxMatchedOn S = G₁.maxMatchedOn S := by
        rw [maxMatchedOn_eq_two_mul_maxMatchingSize_induce,
          maxMatchedOn_eq_two_mul_maxMatchingSize_induce, hG₂_ind_eq, hca.2.2.2.2]
      obtain ⟨_, hC2, _, _, _, hm2, hCAD2⟩ := cor_cadCompleteOn G₂ S
      exact ⟨by rw [hm2, hm₂, hm1], (isADCompleteOn_def _ _).mpr ⟨hCAD2, hC2.trans hC₂⟩⟩
    · have hCempty : gallaiEdmondsC G₁ S = ∅ := by_contra fun hCne ↦ by
        have hDempty : G₁.gallaiEdmondsD S = ∅ := by_contra fun hDne ↦
          h ⟨nonempty_iff_ne_empty.mpr hCne, nonempty_iff_ne_empty.mpr hDne⟩
        have hComps_empty : G₁.gallaiEdmondsComps S = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun K hK ↦
            let ⟨_, hx⟩ := ((G₁.gallaiEdmondsComps_props S).1 K hK).1
            notMem_empty _ (hDempty ▸ ((G₁.gallaiEdmondsComps_props S).1 K hK).2.1 hx)
        have hA_le := card_gallaiEdmondsA_le_card_gallaiEdmondsComps G₁ S
        have hstruct := (G₁.gallai_edmonds_structure S).2
        rw [hComps_empty, card_empty] at hA_le hstruct; rw [hm1] at hstruct; omega
      exact ⟨hm1, (isADCompleteOn_def _ _).mpr ⟨hCAD1, hCempty⟩⟩
  exact ⟨le_adCompleteOn G S, hres.1, hres.2, adCompleteOn_adj_mem_of_adj_mem hiso⟩

/-- `adComplete G` is $AD$-complete with equal matching number when `2 * ν(G) < |V|`. -/
theorem cor_adComplete [Fintype V] {G : SimpleGraph V}
    (hlt : 2 * G.maxMatchingSize < Fintype.card V) :
    G ≤ adComplete G ∧ (adComplete G).maxMatchingSize = G.maxMatchingSize ∧
      IsADComplete (adComplete G) := by
  have hlt' : G.maxMatchedOn univ < (univ : Finset V).card := by
    rw [maxMatchedOn_univ_eq_two_mul_maxMatchingSize, card_univ]; omega
  obtain ⟨hle, hm, hAD, _⟩ := cor_adCompleteOn hlt' (fun _ _ _ ↦ ⟨mem_univ _, mem_univ _⟩)
  rw [maxMatchedOn_univ_eq_two_mul_maxMatchingSize,
    maxMatchedOn_univ_eq_two_mul_maxMatchingSize, ← adComplete_def] at hm
  rw [← adComplete_def] at hle hAD; have h1 := isADCompleteOn_iff.mp hAD
  refine ⟨hle, by omega, (isADComplete_def _).mpr ⟨isCADComplete_iff_cliques.mpr ⟨?_, ?_, ?_⟩,
    geC_def (adComplete G) ▸ h1.1⟩⟩
  · rw [geC_def, h1.1]; simp
  · exact fun a ha v hne ↦ h1.2.1 a (geA_def (adComplete G) ▸ ha) v (mem_univ v) hne
  · exact fun K hK ↦ (h1.2.2.1 K (geComps_def (adComplete G) ▸ hK)).1

/-! ### 3. Subsection 2.3: $D$-Completeness, Isolation (`alg:D:isol`), and `lem:K` -/

/-- Subset-parametric $D$-completeness predicate (`IsADCompleteOn G S` with `A(G, S) = ∅`). -/
def IsDCompleteOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsADCompleteOn G S ∧ G.gallaiEdmondsA S = ∅
theorem isDCompleteOn_def (G : SimpleGraph V) (S : Finset V) :
    IsDCompleteOn G S ↔ IsADCompleteOn G S ∧ G.gallaiEdmondsA S = ∅ := by rw [IsDCompleteOn]
/-- Full-graph $D$-completeness predicate: $\mathsf{GE}(G) = (\emptyset, \emptyset, D)$. -/
def IsDComplete [Fintype V] (G : SimpleGraph V) : Prop := IsADComplete G ∧ geA G = ∅
theorem isDComplete_def [Fintype V] (G : SimpleGraph V) :
    IsDComplete G ↔ IsADComplete G ∧ geA G = ∅ := by rw [IsDComplete]
theorem isDCompleteOn_iff_induce {G : SimpleGraph V} {S : Finset V} :
    IsDCompleteOn G S ↔ IsDComplete (G.induce (S : Set V)) := by
  rw [isDCompleteOn_def, isDComplete_def, isADCompleteOn_iff_induce,
    ← map_geA_induce G S, map_eq_empty]

theorem isDComplete_iff [Fintype V] {G : SimpleGraph V} :
    IsDComplete G ↔ geC G = ∅ ∧ geA G = ∅ ∧ geD G = univ ∧
      ∀ K ∈ geComps G, G.IsClique (K : Set V) ∧ Odd K.card := by
  classical
  rw [isDComplete_def, isADComplete_iff]
  refine ⟨fun ⟨⟨hC, _, hK, _⟩, hA⟩ ↦
      ⟨hC, hA, by simpa [hC, hA] using geC_union_geA_union_geD G, hK⟩,
    fun ⟨hC, hA, hD, hK⟩ ↦ ⟨⟨hC, fun a ha ↦ by simp [hA] at ha, hK, fun ⟨x⟩ ↦ by
      rw [hA, card_empty]
      obtain ⟨K, hK, _⟩ := mem_biUnion.mp ((geComps_props G).2.2.2 ▸ hD ▸ mem_univ x)
      exact card_pos.mpr ⟨K, hK⟩⟩, hA⟩⟩

/-- Partition characterization of $D$-complete graphs. -/
theorem isDComplete_of_partition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {comps : Finset (Finset V)}
    (hcomp_props : ∀ K ∈ comps, K.Nonempty ∧ Odd K.card ∧ G.IsClique (K : Set V))
    (hcomp_disj : (comps : Set (Finset V)).PairwiseDisjoint id)
    (hcomp_un : comps.biUnion id = univ)
    (hcomp_closed : ∀ K ∈ comps, ∀ u ∈ K, ∀ v : V, G.Adj u v → v ∈ K) :
    IsDComplete G ∧ geC G = ∅ ∧ geA G = ∅ ∧ geD G = univ ∧ geComps G = comps ∧
      G.maxMatchingSize = ∑ K ∈ comps, K.card / 2 := by
  obtain ⟨hAD, hC, hA, hD, hcomps, hmax⟩ := isADComplete_of_partition (A := ∅) (D := univ)
    (Finset.disjoint_empty_left _) (empty_union univ) (fun _ h ↦ by simp at h)
    hcomp_props hcomp_disj hcomp_un (fun K hK u hu v _ h ↦ hcomp_closed K hK u hu v h)
    (fun ⟨_, h⟩ ↦ by simp at h)
  rw [card_empty, zero_add] at hmax; exact ⟨⟨hAD, hA⟩, hC, hA, hD, hcomps, hmax⟩

/-- Matching number formula for a $D$-complete graph. -/
theorem maxMatchingSize_eq_sum_div_two_of_isDComplete [Fintype V] {G : SimpleGraph V}
    (hD : IsDComplete G) : G.maxMatchingSize = ∑ K ∈ geComps G, K.card / 2 := by
  have := maxMatchingSize_eq_of_isADComplete hD.1
  rw [hD.2, card_empty, zero_add] at this; exact this

theorem isDComplete_iff_disjoint_odd_cliques [Fintype V] {G : SimpleGraph V} :
    IsDComplete G ↔ ∀ K : Finset V, (∃ u : V, ∀ v : V, v ∈ K ↔ G.Reachable u v) →
      G.IsClique (K : Set V) ∧ Odd K.card := by
  classical
  constructor
  · intro hD K ⟨u, huK⟩; obtain ⟨_, _, hD_eq, hKprop⟩ := isDComplete_iff.mp hD
    have huD : u ∈ geD G := hD_eq ▸ mem_univ u
    exact hKprop K (mem_geComps.mpr ⟨u, huD, fun v ↦ by
      rw [huK v]; exact ⟨fun ⟨p⟩ ↦ ⟨huD, hD_eq ▸ mem_univ v, ⟨p.induce _ fun _ _ ↦
        hD_eq ▸ mem_univ _⟩⟩, fun ⟨_, _, ⟨p⟩⟩ ↦ ⟨p.map (Embedding.induce _).toHom⟩⟩⟩)
  · intro hcl; let compOf : V → Finset V := fun u ↦ univ.filter fun v ↦ G.Reachable u v
    let comps : Finset (Finset V) := univ.image compOf
    have hmem : ∀ K ∈ comps, ∃ u : V, ∀ v : V, v ∈ K ↔ G.Reachable u v := fun K hK ↦
      let ⟨u, _, h⟩ := mem_image.mp hK; h ▸ ⟨u, fun v ↦ by simp [compOf]⟩
    exact (isDComplete_of_partition (comps := comps)
      (fun K hK ↦ let ⟨u, hu⟩ := hmem K hK; ⟨⟨u, (hu u).mpr .rfl⟩, (hcl K ⟨u, hu⟩).2,
        (hcl K ⟨u, hu⟩).1⟩)
      (fun K₁ h₁ K₂ h₂ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne <| by
        obtain ⟨u₁, hu₁⟩ := hmem K₁ h₁; obtain ⟨u₂, hu₂⟩ := hmem K₂ h₂; ext z; rw [hu₁, hu₂]
        exact ⟨fun h ↦ ((hu₂ w).mp hw₂).trans (((hu₁ w).mp hw₁).symm.trans h),
          fun h ↦ ((hu₁ w).mp hw₁).trans (((hu₂ w).mp hw₂).symm.trans h)⟩)
      (ext fun v ↦ ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_biUnion.mpr
        ⟨compOf v, mem_image_of_mem _ (mem_univ v), by simp [compOf]⟩⟩)
      fun K hK x hx y hadj ↦ let ⟨_, hu⟩ := hmem K hK
        (hu y).mpr (((hu x).mp hx).trans hadj.reachable)).1

/-- Deleting `T` from a $D$-complete graph when each component lies in `T` or meets it evenly. -/
theorem lem_dComplete_induce_sdiff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hD : IsDComplete G) {T : Finset V} (hT : ∀ K ∈ geComps G, K ⊆ T ∨ Even (T ∩ K).card) :
    let G' := G.induce ((T : Set V)ᶜ)
    IsDComplete G' ∧ geC G' = ∅ ∧ geA G' = ∅ ∧
      (geD G').map (Function.Embedding.subtype _) = univ \ T ∧
      (geComps G').image (Finset.map (Function.Embedding.subtype _)) =
        ((geComps G).filter fun K ↦ ¬ K ⊆ T).image (· \ T) ∧
      G'.maxMatchingSize + ∑ K ∈ geComps G, (T ∩ K).card / 2 = G.maxMatchingSize := by
  intro G'; have hst := isDComplete_iff.mp hD; have hprops := geComps_props G
  let emb : ↥((T : Set V)ᶜ) ↪ V := Function.Embedding.subtype _
  let keep := (geComps G).filter fun K ↦ ¬ K ⊆ T
  let shrink : Finset V → Finset ↥((T : Set V)ᶜ) := fun K ↦ K.subtype (· ∈ ((T : Set V)ᶜ))
  have hsh_card (K : Finset V) : (shrink K).card = (K \ T).card := by
    rw [← card_map emb, subtype_map_sdiff K T]
  have hsh_inj : Set.InjOn shrink (keep : Set (Finset V)) :=
    subtype_injOn_of_pairwiseDisjoint (hprops.2.2.1.subset (coe_subset.mpr (filter_subset _ _)))
      fun K hK ↦ let ⟨x, hxK, hxT⟩ := not_subset.mp (mem_filter.mp hK).2
        ⟨⟨x, hxT⟩, mem_subtype.mpr hxK⟩
  have hpart := isDComplete_of_partition (G := G') (comps := keep.image shrink)
    (fun K' hK' ↦ by
      obtain ⟨K, hK, rfl⟩ := mem_image.mp hK'; obtain ⟨hKm, hnot⟩ := mem_filter.mp hK
      obtain ⟨x, hxK, hxT⟩ := not_subset.mp hnot; have hev := (hT K hKm).resolve_left hnot
      have := card_sdiff_inter_add K T
      obtain ⟨r, _⟩ := (hst.2.2.2 K hKm).2; obtain ⟨q, _⟩ := hev
      refine ⟨⟨⟨x, hxT⟩, mem_subtype.mpr hxK⟩, by rw [hsh_card]; exact ⟨r - q, by omega⟩,
        fun a ha b hb hne ↦ (hst.2.2.2 K hKm).1 (mem_subtype.mp ha) (mem_subtype.mp hb)
          (fun h ↦ hne (Subtype.ext h))⟩)
    (subtype_pairwiseDisjoint_image (hprops.2.2.1.subset (coe_subset.mpr (filter_subset _ _))))
    (ext fun x ↦ ⟨fun _ ↦ mem_univ _, fun _ ↦ by
      obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp (hprops.2.2.2 ▸ hst.2.2.1.symm ▸ mem_univ x.1)
      exact mem_biUnion.mpr ⟨shrink K, mem_image_of_mem _
        (mem_filter.mpr ⟨hK, fun h ↦ x.2 (h hxK)⟩), mem_subtype.mpr hxK⟩⟩)
    fun K' hK' u hu v hadj ↦ by
      obtain ⟨K, hK, rfl⟩ := mem_image.mp hK'
      exact mem_subtype.mpr (hprops.2.1 K (mem_filter.mp hK).1 u.1 (mem_subtype.mp hu)
        v.1 (hst.2.2.1.symm ▸ mem_univ v.1) hadj)
  have hDmap : (geD G').map emb = univ \ T := by rw [hpart.2.2.2.1]; ext x; exact
    ⟨fun h ↦ let ⟨a, _, hax⟩ := mem_map.mp h; hax ▸ mem_sdiff.mpr ⟨mem_univ _, a.2⟩,
     fun hx ↦ mem_map.mpr ⟨⟨x, (mem_sdiff.mp hx).2⟩, mem_univ _, rfl⟩⟩
  have hComps_img : (geComps G').image (Finset.map emb) = keep.image (· \ T) := by
    rw [hpart.2.2.2.2.1, image_image]; ext C; simp only [mem_image, Function.comp_apply]
    exact ⟨fun ⟨K, hK, hC⟩ ↦ ⟨K, hK, subtype_map_sdiff K T ▸ hC⟩,
      fun ⟨K, hK, hC⟩ ↦ ⟨K, hK, (subtype_map_sdiff K T).symm ▸ hC⟩⟩
  have hsum : G'.maxMatchingSize + ∑ K ∈ geComps G, (T ∩ K).card / 2 = G.maxMatchingSize := by
    rw [hpart.2.2.2.2.2, sum_image (fun K₁ h₁ K₂ h₂ heq ↦ hsh_inj h₁ h₂ heq),
      maxMatchingSize_eq_sum_div_two_of_isDComplete hD, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun K hK ↦ ?_
    rw [hsh_card]; by_cases hKT : K ⊆ T; · simp [hKT]
    · have := card_sdiff_inter_add K T; obtain ⟨r, _⟩ := (hst.2.2.2 K hK).2
      obtain ⟨q, _⟩ := (hT K hK).resolve_left hKT; simp [hKT]; omega
  exact ⟨hpart.1, hpart.2.1, hpart.2.2.1, hDmap, hComps_img, hsum⟩

/-- A set `K` is **scattered** in `G` if its vertices lie in distinct components of `G[D]`. -/
def IsScattered [Fintype V] (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ C ∈ geComps G, ∀ u ∈ K, ∀ v ∈ K, u ∈ C → v ∈ C → u = v
theorem isScattered_def [Fintype V] (G : SimpleGraph V) (K : Finset V) :
    IsScattered G K ↔ ∀ C ∈ geComps G, ∀ u ∈ K, ∀ v ∈ K, u ∈ C → v ∈ C → u = v := by
  rw [IsScattered]
@[simp, grind =] theorem isScattered_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {K : Finset V} : IsScattered G K ↔ ∀ C ∈ geComps G, (K ∩ C).card ≤ 1 := by
  simp only [isScattered_def, card_le_one, mem_inter]
  exact ⟨fun h C hC a ⟨haK, haC⟩ b ⟨hbK, hbC⟩ ↦ h C hC a haK b hbK haC hbC,
    fun h C hC a haK b hbK haC hbC ↦ h C hC a ⟨haK, haC⟩ b ⟨hbK, hbC⟩⟩

/-- $D$-isolation of component `L` with respect to `S ⊆ L` and scattered `K`. -/
def dIsolate (G : SimpleGraph V) (L S K : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ S ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ K) ∨ (v ∈ S ∧ u ∈ K) ∨
    (G.Adj u v ∧ ¬ (u ∈ L ∧ v ∈ L)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | h | h | ⟨hg, hn⟩
    exacts [Or.inl ⟨h2, h1⟩, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h),
      Or.inr (Or.inr (Or.inr ⟨hg.symm, fun ⟨a, b⟩ ↦ hn ⟨b, a⟩⟩))]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
theorem dIsolate_def (G : SimpleGraph V) (L S K : Finset V) :
    (dIsolate G L S K).Adj = fun u v ↦ u ≠ v ∧ ((u ∈ S ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ K) ∨
      (v ∈ S ∧ u ∈ K) ∨ (G.Adj u v ∧ ¬ (u ∈ L ∧ v ∈ L))) := by ext u v; rw [dIsolate]
@[simp, grind =] theorem dIsolate_adj {G : SimpleGraph V} {L S K : Finset V} {u v : V} :
    (dIsolate G L S K).Adj u v ↔ u ≠ v ∧ ((u ∈ S ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ K) ∨
      (v ∈ S ∧ u ∈ K) ∨ (G.Adj u v ∧ ¬ (u ∈ L ∧ v ∈ L))) := by rw [dIsolate]

/-- $D$-isolation moves `S` to $A$, isolates `L \ S` in $D$, and preserves $\nu$. -/
theorem lem_dIsolate [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hD : IsDComplete G)
    {L S K : Finset V} {κ : ℕ} (hL : L ∈ geComps G) (hLcard : L.card = 2 * κ + 1)
    (hκ : 1 ≤ κ) (hSL : S ⊆ L) (hScard : S.card = κ) (hKS : Disjoint K S)
    (hKcard : κ < K.card) (hscat : IsScattered G K) :
    let G' := dIsolate G L S K
    let comps' := (geComps G).erase L ∪ (L \ S).image (fun v ↦ ({v} : Finset V))
    geC G' = ∅ ∧ geA G' = S ∧ geD G' = univ \ S ∧ G'.maxMatchingSize = G.maxMatchingSize ∧
      geComps G' = comps' ∧
      (geComps (G'.induce ((univ \ S : Finset V) : Set V))).image
        (Finset.map (Function.Embedding.subtype _)) = comps' := by
  intro G' comps'; have hst := isDComplete_iff.mp hD; have hprops := geComps_props G
  have hdisj_LS : Disjoint ((geComps G).erase L) ((L \ S).image (fun v ↦ ({v} : Finset V))) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ let ⟨_, hv, h⟩ := mem_image.mp h₂
      Finset.disjoint_left.mp (hprops.2.2.1 (mem_erase.mp h₁).2 hL (mem_erase.mp h₁).1)
        (h ▸ mem_singleton_self _) (sdiff_subset hv)
  have hcomps'_props : ∀ C ∈ comps',
      C.Nonempty ∧ Odd C.card ∧ G'.IsClique (C : Set V) := fun C hC ↦
    (mem_union.mp hC).elim (fun hC1 ↦ let ⟨hne, hCin⟩ := mem_erase.mp hC1
      ⟨(hprops.1 C hCin).1, (hst.2.2.2 C hCin).2, fun _ hu _ hv huv ↦ dIsolate_adj.mpr
        ⟨huv, Or.inr (Or.inr (Or.inr ⟨(hst.2.2.2 C hCin).1 hu hv huv,
          fun ⟨huL, _⟩ ↦ Finset.disjoint_left.mp (hprops.2.2.1 hCin hL hne) hu huL⟩))⟩⟩)
      fun hC2 ↦ let ⟨v, _, hv⟩ := mem_image.mp hC2
        hv ▸ ⟨⟨v, mem_singleton_self v⟩, by simp, by simp⟩
  have hcomps'_disj : (comps' : Set (Finset V)).PairwiseDisjoint id := fun C₁ h₁ C₂ h₂ hne ↦
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      rcases mem_union.mp h₁ with h1 | h1 <;> rcases mem_union.mp h₂ with h2 | h2
      · exact Finset.disjoint_left.mp
          (hprops.2.2.1 (mem_erase.mp h1).2 (mem_erase.mp h2).2 hne) hx₁ hx₂
      · obtain ⟨_, hv, rfl⟩ := mem_image.mp h2
        exact Finset.disjoint_left.mp (hprops.2.2.1 (mem_erase.mp h1).2 hL (mem_erase.mp h1).1)
          (mem_singleton.mp hx₂ ▸ hx₁) (sdiff_subset hv)
      · obtain ⟨_, hv, rfl⟩ := mem_image.mp h1
        exact Finset.disjoint_left.mp (hprops.2.2.1 (mem_erase.mp h2).2 hL (mem_erase.mp h2).1)
          (mem_singleton.mp hx₁ ▸ hx₂) (sdiff_subset hv)
      · obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, rfl⟩ := mem_image.mp h2
        exact hne (by rw [(mem_singleton.mp hx₁).symm.trans (mem_singleton.mp hx₂)])
  have hcomps'_un : comps'.biUnion id = univ \ S := ext fun x ↦ by
    simp only [mem_biUnion, id_eq, mem_sdiff, mem_univ, true_and]; refine ⟨?_, fun hxS ↦ ?_⟩
    · rintro ⟨_, hC, hxC⟩; exact (mem_union.mp hC).elim (fun hC1 hxS ↦ Finset.disjoint_left.mp
          (hprops.2.2.1 (mem_erase.mp hC1).2 hL (mem_erase.mp hC1).1) hxC (hSL hxS))
        fun hC2 ↦ let ⟨_, hv, h⟩ := mem_image.mp hC2
          (mem_singleton.mp (h ▸ hxC)) ▸ (mem_sdiff.mp hv).2
    · obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp (hprops.2.2.2 ▸ hst.2.2.1.symm ▸ mem_univ x)
      exact if hCL : C = L then ⟨{x}, mem_union_right _ (mem_image_of_mem _
        (mem_sdiff.mpr ⟨hCL ▸ hxC, hxS⟩)), mem_singleton_self x⟩
      else ⟨C, mem_union_left _ (mem_erase.mpr ⟨hCL, hC⟩), hxC⟩
  have hK_le1 : ∀ C ∈ comps', (K ∩ C).card ≤ 1 := fun C hC ↦ (mem_union.mp hC).elim
    (fun hC1 ↦ isScattered_iff.mp hscat C (erase_subset _ _ hC1))
    (fun hC2 ↦ let ⟨_, _, h⟩ := mem_image.mp hC2
      h ▸ (card_le_card inter_subset_right).trans_eq (by simp))
  have hsum_eq : S.card + ∑ C ∈ comps', C.card / 2 = G.maxMatchingSize := by
    dsimp only [comps']
    rw [sum_union hdisj_LS, sum_image (fun _ _ _ _ h ↦ singleton_injective h)]
    have : ∑ v ∈ L \ S, ({v} : Finset V).card / 2 = 0 := sum_eq_zero fun _ _ ↦ by simp
    have : L.card / 2 = κ := by rw [hLcard]; omega
    have := maxMatchingSize_eq_sum_div_two_of_isDComplete hD
    have := (add_sum_erase (geComps G) (fun C ↦ C.card / 2) hL).symm; omega
  let G₀ : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ ¬ (u ∈ L ∧ v ∈ L)
      symm := ⟨fun _ _ ⟨h, hn⟩ ↦ ⟨h.symm, fun ⟨a, b⟩ ↦ hn ⟨b, a⟩⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩ }
  let F : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ((u ∈ S ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ K) ∨ (v ∈ S ∧ u ∈ K))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm,
        h.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩) (·.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hG'_eq : G' = G₀ ⊔ F := by
    ext u v; simp only [G', dIsolate_adj, sup_adj, G₀, F]
    have := G.ne_of_adj (a := u) (b := v); tauto
  have hF_cov : F.IsVertexCover (S : Set V) :=
    fun _ _ h ↦ h.2.elim (Or.inl ·.1) (·.elim (Or.inl ·.1) (Or.inr ·.1))
  have hG₀_le : G₀.maxMatchingSize + κ ≤ G.maxMatchingSize := by
    obtain ⟨M₀, hM₀, hM₀c⟩ := G₀.exists_isMatchingSet_card_eq_maxMatchingSize
    have hM₀_disj : Disjoint (edgeMatchingVerts M₀) L :=
      Finset.disjoint_left.mpr fun _ hx hxL ↦ by
      obtain ⟨e, he, hxe⟩ := mem_edgeMatchingVerts_iff.mp hx
      have hcl {u v} (h : G₀.Adj u v) (hu : u ∈ L) : v ∈ L :=
        hprops.2.1 L hL u hu v (hst.2.2.1.symm ▸ mem_univ v) h.1
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      exacts [(hM₀.1 he).2 ⟨hxL, hcl (hM₀.1 he) hxL⟩, (hM₀.1 he).2 ⟨hcl (hM₀.1 he).symm hxL, hxL⟩]
    obtain ⟨ML, hML, hMLv, _⟩ := exists_near_perfect_matching_on_clique
      (hst.2.2.2 L hL).1 (hst.2.2.2 L hL).2 (hprops.1 L hL).1.choose_spec
    obtain ⟨hU, hUd, _⟩ := isMatchingSet_union_of_disjoint_verts (isMatchingSet_of_le
      (G₁ := G₀) (fun _ _ h ↦ h.1) hM₀) hML (hM₀_disj.mono_right (hMLv ▸ erase_subset _ _))
    have := hU.card_le_maxMatchingSize; rw [card_union_of_disjoint hUd, hM₀c] at this; omega
  have hex_miss : ∀ v ∈ univ \ S, ∃ M : Finset (Sym2 V), G'.IsMatchingSet (M : Set (Sym2 V)) ∧
      M.card = G.maxMatchingSize ∧ v ∉ edgeMatchingVerts M := fun v hv ↦ by
    obtain ⟨Kᵥ, hKᵥ, hvKᵥ⟩ := mem_biUnion.mp (hcomps'_un ▸ hv)
    obtain ⟨bad, hbadK, hdisj_bad⟩ : ∃ bad ∈ K, Disjoint (K.erase bad) Kᵥ :=
      if hne : (K ∩ Kᵥ).Nonempty then ⟨hne.choose, (mem_inter.mp hne.choose_spec).1,
        Finset.disjoint_left.mpr fun w hw1 hw2 ↦ have := hK_le1 Kᵥ hKᵥ
          have : 2 ≤ (K ∩ Kᵥ).card := one_lt_card.mpr ⟨hne.choose, hne.choose_spec, w,
            mem_inter.mpr ⟨(mem_erase.mp hw1).2, hw2⟩, (mem_erase.mp hw1).1.symm⟩; by omega⟩
      else let ⟨b, hb⟩ := card_pos.mp (by omega : 0 < K.card)
        ⟨b, hb, Finset.disjoint_left.mpr fun w hw1 hw2 ↦
          hne ⟨w, mem_inter.mpr ⟨erase_subset _ _ hw1, hw2⟩⟩⟩
    have hSle : S.card ≤ (K.erase bad).card := by have := card_erase_add_one hbadK; omega
    let fK := embOfCardLe S (K.erase bad) hSle; let pick : S → V := fun s ↦ (fK s).1
    have hcomp_ex (s : S) : ∃ C ∈ comps', pick s ∈ C := mem_biUnion.mp (hcomps'_un ▸ mem_sdiff.mpr
      ⟨mem_univ _, fun h ↦ Finset.disjoint_left.mp hKS (erase_subset _ _ (fK s).2) h⟩)
    let c : S ↪ comps' := ⟨fun s ↦ ⟨(hcomp_ex s).choose, (hcomp_ex s).choose_spec.1⟩,
      fun s₁ s₂ h ↦ fK.injective (Subtype.ext
        (card_le_one.mp (hK_le1 _ (hcomp_ex s₁).choose_spec.1)
          _ (mem_inter.mpr ⟨erase_subset _ _ (fK s₁).2, (hcomp_ex s₁).choose_spec.2⟩)
          _ (mem_inter.mpr ⟨erase_subset _ _ (fK s₂).2,
            (Subtype.mk.inj h : (hcomp_ex s₁).choose = _) ▸ (hcomp_ex s₂).choose_spec.2⟩)))⟩
    obtain ⟨M', hM', hM'card, hvNot⟩ := exists_matching_of_cliques_cross disjoint_sdiff_self_right
      hcomps'_props hcomps'_disj hcomps'_un c pick (fun s ↦ (hcomp_ex s).choose_spec.2)
      (fun s ↦ dIsolate_adj.mpr ⟨fun h ↦ Finset.disjoint_left.mp hKS (erase_subset _ _ (fK s).2)
          (by dsimp only [pick] at h; rw [← h]; exact s.2),
        Or.inr (Or.inl ⟨s.2, erase_subset _ _ (fK s).2⟩)⟩)
      hKᵥ (fun s hceq ↦ Finset.disjoint_left.mp hdisj_bad (fK s).2
        (hceq ▸ (hcomp_ex s).choose_spec.2)) hvKᵥ
    exact ⟨M', hM', hM'card.trans hsum_eq, hvNot⟩
  have hmax_eq : G'.maxMatchingSize = G.maxMatchingSize := le_antisymm
    (by rw [hG'_eq]
        have := maxMatchingSize_sup_le_add_card_of_isVertexCover (G := G₀) hF_cov; omega)
    (by obtain ⟨v, hv⟩ := card_pos.mp
          (by have := card_sdiff_add_card_eq_card hSL; omega : 0 < (L \ S).card)
        obtain ⟨M, hM, hMcard, _⟩ := hex_miss v (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
        exact hMcard ▸ hM.card_le_maxMatchingSize)
  have hD'_eq : geD G' = univ \ S := le_antisymm (fun v hv ↦ by
      have hsup : (G₀ ⊔ F).maxMatchingSize = G₀.maxMatchingSize + S.card := by
        have := maxMatchingSize_sup_le_add_card_of_isVertexCover (G := G₀) hF_cov
        rw [← hG'_eq, hmax_eq] at this ⊢; omega
      exact mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp
        (disjoint_geD_of_maxMatchingSize_sup_eq (G := G₀) hF_cov hsup).symm (hG'_eq ▸ hv)⟩)
    fun v hv ↦ let ⟨M, hM, hMcard, hvNot⟩ := hex_miss v hv
      mem_geD_iff_exists_isMatchingSet.mpr ⟨M, hM, hMcard.trans hmax_eq.symm, hvNot⟩
  have hA'_eq : geA G' = S := ext fun s ↦ by
    rw [mem_geA, hD'_eq]; simp only [mem_sdiff, mem_univ, true_and, not_not]
    refine ⟨And.left, fun hs ↦ ?_⟩; obtain ⟨k, hk⟩ := card_pos.mp (by omega : 0 < K.card)
    have hkS : k ∉ S := fun h ↦ Finset.disjoint_left.mp hKS hk h
    exact ⟨hs, k, hkS, dIsolate_adj.mpr ⟨fun h ↦ hkS (h ▸ hs), Or.inr (Or.inr (Or.inl ⟨hs, hk⟩))⟩⟩
  have hC'_eq : geC G' = ∅ := ext fun x ↦ by rw [mem_geC, hD'_eq, hA'_eq]; simp
  have hcomps'_eq : geComps G' = comps' := geComps_eq_of_partition hD'_eq
    (fun C hC ↦ ⟨(hcomps'_props C hC).1, (hcomps'_props C hC).2.2⟩) hcomps'_un
    fun C hC u hu v hv hadj ↦ by
      have huS : u ∉ S := (mem_sdiff.mp (hcomps'_un ▸ mem_biUnion.mpr ⟨C, hC, hu⟩)).2
      rcases dIsolate_adj.mp hadj with ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨hg, hnotL⟩⟩
      exacts [(huS h).elim, (huS h).elim, ((mem_sdiff.mp hv).2 h).elim, (mem_union.mp hC).elim
        (fun hC1 ↦ hprops.2.1 C (mem_erase.mp hC1).2 u hu v (hst.2.2.1.symm ▸ mem_univ v) hg)
        fun hC2 ↦ let ⟨w, hwL, hCw⟩ := mem_image.mp hC2
          (hnotL ⟨(mem_singleton.mp (hCw ▸ hu)) ▸ sdiff_subset hwL, hprops.2.1 L hL u
            ((mem_singleton.mp (hCw ▸ hu)) ▸ sdiff_subset hwL) v
            (hst.2.2.1.symm ▸ mem_univ v) hg⟩).elim]
  have hG'_ind_comps : (geComps (G'.induce ((univ \ S : Finset V) : Set V))).image
      (Finset.map (Function.Embedding.subtype _)) = comps' := by
    rw [image_map_geComps_induce]
    have hge := (gallaiEdmonds_sdiff_gallaiEdmondsA G' univ).2.2.2.1
    rwa [← geA_def, hA'_eq, ← geComps_def, hcomps'_eq] at hge
  exact ⟨hC'_eq, hA'_eq, hD'_eq, hmax_eq, hcomps'_eq, hG'_ind_comps⟩

/-- Subset-parametric $CAD$-completion after $D$-isolation on `V_star`. -/
theorem lem_dIsolate_cadCompleteOn [DecidableEq V] {G : SimpleGraph V}
    {V_star L S K : Finset V} {κ : ℕ}
    (hG_Vstar : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ V_star ∧ v ∈ V_star) (hD_on : IsDCompleteOn G V_star)
    (hL : L ∈ G.gallaiEdmondsComps V_star) (hLcard : L.card = 2 * κ + 1)
    (hκ : 1 ≤ κ) (hSL : S ⊆ L) (hScard : S.card = κ) (hKS : Disjoint K S)
    (hK_Vstar : K ⊆ V_star) (hKcard : κ < K.card)
    (hscat : ∀ C ∈ G.gallaiEdmondsComps V_star, (K ∩ C).card ≤ 1) :
    let G₁ := dIsolate G L S K
    let G' := cadCompleteOn G₁ V_star
    let comps' := (G.gallaiEdmondsComps V_star).erase L ∪ (L \ S).image (fun v ↦ ({v} : Finset V))
    G₁ ≤ G' ∧ IsADCompleteOn G' V_star ∧ gallaiEdmondsC G' V_star = ∅ ∧
      G'.gallaiEdmondsA V_star = S ∧ G'.gallaiEdmondsD V_star = V_star \ S ∧
      G'.gallaiEdmondsComps V_star = comps' ∧ G'.maxMatchedOn V_star = G.maxMatchedOn V_star ∧
      ∀ ⦃u v : V⦄, G'.Adj u v → u ∈ V_star ∧ v ∈ V_star := by
  intro G₁ G' comps'
  have hLV : L ⊆ V_star :=
    ((G.gallaiEdmondsComps_props V_star).1 L hL).2.1.trans (G.gallaiEdmondsD_subset V_star)
  have hSV : S ⊆ V_star := hSL.trans hLV
  have hG₁_Vstar : ∀ ⦃u v : V⦄, G₁.Adj u v → u ∈ V_star ∧ v ∈ V_star := fun _ _ huv ↦ by
    rcases dIsolate_adj.mp huv with ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hg, _⟩⟩
    exacts [⟨hSV hu, hSV hv⟩, ⟨hSV hu, hK_Vstar hv⟩, ⟨hK_Vstar hu, hSV hv⟩, hG_Vstar hg]
  let emb := Function.Embedding.subtype (· ∈ (V_star : Set V))
  let L₀ := L.subtype (· ∈ (V_star : Set V)); let S₀ := S.subtype (· ∈ (V_star : Set V))
  let K₀ := K.subtype (· ∈ (V_star : Set V))
  have hmap_sub (F : Finset V) (hF : F ⊆ V_star) :
      (F.subtype (· ∈ (V_star : Set V))).map emb = F := subtype_map_eq F hF
  have hG₁_ind : G₁.induce (V_star : Set V) = dIsolate (G.induce (V_star : Set V)) L₀ S₀ K₀ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩; simp [G₁, L₀, S₀, K₀, Subtype.ext_iff]
  have hscat₀ : IsScattered (G.induce (V_star : Set V)) K₀ := isScattered_iff.mpr fun C hC ↦ by
    have : (K₀ ∩ C).map emb = K ∩ C.map emb := ext fun x ↦ by
      simp only [emb, K₀, mem_map, mem_inter, mem_subtype, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨a, ⟨haK, haC⟩, hax⟩ ↦ ⟨hax ▸ haK, a, haC, hax⟩,
        fun ⟨hxK, a, haC, hax⟩ ↦ ⟨a, ⟨hax.symm ▸ hxK, haC⟩, hax⟩⟩
    rw [← card_map emb, this]
    exact hscat _ (image_map_geComps_induce G V_star ▸ mem_image_of_mem _ hC)
  have his := lem_dIsolate (S := S₀) (K := K₀) (isDCompleteOn_iff_induce.mp hD_on)
    ((geComps_induce_eq_mem hLV).mp hL) (by rw [← card_map emb, hmap_sub L hLV, hLcard]) hκ
    (fun x hx ↦ mem_subtype.mpr (hSL (mem_subtype.mp hx)))
    (by rw [← card_map emb, hmap_sub S hSV, hScard]) (Finset.disjoint_left.mpr fun x h1 h2 ↦
      Finset.disjoint_left.mp hKS (mem_subtype.mp h1) (mem_subtype.mp h2))
    (by rw [← card_map emb, hmap_sub K hK_Vstar]; exact hKcard) hscat₀
  rw [← hG₁_ind] at his
  obtain ⟨hle, hC', hA', hD', hComps', hm', hCAD'⟩ := cor_cadCompleteOn G₁ V_star
  have hC_eq : gallaiEdmondsC G₁ V_star = ∅ := by
    rw [← map_geC_induce G₁ V_star, his.1, map_empty]
  have hA_eq : G₁.gallaiEdmondsA V_star = S :=
    (map_geA_induce G₁ V_star).symm.trans (his.2.1 ▸ hmap_sub S hSV)
  have hD_eq : G₁.gallaiEdmondsD V_star = V_star \ S := by
    rw [← map_geD_induce G₁ V_star, his.2.2.1]; ext x
    simp only [mem_map, mem_sdiff, mem_univ, true_and,
      Function.Embedding.coe_subtype, S₀, mem_subtype]
    exact ⟨fun ⟨a, haS, hax⟩ ↦ ⟨hax ▸ a.2, hax ▸ haS⟩, fun ⟨hxV, hxS⟩ ↦ ⟨⟨x, hxV⟩, hxS, rfl⟩⟩
  have hComps_eq : G₁.gallaiEdmondsComps V_star = comps' := by
    rw [← image_map_geComps_induce G₁ V_star, his.2.2.2.2.1, image_union]; congr 1
    · rw [← image_map_geComps_induce G V_star]; have hLmap : L₀.map emb = L := hmap_sub L hLV
      ext C; simp only [mem_image, mem_erase]; exact ⟨fun ⟨C₀, ⟨h1, h2⟩, h3⟩ ↦
        ⟨fun h ↦ h1 (Finset.map_injective emb (h3.trans (h.trans hLmap.symm))), C₀, h2, h3⟩,
        fun ⟨h1, C₀, h2, h3⟩ ↦
          ⟨C₀, ⟨fun h ↦ h1 (h3 ▸ (congrArg (Finset.map emb) h).trans hLmap), h2⟩, h3⟩⟩
    · rw [image_image]; ext C; simp only [mem_image, Function.comp_apply, mem_sdiff]
      exact ⟨fun ⟨v, ⟨hvL, hvS⟩, h⟩ ↦ ⟨v.1, ⟨mem_subtype.mp hvL, hvS ∘ mem_subtype.mpr⟩, h⟩,
        fun ⟨v, ⟨hvL, hvS⟩, h⟩ ↦ ⟨⟨v, hLV hvL⟩, ⟨mem_subtype.mpr hvL, hvS ∘ mem_subtype.mp⟩, h⟩⟩
  have hm_eq : G₁.maxMatchedOn V_star = G.maxMatchedOn V_star := by
    rw [maxMatchedOn_eq_two_mul_maxMatchingSize_induce,
      maxMatchedOn_eq_two_mul_maxMatchingSize_induce, his.2.2.2.1]
  exact ⟨hle, (isADCompleteOn_def _ _).mpr ⟨hCAD', hC'.trans hC_eq⟩, hC'.trans hC_eq,
    hA'.trans hA_eq, hD'.trans hD_eq, hComps'.trans hComps_eq, hm'.trans hm_eq,
    cadCompleteOn_adj_mem_of_adj_mem hG₁_Vstar⟩

/-- Deleting a component `K` from a $D$-complete graph shifts $\nu$ by `K.card / 2`. -/
theorem lem_erase_comp [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hD : IsDComplete G)
    {K : Finset V} (hK : K ∈ geComps G) :
    let G' := G.induce ((K : Set V)ᶜ)
    IsDComplete G' ∧ geC G' = ∅ ∧ geA G' = ∅ ∧
      (geD G').map (Function.Embedding.subtype _) = geD G \ K ∧
      (geComps G').image (Finset.map (Function.Embedding.subtype _)) = (geComps G).erase K ∧
      G'.maxMatchingSize + K.card / 2 = G.maxMatchingSize := by
  intro G'; have hst := isDComplete_iff.mp hD; have hprops := geComps_props G
  have hd {A B} (hA : A ∈ geComps G) (hB : B ∈ geComps G) (hne : A ≠ B) : Disjoint A B :=
    hprops.2.2.1 hA hB hne
  have h := lem_dComplete_induce_sdiff hD (T := K) fun C hC ↦
    if hCK : C = K then Or.inl (hCK ▸ Subset.rfl)
    else Or.inr (by rw [disjoint_iff_inter_eq_empty.mp (hd hK hC (Ne.symm hCK))]; simp)
  have himg : ((geComps G).filter fun C ↦ ¬ C ⊆ K).image (· \ K) = (geComps G).erase K := by
    ext C; simp only [mem_image, mem_filter, mem_erase]
    exact ⟨fun ⟨C₀, ⟨hC₀, hnot⟩, hC⟩ ↦ have hne : C₀ ≠ K := fun h ↦ hnot (h ▸ Subset.rfl)
        have hCC₀ : C₀ = C := (sdiff_eq_self_of_disjoint (hd hC₀ hK hne)).symm.trans hC
        ⟨hCC₀ ▸ hne, hCC₀ ▸ hC₀⟩,
      fun ⟨hne, hC⟩ ↦ ⟨C, ⟨hC, fun hsub ↦ let ⟨x, hx⟩ := (hprops.1 C hC).1
        Finset.disjoint_left.mp (hd hC hK hne) hx (hsub hx)⟩,
        sdiff_eq_self_of_disjoint (hd hC hK hne)⟩⟩
  have hsum : ∑ C ∈ geComps G, (K ∩ C).card / 2 = K.card / 2 := by
    rw [← add_sum_erase (geComps G) (fun C ↦ (K ∩ C).card / 2) hK, inter_self]
    have : ∑ C ∈ (geComps G).erase K, (K ∩ C).card / 2 = 0 := sum_eq_zero fun C hC ↦ by
      rw [disjoint_iff_inter_eq_empty.mp
        (hd hK (mem_erase.mp hC).2 (Ne.symm (mem_erase.mp hC).1))]; simp
    omega
  exact ⟨h.1, h.2.1, h.2.2.1, hst.2.2.1.symm ▸ h.2.2.2.1, himg ▸ h.2.2.2.2.1,
    by rw [← hsum]; exact h.2.2.2.2.2⟩

/-! ### 4. Subsection 2.4: Algorithm 5 (`alg:D:merge`) and Lemma 2.13 (`lem:D:merge`) -/

/-- $D$-merging of component `L` at `w ∈ L` into component `K`. -/
def dMerge (G : SimpleGraph V) (L : Finset V) (w : V) (K : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (((u ∈ L ∧ u ≠ w) ∧ v ∈ K) ∨ ((v ∈ L ∧ v ≠ w) ∧ u ∈ K) ∨
    (G.Adj u v ∧ ¬ ((u = w ∧ v ∈ L ∧ v ≠ w) ∨ (v = w ∧ u ∈ L ∧ u ≠ w))))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h1 | h2 | ⟨hg, hn⟩
    exacts [Or.inr (Or.inl h1), Or.inl h2,
      Or.inr (Or.inr ⟨hg.symm, fun h ↦ hn (h.elim Or.inr Or.inl)⟩)]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
theorem dMerge_def (G : SimpleGraph V) (L : Finset V) (w : V) (K : Finset V) :
    (dMerge G L w K).Adj = fun u v ↦ u ≠ v ∧ (((u ∈ L ∧ u ≠ w) ∧ v ∈ K) ∨
      ((v ∈ L ∧ v ≠ w) ∧ u ∈ K) ∨
      (G.Adj u v ∧ ¬ ((u = w ∧ v ∈ L ∧ v ≠ w) ∨ (v = w ∧ u ∈ L ∧ u ≠ w)))) := by
  ext u v; rw [dMerge]
@[simp, grind =] theorem dMerge_adj {G : SimpleGraph V} {L : Finset V} {w : V} {K : Finset V}
    {u v : V} : (dMerge G L w K).Adj u v ↔ u ≠ v ∧ (((u ∈ L ∧ u ≠ w) ∧ v ∈ K) ∨
      ((v ∈ L ∧ v ≠ w) ∧ u ∈ K) ∨
      (G.Adj u v ∧ ¬ ((u = w ∧ v ∈ L ∧ v ≠ w) ∨ (v = w ∧ u ∈ L ∧ u ≠ w)))) := by rw [dMerge]

/-- $D$-merging preserves $D$-completeness, component count, and matching number. -/
theorem lem_dMerge [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hD : IsDComplete G)
    {L K : Finset V} (hL : L ∈ geComps G) (hK : K ∈ geComps G) (hne : L ≠ K)
    {w : V} (hw : w ∈ L) :
    let G' := dMerge G L w K
    let comps' :=
      insert ({w} : Finset V) (insert ((L.erase w) ∪ K) (((geComps G).erase L).erase K))
    IsDComplete G' ∧ geC G' = ∅ ∧ geA G' = ∅ ∧ geD G' = univ ∧ geComps G' = comps' ∧
      (geComps G').card = (geComps G).card ∧ G'.maxMatchingSize = G.maxMatchingSize := by
  intro G' comps'; have hst := isDComplete_iff.mp hD; have hprops := geComps_props G
  have hLK_disj : Disjoint L K := hprops.2.2.1 hL hK hne
  let L' := L.erase w; have hL'K_disj : Disjoint L' K := hLK_disj.mono_left (erase_subset _ _)
  have hwL'K : w ∉ L' ∪ K := fun h ↦
    (mem_union.mp h).elim (notMem_erase w L) (Finset.disjoint_left.mp hLK_disj hw)
  let rest := ((geComps G).erase L).erase K
  have hrest_sub : rest ⊆ geComps G := (erase_subset _ _).trans (erase_subset _ _)
  have hm_rest {C y} (hC : C ∈ rest) (hy : y ∈ C) : y ∉ L ∧ y ∉ K :=
    ⟨fun h ↦ Finset.disjoint_left.mp (hprops.2.2.1 (hrest_sub hC) hL
        (mem_erase.mp (mem_erase.mp hC).2).1) hy h,
     fun h ↦ Finset.disjoint_left.mp (hprops.2.2.1 (hrest_sub hC) hK (mem_erase.mp hC).1) hy h⟩
  have hw_not_ins : ({w} : Finset V) ∉ insert (L' ∪ K) rest := by
    rw [mem_insert, not_or]; exact ⟨fun h ↦ hwL'K (h ▸ mem_singleton_self w),
      fun h ↦ (hm_rest h (mem_singleton_self w)).1 hw⟩
  have hLK_not_rest : (L' ∪ K) ∉ rest := fun h ↦
    (hm_rest h (mem_union_right _ (hprops.1 K hK).1.choose_spec)).2 (hprops.1 K hK).1.choose_spec
  have hcw := card_erase_add_one hw; have hcu := card_union_of_disjoint hL'K_disj
  obtain ⟨a, _⟩ := (hst.2.2.2 L hL).2; obtain ⟨b, _⟩ := (hst.2.2.2 K hK).2
  have hcardL'K : (L' ∪ K).card = 2 * (a + b) + 1 := by dsimp only [L'] at hcu ⊢; omega
  have hpart := isDComplete_of_partition (G := G') (comps := comps')
    (fun C hC ↦ (mem_insert.mp hC).elim
      (· ▸ ⟨⟨w, mem_singleton_self w⟩, by simp, by simp [IsClique]⟩)
      fun hC1 ↦ (mem_insert.mp hC1).elim (fun h ↦ h ▸ by
        obtain ⟨u, huK⟩ := (hprops.1 K hK).1
        refine ⟨⟨u, mem_union_right _ huK⟩, ⟨a + b, hcardL'K⟩,
          fun x hx y hy hxy ↦ dMerge_adj.mpr ⟨hxy, ?_⟩⟩
        rcases mem_union.mp hx with hxL | hxK <;> rcases mem_union.mp hy with hyL | hyK
        exacts [Or.inr (Or.inr ⟨(hst.2.2.2 L hL).1 (erase_subset _ _ hxL) (erase_subset _ _ hyL)
            hxy, (·.elim (fun h1 ↦ (mem_erase.mp hxL).1 h1.1)
              (fun h1 ↦ (mem_erase.mp hyL).1 h1.1))⟩),
          Or.inl ⟨⟨(mem_erase.mp hxL).2, (mem_erase.mp hxL).1⟩, hyK⟩,
          Or.inr (Or.inl ⟨⟨(mem_erase.mp hyL).2, (mem_erase.mp hyL).1⟩, hxK⟩),
          Or.inr (Or.inr ⟨(hst.2.2.2 K hK).1 hxK hyK hxy, (·.elim
            (fun h1 ↦ Finset.disjoint_left.mp hLK_disj (h1.1 ▸ hw) hxK)
            (fun h1 ↦ Finset.disjoint_left.mp hLK_disj (h1.1 ▸ hw) hyK))⟩)])
      fun hC2 ↦ have hCm := hrest_sub hC2; ⟨(hprops.1 C hCm).1, (hst.2.2.2 C hCm).2,
        fun x hx y hy hxy ↦ dMerge_adj.mpr ⟨hxy, Or.inr (Or.inr ⟨(hst.2.2.2 C hCm).1 hx hy hxy,
          (·.elim (fun h1 ↦ (hm_rest hC2 hx).1 (h1.1 ▸ hw))
            (fun h1 ↦ (hm_rest hC2 hy).1 (h1.1 ▸ hw)))⟩)⟩⟩)
    (fun C₁ h₁ C₂ h₂ hCne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases mem_insert.mp h₁ with rfl | h1 <;> rcases mem_insert.mp h₂ with rfl | h2
      · exact hCne rfl
      · rw [mem_singleton.mp hx₁] at hx₂
        exact (mem_insert.mp h2).elim (· ▸ hwL'K <| hx₂) (fun h ↦ (hm_rest h hx₂).1 hw)
      · rw [mem_singleton.mp hx₂] at hx₁
        exact (mem_insert.mp h1).elim (· ▸ hwL'K <| hx₁) (fun h ↦ (hm_rest h hx₁).1 hw)
      · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        exacts [hCne rfl, (mem_union.mp hx₁).elim (fun h ↦ (hm_rest h2' hx₂).1
            (erase_subset _ _ h)) (hm_rest h2' hx₂).2,
          (mem_union.mp hx₂).elim
            (fun h ↦ (hm_rest h1' hx₁).1 (erase_subset _ _ h)) (hm_rest h1' hx₁).2,
          Finset.disjoint_left.mp (hprops.2.2.1 (hrest_sub h1') (hrest_sub h2') hCne) hx₁ hx₂])
    (ext fun x ↦ ⟨fun _ ↦ mem_univ _, fun _ ↦ by
      obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp (hprops.2.2.2 ▸ hst.2.2.1.symm ▸ mem_univ x)
      exact if hxL : C = L then if hxw : x = w then
        mem_biUnion.mpr ⟨{w}, mem_insert_self _ _, by simp [hxw]⟩
        else mem_biUnion.mpr ⟨L' ∪ K, mem_insert_of_mem (mem_insert_self _ _),
          mem_union_left _ (mem_erase.mpr ⟨hxw, hxL ▸ hxC⟩)⟩
      else if hxK : C = K then mem_biUnion.mpr ⟨L' ∪ K, mem_insert_of_mem (mem_insert_self _ _),
        mem_union_right _ (hxK ▸ hxC)⟩ else mem_biUnion.mpr ⟨C, mem_insert_of_mem
          (mem_insert_of_mem (mem_erase.mpr ⟨hxK, mem_erase.mpr ⟨hxL, hC⟩⟩)), hxC⟩⟩)
    fun C hC x hx y hadj ↦ by
      have hyD : y ∈ geD G := hst.2.2.1.symm ▸ mem_univ y
      rcases dMerge_adj.mp hadj with ⟨hxy, ⟨⟨hxL, hxw⟩, hyK⟩ | ⟨⟨hyL, hyw⟩, hxK⟩ | ⟨hg, hnot⟩⟩
      · exact ((mem_insert.mp hC).elim (fun h ↦ absurd (mem_singleton.mp (h ▸ hx)) hxw)
          fun h1 ↦ (mem_insert.mp h1).elim id
            fun h2 ↦ absurd hxL (hm_rest h2 hx).1) ▸ mem_union_right _ hyK
      · exact ((mem_insert.mp hC).elim (fun h ↦ absurd (mem_singleton.mp (h ▸ hx) ▸ hxK)
            (Finset.disjoint_left.mp hLK_disj hw)) fun h1 ↦ (mem_insert.mp h1).elim id fun h2 ↦
              absurd hxK (hm_rest h2 hx).2) ▸ mem_union_left _ (mem_erase.mpr ⟨hyw, hyL⟩)
      · rcases mem_insert.mp hC with rfl | h1
        · rw [mem_singleton.mp hx] at hxy hg hnot
          exact absurd (Or.inl ⟨rfl, hprops.2.1 L hL w hw y hyD hg, hxy.symm⟩) hnot
        · rcases mem_insert.mp h1 with rfl | h2
          · exact (mem_union.mp hx).elim (fun hxL ↦ mem_union_left _ (mem_erase.mpr ⟨fun h ↦ hnot
                (Or.inr ⟨h, erase_subset _ _ hxL, (mem_erase.mp hxL).1⟩),
                hprops.2.1 L hL x (erase_subset _ _ hxL) y hyD hg⟩))
              fun hxK ↦ mem_union_right _ (hprops.2.1 K hK x hxK y hyD hg)
          · exact hprops.2.1 C (hrest_sub h2) x hx y hyD hg
  have hcard_eq : (geComps G').card = (geComps G).card := by
    rw [hpart.2.2.2.2.1, card_insert_of_notMem hw_not_ins, card_insert_of_notMem hLK_not_rest,
      card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hK⟩), card_erase_of_mem hL]
    have := card_erase_add_one hL; have := card_pos.mpr ⟨K, mem_erase.mpr ⟨hne.symm, hK⟩⟩; omega
  have hmax_eq : G'.maxMatchingSize = G.maxMatchingSize := by
    rw [hpart.2.2.2.2.2, sum_insert hw_not_ins, sum_insert hLK_not_rest]
    have := maxMatchingSize_eq_sum_div_two_of_isDComplete hD
    have := (add_sum_erase (geComps G) (fun C ↦ C.card / 2) hL).symm
    have := add_sum_erase ((geComps G).erase L) (fun C ↦ C.card / 2)
      (mem_erase.mpr ⟨hne.symm, hK⟩)
    have : ({w} : Finset V).card / 2 = 0 := by simp
    dsimp only [rest] at *; omega
  exact ⟨hpart.1, hpart.2.1, hpart.2.2.1, hpart.2.2.2.1, hpart.2.2.2.2.1, hcard_eq, hmax_eq⟩

end Papers.arxiv_2509_10679
