module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.Resolutions

/-!
# Clade Contraction and Digraph Transport

Global-injection transport for `IsSubdivStep` and `IsOutSplitStep`, clade-preservation lemmas for
subdivisions and out-splits, and the clade contraction theorem
(`exists_binaryOutResolution_of_clades`) used in the backward direction of Lemma 1 (`lem:sdiffspe`).
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Clade Contraction and Transport Along Global Bijections (for Lemma 1 `←`) -/

/-- A single subdivision step is preserved by mapping vertices along a global injection `f`. -/
theorem mapDigraph_subdivStep {D₁ D₂ : FinDigraph V} {f : V → V} (hf : Function.Injective f)
    (hs : IsSubdivStep D₁ D₂) :
    IsSubdivStep (mapDigraph D₁ f hf.injOn) (mapDigraph D₂ f hf.injOn) := by
  obtain ⟨u, v, w, huv, hw, hv', ha'⟩ := hs
  refine ⟨f u, f v, f w, Finset.mem_image_of_mem (fun e : V × V => (f e.1, f e.2)) huv,
    fun h => by obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h; exact hw (hf hze ▸ hz), ?_, ?_⟩
  · simp [mapDigraph_verts, hv', Finset.image_insert]
  · ext ⟨a, b⟩
    simp only [mapDigraph_arcs, ha', Finset.mem_image, Finset.mem_insert, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨⟨x, y⟩, (h1 | h2 | ⟨hne, hxy⟩), hEq⟩
      · cases h1; cases hEq; exact Or.inl rfl
      · cases h2; cases hEq; exact Or.inr (Or.inl rfl)
      · cases hEq
        exact Or.inr (Or.inr ⟨fun h => hne (Prod.ext (hf (congrArg Prod.fst h))
          (hf (congrArg Prod.snd h))), ⟨(x, y), hxy, rfl⟩⟩)
    · rintro (h1 | h2 | ⟨hne, ⟨x, y⟩, hxy, hEq⟩)
      · cases h1; exact ⟨(u, w), Or.inl rfl, rfl⟩
      · cases h2; exact ⟨(w, v), Or.inr (Or.inl rfl), rfl⟩
      · cases hEq
        exact ⟨(x, y), Or.inr (Or.inr ⟨fun h => hne (by cases h; rfl), hxy⟩), rfl⟩

/-- A single out-splitting step is preserved by mapping vertices along a global injection `f`. -/
theorem mapDigraph_outSplitStep {D₁ D₂ : FinDigraph V} {f : V → V} (hf : Function.Injective f)
    (hs : IsOutSplitStep D₁ D₂) :
    IsOutSplitStep (mapDigraph D₁ f hf.injOn) (mapDigraph D₂ f hf.injOn) := by
  obtain ⟨v, u, w, x, hv, hd, hvu, hvw, huw, hx, hv', ha'⟩ := hs
  have hout : (mapDigraph D₁ f hf.injOn).outDeg (f v) = D₁.outDeg v := by
    have himg : (mapDigraph D₁ f hf.injOn).outNeighbors (f v) = (D₁.outNeighbors v).image f := by
      ext z
      simp only [mem_outNeighbors, mapDigraph_arcs, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b⟩, hab, h1, rfl⟩; exact ⟨b, hf h1 ▸ hab, rfl⟩
      · rintro ⟨b, hvb, rfl⟩; exact ⟨(v, b), hvb, rfl, rfl⟩
    rw [outDeg, himg, Finset.card_image_of_injective _ hf]; rfl
  refine ⟨f v, f u, f w, f x, Finset.mem_image_of_mem f hv, hout.symm ▸ hd,
    Finset.mem_image_of_mem (fun e : V × V => (f e.1, f e.2)) hvu,
    Finset.mem_image_of_mem (fun e : V × V => (f e.1, f e.2)) hvw, hf.ne huw,
    fun h => by obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h; exact hx (hf hze ▸ hz), ?_, ?_⟩
  · simp [mapDigraph_verts, hv', Finset.image_insert]
  · ext ⟨a, b⟩
    simp only [mapDigraph_arcs, ha', Finset.mem_image, Finset.mem_insert, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨⟨y, z⟩, (h1 | h2 | h3 | ⟨hn1, hn2, hyz⟩), hEq⟩
      · cases h1; cases hEq; exact Or.inl rfl
      · cases h2; cases hEq; exact Or.inr (Or.inl rfl)
      · cases h3; cases hEq; exact Or.inr (Or.inr (Or.inl rfl))
      · cases hEq
        exact Or.inr (Or.inr (Or.inr ⟨fun h => hn1 (Prod.ext (hf (congrArg Prod.fst h))
            (hf (congrArg Prod.snd h))),
          fun h => hn2 (Prod.ext (hf (congrArg Prod.fst h))
            (hf (congrArg Prod.snd h))),
          ⟨(y, z), hyz, rfl⟩⟩))
    · rintro (h1 | h2 | h3 | ⟨hn1, hn2, ⟨y, z⟩, hyz, hEq⟩)
      · cases h1; exact ⟨(v, x), Or.inl rfl, rfl⟩
      · cases h2; exact ⟨(x, u), Or.inr (Or.inl rfl), rfl⟩
      · cases h3; exact ⟨(x, w), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · cases hEq
        exact ⟨(y, z), Or.inr (Or.inr (Or.inr ⟨fun h => hn1 (by cases h; rfl),
          fun h => hn2 (by cases h; rfl), hyz⟩)), rfl⟩

/-- In an out-tree where every non-leaf has out-degree at least `2`, distinct vertices have distinct
subtree leaf sets. -/
theorem subtree_leaves_inj_of_two_le_outDeg {B : FinDigraph V} (hB : B.IsOutTree)
    (h2 : ∀ v ∈ B.verts, v ∉ B.leaves → 2 ≤ B.outDeg v) {u v : V}
    (hu : u ∈ B.verts) (hv : v ∈ B.verts)
    (heq : (B.subtree u).leaves = (B.subtree v).leaves) : u = v := by
  by_contra hne
  obtain ⟨ℓ, hℓ⟩ := hB.isDAG.subtree_leaves_nonempty hu
  have hℓu := (mem_subtree_leaves.mp hℓ).2
  have hℓv := (mem_subtree_leaves.mp (heq ▸ hℓ)).2
  rcases hB.ancestors_linear hℓu hℓv with huv | hvu
  · have hstrict : B.StrictReaches u v := ⟨huv, hne⟩
    obtain ⟨c, huc, hcv⟩ := (strictReaches_iff_exists_arc_reaches hB.isDAG).mp hstrict
    have hu_nl : u ∉ B.leaves := fun h => (outDeg_eq_zero_iff.mp (mem_leaves.mp h).2) c huc
    have hcard := h2 u hu hu_nl
    have hex : ∃ c2 ∈ B.outNeighbors u, c2 ≠ c := by
      by_contra hall; push Not at hall
      have hsub : B.outNeighbors u ⊆ {c} := fun z hz => Finset.mem_singleton.mpr (hall z hz)
      have := Finset.card_le_card hsub; simp only [Finset.card_singleton] at this
      unfold outDeg at hcard; omega
    obtain ⟨c2, hc2m, hc2ne⟩ := hex
    have huc2 : (u, c2) ∈ B.arcs := mem_outNeighbors.mp hc2m
    obtain ⟨ℓ2, hℓ2⟩ := hB.isDAG.subtree_leaves_nonempty (B.snd_mem_verts huc2)
    have hℓ2u : ℓ2 ∈ (B.subtree u).leaves :=
      mem_subtree_leaves.mpr ⟨(mem_subtree_leaves.mp hℓ2).1,
        reaches_trans (reaches_of_arc huc2) (mem_subtree_leaves.mp hℓ2).2⟩
    have hℓ2v : ℓ2 ∈ (B.subtree v).leaves := heq ▸ hℓ2u
    have hc1_ℓ2 : B.Reaches c ℓ2 := reaches_trans hcv (mem_subtree_leaves.mp hℓ2v).2
    exact hB.disjoint_reaches_of_ne_children huc huc2 hc2ne.symm hc1_ℓ2
      (mem_subtree_leaves.mp hℓ2).2
  · have hstrict : B.StrictReaches v u := ⟨hvu, Ne.symm hne⟩
    obtain ⟨c, hvc, hcu⟩ := (strictReaches_iff_exists_arc_reaches hB.isDAG).mp hstrict
    have hv_nl : v ∉ B.leaves := fun h => (outDeg_eq_zero_iff.mp (mem_leaves.mp h).2) c hvc
    have hcard := h2 v hv hv_nl
    have hex : ∃ c2 ∈ B.outNeighbors v, c2 ≠ c := by
      by_contra hall; push Not at hall
      have hsub : B.outNeighbors v ⊆ {c} := fun z hz => Finset.mem_singleton.mpr (hall z hz)
      have := Finset.card_le_card hsub; simp only [Finset.card_singleton] at this
      unfold outDeg at hcard; omega
    obtain ⟨c2, hc2m, hc2ne⟩ := hex
    have hvc2 : (v, c2) ∈ B.arcs := mem_outNeighbors.mp hc2m
    obtain ⟨ℓ2, hℓ2⟩ := hB.isDAG.subtree_leaves_nonempty (B.snd_mem_verts hvc2)
    have hℓ2v : ℓ2 ∈ (B.subtree v).leaves :=
      mem_subtree_leaves.mpr ⟨(mem_subtree_leaves.mp hℓ2).1,
        reaches_trans (reaches_of_arc hvc2) (mem_subtree_leaves.mp hℓ2).2⟩
    have hℓ2u : ℓ2 ∈ (B.subtree u).leaves := heq.symm ▸ hℓ2v
    have hc1_ℓ2 : B.Reaches c ℓ2 := reaches_trans hcu (mem_subtree_leaves.mp hℓ2u).2
    exact hB.disjoint_reaches_of_ne_children hvc hvc2 hc2ne.symm hc1_ℓ2
      (mem_subtree_leaves.mp hℓ2).2

/-- In an out-tree where every non-leaf has `outDeg ≥ 2`, `B.StrictReaches u v` iff
`(B.subtree v).leaves ⊂ (B.subtree u).leaves`. -/
theorem strictReaches_iff_ssubset_subtree_leaves {B : FinDigraph V} (hB : B.IsOutTree)
    (h2 : ∀ v ∈ B.verts, v ∉ B.leaves → 2 ≤ B.outDeg v) {u v : V}
    (hu : u ∈ B.verts) (hv : v ∈ B.verts) :
    B.StrictReaches u v ↔ (B.subtree v).leaves ⊂ (B.subtree u).leaves := by
  constructor
  · intro huv
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun ℓ hℓ => ?_, fun heq =>
      huv.2 (subtree_leaves_inj_of_two_le_outDeg hB h2 hu hv heq.symm)⟩
    exact mem_subtree_leaves.mpr ⟨(mem_subtree_leaves.mp hℓ).1,
      reaches_trans huv.1 (mem_subtree_leaves.mp hℓ).2⟩
  · intro hss
    obtain ⟨ℓ, hℓv⟩ := hB.isDAG.subtree_leaves_nonempty hv
    have hℓu := hss.1 hℓv
    rcases hB.ancestors_linear (mem_subtree_leaves.mp hℓu).2 (mem_subtree_leaves.mp hℓv).2 with
      huv | hvu
    · exact ⟨huv, fun heq => (heq ▸ hss).2 (Finset.Subset.refl _)⟩
    · exfalso
      have hsub : (B.subtree u).leaves ⊆ (B.subtree v).leaves := fun x hx =>
        mem_subtree_leaves.mpr ⟨(mem_subtree_leaves.mp hx).1,
          reaches_trans hvu (mem_subtree_leaves.mp hx).2⟩
      exact hss.2 hsub

/-- Suppressing a `(1, 1)` vertex preserves the set of all clades `{L(B_v) | v ∈ V(B)}`. -/
theorem IsSubdivStep.clades_eq {D D' : FinDigraph V} (hs : IsSubdivStep D D')
    (hD : D.IsOutTree) :
    ∀ x ∈ D'.verts, ∃ y ∈ D.verts, (D.subtree y).leaves = (D'.subtree x).leaves := by
  have ⟨hD', hL, _⟩ := hs.isOutTree hD
  obtain ⟨u, v, w, huv, hw, hv', ha'⟩ := hs
  -- Show for any `a, b ∈ D.verts`: `D.Reaches a b ↔ D'.Reaches a b`.
  have hreach_iff : ∀ a ∈ D.verts, ∀ b ∈ D.verts, D.Reaches a b ↔ D'.Reaches a b := by
    intro a ha b hb
    constructor
    · intro hab
      refine ⟨hv' ▸ Finset.mem_insert_of_mem ha, hv' ▸ Finset.mem_insert_of_mem hb, ?_⟩
      have hp := hab.path
      clear ha hb hab
      induction hp with
      | refl => exact .refl
      | @tail x y _ hxy ih =>
        by_cases heq : (x, y) = (u, v)
        · cases heq
          have h1 : D'.toDigraph.Adj u w := by rw [toDigraph_adj, ha']; simp
          have h2 : D'.toDigraph.Adj w v := by rw [toDigraph_adj, ha']; simp
          exact (ih.tail h1).tail h2
        · exact ih.tail (by
            rw [toDigraph_adj, ha']
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨heq, hxy⟩)))
    · intro hab
      have hlift : ∀ {x y}, Relation.ReflTransGen D'.toDigraph.Adj x y →
          (x ≠ w ∧ y ≠ w → Relation.ReflTransGen D.toDigraph.Adj x y) ∧
          (x = w ∧ y ≠ w → Relation.ReflTransGen D.toDigraph.Adj v y) ∧
          (x ≠ w ∧ y = w → Relation.ReflTransGen D.toDigraph.Adj x u) := by
        intro x y hxy
        induction hxy with
        | refl =>
          exact ⟨fun _ => .refl, fun ⟨h1, h2⟩ => absurd h1 h2, fun ⟨h1, h2⟩ => absurd h2 h1⟩
        | @tail y z _ hyz ih =>
          rw [toDigraph_adj, ha'] at hyz
          rcases Finset.mem_insert.mp hyz with h1 | h2
          · cases h1
            have huw : u ≠ w := fun h => hw (h ▸ D.fst_mem_verts huv)
            exact ⟨fun ⟨_, hne⟩ => absurd rfl hne, fun ⟨_, hne⟩ => absurd rfl hne,
              fun ⟨hxw, _⟩ => ih.1 ⟨hxw, huw⟩⟩
          · rcases Finset.mem_insert.mp h2 with h3 | h4
            · cases h3
              have hvw : v ≠ w := fun h => hw (h ▸ D.snd_mem_verts huv)
              exact ⟨fun ⟨hxw, _⟩ => (ih.2.2 ⟨hxw, rfl⟩).tail huv,
                fun _ => .refl, fun ⟨_, heq⟩ => absurd heq hvw⟩
            · have hDyz : (y, z) ∈ D.arcs := (Finset.mem_erase.mp h4).2
              have hyw : y ≠ w := fun h => hw (h ▸ D.fst_mem_verts hDyz)
              have hzw : z ≠ w := fun h => hw (h ▸ D.snd_mem_verts hDyz)
              exact ⟨fun ⟨hxw, _⟩ => (ih.1 ⟨hxw, hyw⟩).tail hDyz,
                fun ⟨hxw, _⟩ => (ih.2.1 ⟨hxw, hyw⟩).tail hDyz,
                fun ⟨_, heq⟩ => absurd heq hzw⟩
      have haw : a ≠ w := fun h => hw (h ▸ ha)
      have hbw : b ≠ w := fun h => hw (h ▸ hb)
      exact ⟨ha, hb, (hlift hab.path).1 ⟨haw, hbw⟩⟩
  have hclade_old : ∀ y ∈ D.verts, (D.subtree y).leaves = (D'.subtree y).leaves := by
    intro y hy
    ext ℓ
    rw [mem_subtree_leaves, mem_subtree_leaves, hL]
    constructor
    · rintro ⟨hℓ, hyℓ⟩
      exact ⟨hℓ, (hreach_iff y hy ℓ (mem_leaves.mp hℓ).1).mp hyℓ⟩
    · rintro ⟨hℓ, hyℓ⟩
      exact ⟨hℓ, (hreach_iff y hy ℓ (mem_leaves.mp hℓ).1).mpr hyℓ⟩
  intro x hx
  rw [hv', Finset.mem_insert] at hx
  rcases hx with hxw | hxD
  · rw [hxw]
    refine ⟨v, D.snd_mem_verts huv, ?_⟩
    rw [hclade_old v (D.snd_mem_verts huv)]
    ext ℓ
    rw [mem_subtree_leaves, mem_subtree_leaves]
    have hwv : (w, v) ∈ D'.arcs := by rw [ha']; simp
    have houtw : D'.outNeighbors w = {v} := by
      have hout1 := (IsSubdivStep.degrees huv hw hv' ha').2.1
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hout1
      have hvm : v ∈ D'.outNeighbors w := mem_outNeighbors.mpr hwv
      rw [hc, Finset.mem_singleton] at hvm
      rwa [← hvm] at hc
    constructor
    · rintro ⟨hℓ, hvℓ⟩; exact ⟨hℓ, reaches_trans (reaches_of_arc hwv) hvℓ⟩
    · rintro ⟨hℓ, hwℓ⟩
      refine ⟨hℓ, ?_⟩
      by_cases hweq : w = ℓ
      · exfalso
        have hout0 := (mem_leaves.mp hℓ).2
        have hout1 := (IsSubdivStep.degrees huv hw hv' ha').2.1
        rw [hweq] at hout1; omega
      · obtain ⟨c, hwc, hcℓ⟩ := (strictReaches_iff_exists_arc_reaches hD'.isDAG).mp ⟨hwℓ, hweq⟩
        have hcv : c = v := by
          have := mem_outNeighbors.mpr hwc
          rwa [houtw, Finset.mem_singleton] at this
        rwa [hcv] at hcℓ
  · exact ⟨x, hxD, hclade_old x hxD⟩

/-- An out-split preserves the subtree leaf sets of all original vertices. -/
theorem IsOutSplitStep.subtree_leaves_eq {D D' : FinDigraph V} (hs : IsOutSplitStep D D')
    {z : V} (hz : z ∈ D.verts) :
    (D'.subtree z).leaves = (D.subtree z).leaves := by
  obtain ⟨v, u, w, x, hv, hd, hvu, hvw, huw, hx, hv', ha'⟩ := hs
  have hleaves := (IsOutSplitStep.preserves hv hd hvu hvw huw hx hv' ha').2.2.2.2.2.1
  have hreach_iff : ∀ a ∈ D.verts, ∀ b ∈ D.verts, D'.Reaches a b ↔ D.Reaches a b := by
    intro a ha b hb
    constructor
    · intro hab
      let proj : V → V := fun t => if t = x then v else t
      have harc : ∀ {p q}, (p, q) ∈ D'.arcs →
          (p = v ∧ q = x) ∨ (proj p, proj q) ∈ D.arcs := by
        intro p q hpq
        rw [ha'] at hpq
        rcases Finset.mem_insert.mp hpq with h1 | h2
        · cases h1; exact Or.inl ⟨rfl, rfl⟩
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; right
            have hxu : u ≠ x := fun h => hx (h ▸ D.snd_mem_verts hvu)
            simp [proj, hxu, hvu]
          · rcases Finset.mem_insert.mp h4 with h5 | h6
            · cases h5; right
              have hxw : w ≠ x := fun h => hx (h ▸ D.snd_mem_verts hvw)
              simp [proj, hxw, hvw]
            · right
              have hmem := (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2
              have hp : p ≠ x := fun h => hx (h ▸ D.fst_mem_verts hmem)
              have hq : q ≠ x := fun h => hx (h ▸ D.snd_mem_verts hmem)
              simp [proj, hp, hq, hmem]
      have hpath : ∀ {p q}, Relation.ReflTransGen D'.toDigraph.Adj p q →
          Relation.ReflTransGen D.toDigraph.Adj (proj p) (proj q) := by
        intro p q hpq
        induction hpq with
        | refl => exact .refl
        | @tail r s _ hrs ih =>
          rcases harc hrs with ⟨hrv, hsx⟩ | hD'
          · have hvx : v ≠ x := fun h => hx (h ▸ hv)
            rw [hrv] at ih; rw [hsx]
            simpa [proj, hvx] using ih
          · exact ih.tail hD'
      have hax : a ≠ x := fun h => hx (h ▸ ha)
      have hbx : b ≠ x := fun h => hx (h ▸ hb)
      have hp := hpath hab.path
      simp only [proj, hax, hbx, ↓reduceIte] at hp
      exact ⟨ha, hb, hp⟩
    · intro hab
      refine ⟨hv' ▸ Finset.mem_insert_of_mem ha, hv' ▸ Finset.mem_insert_of_mem hb, ?_⟩
      have hp := hab.path
      clear ha hb hab
      induction hp with
      | refl => exact .refl
      | @tail p q _ hpq ih =>
        by_cases h1 : (p, q) = (v, u)
        · cases h1
          have ha1 : D'.toDigraph.Adj v x := by rw [toDigraph_adj, ha']; simp
          have ha2 : D'.toDigraph.Adj x u := by rw [toDigraph_adj, ha']; simp
          exact (ih.tail ha1).tail ha2
        · by_cases h2 : (p, q) = (v, w)
          · cases h2
            have ha1 : D'.toDigraph.Adj v x := by rw [toDigraph_adj, ha']; simp
            have ha2 : D'.toDigraph.Adj x w := by rw [toDigraph_adj, ha']; simp
            exact (ih.tail ha1).tail ha2
          · exact ih.tail (by
              rw [toDigraph_adj, ha']
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hpq⟩⟩))))
  ext ℓ
  rw [mem_subtree_leaves, mem_subtree_leaves, hleaves]
  constructor
  · rintro ⟨hℓ, hzℓ⟩; exact ⟨hℓ, (hreach_iff z hz ℓ (mem_leaves.mp hℓ).1).mp hzℓ⟩
  · rintro ⟨hℓ, hzℓ⟩; exact ⟨hℓ, (hreach_iff z hz ℓ (mem_leaves.mp hℓ).1).mpr hzℓ⟩

/-- **Clade Contraction Theorem**: If `B₀` is a binary out-tree with no `(1, 1)` vertices,
`2 ≤ outDeg(root B₀)`, `L(B₀) = L(T*)`, and every clade of the phylogenetic tree `T*` is a clade
of `B₀`, then there is an out-tree `T₀` leaf-respectingly isomorphic to `T*` of which `B₀` is a
binary out-resolution. -/
theorem exists_binaryOutResolution_of_clades {TStar B₀ : FinDigraph V}
    (hT : TStar.IsTree) (hB₀ : B₀.IsOutTree) (hbin : B₀.maxOutDeg ≤ 2)
    (hno11 : ∀ v ∈ B₀.verts, ¬ (B₀.inDeg v = 1 ∧ B₀.outDeg v = 1))
    (hroot2 : 2 ≤ B₀.outDeg (B₀.root hB₀.isRooted))
    (hL : B₀.leaves = TStar.leaves)
    (hclades : ∀ x ∈ TStar.verts, ∃ u ∈ B₀.verts,
      (B₀.subtree u).leaves = (TStar.subtree x).leaves) :
    ∃ (T₀ : FinDigraph V) (ι₀ : V → V),
      T₀.IsOutTree ∧ IsBinaryOutResolution B₀ T₀ ∧ IsLeafRespectingIso TStar T₀ ι₀ ∧
      T₀.verts ⊆ B₀.verts := by
  classical
  let targetClades : Finset (Finset V) := TStar.verts.image fun x => (TStar.subtree x).leaves
  -- Generalize over intermediate trees `B` with `IsBinaryOutResolution B₀ B`.
  suffices hgen : ∀ (n : ℕ) (B : FinDigraph V) (hB : B.IsOutTree),
      (B.verts.filter fun v => (B.subtree v).leaves ∉ targetClades).card = n →
      Relation.ReflTransGen IsOutSplitStep B B₀ →
      B.verts ⊆ B₀.verts →
      B.leaves = TStar.leaves →
      (∀ v ∈ B.verts, v ∉ B.leaves → 2 ≤ B.outDeg v) →
      (∀ v ∈ B.verts, (B.subtree v).leaves ∉ targetClades → B.outDeg v = 2) →
      (∀ x ∈ TStar.verts, ∃ u ∈ B.verts, (B.subtree u).leaves = (TStar.subtree x).leaves) →
      ∃ (T₀ : FinDigraph V) (ι₀ : V → V),
        T₀.IsOutTree ∧ Relation.ReflTransGen IsOutSplitStep T₀ B₀ ∧
        IsLeafRespectingIso TStar T₀ ι₀ ∧ T₀.verts ⊆ B₀.verts by
    have hge2 : ∀ v ∈ B₀.verts, v ∉ B₀.leaves → 2 ≤ B₀.outDeg v := by
      intro v hv hnl
      have hout_pos : 0 < B₀.outDeg v := Nat.pos_of_ne_zero fun h0 =>
        hnl (mem_leaves.mpr ⟨hv, h0⟩)
      by_cases hr : v = B₀.root hB₀.isRooted
      · exact hr ▸ hroot2
      · have hin1 : B₀.inDeg v = 1 := hB₀.inDeg_eq_one hv hr
        have hne1 : B₀.outDeg v ≠ 1 := fun h1 => hno11 v hv ⟨hin1, h1⟩
        omega
    have hex2 : ∀ v ∈ B₀.verts, (B₀.subtree v).leaves ∉ targetClades → B₀.outDeg v = 2 := by
      intro v hv hnot
      have hnl : v ∉ B₀.leaves := by
        intro hlv
        apply hnot
        have hlvT : v ∈ TStar.leaves := hL ▸ hlv
        refine Finset.mem_image.mpr ⟨v, (mem_leaves.mp hlvT).1, ?_⟩
        ext ℓ
        rw [mem_subtree_leaves, mem_subtree_leaves]
        constructor
        · rintro ⟨hℓT, hvℓ⟩
          have hEq : v = ℓ := by
            by_contra hne
            obtain ⟨c, hvc, _⟩ := (strictReaches_iff_exists_arc_reaches
              hT.isNetwork.isDAG).mp ⟨hvℓ, hne⟩
            exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hlvT).2) c hvc
          exact ⟨hL.symm ▸ hℓT, hEq ▸ reaches_refl hv⟩
        · rintro ⟨hℓB, hvℓ⟩
          have hEq : v = ℓ := by
            by_contra hne
            obtain ⟨c, hvc, _⟩ := (strictReaches_iff_exists_arc_reaches hB₀.isDAG).mp ⟨hvℓ, hne⟩
            exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hlv).2) c hvc
          exact ⟨hL ▸ hℓB, hEq ▸ reaches_refl (mem_leaves.mp hlvT).1⟩
      have h1 := hge2 v hv hnl
      have h2 := (outDeg_le_maxOutDeg hv).trans hbin
      omega
    obtain ⟨T₀, ι₀, hT₀, hsteps, hι₀, hsub⟩ :=
      hgen _ B₀ hB₀ rfl .refl (Finset.Subset.refl _) hL hge2 hex2 hclades
    exact ⟨T₀, ι₀, hT₀, ⟨hsteps, hbin⟩, hι₀, hsub⟩
  intro n
  induction n with
  | zero =>
    intro B hB hcard hsteps hsub hLB hge2 _ hclB
    -- No extra vertices: B and TStar have the exact same set of clades!
    have hT_ge2 : ∀ x ∈ TStar.verts, x ∉ TStar.leaves → 2 ≤ TStar.outDeg x :=
      fun x hx hnl => hT.two_le_outDeg_of_not_leaf hx hnl
    have hcl_bij : ∀ u ∈ B.verts, ∃ x ∈ TStar.verts,
        (TStar.subtree x).leaves = (B.subtree u).leaves := by
      intro u hu
      have hmem : (B.subtree u).leaves ∈ targetClades := by
        by_contra hnot
        have : u ∈ B.verts.filter fun v => (B.subtree v).leaves ∉ targetClades :=
          Finset.mem_filter.mpr ⟨hu, hnot⟩
        have hpos := Finset.card_pos.mpr ⟨u, this⟩
        omega
      exact Finset.mem_image.mp hmem
    let ι₀ : V → V := fun x =>
      if hx : x ∈ TStar.verts then (hclB x hx).choose else x
    have hι_mem : ∀ x ∈ TStar.verts, ι₀ x ∈ B.verts := fun x hx => by
      simp only [ι₀, hx, ↓reduceDIte]; exact (hclB x hx).choose_spec.1
    have hι_clade : ∀ x ∈ TStar.verts,
        (B.subtree (ι₀ x)).leaves = (TStar.subtree x).leaves := fun x hx => by
      simp only [ι₀, hx, ↓reduceDIte]; exact (hclB x hx).choose_spec.2
    refine ⟨B, ι₀, hB, hsteps, ⟨hLB.symm, hι_mem, ?_, ?_, ?_, ?_⟩, hsub⟩
    · -- injOn
      intro x hx y hy heq
      have hcl : (TStar.subtree x).leaves = (TStar.subtree y).leaves := by
        rw [← hι_clade x hx, ← hι_clade y hy, heq]
      exact subtree_leaves_inj_of_two_le_outDeg hT.isOutTree hT_ge2 hx hy hcl
    · -- surjOn
      intro u hu
      obtain ⟨x, hx, hxcl⟩ := hcl_bij u hu
      refine ⟨x, hx, ?_⟩
      exact subtree_leaves_inj_of_two_le_outDeg hB hge2 (hι_mem x hx) hu
        ((hι_clade x hx).trans hxcl)
    · -- map_arc_iff via Hasse covering on strict inclusion of clades
      intro x hx y hy
      have harc_iff_cover : ∀ {D : FinDigraph V} (hD : D.IsOutTree)
          (hD2 : ∀ z ∈ D.verts, z ∉ D.leaves → 2 ≤ D.outDeg z)
          {a b : V} (ha : a ∈ D.verts) (hb : b ∈ D.verts),
          (a, b) ∈ D.arcs ↔
            (D.subtree b).leaves ⊂ (D.subtree a).leaves ∧
            ∀ z ∈ D.verts, ¬ ((D.subtree b).leaves ⊂ (D.subtree z).leaves ∧
              (D.subtree z).leaves ⊂ (D.subtree a).leaves) := by
        intro D hD hD2 a b ha hb
        constructor
        · intro hab
          refine ⟨(strictReaches_iff_ssubset_subtree_leaves hD hD2 ha hb).mp
              (strictReaches_of_arc hab), fun z hz ⟨h1, h2⟩ => ?_⟩
          have haz := (strictReaches_iff_ssubset_subtree_leaves hD hD2 ha hz).mpr h2
          have hzb := (strictReaches_iff_ssubset_subtree_leaves hD hD2 hz hb).mpr h1
          have hb_ne_r : b ≠ D.root hD.isRooted := fun hr =>
            (inDeg_eq_zero_iff.mp (D.inDeg_root hD.isRooted)) a (hr ▸ hab)
          have hzp := (hD.strictReaches_iff_reaches_parent hb hb_ne_r).mp hzb
          rw [← hD.eq_parent hb hb_ne_r hab] at hzp
          exact hD.isDAG.acyclic a (hD.isDAG.strictReaches_iff_transGen.mp
            (hD.isDAG.strictReaches_of_strict_reaches haz hzp))
        · rintro ⟨hss, hcov⟩
          have hab := (strictReaches_iff_ssubset_subtree_leaves hD hD2 ha hb).mpr hss
          have hb_ne_r : b ≠ D.root hD.isRooted := fun hr => by
            have hrb := hD.isDAG.root_reaches hD.isRooted ha
            exact hD.isDAG.acyclic a (hD.isDAG.strictReaches_iff_transGen.mp
              (hD.isDAG.strictReaches_of_strict_reaches hab (hr ▸ hrb)))
          have hap := (hD.strictReaches_iff_reaches_parent hb hb_ne_r).mp hab
          set p := hD.parent hb hb_ne_r
          have hpb : (p, b) ∈ D.arcs := hD.parent_arc hb hb_ne_r
          by_cases hEq : a = p
          · exact hEq ▸ hpb
          · exfalso
            have hp_mem : p ∈ D.verts := D.fst_mem_verts hpb
            exact hcov p hp_mem
              ⟨(strictReaches_iff_ssubset_subtree_leaves hD hD2 hp_mem hb).mp
                (strictReaches_of_arc hpb),
               (strictReaches_iff_ssubset_subtree_leaves hD hD2 ha hp_mem).mp ⟨hap, hEq⟩⟩
      rw [harc_iff_cover hB hge2 (hι_mem x hx) (hι_mem y hy),
        harc_iff_cover hT.isOutTree hT_ge2 hx hy, hι_clade x hx, hι_clade y hy]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun z hz ⟨hc1, hc2⟩ =>
          h2 (ι₀ z) (hι_mem z hz) ⟨(hι_clade z hz).symm ▸ hc1, (hι_clade z hz).symm ▸ hc2⟩⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun w hw ⟨hc1, hc2⟩ => ?_⟩
        obtain ⟨z, hz, hzcl⟩ := hcl_bij w hw
        exact h2 z hz ⟨hzcl ▸ hc1, hzcl ▸ hc2⟩
    · -- leaf_id
      intro ℓ hℓ
      have hℓv : ℓ ∈ TStar.verts := (mem_leaves.mp hℓ).1
      have hℓB : ℓ ∈ B.leaves := hLB.symm ▸ hℓ
      have hcl1 : (B.subtree ℓ).leaves = {ℓ} := by
        ext z; rw [mem_subtree_leaves, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hℓz⟩
          by_contra hne
          obtain ⟨c, hℓc, _⟩ :=
            (strictReaches_iff_exists_arc_reaches hB.isDAG).mp ⟨hℓz, Ne.symm hne⟩
          exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hℓB).2) c hℓc
        · rintro rfl; exact ⟨hℓB, reaches_refl (mem_leaves.mp hℓB).1⟩
      have hcl2 : (TStar.subtree ℓ).leaves = {ℓ} := by
        ext z; rw [mem_subtree_leaves, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hℓz⟩
          by_contra hne
          obtain ⟨c, hℓc, _⟩ := (strictReaches_iff_exists_arc_reaches
            hT.isNetwork.isDAG).mp ⟨hℓz, Ne.symm hne⟩
          exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hℓ).2) c hℓc
        · rintro rfl; exact ⟨hℓ, reaches_refl hℓv⟩
      exact subtree_leaves_inj_of_two_le_outDeg hB hge2 (hι_mem ℓ hℓv) (mem_leaves.mp hℓB).1
        ((hι_clade ℓ hℓv).trans (hcl2.trans hcl1.symm))
  | succ m ih =>
    intro B hB hcard hsteps hsub hLB hge2 hex2 hclB
    set extra := B.verts.filter fun v => (B.subtree v).leaves ∉ targetClades
    have hex_ne : extra.Nonempty := Finset.card_pos.mp (by omega)
    -- Pick a highest (minimal under `B.StrictReaches`) element `x ∈ extra`.
    have hwf := hB.isDAG.wf_strictReaches
    obtain ⟨x, hx_mem, hx_min⟩ := hwf.has_min (extra : Set V) hex_ne
    have hxB : x ∈ B.verts := (Finset.mem_filter.mp hx_mem).1
    have hx_not : (B.subtree x).leaves ∉ targetClades := (Finset.mem_filter.mp hx_mem).2
    have hx_ne_r : x ≠ B.root hB.isRooted := by
      intro hr
      apply hx_not
      refine Finset.mem_image.mpr ⟨TStar.root hT.isNetwork.isRooted,
        TStar.root_mem_verts _, ?_⟩
      ext ℓ
      rw [mem_subtree_leaves, mem_subtree_leaves, hr, hLB]
      exact ⟨fun ⟨hℓ, _⟩ => ⟨hℓ, hB.isDAG.root_reaches hB.isRooted (mem_leaves.mp (hLB ▸ hℓ)).1⟩,
        fun ⟨hℓ, _⟩ => ⟨hℓ, hT.isNetwork.isDAG.root_reaches hT.isNetwork.isRooted
          (mem_leaves.mp hℓ).1⟩⟩
    set p := hB.parent hxB hx_ne_r
    have hpx : (p, x) ∈ B.arcs := hB.parent_arc hxB hx_ne_r
    have hpB : p ∈ B.verts := B.fst_mem_verts hpx
    have hp_nl : p ∉ B.leaves := fun h => (outDeg_eq_zero_iff.mp (mem_leaves.mp h).2) x hpx
    have hp2 : 2 ≤ B.outDeg p := hge2 p hpB hp_nl
    have hx2 : B.outDeg x = 2 := hex2 x hxB hx_not
    have hp_not_extra : p ∉ extra := fun hp_in =>
      hx_min p hp_in (strictReaches_of_arc hpx)
    obtain ⟨B', hB', hstep, hv', hLB', hother_deg, hp_deg⟩ :=
      exists_contractOutSplit hB hpx hp2 hx2
    have hcl_eq : ∀ z ∈ B'.verts, (B'.subtree z).leaves = (B.subtree z).leaves :=
      fun z hz => (hstep.subtree_leaves_eq hz).symm
    have hex_eq : (B'.verts.filter fun v => (B'.subtree v).leaves ∉ targetClades) =
        extra.erase x := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, extra, hv']
      constructor
      · rintro ⟨⟨hne, hzB⟩, hnot⟩
        exact ⟨hne, hzB, (hcl_eq z (hv' ▸ Finset.mem_erase.mpr ⟨hne, hzB⟩)) ▸ hnot⟩
      · rintro ⟨hne, hzB, hnot⟩
        have hzB' : z ∈ B'.verts := hv' ▸ Finset.mem_erase.mpr ⟨hne, hzB⟩
        exact ⟨⟨hne, hzB⟩, (hcl_eq z hzB').symm ▸ hnot⟩
    have hcard' : (B'.verts.filter fun v => (B'.subtree v).leaves ∉ targetClades).card = m := by
      rw [hex_eq, Finset.card_erase_of_mem hx_mem]
      omega
    have hge2' : ∀ z ∈ B'.verts, z ∉ B'.leaves → 2 ≤ B'.outDeg z := by
      intro z hz hnl
      by_cases hzp : z = p
      · subst hzp; omega
      · rw [hother_deg z hz hzp]
        exact hge2 z (Finset.mem_erase.mp (hv' ▸ hz)).2 (hLB' ▸ hnl)
    have hex2' : ∀ z ∈ B'.verts, (B'.subtree z).leaves ∉ targetClades → B'.outDeg z = 2 := by
      intro z hz hnot
      have hzB : z ∈ B.verts := (Finset.mem_erase.mp (hv' ▸ hz)).2
      have hnotB : (B.subtree z).leaves ∉ targetClades := (hcl_eq z hz) ▸ hnot
      have hzp : z ≠ p := fun heq => hp_not_extra (heq ▸ Finset.mem_filter.mpr ⟨hzB, hnotB⟩)
      rw [hother_deg z hz hzp]
      exact hex2 z hzB hnotB
    have hclB' : ∀ y ∈ TStar.verts, ∃ u ∈ B'.verts,
        (B'.subtree u).leaves = (TStar.subtree y).leaves := by
      intro y hy
      obtain ⟨u, huB, hucl⟩ := hclB y hy
      have hux : u ≠ x := fun heq => hx_not (heq ▸ hucl ▸ Finset.mem_image_of_mem _ hy)
      have huB' : u ∈ B'.verts := hv' ▸ Finset.mem_erase.mpr ⟨hux, huB⟩
      exact ⟨u, huB', (hcl_eq u huB').trans hucl⟩
    exact ih B' hB' hcard' (Relation.ReflTransGen.head hstep hsteps)
      ((hv' ▸ Finset.erase_subset x B.verts).trans hsub) (hLB'.trans hLB) hge2' hex2' hclB'

end Papers.arxiv_2511_20771
