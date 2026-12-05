module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, Peter F. Stadler,
   "Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs",
   arXiv:2502.11791, https://arxiv.org/abs/2502.11791. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11791.PhylogeneticTrees

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Tree-Free Characterization of Two-Colored Quasi-Best Match Graphs and Hereditary Closure

Completes the proof of Proposition 1.1 and derives the uncolored
characterizations, isomorphism transport, and hereditary closure of colored qBMGs, 2qBMGs, and
un2qBMGs from Sections 1–3 of Korchmaros and Stadler, *Forbidden configurations and dominating
bicliques in undirected 2-quasi best match graphs* (`arXiv:2502.11791`), in Lean with standard
axioms:

1. **Laminar cluster construction (`isColoredQBMG_iff_n1_n2_n3`)**:
   given a finite properly Boolean-colored digraph `(D, σ)` satisfying `(N1)`, `(N2)`, and `(N3)`,
   constructs a laminar family of vertex clusters whose Hasse diagram is a rooted phylogenetic tree
   realizing `(D, σ)` as a `qBMG`.
2. **Uncolored characterizations & transport**:
   `isTwoQBMG_iff`, `isTwoQBMG_iff_loopless_bipartite`, `isUnTwoQBMG_iff_exists_digraph`,
   `IsColoredQBMG.of_iso`, `IsTwoQBMG.of_iso`, `isTwoQBMG_congr`, `IsUnTwoQBMG.of_iso`,
   `isUnTwoQBMG_congr`.
3. **Hereditary closure & canonical witnesses**:
   `IsColoredQBMG.induce`, `IsTwoQBMG.induce`, `IsUnTwoQBMG.induce`, plus concrete witnesses
   `isTwoQBMG_bot`, `isTwoQBMG_symm_fin_two`, and `exists_fin_three_n1_n2_n3_not_isTwoQBMG`.

## Main declarations

- `isColoredQBMG_iff_n1_n2_n3`, `isTwoQBMG_iff`, `isTwoQBMG_iff_loopless_bipartite`,
  `isUnTwoQBMG_iff_exists_digraph`
- `IsColoredQBMG.of_iso`, `IsTwoQBMG.of_iso`, `IsUnTwoQBMG.of_iso`
- `IsColoredQBMG.induce`, `IsTwoQBMG.induce`, `IsUnTwoQBMG.induce`
- `isTwoQBMG_bot`, `isTwoQBMG_symm_fin_two`, `exists_fin_three_n1_n2_n3_not_isTwoQBMG`

## Source correspondence

- `\label{pro23112025}` (Section 1): `isColoredQBMG_iff_n1_n2_n3`, `isTwoQBMG_iff`,
  `isTwoQBMG_iff_loopless_bipartite`.
- Section 3: `IsTwoQBMG.induce`, `IsUnTwoQBMG.induce`.
-/

@[expose] public section

namespace Papers.arxiv_2502_11791

universe u v w

/-! ### 1. Laminar Tree Realization for `(N1)`–`(N3)` (Converse of Proposition 1.1) -/

section ConverseProposition

private noncomputable def outFin {V : Type u} [Fintype V] (D : Digraph V) (u : V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ D.Adj u v

@[simp]
private lemma mem_outFin_iff {V : Type u} [Fintype V] {D : Digraph V} {u v : V} :
    v ∈ outFin D u ↔ D.Adj u v := by
  classical simp [outFin]

private noncomputable def samePartCluster {V : Type u} [Fintype V] (D : Digraph V)
    (σ : V → Bool) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦
    σ x = σ u ∧ (((outFin D x).Nonempty ∧ outFin D x ⊆ outFin D u) ∨
      ∃ y ∈ outFin D u, D.Adj y x)

private noncomputable def vertexCluster {V : Type u} [Fintype V] (D : Digraph V) (σ : V → Bool)
    (u : V) : Finset V := by
  classical exact samePartCluster D σ u ∪ outFin D u

@[simp]
private lemma mem_samePartCluster_iff {V : Type u} [Fintype V] {D : Digraph V} {σ : V → Bool}
    {u x : V} :
    x ∈ samePartCluster D σ u ↔
      σ x = σ u ∧ (((outFin D x).Nonempty ∧ outFin D x ⊆ outFin D u) ∨
        ∃ y ∈ outFin D u, D.Adj y x) := by
  classical simp [samePartCluster]

private lemma self_mem_samePartCluster {V : Type u} [Fintype V] {D : Digraph V} {σ : V → Bool}
    {u : V} (hu : (outFin D u).Nonempty) : u ∈ samePartCluster D σ u :=
  mem_samePartCluster_iff.mpr ⟨rfl, .inl ⟨hu, Finset.Subset.rfl⟩⟩

private lemma self_mem_vertexCluster {V : Type u} [Fintype V] {D : Digraph V} {σ : V → Bool}
    {u : V} (hu : (outFin D u).Nonempty) : u ∈ vertexCluster D σ u := by
  classical exact Finset.mem_union_left _ (self_mem_samePartCluster hu)

private lemma mem_vertexCluster_iff_same_color {V : Type u} [Fintype V] {D : Digraph V}
    {σ : V → Bool} (hσ : IsProperTwoColoring D σ) {u x : V} (hx : σ x = σ u) :
    x ∈ vertexCluster D σ u ↔ x ∈ samePartCluster D σ u := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_union_left _ h⟩
  rcases Finset.mem_union.mp h with h1 | h2
  · exact h1
  · exact (hσ (mem_outFin_iff.mp h2) hx.symm).elim

private lemma mem_vertexCluster_iff_opp_color {V : Type u} [Fintype V] {D : Digraph V}
    {σ : V → Bool} (_ : IsProperTwoColoring D σ) {u y : V} (hy : σ y ≠ σ u) :
    y ∈ vertexCluster D σ u ↔ y ∈ outFin D u := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_union_right _ h⟩
  rcases Finset.mem_union.mp h with h1 | h2
  · exact (hy (mem_samePartCluster_iff.mp h1).1).elim
  · exact h2

private lemma outFin_subset_of_mem_samePartCluster {V : Type u} [Fintype V] {D : Digraph V}
    {σ : V → Bool} (hN2 : IsBiTransitive D) {u x : V} (hx : x ∈ samePartCluster D σ u) :
    outFin D x ⊆ outFin D u := by
  rcases (mem_samePartCluster_iff.mp hx).2 with ⟨_, hsub⟩ | ⟨y, hy, hyx⟩
  · exact hsub
  · intro z hz
    rw [mem_outFin_iff] at hy hz ⊢
    exact hN2.adj_of_path3 hy hyx hz

private lemma vertexCluster_subset_of_outFin_subset {V : Type u} [Fintype V] {D : Digraph V}
    {σ : V → Bool} {u v : V} (hcol : σ u = σ v) (hsub : outFin D u ⊆ outFin D v) :
    vertexCluster D σ u ⊆ vertexCluster D σ v := by
  classical
  intro z hz
  rcases Finset.mem_union.mp hz with h1 | h2
  · refine Finset.mem_union_left _ (mem_samePartCluster_iff.mpr
      ⟨(mem_samePartCluster_iff.mp h1).1.trans hcol, ?_⟩)
    rcases (mem_samePartCluster_iff.mp h1).2 with ⟨hne, hzu⟩ | ⟨y, hyu, hyz⟩
    · exact .inl ⟨hne, hzu.trans hsub⟩
    · exact .inr ⟨y, hsub hyu, hyz⟩
  · exact Finset.mem_union_right _ (hsub h2)

private lemma vertexCluster_subset_of_asym {V : Type u} [Fintype V] {D : Digraph V} {σ : V → Bool}
    (hσ : IsProperTwoColoring D σ) (hN1 : IsN1Free D) (hN2 : IsBiTransitive D)
    {u v : V} (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    vertexCluster D σ v ⊆ vertexCluster D σ u := by
  classical
  intro z hz
  rcases Finset.mem_union.mp hz with hzA | hzB
  · refine Finset.mem_union_right _ (mem_outFin_iff.mpr ?_)
    rcases (mem_samePartCluster_iff.mp hzA).2 with ⟨⟨w, hw⟩, hsub⟩ | ⟨w, hw, hwz⟩
    · by_cases hzv : z = v
      · subst hzv; exact huv
      · have hvw : D.Adj v w := mem_outFin_iff.mp (hsub hw)
        have hzw : D.Adj z w := mem_outFin_iff.mp hw
        have hwu_ne : w ≠ u := fun heq ↦ hvu (heq ▸ hvw)
        have hzu_ne : ¬ D.Adj z u :=
          fun hzu ↦ hvu (mem_outFin_iff.mp (hsub (mem_outFin_iff.mpr hzu)))
        have hcol_uv : σ u ≠ σ v := hσ huv
        have hcol_zv : σ z = σ v := (mem_samePartCluster_iff.mp hzA).1
        have hnodup : [u, v, w, z].Nodup := by
          have h1 : u ≠ v := hσ.isLoopless.ne_of_adj huv
          have h2 : u ≠ w := hwu_ne.symm
          have h3 : u ≠ z := fun h ↦ hcol_uv (h ▸ hcol_zv)
          have h4 : v ≠ w := hσ.isLoopless.ne_of_adj hvw
          have h5 : v ≠ z := Ne.symm hzv
          have h6 : w ≠ z := (hσ.isLoopless.ne_of_adj hzw).symm
          simp [h1, h2, h3, h4, h5, h6]
        by_contra hnuz
        exact hN1.not_hasN1Config ⟨hnodup, hnuz, hzu_ne, huv, hzw, hvw⟩
    · exact hN2.adj_of_path3 huv (mem_outFin_iff.mp hw) hwz
  · refine Finset.mem_union_left _ (mem_samePartCluster_iff.mpr
      ⟨?_, .inr ⟨v, mem_outFin_iff.mpr huv, mem_outFin_iff.mp hzB⟩⟩)
    have h1 := hσ huv; have h2 := hσ (mem_outFin_iff.mp hzB)
    cases c1 : σ u <;> cases c2 : σ v <;> cases c3 : σ z <;> simp_all

private lemma vertexCluster_disjoint_of_indep {V : Type u} [Fintype V] {D : Digraph V}
    {σ : V → Bool} (hσ : IsProperTwoColoring D σ) (hN1 : IsN1Free D)
    {u v : V} (hcol : σ u ≠ σ v) (huv : ¬ D.Adj u v) (hvu : ¬ D.Adj v u) :
    Disjoint (vertexCluster D σ u) (vertexCluster D σ v) := by
  classical
  have half : ∀ ⦃a b : V⦄, σ a ≠ σ b → ¬ D.Adj a b → ¬ D.Adj b a →
      ∀ z ∈ outFin D a, z ∈ samePartCluster D σ b → False := by
    intro a b hab h1 h2 z hza hzb
    have haz : D.Adj a z := mem_outFin_iff.mp hza
    have hzb_ne : z ≠ b := fun heq ↦ h1 (heq ▸ haz)
    have hab_ne : a ≠ b := fun heq ↦ hab (congrArg σ heq)
    rcases (mem_samePartCluster_iff.mp hzb).2 with ⟨⟨w, hw⟩, hsub⟩ | ⟨w, hw, hwz⟩
    · have hzw : D.Adj z w := mem_outFin_iff.mp hw
      have hbw : D.Adj b w := mem_outFin_iff.mp (hsub hw)
      have haw_ne : a ≠ w := fun heq ↦ h2 (heq ▸ hbw)
      have hnodup : [a, z, w, b].Nodup := by
        have h_az : a ≠ z := hσ.isLoopless.ne_of_adj haz
        have h_zw : z ≠ w := hσ.isLoopless.ne_of_adj hzw
        have h_wb : w ≠ b := (hσ.isLoopless.ne_of_adj hbw).symm
        simp [h_az, haw_ne, hab_ne, h_zw, hzb_ne, h_wb]
      exact hN1.not_hasN1Config ⟨hnodup, h1, h2, haz, hbw, hzw⟩
    · have hbw : D.Adj b w := mem_outFin_iff.mp hw
      have hwa_ne : w ≠ a := fun heq ↦ h2 (heq ▸ hbw)
      have hnodup : [b, w, z, a].Nodup := by
        have h_bw : b ≠ w := hσ.isLoopless.ne_of_adj hbw
        have h_bz : b ≠ z := hzb_ne.symm
        have h_wz : w ≠ z := hσ.isLoopless.ne_of_adj hwz
        have h_za : z ≠ a := (hσ.isLoopless.ne_of_adj haz).symm
        simp [h_bw, h_bz, hab_ne.symm, h_wz, hwa_ne, h_za]
      exact hN1.not_hasN1Config ⟨hnodup, h2, h1, hbw, haz, hwz⟩
  rw [Finset.disjoint_left]
  intro z hzu hzv
  rcases Finset.mem_union.mp hzu with hzuA | hzuB <;>
    rcases Finset.mem_union.mp hzv with hzvA | hzvB
  · exact hcol ((mem_samePartCluster_iff.mp hzuA).1.symm.trans (mem_samePartCluster_iff.mp hzvA).1)
  · exact half hcol.symm hvu huv z hzvB hzuA
  · exact half hcol huv hvu z hzuB hzvA
  · have h1 := hσ (mem_outFin_iff.mp hzuB)
    have h2 := hσ (mem_outFin_iff.mp hzvB)
    cases cu : σ u <;> cases cv : σ v <;> cases cz : σ z <;> simp_all

private lemma vertexCluster_laminar {V : Type u} [Fintype V] {D : Digraph V} {σ : V → Bool}
    (hσ : IsProperTwoColoring D σ) (hN1 : IsN1Free D) (hN2 : IsBiTransitive D)
    (hN3 : HasNestedOutNeighbors D) {u v : V}
    (hu : (outFin D u).Nonempty)
    (hinter : ∃ x, x ∈ vertexCluster D σ u ∧ x ∈ vertexCluster D σ v) :
    vertexCluster D σ u ⊆ vertexCluster D σ v ∨ vertexCluster D σ v ⊆ vertexCluster D σ u := by
  classical
  by_cases hcol : σ u = σ v
  · obtain ⟨z, hzu, hzv⟩ := hinter
    have hne_out : (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty := by
      by_cases hcz : σ z = σ u
      · have hzuA := (mem_vertexCluster_iff_same_color hσ hcz).mp hzu
        have hzvA := (mem_vertexCluster_iff_same_color hσ (hcz.trans hcol)).mp hzv
        by_cases hne_z : (outFin D z).Nonempty
        · obtain ⟨w, hw⟩ := hne_z
          exact ⟨w, mem_outFin_iff.mp (outFin_subset_of_mem_samePartCluster hN2 hzuA hw),
            mem_outFin_iff.mp (outFin_subset_of_mem_samePartCluster hN2 hzvA hw)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne_z
          rcases (mem_samePartCluster_iff.mp hzuA).2 with ⟨h1, _⟩ | ⟨t₁, ht₁, ht₁z⟩
          · simp [hne_z] at h1
          rcases (mem_samePartCluster_iff.mp hzvA).2 with ⟨h2, _⟩ | ⟨t₂, ht₂, ht₂z⟩
          · simp [hne_z] at h2
          by_cases ht : t₁ = t₂
          · subst ht
            exact ⟨t₁, mem_outFin_iff.mp ht₁, mem_outFin_iff.mp ht₂⟩
          · have huz_ne : u ≠ z := fun heq ↦ by
              subst heq; rw [hne_z] at hu; simp at hu
            have hnodup : [u, t₁, z, t₂].Nodup := by
              have h1 := hσ.isLoopless.ne_of_adj (mem_outFin_iff.mp ht₁)
              have h2 := hσ.isLoopless.ne_of_adj ht₁z
              have h3 := hσ.isLoopless.ne_of_adj ht₂z
              have hc2 := hσ (mem_outFin_iff.mp ht₂)
              have h_ut2 : u ≠ t₂ := fun h ↦ hc2 (h ▸ hcol.symm)
              simp [h1, huz_ne, h_ut2, h2, ht, h3.symm]
            by_cases h_ut2 : D.Adj u t₂
            · exact ⟨t₂, h_ut2, mem_outFin_iff.mp ht₂⟩
            · by_cases h_t2u : D.Adj t₂ u
              · obtain ⟨w, hw⟩ := hu
                exact ⟨w, mem_outFin_iff.mp hw,
                  hN2.adj_of_path3 (mem_outFin_iff.mp ht₂) h_t2u (mem_outFin_iff.mp hw)⟩
              · exact (hN1.not_hasN1Config
                  ⟨hnodup, h_ut2, h_t2u, mem_outFin_iff.mp ht₁, ht₂z, ht₁z⟩).elim
      · exact ⟨z, mem_outFin_iff.mp ((mem_vertexCluster_iff_opp_color hσ hcz).mp hzu),
          mem_outFin_iff.mp ((mem_vertexCluster_iff_opp_color hσ (hcol ▸ hcz)).mp hzv)⟩
    rcases hN3.subset_or_subset hne_out with hsub | hsub
    · exact .inl (vertexCluster_subset_of_outFin_subset hcol fun w hw ↦
        mem_outFin_iff.mpr (hsub (mem_outFin_iff.mp hw)))
    · exact .inr (vertexCluster_subset_of_outFin_subset hcol.symm fun w hw ↦
        mem_outFin_iff.mpr (hsub (mem_outFin_iff.mp hw)))
  · by_cases huv_adj : D.Adj u v
    · by_cases hvu_adj : D.Adj v u
      · have hBu : outFin D u ⊆ samePartCluster D σ v := fun y hy ↦
          mem_samePartCluster_iff.mpr ⟨by
            have h1 := hσ (mem_outFin_iff.mp hy); have h2 := hσ huv_adj
            cases c1 : σ u <;> cases c2 : σ v <;> cases c3 : σ y <;> simp_all,
            .inr ⟨u, mem_outFin_iff.mpr hvu_adj, mem_outFin_iff.mp hy⟩⟩
        have hBv : outFin D v ⊆ samePartCluster D σ u := fun x hx ↦
          mem_samePartCluster_iff.mpr ⟨by
            have h1 := hσ (mem_outFin_iff.mp hx); have h2 := hσ hvu_adj
            cases c1 : σ u <;> cases c2 : σ v <;> cases c3 : σ x <;> simp_all,
            .inr ⟨v, mem_outFin_iff.mpr huv_adj, mem_outFin_iff.mp hx⟩⟩
        by_cases hsubA : samePartCluster D σ u ⊆ outFin D v
        · exact .inl (Finset.union_subset (hsubA.trans fun _ h ↦ Finset.mem_union_right _ h)
            (hBu.trans fun _ h ↦ Finset.mem_union_left _ h))
        · by_cases hsubB : samePartCluster D σ v ⊆ outFin D u
          · exact .inr (Finset.union_subset (hsubB.trans fun _ h ↦ Finset.mem_union_right _ h)
              (hBv.trans fun _ h ↦ Finset.mem_union_left _ h))
          · exfalso
            obtain ⟨x', hx'A, hx'B⟩ := Finset.not_subset.mp hsubA
            obtain ⟨y', hy'A, hy'B⟩ := Finset.not_subset.mp hsubB
            have hx'_not2 : ¬ ∃ y₁ ∈ outFin D u, D.Adj y₁ x' := by
              rintro ⟨y₁, hy₁, hy₁x⟩
              exact hx'B (mem_outFin_iff.mpr
                (hN2.adj_of_path3 hvu_adj (mem_outFin_iff.mp hy₁) hy₁x))
            have hy'_not2 : ¬ ∃ x₁ ∈ outFin D v, D.Adj x₁ y' := by
              rintro ⟨x₁, hx₁, hx₁y⟩
              exact hy'B (mem_outFin_iff.mpr
                (hN2.adj_of_path3 huv_adj (mem_outFin_iff.mp hx₁) hx₁y))
            obtain ⟨⟨y₁, hy₁⟩, hsub_x'⟩ :=
              (mem_samePartCluster_iff.mp hx'A).2.resolve_right hx'_not2
            obtain ⟨⟨x₁, hx₁⟩, hsub_y'⟩ :=
              (mem_samePartCluster_iff.mp hy'A).2.resolve_right hy'_not2
            have hx'u : x' ≠ u := fun heq ↦ hx'B (mem_outFin_iff.mpr (heq ▸ hvu_adj))
            have hy'v : y' ≠ v := fun heq ↦ hy'B (mem_outFin_iff.mpr (heq ▸ huv_adj))
            have hcol_x' : σ x' = σ u := (mem_samePartCluster_iff.mp hx'A).1
            have hcol_y' : σ y' = σ v := (mem_samePartCluster_iff.mp hy'A).1
            by_cases hx'v : D.Adj x' v
            · by_cases hy'u : D.Adj y' u
              · have hx'y' : ¬ D.Adj x' y' := fun h ↦ hy'B (hsub_x' (mem_outFin_iff.mpr h))
                have hy'x' : ¬ D.Adj y' x' := fun h ↦ hx'B (hsub_y' (mem_outFin_iff.mpr h))
                have hnodup : [x', v, u, y'].Nodup := by
                  have h1 : x' ≠ v := fun h ↦ hcol (hcol_x'.symm.trans (congrArg σ h))
                  have h2 : x' ≠ y' :=
                    fun h ↦ hcol (hcol_x'.symm.trans (congrArg σ h |>.trans hcol_y'))
                  have h3 : v ≠ u := hσ.isLoopless.ne_of_adj hvu_adj
                  have h4 : u ≠ y' := fun h ↦ hcol (congrArg σ h |>.trans hcol_y')
                  simp [h1, hx'u, h2, h3, hy'v.symm, h4]
                exact hN1.not_hasN1Config ⟨hnodup, hx'y', hy'x', hx'v, hy'u, hvu_adj⟩
              · have hx₁u : x₁ ≠ u := fun heq ↦ hy'u (heq ▸ mem_outFin_iff.mp hx₁)
                have hx₁_adj : D.Adj v x₁ := mem_outFin_iff.mp (hsub_y' hx₁)
                have hnodup : [u, v, x₁, y'].Nodup := by
                  have h1 : u ≠ v := hσ.isLoopless.ne_of_adj huv_adj
                  have h2 : u ≠ y' := fun h ↦ hcol (congrArg σ h |>.trans hcol_y')
                  have h3 : v ≠ x₁ := hσ.isLoopless.ne_of_adj hx₁_adj
                  have h4 : x₁ ≠ y' := (hσ.isLoopless.ne_of_adj (mem_outFin_iff.mp hx₁)).symm
                  simp [h1, hx₁u.symm, h2, h3, hy'v.symm, h4]
                exact hN1.not_hasN1Config ⟨hnodup, fun h ↦ hy'B (mem_outFin_iff.mpr h), hy'u,
                  huv_adj, mem_outFin_iff.mp hx₁, hx₁_adj⟩
            · have hy₁v : y₁ ≠ v := fun heq ↦ hx'v (heq ▸ mem_outFin_iff.mp hy₁)
              have hy₁_adj : D.Adj u y₁ := mem_outFin_iff.mp (hsub_x' hy₁)
              have hnodup : [v, u, y₁, x'].Nodup := by
                have h1 : v ≠ u := hσ.isLoopless.ne_of_adj hvu_adj
                have h2 : v ≠ x' := fun h ↦ hcol (congrArg σ h |>.trans hcol_x').symm
                have h3 : u ≠ y₁ := hσ.isLoopless.ne_of_adj hy₁_adj
                have h4 : y₁ ≠ x' := (hσ.isLoopless.ne_of_adj (mem_outFin_iff.mp hy₁)).symm
                simp [h1, hy₁v.symm, h2, h3, hx'u.symm, h4]
              exact hN1.not_hasN1Config ⟨hnodup, fun h ↦ hx'B (mem_outFin_iff.mpr h), hx'v,
                hvu_adj, mem_outFin_iff.mp hy₁, hy₁_adj⟩
      · exact .inr (vertexCluster_subset_of_asym hσ hN1 hN2 huv_adj hvu_adj)
    · by_cases hvu_adj : D.Adj v u
      · exact .inl (vertexCluster_subset_of_asym hσ hN1 hN2 hvu_adj huv_adj)
      · obtain ⟨z, hzu, hzv⟩ := hinter
        exact (Finset.disjoint_left.mp (vertexCluster_disjoint_of_indep hσ hN1 hcol huv_adj hvu_adj)
          hzu hzv).elim

private noncomputable def laminarFamily {V : Type u} [Fintype V] (D : Digraph V) (σ : V → Bool) :
    Finset (Finset V) := by
  classical
  exact {Finset.univ} ∪
    ((Finset.univ.filter fun u : V ↦ (outFin D u).Nonempty).image (vertexCluster D σ)) ∪
    (Finset.univ.image fun v : V ↦ ({v} : Finset V))

private lemma laminarFamily_nonempty {V : Type u} [Fintype V] [Nonempty V] {D : Digraph V}
    {σ : V → Bool} {C : Finset V} (hC : C ∈ laminarFamily D σ) : C.Nonempty := by
  classical
  simp only [laminarFamily, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hC
  rcases hC with (rfl | ⟨u, hu, rfl⟩) | ⟨v, rfl⟩
  · exact Finset.univ_nonempty
  · exact ⟨u, self_mem_vertexCluster hu⟩
  · exact ⟨v, Finset.mem_singleton_self v⟩

private lemma laminarFamily_laminar {V : Type u} [Fintype V] {D : Digraph V} {σ : V → Bool}
    (hσ : IsProperTwoColoring D σ) (hN1 : IsN1Free D) (hN2 : IsBiTransitive D)
    (hN3 : HasNestedOutNeighbors D) {C₁ C₂ : Finset V}
    (h1 : C₁ ∈ laminarFamily D σ) (h2 : C₂ ∈ laminarFamily D σ)
    (hinter : ∃ x, x ∈ C₁ ∧ x ∈ C₂) : C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ := by
  classical
  simp only [laminarFamily, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with (rfl | ⟨u, hu, rfl⟩) | ⟨a, rfl⟩ <;>
    rcases h2 with (rfl | ⟨v, _, rfl⟩) | ⟨b, rfl⟩
  · exact .inl Finset.Subset.rfl
  · exact .inr (Finset.subset_univ _)
  · exact .inr (Finset.subset_univ _)
  · exact .inl (Finset.subset_univ _)
  · exact vertexCluster_laminar hσ hN1 hN2 hN3 hu hinter
  · obtain ⟨z, hz1, hz2⟩ := hinter
    have hzb : z = b := Finset.mem_singleton.mp hz2
    exact .inr (Finset.singleton_subset_iff.mpr (hzb ▸ hz1))
  · exact .inl (Finset.subset_univ _)
  · obtain ⟨z, hz1, hz2⟩ := hinter
    have hza : z = a := Finset.mem_singleton.mp hz1
    exact .inl (Finset.singleton_subset_iff.mpr (hza ▸ hz2))
  · obtain ⟨z, hz1, hz2⟩ := hinter
    rw [Finset.mem_singleton] at hz1 hz2
    subst hz1; subst hz2
    exact .inl Finset.Subset.rfl

private lemma covBy_unique_of_laminar {V : Type u} {ℱ : Finset (Finset V)}
    (hne : ∀ C ∈ ℱ, C.Nonempty)
    (hlam : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, (∃ x, x ∈ C₁ ∧ x ∈ C₂) → C₁ ⊆ C₂ ∨ C₂ ⊆ C₁)
    {A B₁ B₂ : {C : Finset V // C ∈ ℱ}} (h1 : A ⋖ B₁) (h2 : A ⋖ B₂) : B₁ = B₂ := by
  classical
  obtain ⟨x, hx⟩ := hne A.1 A.2
  have hx1 : x ∈ B₁.1 := h1.lt.le hx
  have hx2 : x ∈ B₂.1 := h2.lt.le hx
  rcases hlam B₁.1 B₁.2 B₂.1 B₂.2 ⟨x, hx1, hx2⟩ with hsub | hsub
  · have hle : B₁ ≤ B₂ := hsub
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact (h2.2 h1.lt hlt).elim
  · have hle : B₂ ≤ B₁ := hsub
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact (h1.2 h2.lt hlt).elim

private lemma exists_covBy_of_lt_laminar {V : Type u} {ℱ : Finset (Finset V)}
    {A B : {C : Finset V // C ∈ ℱ}} (hAB : A < B) :
    ∃ P : {C : Finset V // C ∈ ℱ}, A ⋖ P ∧ P ≤ B := by
  classical
  let S : Finset {C : Finset V // C ∈ ℱ} := Finset.univ.filter fun C ↦ A < C ∧ C ≤ B
  have hB : B ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB, le_rfl⟩
  obtain ⟨P, hPS, hmin⟩ := S.exists_min_image (fun C ↦ C.1.card) ⟨B, hB⟩
  obtain ⟨-, hAP, hPB⟩ := Finset.mem_filter.mp hPS
  refine ⟨P, ⟨hAP, fun C hAC hCP ↦ ?_⟩, hPB⟩
  have hCS : C ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAC, hCP.le.trans hPB⟩
  have hcard_le := hmin C hCS
  have hcard_lt : C.1.card < P.1.card := Finset.card_lt_card hCP
  omega

private theorem isTree_hasse_laminar {V : Type u} [Fintype V] (ℱ : Finset (Finset V))
    (huniv : Finset.univ ∈ ℱ) (hne : ∀ C ∈ ℱ, C.Nonempty)
    (hlam : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, (∃ x, x ∈ C₁ ∧ x ∈ C₂) → C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) :
    (SimpleGraph.hasse {C : Finset V // C ∈ ℱ}).IsTree := by
  classical
  let W := {C : Finset V // C ∈ ℱ}
  let T := SimpleGraph.hasse W
  let ρ : W := ⟨Finset.univ, huniv⟩
  have hacyc : T.IsAcyclic := by
    let f : W → ℕ := fun A ↦ Fintype.card V - A.1.card
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq f fun A B₁ B₂ h1 h2 hf1 hf2 ↦ ?_
    have hcov : ∀ {X Y : W}, T.Adj X Y → f Y ≤ f X → X ⋖ Y := by
      intro X Y hXY hf
      rcases SimpleGraph.hasse_adj.mp hXY with hlt | hgt
      · exact hlt
      · have hcard : Y.1.card < X.1.card := Finset.card_lt_card hgt.lt
        have hX_le : X.1.card ≤ Fintype.card V := Finset.card_le_univ X.1
        dsimp only [f] at hf
        omega
    exact covBy_unique_of_laminar hne hlam (hcov h1 hf1) (hcov h2 hf2)
  have hreach_root : ∀ n : ℕ, ∀ A : W, Fintype.card V - A.1.card = n → T.Reachable A ρ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hn
      by_cases hA : A = ρ
      · subst hA; exact SimpleGraph.Reachable.refl ρ
      · have hlt : A < ρ := lt_of_le_of_ne (Finset.subset_univ A.1) fun heq ↦ hA heq
        obtain ⟨P, hAP, _⟩ := exists_covBy_of_lt_laminar hlt
        have hadj : T.Adj A P := SimpleGraph.hasse_adj.mpr (.inl hAP)
        have hP_lt : Fintype.card V - P.1.card < n := by
          have hcard : A.1.card < P.1.card := Finset.card_lt_card hAP.lt
          have hP_le : P.1.card ≤ Fintype.card V := Finset.card_le_univ P.1
          omega
        exact (SimpleGraph.Adj.reachable hadj).trans (ih _ hP_lt P rfl)
  have : Nonempty W := ⟨ρ⟩
  have hconn : T.Connected := ⟨fun A B ↦ (hreach_root _ A rfl).trans (hreach_root _ B rfl).symm⟩
  exact ⟨hconn, hacyc⟩

private lemma treeLe_hasse_laminar_iff {V : Type u} [Fintype V] {ℱ : Finset (Finset V)}
    (huniv : Finset.univ ∈ ℱ) (hne : ∀ C ∈ ℱ, C.Nonempty)
    (hlam : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, (∃ x, x ∈ C₁ ∧ x ∈ C₂) → C₁ ⊆ C₂ ∨ C₂ ⊆ C₁)
    {hT : (SimpleGraph.hasse {C : Finset V // C ∈ ℱ}).IsTree}
    (A B : {C : Finset V // C ∈ ℱ}) :
    treeLe hT ⟨Finset.univ, huniv⟩ A B ↔ A ≤ B := by
  classical
  let W := {C : Finset V // C ∈ ℱ}
  let T := SimpleGraph.hasse W
  let ρ : W := ⟨Finset.univ, huniv⟩
  have hchain_path : ∀ n : ℕ, ∀ X : W, Fintype.card V - X.1.card = n →
      ∃ p : T.Walk X ρ, p.IsPath ∧ ∀ Z : W, Z ∈ p.support ↔ X ≤ Z := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X hn
      by_cases hX : X = ρ
      · subst hX
        refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, fun Z ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
        exact ⟨fun h ↦ h ▸ le_rfl, fun h ↦ le_antisymm (Finset.subset_univ Z.1) h⟩
      · have hlt : X < ρ := lt_of_le_of_ne (Finset.subset_univ X.1) fun heq ↦ hX heq
        obtain ⟨P, hXP, _⟩ := exists_covBy_of_lt_laminar hlt
        have hadj : T.Adj X P := SimpleGraph.hasse_adj.mpr (.inl hXP)
        have hP_lt : Fintype.card V - P.1.card < n := by
          have hcard : X.1.card < P.1.card := Finset.card_lt_card hXP.lt
          have hP_le : P.1.card ≤ Fintype.card V := Finset.card_le_univ P.1
          omega
        obtain ⟨q, hq, hq_supp⟩ := ih _ hP_lt P rfl
        have hX_not : X ∉ q.support := fun hmem ↦
          not_le_of_gt hXP.lt ((hq_supp X).mp hmem)
        refine ⟨.cons hadj q, hq.cons hX_not, fun Z ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, hq_supp Z]
        constructor
        · rintro (rfl | hPZ)
          · exact le_rfl
          · exact hXP.lt.le.trans hPZ
        · intro hXZ
          rcases eq_or_lt_of_le hXZ with rfl | hXZ_lt
          · exact .inl rfl
          · right
            obtain ⟨x, hx⟩ := hne X.1 X.2
            rcases hlam P.1 P.2 Z.1 Z.2
                ⟨x, hXP.lt.le hx, hXZ_lt.le hx⟩ with hPZ | hZP
            · exact hPZ
            · by_contra hnot
              have hlt' : Z < P := lt_of_le_of_ne hZP fun heq ↦ hnot (heq ▸ le_rfl)
              exact hXP.2 hXZ_lt hlt'
  obtain ⟨p, hp, hp_supp⟩ := hchain_path _ A rfl
  have hp_rev : p.reverse = hT.uniquePath ρ A := hT.uniquePath_eq_of_isPath hp.reverse
  rw [treeLe_iff, SimpleGraph.IsTree.isAncestor_def, ← hp_rev, SimpleGraph.Walk.support_reverse,
    List.mem_reverse, hp_supp B]

/-- Tree-free characterization of finite two-colored `2qBMG`s via `(N1)`, `(N2)`, and `(N3)`. -/
theorem isColoredQBMG_iff_n1_n2_n3 {V : Type u} [Finite V] [Nonempty V]
    {D : Digraph V} {σ : V → Bool} (hσ : IsProperTwoColoring D σ) :
    IsColoredQBMG D σ ↔ IsN1Free D ∧ IsBiTransitive D ∧ HasNestedOutNeighbors D := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨n1_n2_n3_of_isColoredQBMG, fun ⟨hN1, hN2, hN3⟩ ↦ ?_⟩
  let ℱ := laminarFamily D σ
  have huniv : Finset.univ ∈ ℱ := by simp [ℱ, laminarFamily]
  have hne : ∀ C ∈ ℱ, C.Nonempty := fun _ hC ↦ laminarFamily_nonempty hC
  have hlam : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, (∃ x, x ∈ C₁ ∧ x ∈ C₂) → C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ :=
    fun _ h1 _ h2 hinter ↦ laminarFamily_laminar hσ hN1 hN2 hN3 h1 h2 hinter
  let W := {C : Finset V // C ∈ ℱ}
  let T : SimpleGraph W := SimpleGraph.hasse W
  let hT : T.IsTree := isTree_hasse_laminar ℱ huniv hne hlam
  let ρ : W := ⟨Finset.univ, huniv⟩
  have hle_iff : ∀ A B : W, treeLe hT ρ A B ↔ A ≤ B :=
    treeLe_hasse_laminar_iff huniv hne hlam
  have hleaf_iff : ∀ A : W, hT.IsLeaf ρ A ↔ A.1.card = 1 := by
    intro A
    constructor
    · intro hleaf
      by_contra hne1
      have hpos : 0 < A.1.card := Finset.card_pos.mpr (hne A.1 A.2)
      have hge2 : 2 ≤ A.1.card := by omega
      obtain ⟨x, hxA⟩ := hne A.1 A.2
      let sx : W := ⟨{x}, by simp [ℱ, laminarFamily]⟩
      have hsx_lt : sx < A := by
        refine lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hxA) fun heq ↦ ?_
        have := congrArg Finset.card (congrArg Subtype.val heq)
        simp only [sx, Finset.card_singleton] at this
        omega
      obtain ⟨c, ⟨hcA, _⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp
        ⟨(hle_iff sx A).mpr hsx_lt.le, fun heq ↦ hsx_lt.ne heq⟩
      exact (hT.isLeaf_iff.mp hleaf) c hcA
    · intro hcard1
      rw [hT.isLeaf_iff]
      intro c hc
      have hc_le : c ≤ A := (hle_iff c A).mp hc.isAncestor
      have hc_ne : c ≠ A := hc.ne.symm
      have hc_lt : c.1.card < A.1.card :=
        Finset.card_lt_card (lt_of_le_of_ne hc_le (Subtype.coe_ne_coe.mpr hc_ne))
      have hc_pos : 0 < c.1.card := Finset.card_pos.mpr (hne c.1 c.2)
      omega
  have hP : IsRootedPhylogeneticTree hT ρ := by
    intro A
    rcases (hT.isLeaf_or_isInternal ρ A) with hleaf | hintern
    · exact .inl hleaf
    · right
      have hnot1 : A.1.card ≠ 1 := fun h1 ↦ (hT.not_isLeaf_iff_isInternal.mpr hintern)
        ((hleaf_iff A).mpr h1)
      have hpos : 0 < A.1.card := Finset.card_pos.mpr (hne A.1 A.2)
      have hge2 : 2 ≤ A.1.card := by omega
      obtain ⟨x, hxA⟩ := hne A.1 A.2
      let sx : W := ⟨{x}, by simp [ℱ, laminarFamily]⟩
      have hsx_lt : sx < A := lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hxA) fun heq ↦ by
        have := congrArg Finset.card (congrArg Subtype.val heq)
        simp only [sx, Finset.card_singleton] at this; omega
      obtain ⟨c₁, ⟨hc₁, _⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp
        ⟨(hle_iff sx A).mpr hsx_lt.le, fun heq ↦ hsx_lt.ne heq⟩
      have hc₁_lt : c₁ < A :=
        lt_of_le_of_ne ((hle_iff c₁ A).mp hc₁.isAncestor) hc₁.ne.symm
      obtain ⟨y, hyA, hyc₁⟩ := Finset.exists_of_ssubset hc₁_lt
      let sy : W := ⟨{y}, by simp [ℱ, laminarFamily]⟩
      have hsy_lt : sy < A := lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hyA) fun heq ↦ by
        have := congrArg Finset.card (congrArg Subtype.val heq)
        simp only [sy, Finset.card_singleton] at this; omega
      obtain ⟨c₂, ⟨hc₂, hyc₂⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp
        ⟨(hle_iff sy A).mpr hsy_lt.le, fun heq ↦ hsy_lt.ne heq⟩
      have hc_ne : c₁ ≠ c₂ := by
        intro heq; subst heq
        exact hyc₁ (((hle_iff sy c₁).mp hyc₂) (Finset.mem_singleton_self y))
      have hpair : ({c₁, c₂} : Set W) ⊆ hT.children ρ A := by
        rintro z (rfl | rfl)
        · exact hc₁
        · exact hc₂
      have hnc : ({c₁, c₂} : Set W).ncard = 2 := Set.ncard_pair hc_ne
      exact hnc ▸ Set.ncard_le_ncard hpair (Set.toFinite _)
  let leaf : V ↪ W :=
    ⟨fun v ↦ ⟨{v}, by simp [ℱ, laminarFamily]⟩,
      fun v₁ v₂ h ↦ Finset.singleton_injective (congrArg Subtype.val h)⟩
  have hrange : Set.range leaf = {w : W | hT.IsLeaf ρ w} := by
    ext A
    simp only [Set.mem_range, Set.mem_ofPred_eq, hleaf_iff A]
    constructor
    · rintro ⟨v, rfl⟩; exact Finset.card_singleton v
    · intro hcard1
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      exact ⟨v, Subtype.ext hv.symm⟩
  let clustersAt (x : V) : Finset W :=
    Finset.univ.filter fun C : W ↦
      x ∈ C.1 ∧ ∃ w : V, (outFin D w).Nonempty ∧ C.1 = vertexCluster D σ w
  have hcl_nonempty : ∀ {x : V}, (outFin D x).Nonempty → (clustersAt x).Nonempty := by
    intro x hx
    refine ⟨⟨vertexCluster D σ x, by
      simp only [ℱ, laminarFamily, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact .inl (.inr ⟨x, hx, rfl⟩)⟩, ?_⟩
    simp only [clustersAt, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨self_mem_vertexCluster hx, x, hx, rfl⟩
  let minCluster (x : V) : W :=
    if hx : (outFin D x).Nonempty then
      (clustersAt x).exists_min_image (fun C ↦ C.1.card) (hcl_nonempty hx) |>.choose
    else leaf x
  have hmin_spec : ∀ {x : V} (hx : (outFin D x).Nonempty),
      minCluster x ∈ clustersAt x ∧ ∀ C ∈ clustersAt x, (minCluster x).1.card ≤ C.1.card := by
    intro x hx
    simp only [minCluster, hx, ↓reduceDIte]
    exact (clustersAt x).exists_min_image (fun C ↦ C.1.card) (hcl_nonempty hx) |>.choose_spec
  have hmin_opp : ∀ {x : V} (hx : (outFin D x).Nonempty) {y : V},
      σ y ≠ σ x → (y ∈ (minCluster x).1 ↔ D.Adj x y) := by
    intro x hx y hy_col
    obtain ⟨hx_mem, w, hw, hMw⟩ := (Finset.mem_filter.mp (hmin_spec hx).1).2
    have hcx_mem : (⟨vertexCluster D σ x, by
        simp only [ℱ, laminarFamily, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact .inl (.inr ⟨x, hx, rfl⟩)⟩ : W) ∈ clustersAt x := by
      simp only [clustersAt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨self_mem_vertexCluster hx, x, hx, rfl⟩
    have hcard_le := (hmin_spec hx).2 _ hcx_mem
    have hsub_cx : (minCluster x).1 ⊆ vertexCluster D σ x := by
      rcases hlam (minCluster x).1 (minCluster x).2 (vertexCluster D σ x) (by
          simp only [ℱ, laminarFamily, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact .inl (.inr ⟨x, hx, rfl⟩))
          ⟨x, hx_mem, self_mem_vertexCluster hx⟩ with h1 | h2
      · exact h1
      · exact Finset.eq_of_subset_of_card_le h2 hcard_le ▸ Finset.Subset.rfl
    have hMw' : (minCluster x).1 = vertexCluster D σ w := hMw
    rw [hMw'] at hx_mem hsub_cx ⊢
    by_cases hcol_wx : σ w = σ x
    · have hxwA := (mem_vertexCluster_iff_same_color hσ hcol_wx.symm).mp hx_mem
      have hsub_xw := outFin_subset_of_mem_samePartCluster hN2 hxwA
      have hsub_vc := vertexCluster_subset_of_outFin_subset hcol_wx.symm hsub_xw
      have heq_vc : vertexCluster D σ w = vertexCluster D σ x :=
        Finset.Subset.antisymm hsub_cx hsub_vc
      rw [heq_vc, mem_vertexCluster_iff_opp_color hσ hy_col, mem_outFin_iff]
    · have hwx : D.Adj w x :=
        mem_outFin_iff.mp ((mem_vertexCluster_iff_opp_color hσ (Ne.symm hcol_wx)).mp hx_mem)
      have _ : D.Adj x w :=
        mem_outFin_iff.mp ((mem_vertexCluster_iff_opp_color hσ hcol_wx).mp
          (hsub_cx (self_mem_vertexCluster hw)))
      constructor
      · intro hyw
        exact mem_outFin_iff.mp ((mem_vertexCluster_iff_opp_color hσ hy_col).mp (hsub_cx hyw))
      · intro hxy
        have hcol_wy : σ w = σ y := by
          cases c1 : σ w <;> cases c2 : σ x <;> cases c3 : σ y <;> simp_all
        exact Finset.mem_union_left _ (mem_samePartCluster_iff.mpr
          ⟨hcol_wy.symm, .inr ⟨x, mem_outFin_iff.mpr hwx, hxy⟩⟩)
  let uT : V → Bool → W := fun x s ↦ if s = σ x then leaf x else minCluster x
  have huT : IsTruncationMap hT ρ leaf σ uT := by
    refine ⟨fun x s ↦ ?_, fun x ↦ by simp [uT]⟩
    dsimp only [uT]
    split_ifs with hs
    · exact treeLe_refl hT ρ (leaf x)
    · by_cases hx : (outFin D x).Nonempty
      · refine (hle_iff _ _).mpr ?_
        exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (hmin_spec hx).1).2.1
      · simp only [minCluster, hx, ↓reduceDIte]
        exact treeLe_refl hT ρ (leaf x)
  refine ⟨W, inferInstance, T, hT, ρ, leaf, uT, hP, hrange, huT, ?_⟩
  ext x y
  simp only [qBMG_adj, isQuasiBestMatch_iff]
  have hLca_le_iff : ∀ C : W, ∀ a b : V,
      treeLe hT ρ (treeLcaPair hT ρ (leaf a) (leaf b)) C ↔ a ∈ C.1 ∧ b ∈ C.1 := by
    intro C a b
    rw [treeLe_treeLcaPair_iff, hle_iff, hle_iff]
    change ({a} : Finset V) ⊆ C.1 ∧ ({b} : Finset V) ⊆ C.1 ↔ a ∈ C.1 ∧ b ∈ C.1
    simp only [Finset.singleton_subset_iff]
  constructor
  · intro hxy
    have hy_col : σ y ≠ σ x := hσ hxy |>.symm
    have hx_ne : (outFin D x).Nonempty := ⟨y, mem_outFin_iff.mpr hxy⟩
    have hy_M : y ∈ (minCluster x).1 := (hmin_opp hx_ne hy_col).mpr hxy
    have hLca_eq : treeLcaPair hT ρ (leaf x) (leaf y) = minCluster x := by
      refine @treeLe_antisymm W T hT ρ _ _ ?_ ?_
      · rw [hLca_le_iff]
        exact ⟨(Finset.mem_filter.mp (hmin_spec hx_ne).1).2.1, hy_M⟩
      · have hm_lt : ∀ C : W, ∀ y' : V, x ∈ C.1 → y' ∈ C.1 → σ y' ≠ σ x → minCluster x ≤ C := by
          intro C y' hxC hy'C hy'x
          have hinter : ∃ z, z ∈ (minCluster x).1 ∧ z ∈ C.1 :=
            ⟨x, (Finset.mem_filter.mp (hmin_spec hx_ne).1).2.1, hxC⟩
          rcases hlam (minCluster x).1 (minCluster x).2 C.1 C.2 hinter with hsub | hsub
          · exact hsub
          · have hC_mem : C.1 ∈ ℱ := C.2
            simp only [ℱ, laminarFamily, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and] at hC_mem
            rcases hC_mem with (hC_univ | ⟨w, hw, hCw⟩) | ⟨v, hv⟩
            · exact show (minCluster x).1 ⊆ C.1 from hC_univ.symm ▸ Finset.subset_univ _
            · have hC_cl : C ∈ clustersAt x := by
                simp only [clustersAt, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hxC, w, hw, hCw.symm⟩
              have hcard_le := (hmin_spec hx_ne).2 C hC_cl
              exact show (minCluster x).1 ⊆ C.1 from
                (Finset.eq_of_subset_of_card_le hsub hcard_le).symm ▸ Finset.Subset.rfl
            · have hxv : x = v := Finset.mem_singleton.mp (hv ▸ hxC)
              have hyv : y' = v := Finset.mem_singleton.mp (hv ▸ hy'C)
              exact (hy'x (by rw [hyv, hxv])).elim
        refine (hle_iff _ _).mpr ?_
        have hxy_lca := (hLca_le_iff _ x y).mp (treeLe_refl hT ρ _)
        exact hm_lt _ y hxy_lca.1 hxy_lca.2 hy_col
    refine ⟨⟨hy_col.symm, fun y' hy' ↦ ?_⟩, ?_⟩
    · rw [hLca_eq]
      have hm_lt : ∀ C : W, x ∈ C.1 → y' ∈ C.1 → minCluster x ≤ C := by
        intro C hxC hy'C
        have hinter : ∃ z, z ∈ (minCluster x).1 ∧ z ∈ C.1 :=
          ⟨x, (Finset.mem_filter.mp (hmin_spec hx_ne).1).2.1, hxC⟩
        rcases hlam (minCluster x).1 (minCluster x).2 C.1 C.2 hinter with hsub | hsub
        · exact hsub
        · have hC_mem : C.1 ∈ ℱ := C.2
          simp only [ℱ, laminarFamily, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and] at hC_mem
          rcases hC_mem with (hC_univ | ⟨w, hw, hCw⟩) | ⟨v, hv⟩
          · exact show (minCluster x).1 ⊆ C.1 from hC_univ.symm ▸ Finset.subset_univ _
          · have hC_cl : C ∈ clustersAt x := by
              simp only [clustersAt, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hxC, w, hw, hCw.symm⟩
            have hcard_le := (hmin_spec hx_ne).2 C hC_cl
            exact show (minCluster x).1 ⊆ C.1 from
              (Finset.eq_of_subset_of_card_le hsub hcard_le).symm ▸ Finset.Subset.rfl
          · have hxv : x = v := Finset.mem_singleton.mp (hv ▸ hxC)
            have hyv : y' = v := Finset.mem_singleton.mp (hv ▸ hy'C)
            exact (hy_col (by rw [← hy', hyv, hxv])).elim
      refine (hle_iff _ _).mpr (hm_lt _ ?_ ?_)
      · exact (hLca_le_iff _ x y').mp (treeLe_refl hT ρ _) |>.1
      · exact (hLca_le_iff _ x y').mp (treeLe_refl hT ρ _) |>.2
    · rw [hLca_eq]
      dsimp only [uT]
      simp only [hy_col, ↓reduceIte]
      exact treeLe_refl hT ρ (minCluster x)
  · rintro ⟨⟨hxy_col, _⟩, htrunc⟩
    dsimp only [uT] at htrunc
    simp only [hxy_col.symm, ↓reduceIte] at htrunc
    by_cases hx_ne : (outFin D x).Nonempty
    · have hy_mem : y ∈ (minCluster x).1 :=
        (hLca_le_iff (minCluster x) x y).mp htrunc |>.2
      exact (hmin_opp hx_ne hxy_col.symm).mp hy_mem
    · simp only [minCluster, hx_ne, ↓reduceDIte] at htrunc
      have hy_mem : y ∈ (leaf x).1 := (hLca_le_iff (leaf x) x y).mp htrunc |>.2
      have heq : y = x := Finset.mem_singleton.mp hy_mem
      exact (hxy_col (congrArg σ heq.symm)).elim

end ConverseProposition

/-! ### 2. Uncolored 2qBMG Characterization, Isomorphism Transport, and Hereditary Closure -/

section CharacterizationsAndHereditary

/-- On a finite nonempty vertex type, `D` is a `2qBMG` iff it admits a proper Boolean coloring and
satisfies `(N1)`, `(N2)`, and `(N3)`. -/
theorem isTwoQBMG_iff {V : Type u} [Finite V] [Nonempty V] {D : Digraph V} :
    IsTwoQBMG D ↔
      (∃ σ : V → Bool, IsProperTwoColoring D σ) ∧
        IsN1Free D ∧ IsBiTransitive D ∧ HasNestedOutNeighbors D := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨⟨σ, hσ.isProperTwoColoring⟩, n1_n2_n3_of_isColoredQBMG hσ⟩
  · rintro ⟨⟨σ, hσ⟩, hN1, hN2, hN3⟩
    exact ⟨σ, (isColoredQBMG_iff_n1_n2_n3 hσ).mpr ⟨hN1, hN2, hN3⟩⟩

/-- On a finite nonempty vertex type, `D` is a `2qBMG` iff it is loopless, bipartite, and
satisfies `(N1)`, `(N2)`, and `(N3)`. -/
theorem isTwoQBMG_iff_loopless_bipartite {V : Type u} [Finite V] [Nonempty V] {D : Digraph V} :
    IsTwoQBMG D ↔
      D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartite ∧
        IsN1Free D ∧ IsBiTransitive D ∧ HasNestedOutNeighbors D := by
  rw [isTwoQBMG_iff, exists_isProperTwoColoring_iff, and_assoc]

/-- On a finite nonempty vertex type, `G` is an `un2qBMG` iff `G` is bipartite and arises as the
underlying simple graph of a loopless digraph satisfying `(N1)`, `(N2)`, and `(N3)`. -/
theorem isUnTwoQBMG_iff_exists_digraph {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} :
    IsUnTwoQBMG G ↔
      G.IsBipartite ∧
        ∃ D : Digraph V, D.IsLoopless ∧ D.toSimpleGraphInclusive = G ∧
          IsN1Free D ∧ IsBiTransitive D ∧ HasNestedOutNeighbors D := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨hloop, hbip, hN1, hN2, hN3⟩ := isTwoQBMG_iff_loopless_bipartite.mp hD
    exact ⟨hbip, D, hloop, rfl, hN1, hN2, hN3⟩
  · rintro ⟨hbip, D, hloop, rfl, hN1, hN2, hN3⟩
    exact ⟨D, isTwoQBMG_iff_loopless_bipartite.mpr ⟨hloop, hbip, hN1, hN2, hN3⟩, rfl⟩

/-- Transporting a colored `qBMG` along a digraph isomorphism (across arbitrary universes). -/
theorem IsColoredQBMG.of_iso {V : Type u} {W : Type w} {S : Type v}
    {D : Digraph V} {E : Digraph W} {σ : V → S}
    (hD : IsColoredQBMG D σ) (φ : D.Iso E) : IsColoredQBMG E (σ ∘ φ.symm) := by
  classical
  rcases hD with ⟨U, _, T, hT, ρ, leaf, uT, hP, hrange, huT, rfl⟩
  let n : ℕ := Fintype.card U
  let eU : U ≃ ULift.{w, 0} (Fin n) := (Fintype.equivFin U).trans Equiv.ulift.symm
  let U' := ULift.{w, 0} (Fin n)
  let T' : SimpleGraph U' :=
    { Adj := fun a b ↦ T.Adj (eU.symm a) (eU.symm b)
      symm := ⟨fun _ _ h ↦ T.adj_symm h⟩
      loopless := ⟨fun a h ↦ T.loopless.irrefl (eU.symm a) h⟩ }
  let eIso : T ≃g T' :=
    { toEquiv := eU
      map_rel_iff' := by intro a b; simp [T'] }
  let hT' : T'.IsTree := eIso.isTree_iff.mp hT
  let ρ' : U' := eU ρ
  have hle_iff : ∀ a b : U, treeLe hT' ρ' (eU a) (eU b) ↔ treeLe hT ρ a b := by
    intro a b
    have hpath : (hT.uniquePath ρ a).map eIso.toHom = hT'.uniquePath ρ' (eU a) :=
      hT'.uniquePath_eq_of_isPath ((hT.uniquePath_isPath ρ a).map eIso.injective)
    rw [treeLe_iff, treeLe_iff, SimpleGraph.IsTree.isAncestor_def,
      SimpleGraph.IsTree.isAncestor_def, ← hpath, SimpleGraph.Walk.support_map]
    simp only [List.mem_map]
    refine ⟨fun ⟨x, hx, heqx⟩ ↦ ?_, fun h ↦ ⟨b, h, rfl⟩⟩
    exact (eU.injective heqx) ▸ hx
  have hchild_iff : ∀ a b : U, hT'.IsChild ρ' (eU a) (eU b) ↔ hT.IsChild ρ a b := by
    intro a b
    rw [hT'.isChild_def, hT.isChild_def]
    refine and_congr eIso.map_adj_iff ?_
    exact hle_iff b a
  have hleaf_iff : ∀ a : U, hT'.IsLeaf ρ' (eU a) ↔ hT.IsLeaf ρ a := by
    intro a
    rw [hT'.isLeaf_iff, hT.isLeaf_iff]
    refine ⟨fun h b hb ↦ h (eU b) ((hchild_iff a b).mpr hb), fun h x hx ↦ ?_⟩
    obtain ⟨b, rfl⟩ := eU.surjective x
    exact h b ((hchild_iff a b).mp hx)
  have hP' : IsRootedPhylogeneticTree hT' ρ' := by
    intro x
    obtain ⟨a, rfl⟩ := eU.surjective x
    rcases hP a with hl | hc
    · exact .inl ((hleaf_iff a).mpr hl)
    · right
      have himg : eU '' hT.children ρ a = hT'.children ρ' (eU a) := by
        ext y
        obtain ⟨b, rfl⟩ := eU.surjective y
        simp only [Set.mem_image, SimpleGraph.IsTree.mem_children_iff, hchild_iff]
        exact ⟨fun ⟨b', hb', heq⟩ ↦ (eU.injective heq) ▸ hb', fun h ↦ ⟨b, h, rfl⟩⟩
      rwa [← himg, Set.ncard_image_of_injective _ eU.injective]
  let leaf' : W ↪ U' := ⟨fun w ↦ eU (leaf (φ.symm w)),
    fun _ _ h ↦ φ.symm.injective (leaf.injective (eU.injective h))⟩
  have hrange' : Set.range leaf' = {x : U' | hT'.IsLeaf ρ' x} := by
    ext x
    obtain ⟨a, rfl⟩ := eU.surjective x
    simp only [Set.mem_range, leaf', Set.mem_ofPred_eq, hleaf_iff]
    constructor
    · rintro ⟨w, hw⟩
      have ha : leaf (φ.symm w) = a := eU.injective hw
      rw [← ha]
      have hmem : leaf (φ.symm w) ∈ Set.range leaf := ⟨φ.symm w, rfl⟩
      rwa [hrange] at hmem
    · intro ha
      have ha' : a ∈ {z : U | hT.IsLeaf ρ z} := ha
      rw [← hrange] at ha'
      obtain ⟨v, rfl⟩ := ha'
      refine ⟨φ v, ?_⟩
      change eU (leaf (φ.symm (φ v))) = eU (leaf v)
      rw [φ.symm_apply_apply]
  let uT' : W → S → U' := fun w s ↦ eU (uT (φ.symm w) s)
  have huT' : IsTruncationMap hT' ρ' leaf' (σ ∘ φ.symm) uT' := by
    refine ⟨fun w s ↦ ?_, fun w ↦ ?_⟩
    · exact (hle_iff _ _).mpr (huT.1 (φ.symm w) s)
    · change eU (uT (φ.symm w) (σ (φ.symm w))) = eU (leaf (φ.symm w))
      rw [huT.2]
  have hlca_eq : ∀ a b : U, treeLcaPair hT' ρ' (eU a) (eU b) = eU (treeLcaPair hT ρ a b) := by
    intro a b
    refine @treeLe_antisymm U' T' hT' ρ' _ _ ?_ ?_
    · rw [treeLe_treeLcaPair_iff, hle_iff, hle_iff]
      exact ⟨treeLe_left_treeLcaPair hT ρ a b, treeLe_right_treeLcaPair hT ρ a b⟩
    · obtain ⟨c, hc⟩ := eU.surjective (treeLcaPair hT' ρ' (eU a) (eU b))
      rw [← hc, hle_iff, treeLe_treeLcaPair_iff]
      have ha : treeLe hT' ρ' (eU a) (eU c) := hc ▸ treeLe_left_treeLcaPair hT' ρ' (eU a) (eU b)
      have hb : treeLe hT' ρ' (eU b) (eU c) := hc ▸ treeLe_right_treeLcaPair hT' ρ' (eU a) (eU b)
      exact ⟨(hle_iff a c).mp ha, (hle_iff b c).mp hb⟩
  refine ⟨U', inferInstance, T', hT', ρ', leaf', uT', hP', hrange', huT', ?_⟩
  ext w₁ w₂
  rw [qBMG_adj]
  have hbm_iff : IsBestMatch hT' ρ' leaf' (σ ∘ φ.symm) w₁ w₂ ↔
      IsBestMatch hT ρ leaf σ (φ.symm w₁) (φ.symm w₂) := by
    rw [isBestMatch_iff, isBestMatch_iff]
    refine and_congr Iff.rfl ⟨fun h y' hy' ↦ ?_, fun h y' hy' ↦ ?_⟩
    · have h1 := h (φ y') (by simpa using hy')
      change treeLe hT' ρ' (treeLcaPair hT' ρ' (eU (leaf (φ.symm w₁))) (eU (leaf (φ.symm w₂))))
        (treeLcaPair hT' ρ' (eU (leaf (φ.symm w₁))) (eU (leaf (φ.symm (φ y'))))) at h1
      rw [hlca_eq, hlca_eq, hle_iff] at h1
      simpa using h1
    · have h1 := h (φ.symm y') hy'
      change treeLe hT' ρ' (treeLcaPair hT' ρ' (eU (leaf (φ.symm w₁))) (eU (leaf (φ.symm w₂))))
        (treeLcaPair hT' ρ' (eU (leaf (φ.symm w₁))) (eU (leaf (φ.symm y'))))
      rw [hlca_eq, hlca_eq, hle_iff]
      exact h1
  have hqbm_iff : IsQuasiBestMatch hT' ρ' leaf' (σ ∘ φ.symm) uT' w₁ w₂ ↔
      IsQuasiBestMatch hT ρ leaf σ uT (φ.symm w₁) (φ.symm w₂) := by
    rw [isQuasiBestMatch_iff, isQuasiBestMatch_iff, hbm_iff]
    refine and_congr Iff.rfl ?_
    change treeLe hT' ρ' (treeLcaPair hT' ρ' (eU (leaf (φ.symm w₁))) (eU (leaf (φ.symm w₂))))
        (eU (uT (φ.symm w₁) (σ (φ.symm w₂)))) ↔ _
    rw [hlca_eq, hle_iff]
  rw [hqbm_iff]
  exact φ.symm.map_rel_iff.symm

/-- Digraph isomorphisms preserve `IsTwoQBMG`. -/
theorem IsTwoQBMG.of_iso {V : Type u} {W : Type w} {D : Digraph V} {E : Digraph W}
    (hD : IsTwoQBMG D) (φ : D.Iso E) : IsTwoQBMG E :=
  let ⟨σ, hσ⟩ := hD; ⟨σ ∘ φ.symm, hσ.of_iso φ⟩

/-- Digraph isomorphisms preserve and reflect `IsTwoQBMG`. -/
theorem isTwoQBMG_congr {V : Type u} {W : Type w} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : IsTwoQBMG D ↔ IsTwoQBMG E :=
  ⟨fun h ↦ h.of_iso φ, fun h ↦ h.of_iso φ.symm⟩

/-- Graph isomorphisms preserve `IsUnTwoQBMG`. -/
theorem IsUnTwoQBMG.of_iso {V : Type u} {W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsUnTwoQBMG G) (e : G ≃g H) : IsUnTwoQBMG H := by
  rcases hG with ⟨D, hD, rfl⟩
  let E : Digraph W := ⟨fun x y ↦ D.Adj (e.symm x) (e.symm y)⟩
  let φ : D.Iso E := ⟨e.toEquiv, by intro u v; simp [E]⟩
  refine ⟨E, hD.of_iso φ, ?_⟩
  ext x y
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, E]
  rw [← e.symm.map_adj_iff]
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact and_congr ⟨fun h heq ↦ h (e.symm.injective heq), fun h heq ↦ h (congrArg e.symm heq)⟩
    Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsUnTwoQBMG`. -/
theorem isUnTwoQBMG_congr {V : Type u} {W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsUnTwoQBMG G ↔ IsUnTwoQBMG H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Two-colored `qBMG`s are hereditary on nonempty vertex subsets. -/
theorem IsColoredQBMG.induce {V : Type u} {D : Digraph V} {σ : V → Bool}
    (hD : IsColoredQBMG D σ) {S : Set V} (hS : S.Nonempty) :
    IsColoredQBMG (D.induce S) (σ ∘ Subtype.val) := by
  have := hD.finite
  have : Finite S := Subtype.finite
  have : Nonempty S := hS.to_subtype
  obtain ⟨hN1, hN2, hN3⟩ := n1_n2_n3_of_isColoredQBMG hD
  exact (isColoredQBMG_iff_n1_n2_n3 (hD.isProperTwoColoring.induce S)).mpr
    ⟨hN1.induce S, hN2.induce S, hN3.induce S⟩

/-- `2qBMG`s are hereditary on nonempty vertex subsets. -/
theorem IsTwoQBMG.induce {V : Type u} {D : Digraph V} (hD : IsTwoQBMG D) {S : Set V}
    (hS : S.Nonempty) : IsTwoQBMG (D.induce S) :=
  let ⟨σ, hσ⟩ := hD; ⟨σ ∘ Subtype.val, hσ.induce hS⟩

/-- `un2qBMG`s are hereditary on nonempty vertex subsets. -/
theorem IsUnTwoQBMG.induce {V : Type u} {G : SimpleGraph V} (hG : IsUnTwoQBMG G) {S : Set V}
    (hS : S.Nonempty) : IsUnTwoQBMG (G.induce S) := by
  rcases hG with ⟨D, hD, rfl⟩
  refine ⟨D.induce S, hD.induce hS, ?_⟩
  ext u v
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Subtype.coe_ne_coe]

/-- Convenient equivalence for adjacency in the underlying undirected graph of a loopless digraph.
-/
theorem toSimpleGraphInclusive_adj_iff {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    {u v : V} : D.toSimpleGraphInclusive.Adj u v ↔ D.Adj u v ∨ D.Adj v u := by
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim hloop.ne_of_adj fun hvu ↦ (hloop.ne_of_adj hvu).symm, h⟩⟩

/-- Every edgeless digraph on a finite nonempty vertex type is a `2qBMG`. -/
theorem isTwoQBMG_bot {V : Type*} [Finite V] [Nonempty V] : IsTwoQBMG (⊥ : Digraph V) := by
  refine isTwoQBMG_iff.mpr ⟨⟨fun _ ↦ false, fun _ _ h ↦ h.elim⟩, ?_, ?_, ?_⟩
  · intro u v _ _ _
    simp
  · rw [isBiTransitive_iff]
    intro _ _ _ _ h
    exact h.elim
  · intro u v _ ⟨w, hw, _⟩
    exact hw.elim

/-- Every symmetric `2`-cycle on `Fin 2` is a `2qBMG` (and even a `2-BMG`). -/
theorem isTwoQBMG_symm_fin_two :
    IsTwoQBMG (⟨fun u v : Fin 2 ↦ u ≠ v⟩ : Digraph (Fin 2)) := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
  refine isTwoQBMG_iff.mpr ⟨⟨fun u ↦ u == 0, fun u v huv ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all
  · intro u v huv_ne huv _
    exact (huv huv_ne).elim
  · rw [isBiTransitive_iff]
    intro u v w t huv hvw hwt
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> simp_all
  · intro u v huv_ne ⟨w, hw1, hw2⟩
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

/-- Sharpness witness for bipartiteness in `isTwoQBMG_iff_loopless_bipartite`: the transitive
tournament on `Fin 3` is loopless and satisfies `(N1)`, `(N2)`, and `(N3)`, yet is not bipartite
and therefore is not a `2qBMG`. -/
theorem exists_fin_three_n1_n2_n3_not_isTwoQBMG :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ IsN1Free D ∧ IsBiTransitive D ∧
      HasNestedOutNeighbors D ∧ ¬ IsTwoQBMG D := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u < v⟩
  have hloop : D.IsLoopless := fun v hv ↦ lt_irrefl v hv
  have hN1 : IsN1Free D := by
    intro u v huv_ne huv hvu
    exfalso
    rcases lt_or_gt_of_ne huv_ne with h1 | h2
    · exact huv h1
    · exact hvu h2
  have hN2 : IsBiTransitive D := by
    rw [isBiTransitive_iff]
    intro u v w t huv hvw hwt
    exact huv.trans (hvw.trans hwt)
  have hN3 : HasNestedOutNeighbors D := by
    intro u v _ _
    rcases le_total u v with huv | hvu
    · exact .inr fun w hw ↦ lt_of_le_of_lt huv hw
    · exact .inl fun w hw ↦ lt_of_le_of_lt hvu hw
  refine ⟨D, hloop, hN1, hN2, hN3, fun h2q ↦ ?_⟩
  have hbip := h2q.isBipartite
  have htop : D.toSimpleGraphInclusive = ⊤ := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.top_adj, D]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_or_gt_of_ne h⟩⟩
  rw [htop] at hbip
  obtain ⟨c⟩ := hbip
  have h01 := c.valid (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  have h02 := c.valid (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)
  have h12 := c.valid (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
  omega

end CharacterizationsAndHereditary

end Papers.arxiv_2502_11791
