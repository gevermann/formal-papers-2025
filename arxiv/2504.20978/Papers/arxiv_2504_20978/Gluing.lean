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

public import Papers.arxiv_2504_20978.CycleLabels

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Gluing Lifting Data and Locked Vertices

This module formalizes gluing lifting data (`lem:gluing-lifting-data`), gluing relations
(`cor:gluing-relations`), locked-vertex invariance (`cor:equivalent-links-agree-on-L`), and
locked-vertex palette properties (`cor:locked-vertices`) from Shamil Asgarli, Sara Krehbiel, and
Howard W. Levinson, "Coloring graphs as complete graph invariants" (`arXiv:2504.20978`).

Given `G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')` with `G.chromaticNumber < k` and
a link `k`-coloring `α`, the pair `(gluingColorMap hk iso hα, subgraphEmbed hk iso hα)`
transports every labeled edge of `L_{[α]}` into `L'_{[α]}` across the entire `S_k^d`-orbit `[α]`,
locks all vertices in `lockedSet hk iso hα := (Set.range (subgraphEmbed hk iso hα))ᶜ`, forces
disjoint component palettes across cross-component edges, keeps locked neighbors outside adjacent
component palettes, and (when `G'.chromaticNumber = χ'`) forces `iso α` to attain every color of
`Fin χ'` on the locked set.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

section GluingData

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}

/-- Component-wise palette injection `ψ_c^{[α]} : Fin k → Fin χ'` associated with a link
`k`-coloring `α` of `G` and an isomorphism `iso : C_k(G) ≃g C_{χ'}(G')`: on colors used in
component `c` at `α`, it evaluates `iso α ∘ subgraphEmbed`; on free colors of `c` at `α`, it uses
`freeColorTransport`. -/
noncomputable def gluingColorMap (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (c : G.ConnectedComponent) (a : Fin k) : Fin χ' :=
  if ha : a ∈ compColorImage α c then
    iso α (subgraphEmbed hk iso hα (mem_compColorImage.mp ha).choose)
  else
    freeColorTransport hk iso hα c ⟨a, ha⟩

theorem gluingColorMap_def (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (c : G.ConnectedComponent) (a : Fin k) :
    gluingColorMap hk iso hα c a =
      if ha : a ∈ compColorImage α c then
        iso α (subgraphEmbed hk iso hα (mem_compColorImage.mp ha).choose)
      else
        freeColorTransport hk iso hα c ⟨a, ha⟩ := by
  rfl

/-- Evaluation of `gluingColorMap` on a color `α v` attained on component `c`. -/
theorem gluingColorMap_apply_color [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {c : G.ConnectedComponent} {v : V} (hv : v ∈ c) :
    gluingColorMap hk iso hα c (α v) = iso α (subgraphEmbed hk iso hα v) := by
  have ha : α v ∈ compColorImage α c := mem_compColorImage.mpr ⟨v, hv, rfl⟩
  rw [gluingColorMap_def]
  simp only [ha, ↓reduceDIte]
  have hch := (mem_compColorImage.mp ha).choose_spec
  exact compColorClass_const_of_iso hk iso hα
    (mem_compColorClass.mpr hch) (mem_compColorClass.mpr ⟨hv, rfl⟩)

/-- Evaluation of `gluingColorMap` on a color unused in component `c` at `α`. -/
theorem gluingColorMap_apply_free (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {c : G.ConnectedComponent} {a : Fin k} (ha : a ∉ compColorImage α c) :
    gluingColorMap hk iso hα c a = freeColorTransport hk iso hα c ⟨a, ha⟩ := by
  rw [gluingColorMap_def]
  simp only [ha, ↓reduceDIte]

/-- For every connected component `c` of `G`, `gluingColorMap hk iso hα c` is injective. -/
theorem gluingColorMap_injective [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (c : G.ConnectedComponent) :
    Function.Injective (gluingColorMap hk iso hα c) := by
  intro a₁ a₂ heq
  rw [gluingColorMap_def, gluingColorMap_def] at heq
  split_ifs at heq with ha₁ ha₂ ha₂
  · have h₁ := (mem_compColorImage.mp ha₁).choose_spec
    have h₂ := (mem_compColorImage.mp ha₂).choose_spec
    have hα_eq := (iso_subgraphEmbed_eq_iff hk iso hα h₁.1 h₂.1).mp heq
    exact h₁.2.symm.trans (hα_eq.trans h₂.2)
  · have h₁ := (mem_compColorImage.mp ha₁).choose_spec
    exact False.elim (freeColorTransport_notMem_range hk iso hα h₁.1 ⟨a₂, ha₂⟩ heq.symm)
  · have h₂ := (mem_compColorImage.mp ha₂).choose_spec
    exact False.elim (freeColorTransport_notMem_range hk iso hα h₂.1 ⟨a₁, ha₁⟩ heq)
  · exact congrArg Subtype.val (freeColorTransport_injective hk iso hα c heq)

/-- The component palette `P_c := Set.range (gluingColorMap hk iso hα c)` has cardinality `k`. -/
theorem gluingColorMap_range_ncard [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (c : G.ConnectedComponent) :
    (Set.range (gluingColorMap hk iso hα c)).ncard = k := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (gluingColorMap_injective hk iso hα c),
    Set.ncard_univ, Nat.card_fin]

/-- Locked vertex set `L := (Set.range (subgraphEmbed hk iso hα))ᶜ ⊆ W` associated with `[α]`. -/
noncomputable def lockedSet (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) : Set W :=
  (Set.range (subgraphEmbed hk iso hα))ᶜ

theorem lockedSet_def (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    lockedSet hk iso hα = (Set.range (subgraphEmbed hk iso hα))ᶜ := by
  rfl

@[simp]
theorem mem_lockedSet {hk : G.chromaticNumber < (k : ℕ∞)}
    {iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')}
    {α : G.Coloring (Fin k)} {hα : IsLinkColoring α} {w : W} :
    w ∈ lockedSet hk iso hα ↔ w ∉ Set.range (subgraphEmbed hk iso hα) := Iff.rfl

private lemma linkOrbit_ext_one_local {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p₁ : compColorImage α c₀}
    (h1 : partColor α β.1 c₀ p₁ = partColor α γ.1 c₀ p₁)
    (ho : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ →
      partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2) : β = γ := by
  refine Subtype.ext (DFunLike.ext _ _ fun v ↦ ?_)
  let c := G.connectedComponentMk v
  let a : compColorImage α c := ⟨α v, mem_compColorImage.mpr ⟨v, rfl, rfl⟩⟩
  rw [← partColor_eq_of_areEquivalent β.2 (c := c) (a := a) rfl rfl,
    ← partColor_eq_of_areEquivalent γ.2 (c := c) (a := a) rfl rfl]
  by_cases hca : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₀, p₁⟩
  · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hca
    obtain rfl : a = p₁ := eq_of_heq ha
    exact h1
  · exact ho ⟨c, a⟩ hca

private lemma partColor_eq_of_edge_other_gluing {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c : G.ConnectedComponent} {a : compColorImage α c} {d₁ d₂ : Fin k}
    (h : HasLLGEdgeLabel α β γ c a d₁ d₂) {q : Σ x, compColorImage α x}
    (hq : q ≠ ⟨c, a⟩) :
    partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2 :=
  ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h).2.2.2.2 q hq

private lemma sigma_mk_ne_of_ne_gluing {α : G.Coloring (Fin k)} {c : G.ConnectedComponent}
    {p₁ p₂ : compColorImage α c} (h : p₁ ≠ p₂) :
    (⟨c, p₁⟩ : Σ x, compColorImage α x) ≠ ⟨c, p₂⟩ :=
  fun heq ↦ h (eq_of_heq (Sigma.ext_iff.mp heq).2)

private lemma hasLLGEdgeLabel_of_partColor_gluing {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p₁ : compColorImage α c₀} {d₁ d₂ : Fin k}
    (h1 : partColor α β.1 c₀ p₁ = d₁) (h2 : partColor α γ.1 c₀ p₁ = d₂) (hne : d₁ ≠ d₂)
    (ho : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ →
      partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2) :
    HasLLGEdgeLabel α β γ c₀ p₁ d₁ d₂ := by
  have hadj : (linkGraph α).Adj β γ :=
    linkGraph_adj.mpr ⟨⟨c₀, p₁⟩, by dsimp only; rw [h1, h2]; exact hne,
      fun q hq ↦ by_contra fun hqne ↦ hq (ho q hqne)⟩
  exact (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mpr ⟨hadj, h1, h2, hne, ho⟩

/-- Gluing lifting data (`lem:gluing-lifting-data`), edge-label correspondence: across the entire
equivalence class `[α]`, every labeled edge `β ↔[d₁ P^c_p d₂] γ` in `L_{[α]}` transports to the
labeled edge `β ↔[ψ_c(d₁) φ(P^c_p) ψ_c(d₂)] γ` in `L'_{[α]}` using the fixed pair
`(gluingColorMap hk iso hα, subgraphEmbed hk iso hα)`. -/
theorem lem_gluing_lifting_data_edges [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {β γ : linkOrbit α} {c : G.ConnectedComponent} {p : compColorImage α c} {d₁ d₂ : Fin k}
    (hlab : HasLLGEdgeLabel α β γ c p d₁ d₂) :
    HasLLGPrimeEdgeLabel iso α β γ
      (subgraphEmbed hk iso hα '' compColorClass α c p.1)
      (gluingColorMap hk iso hα c d₁)
      (gluingColorMap hk iso hα c d₂) := by
  let φ := subgraphEmbed hk iso hα
  let ψ := gluingColorMap hk iso hα
  let α₀ : linkOrbit α := ⟨α, areEquivalentColorings_refl α⟩
  have hconn : (linkGraph α).Connected := linkGraph_connected hk hα
  have hmain : ∀ (m : ℕ) {u v : linkOrbit α} {c₀ : G.ConnectedComponent}
      {p₀ : compColorImage α c₀} {a₁ a₂ : Fin k},
      (linkGraph α).dist α₀ u ≤ m →
      HasLLGEdgeLabel α u v c₀ p₀ a₁ a₂ →
      HasLLGPrimeEdgeLabel iso α u v (φ '' compColorClass α c₀ p₀.1) (ψ c₀ a₁) (ψ c₀ a₂) := by
    intro m
    induction m with
    | zero =>
      intro u v c₀ p₀ a₁ a₂ hdist huv
      have hu : u = α₀ := (hconn.dist_eq_zero_iff.mp (Nat.le_zero.mp hdist)).symm
      subst hu
      have hp_eq : a₁ = p₀.1 := by
        have h1 := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp huv).2.1
        have hv₀ := (mem_compColorImage.mp p₀.2).choose_spec
        rw [partColor_eq_of_areEquivalent α₀.2 hv₀.1 hv₀.2] at h1
        exact h1.symm.trans hv₀.2
      have hfree : a₂ ∉ compColorImage α c₀ := notMem_compColorImage_of_hasLLGEdgeLabel huv
      obtain ⟨hprime, _, _⟩ := hasLLGPrimeEdgeLabel_of_hasLLGEdgeLabel hk iso hα huv
      have hb' : (iso α) (φ (mem_compColorImage.mp p₀.2).choose) = ψ c₀ a₁ := by
        have hv₀ := (mem_compColorImage.mp p₀.2).choose_spec
        exact (gluingColorMap_apply_color hk iso hα hv₀.1).symm.trans
          (congrArg (ψ c₀) (hv₀.2.trans hp_eq.symm))
      have hd' : freeColorTransport hk iso hα c₀ ⟨a₂, hfree⟩ = ψ c₀ a₂ :=
        (gluingColorMap_apply_free hk iso hα hfree).symm
      rwa [hb', hd'] at hprime
    | succ m ih =>
      intro u v c' p' b₁ b₂ hdist huv
      by_cases hle : (linkGraph α).dist α₀ u ≤ m
      · exact ih hle huv
      · have heq : (linkGraph α).dist α₀ u = m + 1 := by omega
        obtain ⟨walk, hwalk⟩ := hconn.exists_walk_length_eq_dist α₀ u
        have hrev : walk.reverse.length = m + 1 := by simp [hwalk, heq]
        cases hq : walk.reverse with
        | nil => simp [hq] at hrev
        | cons huγ q =>
          rename_i γ
          have hqlen : q.length = m := by
            have hcons : (Walk.cons huγ q).length = q.length + 1 := Walk.length_cons huγ q
            rw [← hq, hrev] at hcons
            omega
          have hdistγ : (linkGraph α).dist α₀ γ ≤ m := by
            rw [SimpleGraph.dist_comm, ← hqlen]
            exact dist_le q
          have hγu_adj : (linkGraph α).Adj γ u := huγ.symm
          obtain ⟨c, pγ, hγu_lab⟩ := hasLLGEdgeLabel_exists_of_adj hγu_adj
          let a₁ := partColor α γ.1 c pγ
          let a₂ := partColor α u.1 c pγ
          change HasLLGEdgeLabel α γ u c pγ a₁ a₂ at hγu_lab
          have hγu_prime := ih hdistγ hγu_lab
          by_cases hvγ : v = γ
          · subst hvγ
            have hpeq := hasLLGEdgeLabel_unique_part huv (hasLLGEdgeLabel_symm hγu_lab)
            obtain ⟨rfl, hp'⟩ := Sigma.ext_iff.mp hpeq
            obtain rfl : p' = pγ := eq_of_heq hp'
            have hb₁_eq : b₁ = a₂ := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp huv).2.1.symm
            have hb₂_eq : b₂ = a₁ := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp huv).2.2.1.symm
            rw [hb₁_eq, hb₂_eq]
            exact hasLLGPrimeEdgeLabel_symm hγu_prime
          · have hγud := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_lab
            have huvd := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp huv
            by_cases hpart_eq : (⟨c', p'⟩ : Σ x, compColorImage α x) = ⟨c, pγ⟩
            · obtain ⟨hc_eq, hp'⟩ := Sigma.ext_iff.mp hpart_eq
              have hc' : c' = c := hc_eq
              subst hc'
              obtain rfl : p' = pγ := eq_of_heq hp'
              have hb₁_eq : b₁ = a₂ := huvd.2.1.symm.trans hγud.2.2.1
              have hb₂_ne : b₂ ≠ a₁ := by
                intro h
                apply hvγ
                refine linkOrbit_ext_one_local (huvd.2.2.1.trans (h.trans hγud.2.1.symm))
                  fun q hq ↦ (partColor_eq_of_edge_other_gluing huv hq).symm.trans
                    (partColor_eq_of_edge_other_gluing hγu_lab hq).symm
              have hγv_lab : HasLLGEdgeLabel α γ v c' p' a₁ b₂ :=
                hasLLGEdgeLabel_of_partColor_gluing hγud.2.1 huvd.2.2.1 hb₂_ne.symm
                  fun q hq ↦ (partColor_eq_of_edge_other_gluing hγu_lab hq).trans
                    (partColor_eq_of_edge_other_gluing huv hq)
              have hγv_prime := ih hdistγ hγv_lab
              have hψne : ψ c' a₂ ≠ ψ c' b₂ := fun h ↦
                huvd.2.2.2.1 (hb₁_eq.trans (gluingColorMap_injective hk iso hα c' h))
              rw [hb₁_eq]
              exact (lem_squares_in_linked_graph_part2 hk iso hα hψne hγu_prime hγv_prime).1
            · by_cases hcc' : c' = c
              · subst hcc'
                have hp' : p' ≠ pγ := fun h ↦ hpart_eq (congrArg (Sigma.mk c') h)
                have hγp' : partColor α γ.1 c' p' = b₁ :=
                  (partColor_eq_of_edge_other_gluing hγu_lab (sigma_mk_ne_of_ne_gluing hp')).trans
                    huvd.2.1
                by_cases hb₂a₁ : b₂ = a₁
                · have ha₂_unused : ∀ a : compColorImage α c', partColor α γ.1 c' a ≠ a₂ := by
                    intro a ha
                    have hnot := notMem_compColorImage_of_hasLLGEdgeLabel hγu_lab
                    obtain ⟨w, hw, hαw⟩ := mem_compColorImage.mp a.2
                    exact hnot (mem_compColorImage.mpr
                      ⟨w, hw, (partColor_eq_of_areEquivalent γ.2 hw hαw).symm.trans ha⟩)
                  obtain ⟨δ, hγδ_lab, _, _⟩ := update_partColor_in_linkOrbit γ c' p' ha₂_unused
                  rw [hγp'] at hγδ_lab
                  have hγδ_prime := ih hdistγ hγδ_lab
                  obtain ⟨β₁, β₂, β₃, hpath, hβ₁_lab, _, _, _, huniq⟩ :=
                    lem_hexagons_in_linked_graph_of_labels hk iso hα hp'.symm
                      hγu_lab hγδ_lab hγu_prime hγδ_prime
                  obtain ⟨l_uβ₁, _, _, _, _⟩ :=
                    unique_length4Path hp'.symm (hasLLGEdgeLabel_symm hγu_lab) hγδ_lab hpath
                  have hβ₁_eq : β₁ = v := by
                    refine linkOrbit_ext_one_local (c₀ := c') (p₁ := p') ?_ fun q hq ↦ ?_
                    · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp l_uβ₁).2.2.1.trans
                        (hb₂a₁.symm.trans huvd.2.2.1.symm)
                    · exact (partColor_eq_of_edge_other_gluing l_uβ₁ hq).symm.trans
                        (partColor_eq_of_edge_other_gluing huv hq)
                  subst hβ₁_eq
                  rw [hb₂a₁]
                  exact hβ₁_lab
                · have hb₂_unused : ∀ a : compColorImage α c', partColor α γ.1 c' a ≠ b₂ := by
                    intro a ha
                    by_cases hap : a = pγ
                    · subst hap
                      exact hb₂a₁ (hγud.2.1.symm.trans ha).symm
                    · have hu_a : partColor α u.1 c' a = b₂ :=
                        (partColor_eq_of_edge_other_gluing hγu_lab
                          (sigma_mk_ne_of_ne_gluing hap)).symm.trans ha
                      have hnot := notMem_compColorImage_of_hasLLGEdgeLabel huv
                      obtain ⟨w, hw, hαw⟩ := mem_compColorImage.mp a.2
                      exact hnot (mem_compColorImage.mpr
                        ⟨w, hw, (partColor_eq_of_areEquivalent u.2 hw hαw).symm.trans hu_a⟩)
                  obtain ⟨δ, hγδ_lab, _, _⟩ := update_partColor_in_linkOrbit γ c' p' hb₂_unused
                  rw [hγp'] at hγδ_lab
                  have hγδ_prime := ih hdistγ hγδ_lab
                  have hγδd := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ_lab
                  have ha₂_ne_b₂ : a₂ ≠ b₂ := by
                    intro h
                    have hnot := notMem_compColorImage_of_hasLLGEdgeLabel huv
                    obtain ⟨w, hw, hαw⟩ := mem_compColorImage.mp pγ.2
                    exact hnot (mem_compColorImage.mpr
                      ⟨w, hw, (partColor_eq_of_areEquivalent u.2 hw hαw).symm.trans
                        (hγud.2.2.1.trans h)⟩)
                  have hdisj : Disjoint (φ '' compColorClass α c' pγ.1)
                      (φ '' compColorClass α c' p'.1) :=
                    Set.disjoint_image_of_injective φ.injective
                      (compColorClass_disjoint (Or.inr (Subtype.coe_ne_coe.mpr hp'.symm)))
                  have hψne : ψ c' a₂ ≠ ψ c' b₂ := fun h ↦
                    ha₂_ne_b₂ (gluingColorMap_injective hk iso hα c' h)
                  obtain ⟨_, β, _, h_uβ, _, huniq⟩ :=
                    lem_squares_in_linked_graph_part1 hk iso hα hdisj hψne hγu_prime hγδ_prime
                  have hvδ_lab : HasLLGEdgeLabel α v δ c' pγ a₂ a₁ := by
                    have hv_pγ : partColor α v.1 c' pγ = a₂ :=
                      (partColor_eq_of_edge_other_gluing huv
                        (sigma_mk_ne_of_ne_gluing hp'.symm)).symm.trans hγud.2.2.1
                    have hδ_pγ : partColor α δ.1 c' pγ = a₁ :=
                      (partColor_eq_of_edge_other_gluing hγδ_lab
                        (sigma_mk_ne_of_ne_gluing hp'.symm)).symm.trans hγud.2.1
                    refine hasLLGEdgeLabel_of_partColor_gluing hv_pγ hδ_pγ hγud.2.2.2.1.symm
                      fun q hqpγ ↦ ?_
                    by_cases hqp' : q = ⟨c', p'⟩
                    · subst hqp'
                      exact huvd.2.2.1.trans hγδd.2.2.1.symm
                    · exact (partColor_eq_of_edge_other_gluing huv hqp').symm.trans
                        ((partColor_eq_of_edge_other_gluing hγu_lab hqpγ).symm.trans
                          (partColor_eq_of_edge_other_gluing hγδ_lab hqp'))
                  have hv_eq_β : v = β :=
                    huniq v hvγ huvd.1 ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hvδ_lab).1
                  rwa [hv_eq_β]
              · have hγp' : partColor α γ.1 c' p' = b₁ :=
                  (partColor_eq_of_edge_other_gluing hγu_lab (q := ⟨c', p'⟩)
                    (fun h ↦ hcc' (Sigma.ext_iff.mp h).1)).trans huvd.2.1
                have hb₂_unused : ∀ a : compColorImage α c', partColor α γ.1 c' a ≠ b₂ := by
                  intro a ha
                  have hu_a : partColor α u.1 c' a = b₂ :=
                    (partColor_eq_of_edge_other_gluing hγu_lab (q := ⟨c', a⟩)
                      (fun h ↦ hcc' (Sigma.ext_iff.mp h).1)).symm.trans ha
                  have hnot := notMem_compColorImage_of_hasLLGEdgeLabel huv
                  obtain ⟨w, hw, hαw⟩ := mem_compColorImage.mp a.2
                  exact hnot (mem_compColorImage.mpr
                    ⟨w, hw, (partColor_eq_of_areEquivalent u.2 hw hαw).symm.trans hu_a⟩)
                obtain ⟨δ, hγδ_lab, _, _⟩ := update_partColor_in_linkOrbit γ c' p' hb₂_unused
                rw [hγp'] at hγδ_lab
                have hγδ_prime := ih hdistγ hγδ_lab
                have hγδd := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ_lab
                obtain ⟨_, β, _, h_uβ, _, huniq⟩ :=
                  lem_squares_in_linked_graph_part3 hk iso hα (Ne.symm hcc')
                    hγu_lab hγδ_lab hγu_prime hγδ_prime
                have hvδ_lab : HasLLGEdgeLabel α v δ c pγ a₂ a₁ := by
                  have hne_c : (⟨c, pγ⟩ : Σ x, compColorImage α x) ≠ ⟨c', p'⟩ := fun h ↦
                    hcc' (Sigma.ext_iff.mp h).1.symm
                  have hv_pγ : partColor α v.1 c pγ = a₂ :=
                    (partColor_eq_of_edge_other_gluing huv hne_c).symm.trans hγud.2.2.1
                  have hδ_pγ : partColor α δ.1 c pγ = a₁ :=
                    (partColor_eq_of_edge_other_gluing hγδ_lab hne_c).symm.trans hγud.2.1
                  refine hasLLGEdgeLabel_of_partColor_gluing hv_pγ hδ_pγ hγud.2.2.2.1.symm
                    fun q hqpγ ↦ ?_
                  by_cases hqp' : q = ⟨c', p'⟩
                  · subst hqp'
                    exact huvd.2.2.1.trans hγδd.2.2.1.symm
                  · exact (partColor_eq_of_edge_other_gluing huv hqp').symm.trans
                      ((partColor_eq_of_edge_other_gluing hγu_lab hqpγ).symm.trans
                        (partColor_eq_of_edge_other_gluing hγδ_lab hqp'))
                have hv_eq_β : v = β :=
                  huniq v hvγ huvd.1 ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hvδ_lab).1
                rwa [hv_eq_β]
  exact hmain ((linkGraph α).dist α₀ β) le_rfl hlab

/-- Gluing lifting data (`lem:gluing-lifting-data`), bundled statement: for each connected
component `c` of `G`, there exists a palette `P_c ⊆ Fin χ'` of size `k`, a bijection
`ψ_c : Fin k ≃ P_c`, and a graph isomorphism `φ_c : c.toSimpleGraph ≃g G'.induce (φ '' c.supp)`
that transport every labeled edge of `L_{[α]}` into `L'_{[α]}`. -/
theorem lem_gluing_lifting_data [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    ∃ (P : G.ConnectedComponent → Set (Fin χ'))
      (ψ : G.ConnectedComponent → Fin k → Fin χ')
      (φ : V ↪ W),
      (∀ c : G.ConnectedComponent, (P c).ncard = k ∧ Set.BijOn (ψ c) Set.univ (P c)) ∧
      (∀ c : G.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g G'.induce (φ '' c.supp))) ∧
      (∀ {β γ : linkOrbit α} {c : G.ConnectedComponent} {p : compColorImage α c} {d₁ d₂ : Fin k},
        HasLLGEdgeLabel α β γ c p d₁ d₂ →
          HasLLGPrimeEdgeLabel iso α β γ
            (φ '' compColorClass α c p.1) (ψ c d₁) (ψ c d₂)) := by
  refine ⟨fun c ↦ Set.range (gluingColorMap hk iso hα c), gluingColorMap hk iso hα,
    subgraphEmbed hk iso hα,
    fun c ↦ ⟨gluingColorMap_range_ncard hk iso hα c,
      ⟨fun _ _ ↦ Set.mem_range_self _,
        (gluingColorMap_injective hk iso hα c).injOn,
        fun _ ⟨a, ha⟩ ↦ ⟨a, Set.mem_univ a, ha⟩⟩⟩,
    fun c ↦ ⟨subgraphEmbed_component_iso hk iso hα c⟩,
    fun hlab ↦ lem_gluing_lifting_data_edges hk iso hα hlab⟩

/-- Gluing relations (`cor:gluing-relations`): for every equivalent link coloring
`β ∈ linkOrbit α`, every connected component `c` of `G`, and every `v ∈ c`,
`(iso β.1) (subgraphEmbed hk iso hα v) = gluingColorMap hk iso hα c (β.1 v)`. -/
theorem cor_gluing_relations [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (β : linkOrbit α) {c : G.ConnectedComponent} {v : V} (hv : v ∈ c) :
    iso β.1 (subgraphEmbed hk iso hα v) = gluingColorMap hk iso hα c (β.1 v) := by
  let φ := subgraphEmbed hk iso hα
  let ψ := gluingColorMap hk iso hα
  let α₀ : linkOrbit α := ⟨α, areEquivalentColorings_refl α⟩
  have hstep : ∀ {u x : linkOrbit α}, (linkGraph α).Adj u x →
      iso u.1 (φ v) = ψ c (u.1 v) → iso x.1 (φ v) = ψ c (x.1 v) := by
    intro u x hux hu
    obtain ⟨c₀, p₀, hlab⟩ := hasLLGEdgeLabel_exists_of_adj hux
    have hprime := lem_gluing_lifting_data_edges hk iso hα hlab
    have hpd := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp hprime
    by_cases hvmem : v ∈ compColorClass α c₀ p₀.1
    · have hc₀ : c₀ = c := by
        have hv₀ := (mem_compColorClass.mp hvmem).1
        exact hv₀.symm.trans hv
      subst hc₀
      have hxval : x.1 v = partColor α x.1 c₀ p₀ :=
        (partColor_eq_of_areEquivalent x.2 hv (mem_compColorClass.mp hvmem).2).symm
      rw [hxval]
      exact (hpd.2.2.2.1 (φ v) ⟨v, hvmem, rfl⟩).2
    · have hφnot : φ v ∉ φ '' compColorClass α c₀ p₀.1 := by
        rintro ⟨v', hv', heq⟩
        exact hvmem (φ.injective heq ▸ hv')
      have hagree : iso u.1 (φ v) = iso x.1 (φ v) := hpd.2.2.2.2 (φ v) hφnot
      let av : compColorImage α c := ⟨α v, mem_compColorImage.mpr ⟨v, hv, rfl⟩⟩
      have hqne : (⟨c, av⟩ : Σ z, compColorImage α z) ≠ ⟨c₀, p₀⟩ := by
        intro heq
        obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp heq
        obtain rfl : av = p₀ := eq_of_heq ha
        exact hvmem (mem_compColorClass.mpr ⟨hv, rfl⟩)
      have hux_v : u.1 v = x.1 v := by
        have hpart := partColor_eq_of_edge_other_gluing hlab hqne
        rw [partColor_eq_of_areEquivalent u.2 hv rfl,
          partColor_eq_of_areEquivalent x.2 hv rfl] at hpart
        exact hpart
      rw [← hagree, hu, hux_v]
  have hwalk : ∀ {a b : linkOrbit α} (_ : (linkGraph α).Walk a b),
      iso b.1 (φ v) = ψ c (b.1 v) → iso a.1 (φ v) = ψ c (a.1 v) := by
    intro a b walk
    induction walk with
    | nil => exact id
    | @cons u x y hux p ih => exact fun hy ↦ hstep hux.symm (ih hy)
  obtain ⟨walk⟩ := linkGraph_connected hk hα β α₀
  exact hwalk walk (gluingColorMap_apply_color hk iso hα hv).symm

/-- Locked-vertex invariance (`cor:equivalent-links-agree-on-L`): for every equivalent link
coloring `β ∈ linkOrbit α` and every locked vertex `w ∈ lockedSet hk iso hα`,
`iso β.1 w = iso α w`. -/
theorem cor_equivalent_links_agree_on_L [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (β : linkOrbit α) {w : W} (hw : w ∈ lockedSet hk iso hα) :
    iso β.1 w = iso α w := by
  let φ := subgraphEmbed hk iso hα
  let α₀ : linkOrbit α := ⟨α, areEquivalentColorings_refl α⟩
  have hstep : ∀ {u x : linkOrbit α}, (linkGraph α).Adj u x →
      iso u.1 w = iso α w → iso x.1 w = iso α w := by
    intro u x hux hu
    obtain ⟨c₀, p₀, hlab⟩ := hasLLGEdgeLabel_exists_of_adj hux
    have hprime := lem_gluing_lifting_data_edges hk iso hα hlab
    have hpd := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp hprime
    have hwnot : w ∉ φ '' compColorClass α c₀ p₀.1 := by
      rintro ⟨v, _, rfl⟩
      exact hw ⟨v, rfl⟩
    exact (hpd.2.2.2.2 w hwnot).symm.trans hu
  have hwalk : ∀ {a b : linkOrbit α} (_ : (linkGraph α).Walk a b),
      iso b.1 w = iso α w → iso a.1 w = iso α w := by
    intro a b walk
    induction walk with
    | nil => exact id
    | @cons u x y hux p ih => exact fun hy ↦ hstep hux.symm (ih hy)
  obtain ⟨walk⟩ := linkGraph_connected hk hα β α₀
  exact hwalk walk rfl

/-- Locked-vertex palette properties (`cor:locked-vertices`, item 1): if `G'` has an edge between
vertices `φ u ∈ H'_c₁` and `φ v ∈ H'_c₂` from distinct components `c₁ ≠ c₂` of `G`, then their
component palettes `Set.range (ψ c₁)` and `Set.range (ψ c₂)` are disjoint. -/
theorem disjoint_palettes_of_adj [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {c₁ c₂ : G.ConnectedComponent} (hc : c₁ ≠ c₂)
    {u v : V} (hu : u ∈ c₁) (hv : v ∈ c₂)
    (hadj : G'.Adj (subgraphEmbed hk iso hα u) (subgraphEmbed hk iso hα v)) :
    Disjoint (Set.range (gluingColorMap hk iso hα c₁))
      (Set.range (gluingColorMap hk iso hα c₂)) := by
  classical
  refine Set.disjoint_left.mpr fun c' hc'₁ hc'₂ ↦ ?_
  rcases hc'₁ with ⟨a₁, ha₁⟩
  rcases hc'₂ with ⟨a₂, ha₂⟩
  let σ : G.ConnectedComponent → Equiv.Perm (Fin k) := fun c ↦
    if c = c₁ then Equiv.swap (α u) a₁
    else if c = c₂ then Equiv.swap (α v) a₂
    else 1
  let β : linkOrbit α := ⟨componentPermAct σ α, areEquivalentColorings_iff.mpr ⟨σ, rfl⟩⟩
  have hβu : β.1 u = a₁ := by
    have hmk : G.connectedComponentMk u = c₁ := hu
    simp [β, componentPermAct_apply, hmk, σ]
  have hβv : β.1 v = a₂ := by
    have hmk : G.connectedComponentMk v = c₂ := hv
    simp [β, componentPermAct_apply, hmk, σ, hc.symm]
  have heq : iso β.1 (subgraphEmbed hk iso hα u) = iso β.1 (subgraphEmbed hk iso hα v) := by
    rw [cor_gluing_relations hk iso hα β hu, cor_gluing_relations hk iso hα β hv, hβu, hβv,
      ha₁, ha₂]
  exact (iso β.1).valid hadj heq

/-- Locked-vertex palette properties (`cor:locked-vertices`, item 2): for every component `c`,
every `u ∈ c`, and every locked vertex `w ∈ lockedSet hk iso hα` adjacent to
`subgraphEmbed hk iso hα u`, the color `iso α w` lies outside the component palette
`Set.range (gluingColorMap hk iso hα c)`. -/
theorem locked_neighbor_notMem_palette [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {c : G.ConnectedComponent} {u : V} (hu : u ∈ c)
    {w : W} (hw : w ∈ lockedSet hk iso hα)
    (hadj : G'.Adj (subgraphEmbed hk iso hα u) w) :
    iso α w ∉ Set.range (gluingColorMap hk iso hα c) := by
  rintro ⟨a, ha⟩
  let σ : G.ConnectedComponent → Equiv.Perm (Fin k) := fun _ ↦ Equiv.swap (α u) a
  let β : linkOrbit α := ⟨componentPermAct σ α, areEquivalentColorings_iff.mpr ⟨σ, rfl⟩⟩
  have hβu : β.1 u = a := by
    simp [β, componentPermAct_apply, σ]
  have heq : iso β.1 (subgraphEmbed hk iso hα u) = iso β.1 w := by
    rw [cor_gluing_relations hk iso hα β hu, hβu, ha,
      cor_equivalent_links_agree_on_L hk iso hα β hw]
  exact (iso β.1).valid hadj heq

/-- Helper: given any color `c' : Fin χ'`, there exists `β ∈ linkOrbit α` such that `iso β.1`
never assigns color `c'` to any vertex in `Set.range (subgraphEmbed hk iso hα)`. -/
theorem exists_linkOrbit_avoiding_color_on_subgraph [Finite V]
    (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c' : Fin χ') :
    ∃ β : linkOrbit α, ∀ v : V, iso β.1 (subgraphEmbed hk iso hα v) ≠ c' := by
  classical
  have hfree : ∀ c : G.ConnectedComponent, ∃ f : Fin k, f ∉ compColorImage α c := by
    intro c
    have hlt : (compColorImage α c).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact card_compColorImage_lt_of_isLinkColoring hα hk c
    obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨f, hf⟩
  let σ : G.ConnectedComponent → Equiv.Perm (Fin k) := fun c ↦
    if h : ∃ a : Fin k, gluingColorMap hk iso hα c a = c' then
      Equiv.swap h.choose (hfree c).choose
    else 1
  let β : linkOrbit α := ⟨componentPermAct σ α, areEquivalentColorings_iff.mpr ⟨σ, rfl⟩⟩
  refine ⟨β, fun v hv ↦ ?_⟩
  let c := G.connectedComponentMk v
  have hmem : v ∈ c := rfl
  rw [cor_gluing_relations hk iso hα β hmem] at hv
  have hex : ∃ a : Fin k, gluingColorMap hk iso hα c a = c' := ⟨β.1 v, hv⟩
  have hch_eq : β.1 v = hex.choose :=
    gluingColorMap_injective hk iso hα c (hv.trans hex.choose_spec.symm)
  change componentPermAct σ α v = hex.choose at hch_eq
  rw [componentPermAct_apply] at hch_eq
  change σ c (α v) = hex.choose at hch_eq
  have hσc : σ c = Equiv.swap hex.choose (hfree c).choose := by
    simp only [σ, hex, ↓reduceDIte]
  rw [hσc] at hch_eq
  have hαv_eq : α v = (hfree c).choose := by
    have h := congrArg (Equiv.swap hex.choose (hfree c).choose) hch_eq
    simpa only [Equiv.swap_apply_self, Equiv.swap_apply_left] using h
  have hαv_mem : α v ∈ compColorImage α c := mem_compColorImage.mpr ⟨v, hmem, rfl⟩
  exact (hfree c).choose_spec (hαv_eq ▸ hαv_mem)

/-- Locked-vertex palette properties (`cor:locked-vertices`, item 3): when
`G'.chromaticNumber = χ'`, the locked set `lockedSet hk iso hα` attains every color in `Fin χ'`
under `iso α`. -/
theorem every_color_locked [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (hχ' : G'.chromaticNumber = (χ' : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    iso α '' lockedSet hk iso hα = Set.univ := by
  classical
  ext c'
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  by_contra hnone
  push Not at hnone
  obtain ⟨β, hβ_sub⟩ := exists_linkOrbit_avoiding_color_on_subgraph hk iso hα c'
  have hne : ∀ w : W, iso β.1 w ≠ c' := by
    intro w
    by_cases hw : w ∈ Set.range (subgraphEmbed hk iso hα)
    · rcases hw with ⟨v, rfl⟩
      exact hβ_sub v
    · rw [cor_equivalent_links_agree_on_L hk iso hα β hw]
      exact hnone w hw
  let col : G'.Coloring {x : Fin χ' // x ≠ c'} :=
    Coloring.mk (fun w ↦ ⟨iso β.1 w, hne w⟩) fun {u v} huv heq ↦
      (iso β.1).valid huv (congrArg Subtype.val heq)
  have hle : G'.chromaticNumber ≤ (Fintype.card {x : Fin χ' // x ≠ c'} : ℕ∞) :=
    col.colorable.chromaticNumber_le
  have hcard : Fintype.card {x : Fin χ' // x ≠ c'} = χ' - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hpos : 0 < χ' := Fin.pos c'
  rw [hχ', hcard] at hle
  have hle_nat : χ' ≤ χ' - 1 := by exact_mod_cast hle
  omega

/-- Bundled locked-vertex palette properties (`cor:locked-vertices`). -/
theorem cor_locked_vertices [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (hχ' : G'.chromaticNumber = (χ' : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    (∀ {c₁ c₂ : G.ConnectedComponent}, c₁ ≠ c₂ →
      ∀ {u v : V}, u ∈ c₁ → v ∈ c₂ →
      G'.Adj (subgraphEmbed hk iso hα u) (subgraphEmbed hk iso hα v) →
      Disjoint (Set.range (gluingColorMap hk iso hα c₁))
        (Set.range (gluingColorMap hk iso hα c₂))) ∧
    (∀ {c : G.ConnectedComponent} {u : V}, u ∈ c →
      ∀ {w : W}, w ∈ lockedSet hk iso hα →
      G'.Adj (subgraphEmbed hk iso hα u) w →
      iso α w ∉ Set.range (gluingColorMap hk iso hα c)) ∧
    iso α '' lockedSet hk iso hα = Set.univ :=
  ⟨fun {_ _} hc {_ _} hu hv hadj ↦ disjoint_palettes_of_adj hk iso hα hc hu hv hadj,
   fun {_ _} hu {_} hw hadj ↦ locked_neighbor_notMem_palette hk iso hα hu hw hadj,
   every_color_locked hk hχ' iso hα⟩

end GluingData

end Papers.arxiv_2504_20978
