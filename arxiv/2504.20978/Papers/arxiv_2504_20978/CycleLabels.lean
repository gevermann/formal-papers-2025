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

public import Papers.arxiv_2504_20978.LabeledLinkGraph
public import Papers.arxiv_2504_20978.PartitionTransfer

import Mathlib.Data.Set.Card

/-!
# Cycle Label Propagation in `L'_{[α]}`

This module formalizes hexagon and square/triangle cycle label propagation in `L'_{[α]}`
(`lem:hexagons-in-linked-graph` and `lem:squares-in-linked-graph`) from Shamil Asgarli, Sara
Krehbiel, and Howard W. Levinson, "Coloring graphs as complete graph invariants"
(`arXiv:2504.20978`).

- `lem_hexagons_in_linked_graph_of_labels` and `lem_hexagons_in_linked_graph`: every
  closed-neighborhood-avoiding `6`-cycle extending `α₁ - α₀ - α₂` in `L'_{[α]}` carries the
  exact alternating two-part three-color edge labels.
- `lem_squares_in_linked_graph_part1`, `lem_squares_in_linked_graph_part2`, and
  `lem_squares_in_linked_graph_part3`: induced `4`-cycles (same component with distinct target
  colors, or distinct components) and `3`-cycles (same part) in `L'_{[α]}` carry the exact
  corresponding edge labels.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

section CycleLabels

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}

private lemma linkOrbit_ext_local {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    (h : ∀ c (a : compColorImage α c), partColor α β.1 c a = partColor α γ.1 c a) :
    β = γ := by
  refine Subtype.ext (DFunLike.ext _ _ fun v ↦ ?_)
  let c := G.connectedComponentMk v
  let a : compColorImage α c := ⟨α v, mem_compColorImage.mpr ⟨v, rfl, rfl⟩⟩
  rw [← partColor_eq_of_areEquivalent β.2 (c := c) (a := a) rfl rfl,
    ← partColor_eq_of_areEquivalent γ.2 (c := c) (a := a) rfl rfl]
  exact h c a

private lemma partColor_eq_of_edge_other_local {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c : G.ConnectedComponent} {a : compColorImage α c} {d₁ d₂ : Fin k}
    (h : HasLLGEdgeLabel α β γ c a d₁ d₂) {q : Σ x, compColorImage α x}
    (hq : q ≠ ⟨c, a⟩) :
    partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2 :=
  ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h).2.2.2.2 q hq

private lemma set_finite_of_hasLLGPrimeEdgeLabel [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {β γ : linkOrbit α}
    {c : G.ConnectedComponent} {p : compColorImage α c} {b d : Fin k}
    {Q : Set W} {b' d' : Fin χ'}
    (hlab : HasLLGEdgeLabel α β γ c p b d)
    (hp : HasLLGPrimeEdgeLabel iso α β γ Q b' d') :
    Q.Finite ∧ Q.ncard = (compColorClass α c p.1).ncard := by
  obtain ⟨hQ, hncard, _⟩ := hypercube_to_part_change hk iso hα hlab hp
  refine ⟨?_, hncard⟩
  rw [hQ]
  exact (Set.toFinite _).image _

private lemma exists_common_neighbor_of_commuting_edges {α : G.Coloring (Fin k)}
    {α₀ α₁ α₂ : linkOrbit α}
    {c₁ c₂ : G.ConnectedComponent} {p₁ : compColorImage α c₁} {p₂ : compColorImage α c₂}
    {b₁ d₁ b₂ d₂ : Fin k}
    (hp : (⟨c₁, p₁⟩ : Σ c, compColorImage α c) ≠ ⟨c₂, p₂⟩)
    (hcomm : c₁ = c₂ → d₁ ≠ d₂)
    (h₁ : HasLLGEdgeLabel α α₀ α₁ c₁ p₁ b₁ d₁)
    (h₂ : HasLLGEdgeLabel α α₀ α₂ c₂ p₂ b₂ d₂) :
    ¬ (linkGraph α).Adj α₁ α₂ ∧
    ∃ β : linkOrbit α,
      β ≠ α₀ ∧
      HasLLGEdgeLabel α α₁ β c₂ p₂ b₂ d₂ ∧
      HasLLGEdgeLabel α β α₂ c₁ p₁ d₁ b₁ ∧
      ∀ ζ : linkOrbit α, ζ ≠ α₀ → (linkGraph α).Adj α₁ ζ → (linkGraph α).Adj ζ α₂ → ζ = β := by
  have h1d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₁
  have h2d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₂
  have hα₁_2 : partColor α α₁.1 c₂ p₂ = b₂ :=
    (partColor_eq_of_edge_other_local h₁ hp.symm).symm.trans h2d.2.1
  have hα₂_1 : partColor α α₂.1 c₁ p₁ = b₁ :=
    (partColor_eq_of_edge_other_local h₂ hp).symm.trans h1d.2.1
  have hnadj : ¬ (linkGraph α).Adj α₁ α₂ := by
    intro hadj
    obtain ⟨q, _, huniq⟩ := linkGraph_adj.mp hadj
    have hq1 : (⟨c₁, p₁⟩ : Σ c, compColorImage α c) = q :=
      huniq ⟨c₁, p₁⟩ (by dsimp only; rw [h1d.2.2.1, hα₂_1]; exact h1d.2.2.2.1.symm)
    have hq2 : (⟨c₂, p₂⟩ : Σ c, compColorImage α c) = q :=
      huniq ⟨c₂, p₂⟩ (by dsimp only; rw [hα₁_2, h2d.2.2.1]; exact h2d.2.2.2.1)
    exact hp (hq1.trans hq2.symm)
  have hd₂_unused : ∀ a : compColorImage α c₂, partColor α α₁.1 c₂ a ≠ d₂ := by
    intro a ha
    by_cases hqa : (⟨c₂, a⟩ : Σ c, compColorImage α c) = ⟨c₁, p₁⟩
    · obtain ⟨hc, hpa⟩ := Sigma.ext_iff.mp hqa
      subst hc
      obtain rfl : a = p₁ := eq_of_heq hpa
      exact hcomm rfl (h1d.2.2.1.symm.trans ha)
    · have hα₀a : partColor α α₀.1 c₂ a = d₂ :=
        (partColor_eq_of_edge_other_local h₁ hqa).trans ha
      have hnot := notMem_compColorImage_of_hasLLGEdgeLabel h₂
      obtain ⟨v, hv, hαv⟩ := mem_compColorImage.mp a.2
      exact hnot (mem_compColorImage.mpr
        ⟨v, hv, (partColor_eq_of_areEquivalent α₀.2 hv hαv).symm.trans hα₀a⟩)
  obtain ⟨β, hβ_lab, hβ_p2, hβ_other⟩ := update_partColor_in_linkOrbit α₁ c₂ p₂ hd₂_unused
  rw [hα₁_2] at hβ_lab
  have hβne : β ≠ α₀ := by
    intro h
    have h1 := hβ_p2
    rw [h, h2d.2.1] at h1
    exact h2d.2.2.2.1 h1
  have hβ_p1 : partColor α β.1 c₁ p₁ = d₁ := (hβ_other ⟨c₁, p₁⟩ hp).trans h1d.2.2.1
  have hβ_α₂ : HasLLGEdgeLabel α β α₂ c₁ p₁ d₁ b₁ := by
    have hother : ∀ q : Σ c, compColorImage α c, q ≠ ⟨c₁, p₁⟩ →
        partColor α β.1 q.1 q.2 = partColor α α₂.1 q.1 q.2 := by
      intro q hq1
      by_cases hq2 : q = ⟨c₂, p₂⟩
      · subst hq2
        exact hβ_p2.trans h2d.2.2.1.symm
      · exact (hβ_other q hq2).trans
          ((partColor_eq_of_edge_other_local h₁ hq1).symm.trans
            (partColor_eq_of_edge_other_local h₂ hq2))
    have hadj : (linkGraph α).Adj β α₂ :=
      linkGraph_adj.mpr ⟨⟨c₁, p₁⟩, by dsimp only; rw [hβ_p1, hα₂_1]; exact h1d.2.2.2.1.symm,
        fun q hq ↦ by_contra fun hne ↦ hq (hother q hne)⟩
    exact (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mpr
      ⟨hadj, hβ_p1, hα₂_1, h1d.2.2.2.1.symm, hother⟩
  refine ⟨hnadj, β, hβne, hβ_lab, hβ_α₂, fun ζ hζne h₁ζ hζ₂ ↦ ?_⟩
  obtain ⟨c', p', h1ζ_lab⟩ := hasLLGEdgeLabel_exists_of_adj h₁ζ
  obtain ⟨c'', p'', hζ2_lab⟩ := hasLLGEdgeLabel_exists_of_adj hζ₂
  have hq_mem : ∀ q : Σ c, compColorImage α c,
      partColor α α₁.1 q.1 q.2 ≠ partColor α α₂.1 q.1 q.2 →
      q = ⟨c', p'⟩ ∨ q = ⟨c'', p''⟩ := fun q hq ↦ by
    by_contra hnot
    push Not at hnot
    exact hq ((partColor_eq_of_edge_other_local h1ζ_lab hnot.1).trans
      (partColor_eq_of_edge_other_local hζ2_lab hnot.2))
  have hq1_diff : partColor α α₁.1 c₁ p₁ ≠ partColor α α₂.1 c₁ p₁ := by
    rw [h1d.2.2.1, hα₂_1]; exact h1d.2.2.2.1.symm
  have hq2_diff : partColor α α₁.1 c₂ p₂ ≠ partColor α α₂.1 c₂ p₂ := by
    rw [hα₁_2, h2d.2.2.1]; exact h2d.2.2.2.1
  rcases hq_mem ⟨c₁, p₁⟩ hq1_diff with h1a | h1b <;>
    rcases hq_mem ⟨c₂, p₂⟩ hq2_diff with h2a | h2b
  · exact False.elim (hp (h1a.trans h2a.symm))
  · exfalso
    apply hζne
    refine linkOrbit_ext_local fun c a ↦ ?_
    by_cases hq1 : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₁, p₁⟩
    · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hq1
      obtain rfl : a = p₁ := eq_of_heq ha
      have hnot2 : (⟨c, a⟩ : Σ x, compColorImage α x) ≠ ⟨c'', p''⟩ := fun h ↦
        hp (h.trans h2b.symm)
      exact (partColor_eq_of_edge_other_local hζ2_lab hnot2).trans hα₂_1 |>.trans h1d.2.1.symm
    · have hnot1 : (⟨c, a⟩ : Σ x, compColorImage α x) ≠ ⟨c', p'⟩ := fun h ↦
        hq1 (h.trans h1a.symm)
      exact (partColor_eq_of_edge_other_local h1ζ_lab hnot1).symm.trans
        (partColor_eq_of_edge_other_local h₁ hq1).symm
  · refine linkOrbit_ext_local fun c a ↦ ?_
    by_cases hq2 : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₂, p₂⟩
    · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hq2
      obtain rfl : a = p₂ := eq_of_heq ha
      have hnot1 : (⟨c, a⟩ : Σ x, compColorImage α x) ≠ ⟨c'', p''⟩ := fun h ↦
        hp (h1b.trans h.symm)
      exact (partColor_eq_of_edge_other_local hζ2_lab hnot1).trans
        (h2d.2.2.1.trans hβ_p2.symm)
    · have hnot2 : (⟨c, a⟩ : Σ x, compColorImage α x) ≠ ⟨c', p'⟩ := fun h ↦
        hq2 (h.trans h2a.symm)
      exact (partColor_eq_of_edge_other_local h1ζ_lab hnot2).symm.trans (hβ_other ⟨c, a⟩ hq2).symm
  · exact False.elim (hp (h1b.trans h2b.symm))

/-- Core form of hexagon label propagation (`lem:hexagons-in-linked-graph`) starting from
`HasLLGEdgeLabel` hypotheses for `α₀ → α₁` and `α₀ → α₂` targeting the same free color `d` on
component `c`. -/
theorem lem_hexagons_in_linked_graph_of_labels [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {α₀ α₁ α₂ : linkOrbit α}
    {c : G.ConnectedComponent} {p₁ p₂ : compColorImage α c} {b₁ b₂ d : Fin k}
    {Q₁ Q₂ : Set W} {c₁ c₂ c₃ : Fin χ'}
    (hp : p₁ ≠ p₂)
    (hlab₁ : HasLLGEdgeLabel α α₀ α₁ c p₁ b₁ d)
    (hlab₂ : HasLLGEdgeLabel α α₀ α₂ c p₂ b₂ d)
    (h₁ : HasLLGPrimeEdgeLabel iso α α₀ α₁ Q₁ c₁ c₃)
    (h₂ : HasLLGPrimeEdgeLabel iso α α₀ α₂ Q₂ c₂ c₃) :
    ∃ β γ δ : linkOrbit α,
      IsClosedNeighborhoodAvoidingLength4Path (linkGraph α) α₀ α₁ α₂ β γ δ ∧
      HasLLGPrimeEdgeLabel iso α α₁ β Q₂ c₂ c₁ ∧
      HasLLGPrimeEdgeLabel iso α β γ Q₁ c₃ c₂ ∧
      HasLLGPrimeEdgeLabel iso α γ δ Q₂ c₁ c₃ ∧
      HasLLGPrimeEdgeLabel iso α δ α₂ Q₁ c₂ c₁ ∧
      ∀ β' γ' δ' : linkOrbit α,
        IsClosedNeighborhoodAvoidingLength4Path (linkGraph α) α₀ α₁ α₂ β' γ' δ' →
          (β', γ', δ') = (β, γ, δ) := by
  obtain ⟨β, γ, δ, hpath, l_α₁β, l_βγ, l_γδ, l_δα₂⟩ :=
    exists_length4Path_of_same_target hp (hasLLGEdgeLabel_symm hlab₁) hlab₂
  obtain ⟨_, _, _, _, huniq⟩ :=
    unique_length4Path hp (hasLLGEdgeLabel_symm hlab₁) hlab₂ hpath
  have l_α₁α₀ := hasLLGEdgeLabel_symm hlab₁
  have l_βα₁ := hasLLGEdgeLabel_symm l_α₁β
  have l_γβ := hasLLGEdgeLabel_symm l_βγ
  have l_δγ := hasLLGEdgeLabel_symm l_γδ
  have l_α₂α₀ := hasLLGEdgeLabel_symm hlab₂
  have l_α₂δ := hasLLGEdgeLabel_symm l_δα₂
  obtain ⟨Wset, cW, c1W, h_α₁β⟩ :=
    hasLLGPrimeEdgeLabel_exists_of_adj hk iso hα ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp l_α₁β).1
  obtain ⟨Xset, aX, bX, h_βγ⟩ :=
    hasLLGPrimeEdgeLabel_exists_of_adj hk iso hα ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp l_βγ).1
  obtain ⟨Yset, aY, bY, h_γδ⟩ :=
    hasLLGPrimeEdgeLabel_exists_of_adj hk iso hα ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp l_γδ).1
  obtain ⟨Zset, aZ, bZ, h_δα₂⟩ :=
    hasLLGPrimeEdgeLabel_exists_of_adj hk iso hα ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp l_δα₂).1
  have hQ₁_fin := set_finite_of_hasLLGPrimeEdgeLabel hk iso hα hlab₁ h₁
  have hQ₂_fin := set_finite_of_hasLLGPrimeEdgeLabel hk iso hα hlab₂ h₂
  have hW_fin := set_finite_of_hasLLGPrimeEdgeLabel hk iso hα l_α₁β h_α₁β
  have hX_fin := set_finite_of_hasLLGPrimeEdgeLabel hk iso hα l_βγ h_βγ
  have hY_fin := set_finite_of_hasLLGPrimeEdgeLabel hk iso hα l_γδ h_γδ
  have hZ_fin := set_finite_of_hasLLGPrimeEdgeLabel hk iso hα l_δα₂ h_δα₂
  obtain ⟨hdisj_Q1Q2, hc12, _, hc13, hc23⟩ :=
    same_free_color_in_G' hk iso hα hp hlab₁ hlab₂ h₁ h₂
  obtain ⟨hdisj_Q1W, hc3W, hc1W_eq, _, hcW1⟩ :=
    same_free_color_in_G' hk iso hα hp l_α₁α₀ l_α₁β (hasLLGPrimeEdgeLabel_symm h₁) h_α₁β
  subst hc1W_eq
  obtain ⟨hdisj_WX, hc1aX, hbX_eq, _, haXcW⟩ :=
    same_free_color_in_G' hk iso hα hp.symm l_βα₁ l_βγ (hasLLGPrimeEdgeLabel_symm h_α₁β) h_βγ
  subst hbX_eq
  obtain ⟨hdisj_XY, hcWaY, hbY_eq, _, haYaX⟩ :=
    same_free_color_in_G' hk iso hα hp l_γβ l_γδ (hasLLGPrimeEdgeLabel_symm h_βγ) h_γδ
  subst hbY_eq
  obtain ⟨hdisj_YZ, haXaZ, hbZ_eq, _, haZaY⟩ :=
    same_free_color_in_G' hk iso hα hp.symm l_δγ l_δα₂ (hasLLGPrimeEdgeLabel_symm h_γδ) h_δα₂
  subst hbZ_eq
  obtain ⟨hdisj_Q2Z, hc3aY, haZ_eq, _, haYc2⟩ :=
    same_free_color_in_G' hk iso hα hp.symm l_α₂α₀ l_α₂δ
      (hasLLGPrimeEdgeLabel_symm h₂) (hasLLGPrimeEdgeLabel_symm h_δα₂)
  have h1d := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₁
  have h2d := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₂
  have hWd := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h_α₁β
  have hXd := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h_βγ
  have hYd := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h_γδ
  have hZd := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h_δα₂
  have hQ2_sub_WY : ∀ w ∈ Q₂, w ∈ Wset ∧ w ∈ Yset ∧ aY = c₁ ∧ aX = c₃ := by
    intro w hwQ2
    have hw_not_Q1 : w ∉ Q₁ := Set.disjoint_right.mp hdisj_Q1Q2 hwQ2
    have hw_not_Z : w ∉ Zset := Set.disjoint_left.mp hdisj_Q2Z hwQ2
    have hα₁w : iso α₁.1 w = c₂ := (h1d.2.2.2.2 w hw_not_Q1).symm.trans (h2d.2.2.2.1 w hwQ2).1
    have hδw : iso δ.1 w = c₃ := (hZd.2.2.2.2 w hw_not_Z).trans (h2d.2.2.2.1 w hwQ2).2
    by_cases hwW : w ∈ Wset
    · have hβw : iso β.1 w = c₁ := (hWd.2.2.2.1 w hwW).2
      have hw_not_X : w ∉ Xset := Set.disjoint_left.mp hdisj_WX hwW
      have hγw : iso γ.1 w = c₁ := (hXd.2.2.2.2 w hw_not_X).symm.trans hβw
      have hwY : w ∈ Yset := by
        by_contra hw_not_Y
        exact hc13 (hγw.symm.trans ((hYd.2.2.2.2 w hw_not_Y).trans hδw))
      exact ⟨hwW, hwY, (hYd.2.2.2.1 w hwY).1.symm.trans hγw,
        (hYd.2.2.2.1 w hwY).2.symm.trans hδw⟩
    · exfalso
      have hβw : iso β.1 w = c₂ := (hWd.2.2.2.2 w hwW).symm.trans hα₁w
      by_cases hwX : w ∈ Xset
      · have hw_not_Y : w ∉ Yset := Set.disjoint_left.mp hdisj_XY hwX
        have hγw : iso γ.1 w = cW := (hXd.2.2.2.1 w hwX).2
        have hcW_eq_c3 : cW = c₃ := hγw.symm.trans ((hYd.2.2.2.2 w hw_not_Y).trans hδw)
        exact hc3W hcW_eq_c3.symm
      · have hγw : iso γ.1 w = c₂ := (hXd.2.2.2.2 w hwX).symm.trans hβw
        have hwY : w ∈ Yset := by
          by_contra hw_not_Y
          exact hc23 (hγw.symm.trans ((hYd.2.2.2.2 w hw_not_Y).trans hδw))
        have haY_eq_c2 : aY = c₂ := (hYd.2.2.2.1 w hwY).1.symm.trans hγw
        exact haYc2 haY_eq_c2
  have hQ2_sub_W : Q₂ ⊆ Wset := fun w hw ↦ (hQ2_sub_WY w hw).1
  have hQ2_sub_Y : Q₂ ⊆ Yset := fun w hw ↦ (hQ2_sub_WY w hw).2.1
  have hW_eq_Q2 : Wset = Q₂ :=
    (Set.eq_of_subset_of_ncard_le hQ2_sub_W (by rw [hW_fin.2, hQ₂_fin.2]) hW_fin.1).symm
  have hY_eq_Q2 : Yset = Q₂ :=
    (Set.eq_of_subset_of_ncard_le hQ2_sub_Y (by rw [hY_fin.2, hQ₂_fin.2]) hY_fin.1).symm
  obtain ⟨w₀, hw₀⟩ := h2d.2.1
  have haY_eq : aY = c₁ := (hQ2_sub_WY w₀ hw₀).2.2.1
  have haX_eq : aX = c₃ := (hQ2_sub_WY w₀ hw₀).2.2.2
  have hcW_eq : cW = c₂ := by
    have hw₀W : w₀ ∈ Wset := hW_eq_Q2.symm ▸ hw₀
    have hw₀_not_Q1 : w₀ ∉ Q₁ := Set.disjoint_right.mp hdisj_Q1Q2 hw₀
    have hα₁w₀ : iso α₁.1 w₀ = c₂ :=
      (h1d.2.2.2.2 w₀ hw₀_not_Q1).symm.trans (h2d.2.2.2.1 w₀ hw₀).1
    exact (hWd.2.2.2.1 w₀ hw₀W).1.symm.trans hα₁w₀
  have hQ1_sub_X : Q₁ ⊆ Xset := by
    intro w hwQ1
    have hw_not_W : w ∉ Wset := Set.disjoint_left.mp hdisj_Q1W hwQ1
    have hw_not_Q2 : w ∉ Q₂ := Set.disjoint_left.mp hdisj_Q1Q2 hwQ1
    have hw_not_Y : w ∉ Yset := hY_eq_Q2.symm ▸ hw_not_Q2
    have hβw : iso β.1 w = c₃ := (hWd.2.2.2.2 w hw_not_W).symm.trans (h1d.2.2.2.1 w hwQ1).2
    have hα₂w : iso α₂.1 w = c₁ := (h2d.2.2.2.2 w hw_not_Q2).symm.trans (h1d.2.2.2.1 w hwQ1).1
    by_contra hw_not_X
    have hγw : iso γ.1 w = c₃ := (hXd.2.2.2.2 w hw_not_X).symm.trans hβw
    have hδw : iso δ.1 w = c₃ := (hYd.2.2.2.2 w hw_not_Y).symm.trans hγw
    have hwZ : w ∈ Zset := by
      by_contra hw_not_Z
      exact hc13 (hα₂w.symm.trans ((hZd.2.2.2.2 w hw_not_Z).symm.trans hδw))
    have hδw2 : iso δ.1 w = c₂ := (hZd.2.2.2.1 w hwZ).1.trans haZ_eq.symm
    exact hc23 (hδw2.symm.trans hδw)
  have hX_eq_Q1 : Xset = Q₁ :=
    (Set.eq_of_subset_of_ncard_le hQ1_sub_X (by rw [hX_fin.2, hQ₁_fin.2]) hX_fin.1).symm
  have hQ1_sub_Z : Q₁ ⊆ Zset := by
    intro w hwQ1
    have hwX : w ∈ Xset := hX_eq_Q1.symm ▸ hwQ1
    have hw_not_Q2 : w ∉ Q₂ := Set.disjoint_left.mp hdisj_Q1Q2 hwQ1
    have hw_not_Y : w ∉ Yset := hY_eq_Q2.symm ▸ hw_not_Q2
    have hγw : iso γ.1 w = c₂ := (hXd.2.2.2.1 w hwX).2.trans hcW_eq
    have hδw : iso δ.1 w = c₂ := (hYd.2.2.2.2 w hw_not_Y).symm.trans hγw
    have hα₂w : iso α₂.1 w = c₁ := (h2d.2.2.2.2 w hw_not_Q2).symm.trans (h1d.2.2.2.1 w hwQ1).1
    by_contra hw_not_Z
    exact hc12 (hα₂w.symm.trans ((hZd.2.2.2.2 w hw_not_Z).symm.trans hδw))
  have hZ_eq_Q1 : Zset = Q₁ :=
    (Set.eq_of_subset_of_ncard_le hQ1_sub_Z (by rw [hZ_fin.2, hQ₁_fin.2]) hZ_fin.1).symm
  subst hW_eq_Q2 hY_eq_Q2 hX_eq_Q1 hZ_eq_Q1 hcW_eq haX_eq haY_eq
  rw [← haZ_eq] at h_δα₂
  exact ⟨β, γ, δ, hpath, h_α₁β, h_βγ, h_γδ, h_δα₂, fun β' γ' δ' h' ↦ (huniq β' γ' δ' h').symm⟩

/-- Hexagon label propagation (`lem:hexagons-in-linked-graph`): given `α₀ ↔[c₁ Q₁ c₃] α₁` and
`α₀ ↔[c₂ Q₂ c₃] α₂` in `L'_{[α]}` with `α₁ ≠ α₂` non-adjacent and sharing `α₀` as their only
common neighbor, there is a unique closed-neighborhood-avoiding `6`-cycle extending `α₁ - α₀ - α₂`,
and its edge labels in `L'_{[α]}` alternate on `Q₁` and `Q₂` among `{c₁, c₂, c₃}`. -/
theorem lem_hexagons_in_linked_graph [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {α₀ α₁ α₂ : linkOrbit α}
    {Q₁ Q₂ : Set W} {c₁ c₂ c₃ : Fin χ'}
    (h₁₂_ne : α₁ ≠ α₂)
    (h_nadj : ¬ (linkGraph α).Adj α₁ α₂)
    (h_only : ∀ ζ : linkOrbit α, (linkGraph α).Adj α₁ ζ → (linkGraph α).Adj ζ α₂ → ζ = α₀)
    (h₁ : HasLLGPrimeEdgeLabel iso α α₀ α₁ Q₁ c₁ c₃)
    (h₂ : HasLLGPrimeEdgeLabel iso α α₀ α₂ Q₂ c₂ c₃) :
    ∃ β γ δ : linkOrbit α,
      IsClosedNeighborhoodAvoidingLength4Path (linkGraph α) α₀ α₁ α₂ β γ δ ∧
      HasLLGPrimeEdgeLabel iso α α₁ β Q₂ c₂ c₁ ∧
      HasLLGPrimeEdgeLabel iso α β γ Q₁ c₃ c₂ ∧
      HasLLGPrimeEdgeLabel iso α γ δ Q₂ c₁ c₃ ∧
      HasLLGPrimeEdgeLabel iso α δ α₂ Q₁ c₂ c₁ ∧
      ∀ β' γ' δ' : linkOrbit α,
        IsClosedNeighborhoodAvoidingLength4Path (linkGraph α) α₀ α₁ α₂ β' γ' δ' →
          (β', γ', δ') = (β, γ, δ) := by
  have hadj₁ := ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₁).1
  have hadj₂ := ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₂).1
  obtain ⟨c₁G, p₁, hlab₁⟩ := hasLLGEdgeLabel_exists_of_adj hadj₁
  obtain ⟨c₂G, p₂, hlab₂⟩ := hasLLGEdgeLabel_exists_of_adj hadj₂
  have h1d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab₁
  have h2d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab₂
  have hp_ne : (⟨c₁G, p₁⟩ : Σ c, compColorImage α c) ≠ ⟨c₂G, p₂⟩ := by
    intro heq
    obtain ⟨rfl, hp_eq⟩ := Sigma.ext_iff.mp heq
    obtain rfl : p₁ = p₂ := eq_of_heq hp_eq
    by_cases hd : partColor α α₁.1 c₁G p₁ = partColor α α₂.1 c₁G p₁
    · apply h₁₂_ne
      refine linkOrbit_ext_local fun c a ↦ ?_
      by_cases hq : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₁G, p₁⟩
      · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hq
        obtain rfl : a = p₁ := eq_of_heq ha
        exact hd
      · exact (partColor_eq_of_edge_other_local hlab₁ hq).symm.trans
          (partColor_eq_of_edge_other_local hlab₂ hq)
    · apply h_nadj
      refine linkGraph_adj.mpr ⟨⟨c₁G, p₁⟩, hd, fun q hq ↦ by_contra fun hne ↦ hq ?_⟩
      exact (partColor_eq_of_edge_other_local hlab₁ hne).symm.trans
        (partColor_eq_of_edge_other_local hlab₂ hne)
  have hc_eq : c₁G = c₂G := by
    by_contra hc_ne
    obtain ⟨_, β, hβne, hβ₁, hβ₂, _⟩ :=
      exists_common_neighbor_of_commuting_edges hp_ne (fun h ↦ False.elim (hc_ne h)) hlab₁ hlab₂
    exact hβne (h_only β ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hβ₁).1
      ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hβ₂).1)
  subst hc_eq
  have hp : p₁ ≠ p₂ := fun h ↦ hp_ne (congrArg (Sigma.mk c₁G) h)
  have hd_eq : partColor α α₁.1 c₁G p₁ = partColor α α₂.1 c₁G p₂ := by
    by_contra hd_ne
    obtain ⟨_, β, hβne, hβ₁, hβ₂, _⟩ :=
      exists_common_neighbor_of_commuting_edges hp_ne (fun _ ↦ hd_ne) hlab₁ hlab₂
    exact hβne (h_only β ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hβ₁).1
      ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hβ₂).1)
  rw [← hd_eq] at hlab₂
  exact lem_hexagons_in_linked_graph_of_labels hk iso hα hp hlab₁ hlab₂ h₁ h₂

private lemma four_cycle_labels_of_commuting [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {α₀ α₁ α₂ : linkOrbit α}
    {c₁G c₂G : G.ConnectedComponent}
    {p₁ : compColorImage α c₁G} {p₂ : compColorImage α c₂G}
    {b₁ d₁ b₂ d₂ : Fin k}
    {Q₁ Q₂ : Set W} {c₁ c₂ c₃ c₄ : Fin χ'}
    (hp : (⟨c₁G, p₁⟩ : Σ c, compColorImage α c) ≠ ⟨c₂G, p₂⟩)
    (hcomm : c₁G = c₂G → d₁ ≠ d₂)
    (hdisj : Disjoint Q₁ Q₂)
    (hlab₁ : HasLLGEdgeLabel α α₀ α₁ c₁G p₁ b₁ d₁)
    (hlab₂ : HasLLGEdgeLabel α α₀ α₂ c₂G p₂ b₂ d₂)
    (h₁ : HasLLGPrimeEdgeLabel iso α α₀ α₁ Q₁ c₁ c₃)
    (h₂ : HasLLGPrimeEdgeLabel iso α α₀ α₂ Q₂ c₂ c₄) :
    ¬ (linkGraph α).Adj α₁ α₂ ∧
    ∃ β : linkOrbit α,
      β ≠ α₀ ∧
      HasLLGPrimeEdgeLabel iso α α₁ β Q₂ c₂ c₄ ∧
      HasLLGPrimeEdgeLabel iso α β α₂ Q₁ c₃ c₁ ∧
      ∀ ζ : linkOrbit α, ζ ≠ α₀ → (linkGraph α).Adj α₁ ζ → (linkGraph α).Adj ζ α₂ → ζ = β := by
  obtain ⟨hnadj, β, hβne, l_α₁β, l_βα₂, huniq⟩ :=
    exists_common_neighbor_of_commuting_edges hp hcomm hlab₁ hlab₂
  obtain ⟨Xset, aX, bX, h_α₁β⟩ :=
    hasLLGPrimeEdgeLabel_exists_of_adj hk iso hα ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp l_α₁β).1
  obtain ⟨Yset, aY, bY, h_βα₂⟩ :=
    hasLLGPrimeEdgeLabel_exists_of_adj hk iso hα ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp l_βα₂).1
  have hQ₁_fin := set_finite_of_hasLLGPrimeEdgeLabel hk iso hα hlab₁ h₁
  have hQ₂_fin := set_finite_of_hasLLGPrimeEdgeLabel hk iso hα hlab₂ h₂
  have hX_fin := set_finite_of_hasLLGPrimeEdgeLabel hk iso hα l_α₁β h_α₁β
  have hY_fin := set_finite_of_hasLLGPrimeEdgeLabel hk iso hα l_βα₂ h_βα₂
  have hdisj_Q1X : Disjoint Q₁ Xset := by
    by_cases hc : c₁G = c₂G
    · subst hc
      have hp' : p₁ ≠ p₂ := fun h ↦ hp (congrArg (Sigma.mk c₁G) h)
      have hb1_ne_d2 : b₁ ≠ d₂ := by
        intro heq
        have hnot := notMem_compColorImage_of_hasLLGEdgeLabel hlab₂
        obtain ⟨v, hv, hαv⟩ := mem_compColorImage.mp p₁.2
        have hα₀v : α₀.1 v = d₂ :=
          (partColor_eq_of_areEquivalent α₀.2 hv hαv).symm.trans
            (((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab₁).2.1.trans heq)
        exact hnot (mem_compColorImage.mpr ⟨v, hv, hα₀v⟩)
      exact (diff_free_color_in_G' hk iso hα hp' hb1_ne_d2
        (hasLLGEdgeLabel_symm hlab₁) l_α₁β (hasLLGPrimeEdgeLabel_symm h₁) h_α₁β).1
    · exact cross_comp_disjoint_in_G' hk iso hα hc
        (hasLLGEdgeLabel_symm hlab₁) l_α₁β (hasLLGPrimeEdgeLabel_symm h₁) h_α₁β
  have h1d := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₁
  have h2d := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₂
  have hXd := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h_α₁β
  have hYd := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h_βα₂
  have hsub_union : Q₁ ∪ Q₂ ⊆ Xset ∪ Yset := by
    rintro w (hw1 | hw2)
    · have hw_not_2 : w ∉ Q₂ := Set.disjoint_left.mp hdisj hw1
      have hα₁w : iso α₁.1 w = c₃ := (h1d.2.2.2.1 w hw1).2
      have hα₂w : iso α₂.1 w = c₁ := (h2d.2.2.2.2 w hw_not_2).symm.trans (h1d.2.2.2.1 w hw1).1
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      exact h1d.2.2.1 (hα₂w.symm.trans
        ((hYd.2.2.2.2 w hnot.2).symm.trans ((hXd.2.2.2.2 w hnot.1).symm.trans hα₁w)))
    · have hw_not_1 : w ∉ Q₁ := Set.disjoint_right.mp hdisj hw2
      have hα₁w : iso α₁.1 w = c₂ := (h1d.2.2.2.2 w hw_not_1).symm.trans (h2d.2.2.2.1 w hw2).1
      have hα₂w : iso α₂.1 w = c₄ := (h2d.2.2.2.1 w hw2).2
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      exact h2d.2.2.1 (hα₁w.symm.trans
        ((hXd.2.2.2.2 w hnot.1).trans ((hYd.2.2.2.2 w hnot.2).trans hα₂w)))
  have hcard_le : (Xset ∪ Yset).ncard ≤ (Q₁ ∪ Q₂).ncard := by
    calc (Xset ∪ Yset).ncard
      _ ≤ Xset.ncard + Yset.ncard := Set.ncard_union_le Xset Yset
      _ = Q₂.ncard + Q₁.ncard := by rw [hX_fin.2, hQ₂_fin.2, hY_fin.2, hQ₁_fin.2]
      _ = Q₁.ncard + Q₂.ncard := Nat.add_comm _ _
      _ = (Q₁ ∪ Q₂).ncard := (Set.ncard_union_eq hdisj hQ₁_fin.1 hQ₂_fin.1).symm
  have hunion_eq : Q₁ ∪ Q₂ = Xset ∪ Yset :=
    Set.eq_of_subset_of_ncard_le hsub_union hcard_le (hX_fin.1.union hY_fin.1)
  have hX_sub_Q2 : Xset ⊆ Q₂ := by
    intro w hwX
    have hwU : w ∈ Q₁ ∪ Q₂ := hunion_eq.symm ▸ Or.inl hwX
    rcases hwU with hw1 | hw2
    · exact False.elim (Set.disjoint_left.mp hdisj_Q1X hw1 hwX)
    · exact hw2
  have hX_eq_Q2 : Xset = Q₂ :=
    Set.eq_of_subset_of_ncard_le hX_sub_Q2 (by rw [hX_fin.2, hQ₂_fin.2]) hQ₂_fin.1
  have hQ1_sub_Y : Q₁ ⊆ Yset := by
    intro w hw1
    have hwU : w ∈ Xset ∪ Yset := hunion_eq ▸ Or.inl hw1
    rcases hwU with hwX | hwY
    · exact False.elim (Set.disjoint_left.mp hdisj_Q1X hw1 hwX)
    · exact hwY
  have hY_eq_Q1 : Yset = Q₁ :=
    (Set.eq_of_subset_of_ncard_le hQ1_sub_Y (by rw [hY_fin.2, hQ₁_fin.2]) hY_fin.1).symm
  rcases hX_eq_Q2.symm with rfl
  rcases hY_eq_Q1.symm with rfl
  obtain ⟨w₂, hw₂⟩ := h2d.2.1
  have hw₂_not_Q1 : w₂ ∉ Q₁ := Set.disjoint_right.mp hdisj hw₂
  have haX_eq : aX = c₂ :=
    (hXd.2.2.2.1 w₂ hw₂).1.symm.trans
      ((h1d.2.2.2.2 w₂ hw₂_not_Q1).symm.trans (h2d.2.2.2.1 w₂ hw₂).1)
  have hbX_eq : bX = c₄ :=
    (hXd.2.2.2.1 w₂ hw₂).2.symm.trans
      ((hYd.2.2.2.2 w₂ hw₂_not_Q1).trans (h2d.2.2.2.1 w₂ hw₂).2)
  obtain ⟨w₁, hw₁⟩ := h1d.2.1
  have hw₁_not_Q2 : w₁ ∉ Q₂ := Set.disjoint_left.mp hdisj hw₁
  have haY_eq : aY = c₃ :=
    (hYd.2.2.2.1 w₁ hw₁).1.symm.trans
      ((hXd.2.2.2.2 w₁ hw₁_not_Q2).symm.trans (h1d.2.2.2.1 w₁ hw₁).2)
  have hbY_eq : bY = c₁ :=
    (hYd.2.2.2.1 w₁ hw₁).2.symm.trans
      ((h2d.2.2.2.2 w₁ hw₁_not_Q2).symm.trans (h1d.2.2.2.1 w₁ hw₁).1)
  subst haX_eq hbX_eq haY_eq hbY_eq
  exact ⟨hnadj, β, hβne, h_α₁β, h_βα₂, huniq⟩

/-- Square/triangle cycle label propagation (`lem:squares-in-linked-graph`, part 1): given
`α₀ ↔[c₁ Q₁ c₃] α₁` and `α₀ ↔[c₂ Q₂ c₄] α₂` in `L'_{[α]}` with `Disjoint Q₁ Q₂` and `c₃ ≠ c₄`
(in particular when `c₁, c₂, c₃, c₄` are all distinct), there is a unique induced `4`-cycle
extending `α₁ - α₀ - α₂`, with labels `α₁ ↔[c₂ Q₂ c₄] β ↔[c₃ Q₁ c₁] α₂`. -/
theorem lem_squares_in_linked_graph_part1 [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {α₀ α₁ α₂ : linkOrbit α}
    {Q₁ Q₂ : Set W} {c₁ c₂ c₃ c₄ : Fin χ'}
    (hdisj : Disjoint Q₁ Q₂) (hc₃₄ : c₃ ≠ c₄)
    (h₁ : HasLLGPrimeEdgeLabel iso α α₀ α₁ Q₁ c₁ c₃)
    (h₂ : HasLLGPrimeEdgeLabel iso α α₀ α₂ Q₂ c₂ c₄) :
    ¬ (linkGraph α).Adj α₁ α₂ ∧
    ∃ β : linkOrbit α,
      β ≠ α₀ ∧
      HasLLGPrimeEdgeLabel iso α α₁ β Q₂ c₂ c₄ ∧
      HasLLGPrimeEdgeLabel iso α β α₂ Q₁ c₃ c₁ ∧
      ∀ ζ : linkOrbit α, ζ ≠ α₀ → (linkGraph α).Adj α₁ ζ → (linkGraph α).Adj ζ α₂ → ζ = β := by
  have hadj₁ := ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₁).1
  have hadj₂ := ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₂).1
  obtain ⟨c₁G, p₁, hlab₁⟩ := hasLLGEdgeLabel_exists_of_adj hadj₁
  obtain ⟨c₂G, p₂, hlab₂⟩ := hasLLGEdgeLabel_exists_of_adj hadj₂
  have hp : (⟨c₁G, p₁⟩ : Σ c, compColorImage α c) ≠ ⟨c₂G, p₂⟩ := by
    intro heq
    obtain ⟨rfl, hp_eq⟩ := Sigma.ext_iff.mp heq
    obtain rfl : p₁ = p₂ := eq_of_heq hp_eq
    obtain ⟨hQ₁, _⟩ := hypercube_to_part_change hk iso hα hlab₁ h₁
    obtain ⟨hQ₂, _⟩ := hypercube_to_part_change hk iso hα hlab₂ h₂
    obtain ⟨w, hw⟩ := ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₁).2.1
    exact Set.disjoint_left.mp hdisj hw (hQ₂.symm ▸ hQ₁ ▸ hw)
  have hcomm : c₁G = c₂G → partColor α α₁.1 c₁G p₁ ≠ partColor α α₂.1 c₂G p₂ := by
    rintro rfl hd
    have hp' : p₁ ≠ p₂ := fun h ↦ hp (congrArg (Sigma.mk c₁G) h)
    rw [← hd] at hlab₂
    exact hc₃₄ (same_free_color_in_G' hk iso hα hp' hlab₁ hlab₂ h₁ h₂).2.2.1
  exact four_cycle_labels_of_commuting hk iso hα hp hcomm hdisj hlab₁ hlab₂ h₁ h₂

/-- Square/triangle cycle label propagation (`lem:squares-in-linked-graph`, part 2): given
`α₀ ↔[c₁ Q₁ c₃] α₁` and `α₀ ↔[c₁ Q₁ c₄] α₂` in `L'_{[α]}` with `c₃ ≠ c₄`, the vertices
`α₀, α₁, α₂` form a `3`-cycle with labels `α₁ ↔[c₃ Q₁ c₄] α₂ ↔[c₄ Q₁ c₁] α₀`. -/
theorem lem_squares_in_linked_graph_part2 [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {α₀ α₁ α₂ : linkOrbit α}
    {Q₁ : Set W} {c₁ c₃ c₄ : Fin χ'}
    (hc₃₄ : c₃ ≠ c₄)
    (h₁ : HasLLGPrimeEdgeLabel iso α α₀ α₁ Q₁ c₁ c₃)
    (h₂ : HasLLGPrimeEdgeLabel iso α α₀ α₂ Q₁ c₁ c₄) :
    HasLLGPrimeEdgeLabel iso α α₁ α₂ Q₁ c₃ c₄ ∧
    HasLLGPrimeEdgeLabel iso α α₂ α₀ Q₁ c₄ c₁ := by
  have h1d := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₁
  have h2d := (hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp h₂
  obtain ⟨c₁G, p₁, hlab₁⟩ := hasLLGEdgeLabel_exists_of_adj h1d.1
  obtain ⟨c₂G, p₂, hlab₂⟩ := hasLLGEdgeLabel_exists_of_adj h2d.1
  have hp_eq : (⟨c₁G, p₁⟩ : Σ c, compColorImage α c) = ⟨c₂G, p₂⟩ := by
    by_contra hp_ne
    have hdisj : Disjoint Q₁ Q₁ := by
      by_cases hc : c₁G = c₂G
      · subst hc
        have hp' : p₁ ≠ p₂ := fun h ↦ hp_ne (congrArg (Sigma.mk c₁G) h)
        by_cases hd : partColor α α₁.1 c₁G p₁ = partColor α α₂.1 c₁G p₂
        · rw [← hd] at hlab₂
          exact (same_free_color_in_G' hk iso hα hp' hlab₁ hlab₂ h₁ h₂).1
        · exact (diff_free_color_in_G' hk iso hα hp' hd hlab₁ hlab₂ h₁ h₂).1
      · exact cross_comp_disjoint_in_G' hk iso hα hc hlab₁ hlab₂ h₁ h₂
    obtain ⟨w, hw⟩ := h1d.2.1
    exact Set.disjoint_left.mp hdisj hw hw
  obtain ⟨rfl, hp'⟩ := Sigma.ext_iff.mp hp_eq
  obtain rfl : p₁ = p₂ := eq_of_heq hp'
  have hd_ne : partColor α α₁.1 c₁G p₁ ≠ partColor α α₂.1 c₁G p₁ := by
    intro hd
    have hα₁₂ : α₁ = α₂ := by
      refine linkOrbit_ext_local fun c a ↦ ?_
      by_cases hq : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₁G, p₁⟩
      · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hq
        obtain rfl : a = p₁ := eq_of_heq ha
        exact hd
      · exact (partColor_eq_of_edge_other_local hlab₁ hq).symm.trans
          (partColor_eq_of_edge_other_local hlab₂ hq)
    obtain ⟨w, hw⟩ := h1d.2.1
    exact hc₃₄ ((h1d.2.2.2.1 w hw).2.symm.trans (hα₁₂ ▸ (h2d.2.2.2.1 w hw).2))
  have hadj₁₂ : (linkGraph α).Adj α₁ α₂ :=
    linkGraph_adj.mpr ⟨⟨c₁G, p₁⟩, hd_ne, fun q hq ↦ by_contra fun hne ↦ hq
      ((partColor_eq_of_edge_other_local hlab₁ hne).symm.trans
        (partColor_eq_of_edge_other_local hlab₂ hne))⟩
  refine ⟨(hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mpr ⟨hadj₁₂, h1d.2.1, hc₃₄,
    fun w hw ↦ ⟨(h1d.2.2.2.1 w hw).2, (h2d.2.2.2.1 w hw).2⟩,
    fun w hw ↦ (h1d.2.2.2.2 w hw).symm.trans (h2d.2.2.2.2 w hw)⟩,
    hasLLGPrimeEdgeLabel_symm h₂⟩

/-- Square/triangle cycle label propagation (`lem:squares-in-linked-graph`, part 3): given
`α₀ ↔[c₁ Q₁ c₃] α₁` and `α₀ ↔[c₂ Q₂ c₄] α₂` arising from distinct components `c₁G ≠ c₂G` of `G`
(even if `c₃ = c₄`), there is a unique induced `4`-cycle extending `α₁ - α₀ - α₂`, with labels
`α₁ ↔[c₂ Q₂ c₄] β ↔[c₃ Q₁ c₁] α₂`. -/
theorem lem_squares_in_linked_graph_part3 [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {α₀ α₁ α₂ : linkOrbit α}
    {c₁G c₂G : G.ConnectedComponent}
    {p₁ : compColorImage α c₁G} {p₂ : compColorImage α c₂G}
    {b₁ d₁ b₂ d₂ : Fin k}
    {Q₁ Q₂ : Set W} {c₁ c₂ c₃ c₄ : Fin χ'}
    (hc : c₁G ≠ c₂G)
    (hlab₁ : HasLLGEdgeLabel α α₀ α₁ c₁G p₁ b₁ d₁)
    (hlab₂ : HasLLGEdgeLabel α α₀ α₂ c₂G p₂ b₂ d₂)
    (h₁ : HasLLGPrimeEdgeLabel iso α α₀ α₁ Q₁ c₁ c₃)
    (h₂ : HasLLGPrimeEdgeLabel iso α α₀ α₂ Q₂ c₂ c₄) :
    ¬ (linkGraph α).Adj α₁ α₂ ∧
    ∃ β : linkOrbit α,
      β ≠ α₀ ∧
      HasLLGPrimeEdgeLabel iso α α₁ β Q₂ c₂ c₄ ∧
      HasLLGPrimeEdgeLabel iso α β α₂ Q₁ c₃ c₁ ∧
      ∀ ζ : linkOrbit α, ζ ≠ α₀ → (linkGraph α).Adj α₁ ζ → (linkGraph α).Adj ζ α₂ → ζ = β := by
  have hp : (⟨c₁G, p₁⟩ : Σ c, compColorImage α c) ≠ ⟨c₂G, p₂⟩ := fun h ↦
    hc (congrArg Sigma.fst h)
  have hdisj : Disjoint Q₁ Q₂ := cross_comp_disjoint_in_G' hk iso hα hc hlab₁ hlab₂ h₁ h₂
  exact four_cycle_labels_of_commuting hk iso hα hp (fun h ↦ False.elim (hc h)) hdisj
    hlab₁ hlab₂ h₁ h₂

end CycleLabels

end Papers.arxiv_2504_20978
