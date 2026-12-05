module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Automorphisms and
   quotients of 2-colored quasi best match graphs", arXiv:2502.18944 (v1),
   https://arxiv.org/abs/2502.18944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18944.Basic

/-!
# Automorphism Groups and Orbit Structure of Thin 2-qBMGs

This module formalizes Section 5.1 (`L291-331`) of Annachiara Korchmaros, "Automorphisms and
quotients of 2-colored quasi best match graphs" (`arXiv:2502.18944v1`), placed in
`namespace Papers.arxiv_2502_18944`:

1. **Orbit twin criterion (`Proposition pro20102024`, `L298-308`)**: if two vertices `x, y` of a
   2-qBMG lie in the same automorphism orbit and share a common out-neighbor, then `x` and `y`
   are twins (`D.SameNeighbor x y`).
2. **In-neighborhood pointwise rigidity (`Proposition pro20102024A`, `L310-314`)**: in a thin
   2-qBMG, any automorphism fixing a vertex `v` fixes every in-neighbor of `v` pointwise.
3. **Orbit-pair structure theorem (`Theorem pro20102024B`, `L315-327`)**: for any two
   automorphism orbits `U₁ ⊆ U` and `W₁ ⊆ W` of a thin 2-qBMG with at least one arc from `U₁` to
   `W₁`, the induced subdigraph on `U₁ ∪ W₁` is either a disjoint union of stars directed from
   `U₁` to `W₁` (with `|N^+(x₁)| * |U₁| = |W₁|`) or a union of pairwise disjoint symmetric edges.
4. **Balanced orbit-transitive thin 2-qBMGs (`Proposition pro20102024C`, `L329-331`)**: if `D` is
   a balanced thin 2-qBMG whose color classes `U` and `W` are `Aut_I(D)`-orbits, then `D` is a
   union of pairwise disjoint directed edges or pairwise disjoint symmetric edges, and
   `D.colorPreservingAut U ≃* Equiv.Perm U`.

## Main declarations

- `Papers.arxiv_2502_18944.IsTwoQBMG.sameNeighbor_of_mem_orbit_of_common_outNeighbor`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.sameNeighbor_of_mem_colorPreservingAut_orbit`
- `Papers.arxiv_2502_18944.IsTwoQBMG.eq_of_mem_inNeighborSet_of_fix`
- `Papers.arxiv_2502_18944.IsTwoQBMG.orbit_bipartite_induced_structure`
- `Papers.arxiv_2502_18944.IsTwoQBMG.balanced_orbit_thin_twoQBMG_structure`

## Source correspondence (`main_arxiv.tex`)

- `L298-308` (`Proposition pro20102024`):
  `IsTwoQBMG.sameNeighbor_of_mem_orbit_of_common_outNeighbor`,
  `IsTwoQBMG.sameNeighbor_of_mem_colorPreservingAut_orbit`.
- `L310-314` (`Proposition pro20102024A`): `IsTwoQBMG.eq_of_mem_inNeighborSet_of_fix`.
- `L315-327` (`Theorem pro20102024B`): `IsTwoQBMG.orbit_bipartite_induced_structure`.
- `L329-331` (`Proposition pro20102024C`): `IsTwoQBMG.balanced_orbit_thin_twoQBMG_structure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph Function

section ThinStructure
variable {V : Type*}

/-- **Proposition 5.1 (`pro20102024`, `L298-308`)**: if `x` and `y` lie in the same
automorphism orbit of a 2-qBMG `(D, U, W)` and share a common out-neighbor, then `x` and `y` are
twins (`D.SameNeighbor x y`). -/
theorem IsTwoQBMG.sameNeighbor_of_mem_orbit_of_common_outNeighbor {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) {x y : V}
    (hfin_out : (D.outNeighborSet x).Finite) (hfin_in : (D.inNeighborSet x).Finite)
    (horb : y ∈ MulAction.orbit (D.Iso D) x)
    (hcommon : (D.outNeighborSet x ∩ D.outNeighborSet y).Nonempty) :
    D.SameNeighbor x y := by
  obtain ⟨σ, rfl⟩ := horb
  change D.SameNeighbor x (σ x)
  have hout_eq : D.outNeighborSet x = D.outNeighborSet (σ x) := by
    have hcard : (D.outNeighborSet (σ x)).ncard = (D.outNeighborSet x).ncard := by
      rw [← σ.image_outNeighborSet x]
      exact Set.ncard_image_of_injective _ σ.injective
    rcases h.hasN3 hcommon with hsub | hsub
    · have hfin_y : (D.outNeighborSet (σ x)).Finite := by
        rw [← σ.image_outNeighborSet x]; exact hfin_out.image _
      exact Set.eq_of_subset_of_ncard_le hsub (le_of_eq hcard) hfin_y
    · exact (Set.eq_of_subset_of_ncard_le hsub (le_of_eq hcard.symm) hfin_out).symm
  have hin_eq : D.inNeighborSet x = D.inNeighborSet (σ x) := by
    have hcard : (D.inNeighborSet (σ x)).ncard = (D.inNeighborSet x).ncard := by
      rw [← σ.image_inNeighborSet x]
      exact Set.ncard_image_of_injective _ σ.injective
    by_cases hpath1 : ∃ w : V, D.Adj x w ∧ D.Adj w (σ x)
    · obtain ⟨w, hxw, hwσ⟩ := hpath1
      have hsub : D.inNeighborSet x ⊆ D.inNeighborSet (σ x) := fun z hz ↦
        mem_inNeighborSet_iff.mpr (h.hasN2 (mem_inNeighborSet_iff.mp hz) hxw hwσ)
      have hfin_y : (D.inNeighborSet (σ x)).Finite := by
        rw [← σ.image_inNeighborSet x]; exact hfin_in.image _
      exact Set.eq_of_subset_of_ncard_le hsub (le_of_eq hcard) hfin_y
    · by_cases hpath2 : ∃ w : V, D.Adj (σ x) w ∧ D.Adj w x
      · obtain ⟨w, hσw, hwx⟩ := hpath2
        have hsub : D.inNeighborSet (σ x) ⊆ D.inNeighborSet x := fun z hz ↦
          mem_inNeighborSet_iff.mpr (h.hasN2 (mem_inNeighborSet_iff.mp hz) hσw hwx)
        exact (Set.eq_of_subset_of_ncard_le hsub (le_of_eq hcard.symm) hfin_in).symm
      · obtain ⟨w₀, hxw₀, hσw₀⟩ := hcommon
        have hxw₀' : D.Adj x w₀ := mem_outNeighborSet_iff.mp hxw₀
        have hσw₀' : D.Adj (σ x) w₀ := mem_outNeighborSet_iff.mp hσw₀
        have hcol : (x ∈ U ∧ σ x ∈ U) ∨ (x ∈ W ∧ σ x ∈ W) := by
          rcases h.isBipartiteWith.mem_or_mem w₀ with hwU | hwW
          · exact .inr ⟨h.isBipartiteWith.mem_right_of_adj_left' hxw₀' hwU,
              h.isBipartiteWith.mem_right_of_adj_left' hσw₀' hwU⟩
          · exact .inl ⟨h.isBipartiteWith.mem_left_of_adj_right' hxw₀' hwW,
              h.isBipartiteWith.mem_left_of_adj_right' hσw₀' hwW⟩
        have hno2 : ¬ ∃ w : V, (D.Adj x w ∧ D.Adj w (σ x)) ∨ (D.Adj (σ x) w ∧ D.Adj w x) := by
          rintro ⟨w, hw | hw⟩
          · exact hpath1 ⟨w, hw⟩
          · exact hpath2 ⟨w, hw⟩
        exact (h.hasN3Star hcol ⟨w₀, hxw₀, hσw₀⟩ hno2).1
  exact ⟨hout_eq, hin_eq⟩

/-- Color-preserving orbit specialization of `Proposition pro20102024` (`L299`). -/
theorem IsTwoQBMG.sameNeighbor_of_mem_colorPreservingAut_orbit {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) {x y : V}
    (hfin_out : (D.outNeighborSet x).Finite) (hfin_in : (D.inNeighborSet x).Finite)
    (horb : y ∈ MulAction.orbit (D.colorPreservingAut U) x)
    (hcommon : (D.outNeighborSet x ∩ D.outNeighborSet y).Nonempty) :
    D.SameNeighbor x y := by
  obtain ⟨⟨σ, _⟩, rfl⟩ := horb
  exact h.sameNeighbor_of_mem_orbit_of_common_outNeighbor hfin_out hfin_in ⟨σ, rfl⟩ hcommon

/-- **Proposition 5.2 (`pro20102024A`, `L310-314`)**: in a thin (twin-free) 2-qBMG `(D, U, W)`,
every automorphism `g` fixing a vertex `v` fixes every in-neighbor of `v` pointwise. -/
theorem IsTwoQBMG.eq_of_mem_inNeighborSet_of_fix {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hthin : D.IsTwinFree) [Finite V]
    (g : D.Iso D) {v : V} (hv : g v = v) {x : V} (hx : x ∈ D.inNeighborSet v) :
    g x = x := by
  have hxv : D.Adj x v := mem_inNeighborSet_iff.mp hx
  have hgx_v : D.Adj (g x) v := hv ▸ (g.map_rel_iff.mpr hxv)
  have hsame := h.sameNeighbor_of_mem_orbit_of_common_outNeighbor
    (Set.toFinite _) (Set.toFinite _) ⟨g, rfl⟩
    ⟨v, mem_outNeighborSet_iff.mpr hxv, mem_outNeighborSet_iff.mpr hgx_v⟩
  exact (isTwinFree_iff_sameNeighbor_eq.mp hthin hsame).symm

/-- **Theorem 5.3 (`pro20102024B`, `L315-327`)**: let `(D, U, W)` be a finite thin 2-qBMG and let
`U₁ = MulAction.orbit G u₀`, `W₁ = MulAction.orbit G w₀` be `G`-orbits (`G ≤ D.Iso D`, e.g.,
`G = ⊤` for `Aut(D)`-orbits or `G = D.colorPreservingAut U` for `Aut_I(D)`-orbits, in which case
`U₁ ⊆ U` and `W₁ ⊆ W`) with at least one arc `x₁ → y₁` (`x₁ ∈ U₁`, `y₁ ∈ W₁`). Then either:
- (i) `D` induced on `U₁ ∪ W₁` is a disjoint union of stars with sources `U₁` and sinks `W₁`,
  `(D.outNeighborSet x₁ ∩ W₁).ncard * U₁.ncard = W₁.ncard`, and if `U₁.ncard = W₁.ncard` then
  the arcs between `U₁` and `W₁` form a bijection; or
- (ii) the arcs between `U₁` and `W₁` form a union of pairwise disjoint symmetric edges. -/
theorem IsTwoQBMG.orbit_bipartite_induced_structure {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hthin : D.IsTwinFree) [Finite V]
    {G : Subgroup (D.Iso D)} {u₀ w₀ : V}
    {x₁ y₁ : V} (hx₁ : x₁ ∈ MulAction.orbit G u₀) (hy₁ : y₁ ∈ MulAction.orbit G w₀)
    (hxy₁ : D.Adj x₁ y₁) :
    let U₁ := MulAction.orbit G u₀
    let W₁ := MulAction.orbit G w₀
    ((∀ u ∈ U₁, ∀ w ∈ W₁, ¬ D.Adj w u) ∧
      (∀ w ∈ W₁, ∃! u ∈ U₁, D.Adj u w) ∧
      (∀ u ∈ U₁, ∀ u' ∈ U₁, u ≠ u' →
        Disjoint (D.outNeighborSet u ∩ W₁) (D.outNeighborSet u' ∩ W₁)) ∧
      (D.outNeighborSet x₁ ∩ W₁).ncard * U₁.ncard = W₁.ncard ∧
      (U₁.ncard = W₁.ncard → ∀ u ∈ U₁, ∃! w ∈ W₁, D.Adj u w)) ∨
    ((∀ u ∈ U₁, ∀ w ∈ W₁, D.Adj u w ↔ D.Adj w u) ∧
      (∀ u ∈ U₁, ∃! w ∈ W₁, D.Adj u w ∧ D.Adj w u) ∧
      (∀ w ∈ W₁, ∃! u ∈ U₁, D.Adj u w ∧ D.Adj w u)) := by
  dsimp only
  set U₁ := MulAction.orbit G u₀
  set W₁ := MulAction.orbit G w₀
  have hU₁_orb : ∀ u₁ ∈ U₁, ∀ u₂ ∈ U₁, ∃ π : G, (π : D.Iso D) u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨g₁, rfl⟩ := hu₁
    obtain ⟨g₂, rfl⟩ := hu₂
    exact ⟨g₂ * g₁⁻¹, by simp [Subgroup.smul_def]⟩
  have hW₁_orb : ∀ w₁ ∈ W₁, ∀ w₂ ∈ W₁, ∃ π : G, (π : D.Iso D) w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨g₁, rfl⟩ := hw₁
    obtain ⟨g₂, rfl⟩ := hw₂
    exact ⟨g₂ * g₁⁻¹, by simp [Subgroup.smul_def]⟩
  have huniq_in : ∀ w ∈ W₁, ∀ u ∈ U₁, ∀ u' ∈ U₁, D.Adj u w → D.Adj u' w → u = u' := by
    intro w _ u hu u' hu' huw hu'w
    obtain ⟨π, rfl⟩ := hU₁_orb u hu u' hu'
    have hsame := h.sameNeighbor_of_mem_orbit_of_common_outNeighbor
      (Set.toFinite _) (Set.toFinite _) ⟨π.1, rfl⟩
      ⟨w, mem_outNeighborSet_iff.mpr huw, mem_outNeighborSet_iff.mpr hu'w⟩
    exact isTwinFree_iff_sameNeighbor_eq.mp hthin hsame
  by_cases hrev : ∃ u₂ ∈ U₁, ∃ w₂ ∈ W₁, D.Adj w₂ u₂
  · right
    obtain ⟨u₂, hu₂, w₂, hw₂, hw₂u₂⟩ := hrev
    obtain ⟨π, hπw⟩ := hW₁_orb w₂ hw₂ y₁ hy₁
    have hπu_mem : (π : D.Iso D) u₂ ∈ U₁ := by
      rcases hu₂ with ⟨g, rfl⟩
      exact ⟨π * g, by simp [Subgroup.smul_def, mul_smul]⟩
    have hy₁_πu : D.Adj y₁ ((π : D.Iso D) u₂) := hπw ▸ π.1.map_rel_iff.mpr hw₂u₂
    have hx₁_eq : x₁ = (π : D.Iso D) u₂ := by
      by_contra hne
      obtain ⟨ρ, hρ⟩ := hU₁_orb x₁ hx₁ ((π : D.Iso D) u₂) hπu_mem
      have hin_sub : D.inNeighborSet x₁ ⊆ D.inNeighborSet ((π : D.Iso D) u₂) := fun z hz ↦
        mem_inNeighborSet_iff.mpr (h.hasN2 (mem_inNeighborSet_iff.mp hz) hxy₁ hy₁_πu)
      have hcard_in : (D.inNeighborSet ((π : D.Iso D) u₂)).ncard = (D.inNeighborSet x₁).ncard := by
        rw [← hρ, ← ρ.1.image_inNeighborSet x₁]
        exact Set.ncard_image_of_injective _ ρ.1.injective
      have hin_eq : D.inNeighborSet x₁ = D.inNeighborSet ((π : D.Iso D) u₂) :=
        Set.eq_of_subset_of_ncard_le hin_sub (le_of_eq hcard_in) (Set.toFinite _)
      have hcard_out : (D.outNeighborSet ((π : D.Iso D) u₂)).ncard =
          (D.outNeighborSet x₁).ncard := by
        rw [← hρ, ← ρ.1.image_outNeighborSet x₁]
        exact Set.ncard_image_of_injective _ ρ.1.injective
      have hout_sub : D.outNeighborSet ((π : D.Iso D) u₂) ⊆ D.outNeighborSet x₁ := fun z hz ↦
        mem_outNeighborSet_iff.mpr (h.hasN2 hxy₁ hy₁_πu (mem_outNeighborSet_iff.mp hz))
      have hout_eq : D.outNeighborSet x₁ = D.outNeighborSet ((π : D.Iso D) u₂) :=
        (Set.eq_of_subset_of_ncard_le hout_sub (le_of_eq hcard_out.symm) (Set.toFinite _)).symm
      exact hne (isTwinFree_iff_sameNeighbor_eq.mp hthin ⟨hout_eq, hin_eq⟩)
    have hsymm₁ : D.Adj x₁ y₁ ∧ D.Adj y₁ x₁ := ⟨hxy₁, hx₁_eq ▸ hy₁_πu⟩
    have hex_U : ∀ u ∈ U₁, ∃ w ∈ W₁, D.Adj u w ∧ D.Adj w u := by
      intro u hu; obtain ⟨ρ, rfl⟩ := hU₁_orb x₁ hx₁ u hu
      refine ⟨(ρ : D.Iso D) y₁, ?_, ρ.1.map_rel_iff.mpr hsymm₁.1, ρ.1.map_rel_iff.mpr hsymm₁.2⟩
      rcases hy₁ with ⟨g, rfl⟩; exact ⟨ρ * g, by simp [Subgroup.smul_def, mul_smul]⟩
    have hex_W : ∀ w ∈ W₁, ∃ u ∈ U₁, D.Adj u w ∧ D.Adj w u := by
      intro w hw; obtain ⟨ρ, rfl⟩ := hW₁_orb y₁ hy₁ w hw
      refine ⟨(ρ : D.Iso D) x₁, ?_, ρ.1.map_rel_iff.mpr hsymm₁.1, ρ.1.map_rel_iff.mpr hsymm₁.2⟩
      rcases hx₁ with ⟨g, rfl⟩; exact ⟨ρ * g, by simp [Subgroup.smul_def, mul_smul]⟩
    have huniq_out : ∀ u ∈ U₁, ∀ w ∈ W₁, ∀ w' ∈ W₁, D.Adj u w → D.Adj u w' → w = w' := by
      intro u huU w hw w' hw' huw huw'
      obtain ⟨ρ, rfl⟩ := hW₁_orb w hw w' hw'
      obtain ⟨u₀, hu₀, hwu₀⟩ := hex_W w hw
      have hu_eq : u₀ = u := huniq_in w hw u₀ hu₀ u huU hwu₀.1 huw
      obtain ⟨u₀', hu₀', hwu₀'⟩ := hex_W (ρ.1 w) hw'
      have hu'_eq : u₀' = u := huniq_in (ρ.1 w) hw' u₀' hu₀' u huU hwu₀'.1 huw'
      have hsame := h.sameNeighbor_of_mem_orbit_of_common_outNeighbor
        (Set.toFinite _) (Set.toFinite _) ⟨ρ.1, rfl⟩
        ⟨u, mem_outNeighborSet_iff.mpr (hu_eq ▸ hwu₀.2),
          mem_outNeighborSet_iff.mpr (hu'_eq ▸ hwu₀'.2)⟩
      exact isTwinFree_iff_sameNeighbor_eq.mp hthin hsame
    refine ⟨fun u hu w hw ↦ ⟨fun huw ↦ ?_, fun hwu ↦ ?_⟩, fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨w', hw', huw', hwu'⟩ := hex_U u hu
      exact (huniq_out u hu w hw w' hw' huw huw') ▸ hwu'
    · obtain ⟨w', hw', huw', hwu'⟩ := hex_U u hu
      obtain ⟨ρ, rfl⟩ := hW₁_orb w hw w' hw'
      have hsame := h.sameNeighbor_of_mem_orbit_of_common_outNeighbor
        (Set.toFinite _) (Set.toFinite _) ⟨ρ.1, rfl⟩
        ⟨u, mem_outNeighborSet_iff.mpr hwu, mem_outNeighborSet_iff.mpr hwu'⟩
      have hww' : w = ρ.1 w := isTwinFree_iff_sameNeighbor_eq.mp hthin hsame
      exact hww' ▸ huw'
    · obtain ⟨w, hw, huw, hwu⟩ := hex_U u hu
      exact ⟨w, ⟨hw, huw, hwu⟩, fun w' ⟨hw', huw', _⟩ ↦ huniq_out u hu w' hw' w hw huw' huw⟩
    · obtain ⟨u, hu, huw, hwu⟩ := hex_W w hw
      exact ⟨u, ⟨hu, huw, hwu⟩, fun u' ⟨hu', hu'w, _⟩ ↦ huniq_in w hw u' hu' u hu hu'w huw⟩
  · left
    push Not at hrev
    have hex_in : ∀ w ∈ W₁, ∃ u ∈ U₁, D.Adj u w := by
      intro w hw; obtain ⟨π, rfl⟩ := hW₁_orb y₁ hy₁ w hw
      refine ⟨(π : D.Iso D) x₁, ?_, π.1.map_rel_iff.mpr hxy₁⟩
      rcases hx₁ with ⟨g, rfl⟩; exact ⟨π * g, by simp [Subgroup.smul_def, mul_smul]⟩
    have hdisj : ∀ u ∈ U₁, ∀ u' ∈ U₁, u ≠ u' →
        Disjoint (D.outNeighborSet u ∩ W₁) (D.outNeighborSet u' ∩ W₁) := by
      intro u hu u' hu' hne
      rw [Set.disjoint_left]
      rintro w ⟨huw, hw⟩ ⟨hu'w, _⟩
      exact hne (huniq_in w hw u hu u' hu'
        (mem_outNeighborSet_iff.mp huw) (mem_outNeighborSet_iff.mp hu'w))
    have hcov : (⋃ u ∈ U₁, D.outNeighborSet u ∩ W₁) = W₁ := by
      ext w; simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_outNeighborSet_iff, exists_prop]
      exact ⟨fun ⟨_, _, _, hw⟩ ↦ hw, fun hw ↦
        let ⟨u, hu, huw⟩ := hex_in w hw; ⟨u, hu, huw, hw⟩⟩
    have hdeg_eq :
        ∀ u ∈ U₁, (D.outNeighborSet u ∩ W₁).ncard = (D.outNeighborSet x₁ ∩ W₁).ncard := by
      intro u hu; obtain ⟨π, rfl⟩ := hU₁_orb x₁ hx₁ u hu
      have himgW : (π : D.Iso D) '' W₁ = W₁ := by
        ext z; simp only [Set.mem_image]
        refine ⟨?_, fun hz ↦ ⟨π⁻¹.1 z, ?_, by simp⟩⟩
        · rintro ⟨w, ⟨g, rfl⟩, rfl⟩; exact ⟨π * g, by simp [Subgroup.smul_def, mul_smul]⟩
        · rcases hz with ⟨g, rfl⟩; exact ⟨π⁻¹ * g, by simp [Subgroup.smul_def, mul_smul]⟩
      have himg : (π : D.Iso D) '' (D.outNeighborSet x₁ ∩ W₁) =
          D.outNeighborSet ((π : D.Iso D) x₁) ∩ W₁ := by
        rw [Set.image_inter π.1.injective, π.1.image_outNeighborSet, himgW]
      rw [← himg]
      exact Set.ncard_image_of_injective _ π.1.injective
    have hprod : (D.outNeighborSet x₁ ∩ W₁).ncard * U₁.ncard = W₁.ncard := by
      classical
      have hfinU₁ : U₁.Finite := Set.toFinite U₁
      let S : Finset V :=
        hfinU₁.toFinset.biUnion fun u ↦ (Set.toFinite (D.outNeighborSet u ∩ W₁)).toFinset
      have hS : (S : Set V) = W₁ := by
        rw [← hcov]; ext z; simp [S]
      have hbi : (hfinU₁.toFinset : Set V).PairwiseDisjoint
          (fun u ↦ (Set.toFinite (D.outNeighborSet u ∩ W₁)).toFinset) := by
        intro u hu u' hu' hne
        dsimp only [Function.onFun]
        rw [← Finset.disjoint_coe]
        simp only [Set.Finite.coe_toFinset]
        exact hdisj u (hfinU₁.mem_toFinset.mp hu) u' (hfinU₁.mem_toFinset.mp hu') hne
      have hcardS : S.card = ∑ u ∈ hfinU₁.toFinset, (D.outNeighborSet u ∩ W₁).ncard := by
        rw [Finset.card_biUnion hbi]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hsum_const : ∑ u ∈ hfinU₁.toFinset, (D.outNeighborSet u ∩ W₁).ncard =
          ∑ _u ∈ hfinU₁.toFinset, (D.outNeighborSet x₁ ∩ W₁).ncard :=
        Finset.sum_congr rfl fun u hu ↦ hdeg_eq u (hfinU₁.mem_toFinset.mp hu)
      have hcardU₁ : (hfinU₁.toFinset.card : ℕ) = U₁.ncard := by
        rw [← Set.ncard_coe_finset, hfinU₁.coe_toFinset]
      have hcardW₁ : (S.card : ℕ) = W₁.ncard := by
        rw [← Set.ncard_coe_finset, hS]
      rw [← hcardW₁, hcardS, hsum_const, Finset.sum_const, smul_eq_mul, mul_comm, hcardU₁]
    refine ⟨hrev, fun w hw ↦ ?_, hdisj, hprod, fun hcard u hu ↦ ?_⟩
    · obtain ⟨u, hu, huw⟩ := hex_in w hw
      exact ⟨u, ⟨hu, huw⟩, fun u' ⟨hu', hu'w⟩ ↦ huniq_in w hw u' hu' u hu hu'w huw⟩
    · have hU_pos : 0 < U₁.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨x₁, hx₁⟩
      have hdeg1 : (D.outNeighborSet x₁ ∩ W₁).ncard = 1 := by
        rw [← hcard] at hprod
        exact Nat.eq_of_mul_eq_mul_right hU_pos (hprod.trans (one_mul _).symm)
      have hdegu1 : (D.outNeighborSet u ∩ W₁).ncard = 1 := (hdeg_eq u hu).trans hdeg1
      obtain ⟨w, hw_mem⟩ := Set.ncard_eq_one.mp hdegu1
      have hw_in : w ∈ D.outNeighborSet u ∩ W₁ := hw_mem ▸ Set.mem_singleton w
      refine ⟨w, ⟨hw_in.2, mem_outNeighborSet_iff.mp hw_in.1⟩, fun w' ⟨hw', huw'⟩ ↦ ?_⟩
      have hw'_in : w' ∈ ({w} : Set V) := hw_mem ▸ ⟨mem_outNeighborSet_iff.mpr huw', hw'⟩
      exact Set.mem_singleton_iff.mp hw'_in

/-- **Proposition 5.4 (`pro20102024C`, `L329-331`)**: if `(D, U, W)` is a finite balanced
(`U.ncard = W.ncard`) thin 2-qBMG whose color classes `U` and `W` are `Aut_I(D)`-orbits, then
`D` is empty (`U = W = ∅`), a union of pairwise disjoint directed edges, or a union of pairwise
disjoint symmetric edges, and `D.colorPreservingAut U ≃* Equiv.Perm U`. -/
theorem IsTwoQBMG.balanced_orbit_thin_twoQBMG_structure {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hthin : D.IsTwinFree) [Finite V]
    (hbal : U.ncard = W.ncard)
    (hU_orb : U.Nonempty → ∃ u₀, U = MulAction.orbit (D.colorPreservingAut U) u₀)
    (hW_orb : W.Nonempty → ∃ w₀, W = MulAction.orbit (D.colorPreservingAut U) w₀) :
    ((D = ⊥ ∧ U = ∅ ∧ W = ∅) ∨
      (∃ f : U ≃ W,
        ((∀ u : U, ∀ w : W, D.Adj u w ↔ f u = w) ∧ (∀ w : W, ∀ u : U, ¬ D.Adj w u)) ∨
        ((∀ w : W, ∀ u : U, D.Adj w u ↔ f.symm w = u) ∧ (∀ u : U, ∀ w : W, ¬ D.Adj u w)) ∨
        (∀ u : U, ∀ w : W, (D.Adj u w ↔ f u = w) ∧ (D.Adj w u ↔ f u = w)))) ∧
    Nonempty ((D.colorPreservingAut U) ≃* Equiv.Perm U) := by
  classical
  by_cases hbot : D = ⊥
  · subst hbot
    have hsub : Subsingleton V := ⟨fun a b ↦ isTwinFree_iff_sameNeighbor_eq.mp hthin
      (by rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]; simp)⟩
    have hempU : U = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hU1 : U.ncard = 1 := by
        have : U = {u} := Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun x _ ↦ Subsingleton.elim x u⟩
        rw [this, Set.ncard_singleton]
      obtain ⟨w, hw⟩ := Set.ncard_pos (Set.toFinite W) |>.mp (hbal ▸ (by omega : 0 < U.ncard))
      exact h.isBipartiteWith.not_mem_right_of_mem_left hu ((Subsingleton.elim w u) ▸ hw)
    have hempW : W = ∅ := Set.ncard_eq_zero (Set.toFinite W) |>.mp
      (hbal.symm.trans (by simp [hempU]))
    have hsubG : Subsingleton ((⊥ : Digraph V).colorPreservingAut U) :=
      ⟨fun a b ↦ Subtype.ext (RelIso.ext fun v ↦ Subsingleton.elim _ _)⟩
    have hsubP : Subsingleton (Equiv.Perm U) :=
      ⟨fun a b ↦ Equiv.ext fun x ↦ Subsingleton.elim _ _⟩
    exact ⟨.inl ⟨rfl, hempU, hempW⟩,
      ⟨{ toFun := fun _ ↦ 1, invFun := fun _ ↦ 1,
         left_inv := fun _ ↦ Subsingleton.elim _ _,
         right_inv := fun _ ↦ Subsingleton.elim _ _,
         map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩
  · have hex_adj : ∃ a b : V, D.Adj a b := by
      by_contra hno; push Not at hno; exact hbot (by ext a b; exact iff_of_false (hno a b) id)
    obtain ⟨a, b, hab⟩ := hex_adj
    have hU_ne : U.Nonempty := by
      rcases h.isBipartiteWith.mem_of_adj hab with ⟨ha, _⟩ | ⟨_, hb⟩
      exacts [⟨a, ha⟩, ⟨b, hb⟩]
    have hW_ne : W.Nonempty := by
      rcases h.isBipartiteWith.mem_of_adj hab with ⟨_, hb⟩ | ⟨ha, _⟩
      exacts [⟨b, hb⟩, ⟨a, ha⟩]
    have hcase : ∀ {U₁ W₁ : Set V} (h₁ : IsTwoQBMG D U₁ W₁),
        U₁.ncard = W₁.ncard →
        (U₁.Nonempty → ∃ u₀, U₁ = MulAction.orbit (D.colorPreservingAut U₁) u₀) →
        (W₁.Nonempty → ∃ w₀, W₁ = MulAction.orbit (D.colorPreservingAut U₁) w₀) →
        ∀ {a₁ b₁ : V}, a₁ ∈ U₁ → b₁ ∈ W₁ → D.Adj a₁ b₁ →
          (∃ f : U₁ ≃ W₁,
            ((∀ u : U₁, ∀ w : W₁, D.Adj u w ↔ f u = w) ∧ (∀ w : W₁, ∀ u : U₁, ¬ D.Adj w u)) ∨
            (∀ u : U₁, ∀ w : W₁, (D.Adj u w ↔ f u = w) ∧ (D.Adj w u ↔ f u = w))) ∧
          Nonempty ((D.colorPreservingAut U₁) ≃* Equiv.Perm U₁) := by
      intro U₁ W₁ h₁ hbal₁ hU₁_orb hW₁_orb a₁ b₁ ha₁ hb₁ hab₁
      obtain ⟨u₁, hu₁⟩ := hU₁_orb ⟨a₁, ha₁⟩
      obtain ⟨w₁, hw₁⟩ := hW₁_orb ⟨b₁, hb₁⟩
      let buildEquiv : ∀ (f : U₁ ≃ W₁)
          (_hf : ∀ (g : D.colorPreservingAut U₁) (u : U₁),
            ∃ u' : U₁, g.1 u = u' ∧ g.1 (f u) = f u'),
          (∀ p : Equiv.Perm U₁,
            ∃ g : D.colorPreservingAut U₁, ∀ v : V,
              g.1 v = if hv : v ∈ U₁ then (p ⟨v, hv⟩ : V)
                else if hw : v ∈ W₁ then (f (p (f.symm ⟨v, hw⟩)) : V) else v) →
          (D.colorPreservingAut U₁) ≃* Equiv.Perm U₁ := by
        intro f hf hlift
        let toP (g : D.colorPreservingAut U₁) : Equiv.Perm U₁ :=
          Equiv.Perm.subtypePerm g.1.toEquiv fun v ↦ g.2 v
        refine
          { toFun := toP
            invFun := fun p ↦ Classical.choose (hlift p)
            left_inv := fun g ↦ by
              apply Subtype.ext; ext v
              rw [Classical.choose_spec (hlift (toP g)) v]
              by_cases hv : v ∈ U₁
              · simp only [hv, ↓reduceDIte]; rfl
              · have hw : v ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hv
                simp only [hv, hw, ↓reduceDIte]
                obtain ⟨u', hu', hfu'⟩ := hf g (f.symm ⟨v, hw⟩)
                have hfu_eq : (f (f.symm ⟨v, hw⟩) : V) = v :=
                  congrArg Subtype.val (f.apply_symm_apply _)
                rw [hfu_eq] at hfu'
                have hp_eq' : toP g (f.symm ⟨v, hw⟩) = u' := Subtype.ext hu'
                rw [hp_eq']; exact hfu'.symm
            right_inv := fun p ↦ Equiv.ext fun u ↦ Subtype.ext <| by
              change (Classical.choose (hlift p)).1 u.1 = (p u).1
              rw [Classical.choose_spec (hlift p) u.1]
              simp only [u.2, ↓reduceDIte]
            map_mul' := fun g₁ g₂ ↦ Equiv.ext fun _ ↦ rfl }
      let liftPerm (f : U₁ ≃ W₁)
          (hrel : ∀ p : Equiv.Perm U₁, ∀ x y : V,
            D.Adj (if hx : x ∈ U₁ then (p ⟨x, hx⟩ : V)
                   else if hxW : x ∈ W₁ then (f (p (f.symm ⟨x, hxW⟩)) : V) else x)
                  (if hy : y ∈ U₁ then (p ⟨y, hy⟩ : V)
                   else if hyW : y ∈ W₁ then (f (p (f.symm ⟨y, hyW⟩)) : V) else y) ↔
            D.Adj x y) (p : Equiv.Perm U₁) :
          ∃ g : D.colorPreservingAut U₁, ∀ v : V,
            g.1 v = if hv : v ∈ U₁ then (p ⟨v, hv⟩ : V)
              else if hw : v ∈ W₁ then (f (p (f.symm ⟨v, hw⟩)) : V) else v := by
        let fn (q : Equiv.Perm U₁) (v : V) : V :=
          if hv : v ∈ U₁ then (q ⟨v, hv⟩ : V)
          else if hw : v ∈ W₁ then (f (q (f.symm ⟨v, hw⟩)) : V) else v
        have hinv (q : Equiv.Perm U₁) (v : V) : fn q⁻¹ (fn q v) = v := by
          by_cases hv : v ∈ U₁
          · have hv1 : fn q v = (q ⟨v, hv⟩ : V) := by
              dsimp only [fn]; rw [dite_eq_left_of_eq_true (eq_true hv)]
            rw [hv1]
            dsimp only [fn]; rw [dite_eq_left_of_eq_true (eq_true (q ⟨v, hv⟩).2)]
            simp only [Subtype.coe_eta, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          · have hw : v ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hv
            have hv1 : fn q v = (f (q (f.symm ⟨v, hw⟩)) : V) := by
              dsimp only [fn]
              rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_left_of_eq_true (eq_true hw)]
            have hnotU : (f (q (f.symm ⟨v, hw⟩)) : V) ∉ U₁ :=
              h₁.isBipartiteWith.not_mem_left_of_mem_right (f (q (f.symm ⟨v, hw⟩))).2
            have hW2 : (f (q (f.symm ⟨v, hw⟩)) : V) ∈ W₁ := (f (q (f.symm ⟨v, hw⟩))).2
            rw [hv1]
            dsimp only [fn]
            rw [dite_eq_right_of_eq_false (eq_false hnotU), dite_eq_left_of_eq_true (eq_true hW2)]
            simp only [Subtype.coe_eta, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
              Equiv.apply_symm_apply]
        let e : Equiv.Perm V :=
          { toFun := fn p
            invFun := fn p⁻¹
            left_inv := hinv p
            right_inv := hinv p⁻¹ }
        refine ⟨⟨⟨e, fun {x y} ↦ hrel p x y⟩,
          fun v ↦ by
            by_cases hv : v ∈ U₁
            · simp [e, fn, hv]
            · have hw : v ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hv
              simp [e, fn, hv, hw, h₁.isBipartiteWith.not_mem_left_of_mem_right
                (f (p (f.symm ⟨v, hw⟩))).2]⟩,
          fun _ ↦ rfl⟩
      rcases h₁.orbit_bipartite_induced_structure hthin (hu₁ ▸ ha₁) (hw₁ ▸ hb₁) hab₁ with
        hdir | hsymm
      · rw [← hu₁, ← hw₁] at hdir
        obtain ⟨hno_rev, hunq_in, _, _, hunq_out⟩ := hdir
        have hex_w : ∀ u : U₁, ∃! w : W₁, D.Adj u.1 w.1 := fun u ↦ by
          obtain ⟨w, ⟨hw, huw⟩, hu⟩ := hunq_out hbal₁ u.1 u.2
          exact ⟨⟨w, hw⟩, huw, fun w' huw' ↦ Subtype.ext (hu w'.1 ⟨w'.2, huw'⟩)⟩
        let f : U₁ ≃ W₁ :=
          { toFun := fun u ↦ Classical.choose (hex_w u)
            invFun := fun w ↦
              let h := hunq_in w.1 w.2
              ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩
            left_inv := fun u ↦ by
              apply Subtype.ext
              have hw := (Classical.choose_spec (hex_w u)).1
              have h := hunq_in (Classical.choose (hex_w u)).1 (Classical.choose (hex_w u)).2
              exact ((Classical.choose_spec h).2 u.1 ⟨u.2, hw⟩).symm
            right_inv := fun w ↦ by
              apply Subtype.ext
              have h := hunq_in w.1 w.2
              let u' : U₁ := ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩
              have hu'w : D.Adj u'.1 w.1 := (Classical.choose_spec h).1.2
              exact (congrArg Subtype.val ((Classical.choose_spec (hex_w u')).2 w hu'w)).symm }
        have hadj_iff : ∀ u : U₁, ∀ w : W₁, D.Adj u.1 w.1 ↔ f u = w := fun u w ↦ by
          refine ⟨fun huw ↦ ((Classical.choose_spec (hex_w u)).2 w huw).symm, fun hfw ↦ ?_⟩
          rw [← hfw]; exact (Classical.choose_spec (hex_w u)).1
        refine ⟨⟨f, .inl ⟨hadj_iff, fun w u ↦ hno_rev u.1 u.2 w.1 w.2⟩⟩,
          ⟨buildEquiv f ?_ (liftPerm f fun p x y ↦ ?_)⟩⟩
        · intro g u
          let u' : U₁ := ⟨g.1 u.1, (g.2 u.1).mpr u.2⟩
          have hgfu_W : g.1 (f u).1 ∈ W₁ :=
            (h₁.isBipartiteWith.mem_colorPreservingAut_iff_right.mp g.2 (f u).1).mpr (f u).2
          have hadj' : D.Adj u'.1 (g.1 (f u).1) :=
            g.1.map_rel_iff.mpr ((hadj_iff u (f u)).mpr rfl)
          have hfeq : f u' = ⟨g.1 (f u).1, hgfu_W⟩ :=
            (hadj_iff u' ⟨g.1 (f u).1, hgfu_W⟩).mp hadj'
          exact ⟨u', rfl, congrArg Subtype.val hfeq.symm⟩
        · by_cases hxU : x ∈ U₁ <;> by_cases hyU : y ∈ U₁
          · simp only [hxU, hyU, ↓reduceDIte]
            exact iff_of_false
              (h₁.isBipartiteWith.not_adj_of_mem_left (p ⟨x, hxU⟩).2 (p ⟨y, hyU⟩).2)
              (h₁.isBipartiteWith.not_adj_of_mem_left hxU hyU)
          · have hyW : y ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hyU
            simp only [hxU, hyU, hyW, ↓reduceDIte]
            rw [hadj_iff ⟨x, hxU⟩ ⟨y, hyW⟩,
              hadj_iff (p ⟨x, hxU⟩) (f (p (f.symm ⟨y, hyW⟩)))]
            simp [Equiv.eq_symm_apply]
          · have hxW : x ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hxU
            simp only [hxU, hxW, hyU, ↓reduceDIte]
            exact iff_of_false
              (hno_rev _ (p ⟨y, hyU⟩).2 _ (f _).2)
              (hno_rev y hyU x hxW)
          · have hxW : x ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hxU
            have hyW : y ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hyU
            simp only [hxU, hxW, hyU, hyW, ↓reduceDIte]
            exact iff_of_false
              (h₁.isBipartiteWith.not_adj_of_mem_right (f _).2 (f _).2)
              (h₁.isBipartiteWith.not_adj_of_mem_right hxW hyW)
      · rw [← hu₁, ← hw₁] at hsymm
        obtain ⟨hsymm_iff, hunq_out, hunq_in⟩ := hsymm
        let f : U₁ ≃ W₁ :=
          { toFun := fun u ↦
              let h := hunq_out u.1 u.2
              ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩
            invFun := fun w ↦
              let h := hunq_in w.1 w.2
              ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩
            left_inv := fun u ↦ by
              apply Subtype.ext
              have hu := (Classical.choose_spec (hunq_out u.1 u.2)).1
              have h := hunq_in (Classical.choose (hunq_out u.1 u.2)) hu.1
              exact ((Classical.choose_spec h).2 u.1 ⟨u.2, hu.2⟩).symm
            right_inv := fun w ↦ by
              apply Subtype.ext
              have hw := (Classical.choose_spec (hunq_in w.1 w.2)).1
              have h := hunq_out (Classical.choose (hunq_in w.1 w.2)) hw.1
              exact ((Classical.choose_spec h).2 w.1 ⟨w.2, hw.2⟩).symm }
        have hadj_iff : ∀ u : U₁, ∀ w : W₁,
            (D.Adj u.1 w.1 ↔ f u = w) ∧ (D.Adj w.1 u.1 ↔ f u = w) := by
          intro u w
          have h1 : D.Adj u.1 w.1 ↔ f u = w :=
            ⟨fun huw ↦ Subtype.ext (((Classical.choose_spec (hunq_out u.1 u.2)).2 w.1
              ⟨w.2, huw, (hsymm_iff u.1 u.2 w.1 w.2).mp huw⟩).symm),
             fun hfw ↦ hfw ▸ (Classical.choose_spec (hunq_out u.1 u.2)).1.2.1⟩
          exact ⟨h1, (hsymm_iff u.1 u.2 w.1 w.2).symm.trans h1⟩
        refine ⟨⟨f, .inr hadj_iff⟩,
          ⟨buildEquiv f ?_ (liftPerm f fun p x y ↦ ?_)⟩⟩
        · intro g u
          let u' : U₁ := ⟨g.1 u.1, (g.2 u.1).mpr u.2⟩
          have hgfu_W : g.1 (f u).1 ∈ W₁ :=
            (h₁.isBipartiteWith.mem_colorPreservingAut_iff_right.mp g.2 (f u).1).mpr (f u).2
          have hadj' : D.Adj u'.1 (g.1 (f u).1) :=
            g.1.map_rel_iff.mpr ((hadj_iff u (f u)).1.mpr rfl)
          have hfeq : f u' = ⟨g.1 (f u).1, hgfu_W⟩ :=
            (hadj_iff u' ⟨g.1 (f u).1, hgfu_W⟩).1.mp hadj'
          exact ⟨u', rfl, congrArg Subtype.val hfeq.symm⟩
        · by_cases hxU : x ∈ U₁ <;> by_cases hyU : y ∈ U₁
          · simp only [hxU, hyU, ↓reduceDIte]
            exact iff_of_false
              (h₁.isBipartiteWith.not_adj_of_mem_left (p ⟨x, hxU⟩).2 (p ⟨y, hyU⟩).2)
              (h₁.isBipartiteWith.not_adj_of_mem_left hxU hyU)
          · have hyW : y ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hyU
            simp only [hxU, hyU, hyW, ↓reduceDIte]
            rw [(hadj_iff ⟨x, hxU⟩ ⟨y, hyW⟩).1,
              (hadj_iff (p ⟨x, hxU⟩) (f (p (f.symm ⟨y, hyW⟩)))).1]
            simp [Equiv.eq_symm_apply]
          · have hxW : x ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hxU
            simp only [hxU, hxW, hyU, ↓reduceDIte]
            rw [(hadj_iff ⟨y, hyU⟩ ⟨x, hxW⟩).2,
              (hadj_iff (p ⟨y, hyU⟩) (f (p (f.symm ⟨x, hxW⟩)))).2]
            simp [Equiv.eq_symm_apply]
          · have hxW : x ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hxU
            have hyW : y ∈ W₁ := h₁.isBipartiteWith.mem_right_iff_not_mem_left.mpr hyU
            simp only [hxU, hxW, hyU, hyW, ↓reduceDIte]
            exact iff_of_false
              (h₁.isBipartiteWith.not_adj_of_mem_right (f _).2 (f _).2)
              (h₁.isBipartiteWith.not_adj_of_mem_right hxW hyW)
    rcases h.isBipartiteWith.mem_of_adj hab with ⟨haU, hbW⟩ | ⟨haW, hbU⟩
    · obtain ⟨⟨f, hcases⟩, he⟩ := hcase h hbal hU_orb hW_orb haU hbW hab
      refine ⟨.inr ⟨f, ?_⟩, he⟩
      rcases hcases with hdir | hsymm
      · exact .inl hdir
      · exact .inr (.inr hsymm)
    · have hW_orb' :
          W.Nonempty → ∃ w₀, W = MulAction.orbit (D.colorPreservingAut W) w₀ := fun hne ↦ by
        rw [h.isBipartiteWith.colorPreservingAut_eq]; exact hW_orb hne
      have hU_orb' :
          U.Nonempty → ∃ u₀, U = MulAction.orbit (D.colorPreservingAut W) u₀ := fun hne ↦ by
        rw [h.isBipartiteWith.colorPreservingAut_eq]; exact hU_orb hne
      obtain ⟨⟨f', hcases'⟩, ⟨e'⟩⟩ := hcase h.symm hbal.symm hW_orb' hU_orb' haW hbU hab
      let f : U ≃ W := f'.symm
      let eSub : (D.colorPreservingAut U) ≃* (D.colorPreservingAut W) :=
        MulEquiv.subgroupCongr h.isBipartiteWith.colorPreservingAut_eq.symm
      let ePerm : Equiv.Perm W ≃* Equiv.Perm U :=
        { toEquiv := Equiv.permCongr f'
          map_mul' := fun a b ↦ Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply] }
      refine ⟨.inr ⟨f, ?_⟩, ⟨eSub.trans (e'.trans ePerm)⟩⟩
      rcases hcases' with ⟨hadj', hno'⟩ | hsymm'
      · exact .inr (.inl ⟨hadj', hno'⟩)
      · exact .inr (.inr fun u w ↦
          ⟨(hsymm' w u).2.trans (f'.symm_apply_eq.trans eq_comm).symm,
           (hsymm' w u).1.trans (f'.symm_apply_eq.trans eq_comm).symm⟩)

end ThinStructure

end Papers.arxiv_2502_18944
