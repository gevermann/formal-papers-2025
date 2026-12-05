module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Van Raamsdonk, "Finite entropy sums in
   quantum field theory", arXiv:2508.21276 (v1), https://arxiv.org/abs/2508.21276v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21276.HypergraphInformation
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Insufficiency of Mutual and Tripartite Information on Higher-Codimension Hypergraphs

Formalization of Proposition 4.12 (`main.tex:695–705`) in Section 4.2 of Mark Van Raamsdonk,
*Finite entropy sums in quantum field theory* (`arXiv:2508.21276v1`): for any vertex set `V` of
cardinality `|V| ≥ 6`, the hypergraph `H` whose edges are all `2`-element and `4`-element subsets
satisfies `𝒯_H^* < 𝒯_H` (`dim 𝒯_H^* ≤ 2^{|V|-1} + 1 < 2^{|V|} - C(|V|, 2) - C(|V|, 4) = dim 𝒯_H`).

## Main declarations

* `Papers.arxiv_2508_21276.twoFourHypergraph`: the `(2, 4)`-complete hypergraph on `V`.
* `Papers.arxiv_2508_21276.finrank_hypergraphSafeSubspace_twoFourHypergraph`:
  `dim 𝒯_H = 2^{|V|} - C(|V|, 2) - C(|V|, 4)`.
* `Papers.arxiv_2508_21276.tripartiteInfoVec_eq_complDiffVec_of_partition` and
  `Papers.arxiv_2508_21276.finrank_hypergraphInfoSubspace_twoFourHypergraph_le`:
  partition reduction `T_{σ, τ, υ} = T_V + T₀ + T_σ + T_τ + T_υ` and bound
  `dim 𝒯_H^* ≤ 2^{|V|-1} + 1`.
* `Papers.arxiv_2508_21276.hypergraphInfoSubspace_twoFourHypergraph_lt` and
  `Papers.arxiv_2508_21276.hypergraphInfoSubspace_twoFourHypergraph_fin6_lt`: strict inclusion
  `𝒯_H^* < 𝒯_H` for all `6 ≤ |V|` and specialization to `Fin 6` (`33 < 34`).

## Source correspondence

* Section 4.2, Proposition (`main.tex:695–705`): `twoFourHypergraph`,
  `finrank_hypergraphSafeSubspace_twoFourHypergraph`,
  `tripartiteInfoVec_eq_complDiffVec_of_partition`,
  `finrank_hypergraphInfoSubspace_twoFourHypergraph_le`,
  `hypergraphInfoSubspace_twoFourHypergraph_lt`,
  `hypergraphInfoSubspace_twoFourHypergraph_fin6_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21276

open Module

section TwoFourCounterexample

/-- The hypergraph on `V` whose hyperedges are all `2`-element and `4`-element subsets of `V`. -/
def twoFourHypergraph (V : Type*) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {s : Set V | ∃ I : Finset V, (I.card = 2 ∨ I.card = 4) ∧ (I : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Membership in `hypergraphIntersections (twoFourHypergraph V)` holds iff `|I| = 2` or
`|I| = 4`. -/
theorem mem_hypergraphIntersections_twoFourHypergraph_iff {V : Type*} [Fintype V]
    (I : Finset V) :
    I ∈ hypergraphIntersections (twoFourHypergraph V) ↔ I.card = 2 ∨ I.card = 4 := by
  rw [mem_hypergraphIntersections_iff]
  simp only [twoFourHypergraph, Set.mem_ofPred, Finset.coe_inj]
  constructor
  · rintro ⟨_, J, hJ, rfl⟩; exact hJ
  · intro h; refine ⟨?_, I, h, rfl⟩; rcases h with h2 | h4 <;> omega

/-- Membership in `evenIntersectionSubsets (twoFourHypergraph V)` holds iff `σ = ∅`, `|σ| = 2`,
or `|σ| = 4`. -/
theorem mem_evenIntersectionSubsets_twoFourHypergraph_iff {V : Type*} [Fintype V]
    (σ : Finset V) :
    σ ∈ evenIntersectionSubsets (twoFourHypergraph V) ↔
      σ = ∅ ∨ σ.card = 2 ∨ σ.card = 4 := by
  rw [mem_evenIntersectionSubsets_iff]
  constructor
  · rintro (rfl | ⟨hev, I, hI, hσI⟩)
    · exact Or.inl rfl
    · rw [mem_hypergraphIntersections_twoFourHypergraph_iff] at hI
      have hle : σ.card ≤ 4 := by
        have := Finset.card_le_card hσI
        rcases hI with h2 | h4 <;> omega
      rcases hev with ⟨k, hk⟩
      by_cases h0 : σ.card = 0
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · exact Or.inr (by omega)
  · rintro (rfl | h2 | h4)
    · exact Or.inl rfl
    · exact Or.inr ⟨h2 ▸ even_two, σ,
        (mem_hypergraphIntersections_twoFourHypergraph_iff σ).mpr (Or.inl h2),
        Finset.Subset.rfl⟩
    · exact Or.inr ⟨h4 ▸ ⟨2, rfl⟩, σ,
        (mem_hypergraphIntersections_twoFourHypergraph_iff σ).mpr (Or.inr h4),
        Finset.Subset.rfl⟩

/-- Cardinality `|I_E| = 1 + C(|V|, 2) + C(|V|, 4)` for `twoFourHypergraph V`. -/
theorem card_evenIntersectionSubsets_twoFourHypergraph (V : Type*) [Fintype V] :
    (evenIntersectionSubsets (twoFourHypergraph V)).card =
      1 + (Fintype.card V).choose 2 + (Fintype.card V).choose 4 := by
  classical
  let P0 : Finset (Finset V) := {∅}
  let P2 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 2
  let P4 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 4
  have heq : evenIntersectionSubsets (twoFourHypergraph V) = P0 ∪ P2 ∪ P4 := by
    ext σ
    simp only [mem_evenIntersectionSubsets_twoFourHypergraph_iff, Finset.mem_union, P0, P2, P4,
      Finset.mem_singleton, Finset.mem_powersetCard, Finset.subset_univ, true_and, or_assoc]
  have hd02 : Disjoint P0 P2 := Finset.disjoint_left.mpr fun σ h0 h2 ↦ by
    rw [Finset.mem_singleton.mp h0] at h2; simp [P2] at h2
  have hd024 : Disjoint (P0 ∪ P2) P4 := Finset.disjoint_left.mpr fun σ h02 h4 ↦ by
    have hc4 := (Finset.mem_powersetCard.mp h4).2
    rcases Finset.mem_union.mp h02 with h0 | h2
    · rw [Finset.mem_singleton.mp h0] at hc4; simp at hc4
    · have hc2 := (Finset.mem_powersetCard.mp h2).2; omega
  rw [heq, Finset.card_union_of_disjoint hd024, Finset.card_union_of_disjoint hd02]
  simp [P0, P2, P4, Finset.card_powersetCard]

/-- Dimension formula `dim 𝒯_H = 2^{|V|} - C(|V|, 2) - C(|V|, 4)` for `twoFourHypergraph V`. -/
theorem finrank_hypergraphSafeSubspace_twoFourHypergraph (V : Type*) [Fintype V] :
    Module.finrank ℝ (hypergraphSafeSubspace (twoFourHypergraph V)) =
      2 ^ Fintype.card V - (Fintype.card V).choose 2 - (Fintype.card V).choose 4 := by
  have hle := card_evenIntersectionSubsets_le (twoFourHypergraph V)
  rw [card_evenIntersectionSubsets_twoFourHypergraph] at hle
  rw [finrank_hypergraphSafeSubspace, card_evenIntersectionSubsets_twoFourHypergraph]
  omega

/-- In `twoFourHypergraph V`, every pair of nonempty disjoint subsets is `I_E`-adjacent. -/
theorem isPairEvenAdj_twoFourHypergraph_of_nonempty {V : Type*} [Fintype V]
    {σ τ : Finset V} (hdisj : Disjoint σ τ) (hσ : σ.Nonempty) (hτ : τ.Nonempty) :
    IsPairEvenAdj (twoFourHypergraph V) σ τ := by
  classical
  obtain ⟨x, hx⟩ := hσ
  obtain ⟨y, hy⟩ := hτ
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  rw [isPairEvenAdj_iff_exists_intersection (twoFourHypergraph V) hdisj]
  exact ⟨{x, y}, (mem_hypergraphIntersections_twoFourHypergraph_iff {x, y}).mpr
    (Or.inl (Finset.card_pair hxy)),
    ⟨x, Finset.mem_inter.mpr ⟨hx, by simp⟩⟩,
    ⟨y, Finset.mem_inter.mpr ⟨hy, by simp⟩⟩⟩

/-- In `twoFourHypergraph V`, every triple of nonempty pairwise disjoint subsets whose union is
not `Finset.univ` is `I_E`-adjacent. -/
theorem isTripleEvenAdj_twoFourHypergraph_of_union_ne_univ {V : Type*} [Fintype V] [DecidableEq V]
    {σ τ υ : Finset V} (hστ : Disjoint σ τ) (hσυ : Disjoint σ υ) (hτυ : Disjoint τ υ)
    (hσ : σ.Nonempty) (hτ : τ.Nonempty) (hυ : υ.Nonempty) (hne : σ ∪ τ ∪ υ ≠ Finset.univ) :
    IsTripleEvenAdj (twoFourHypergraph V) σ τ υ := by
  obtain ⟨x, hx⟩ := hσ
  obtain ⟨y, hy⟩ := hτ
  obtain ⟨z, hz⟩ := hυ
  have hnc : (σ ∪ τ ∪ υ)ᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hne (by simpa using congrArg compl h0)
  obtain ⟨w, hw⟩ := hnc
  rw [Finset.mem_compl, Finset.mem_union, Finset.mem_union, not_or, not_or] at hw
  obtain ⟨⟨hwσ, hwτ⟩, hwυ⟩ := hw
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hστ hx (h ▸ hy)
  have hxz : x ≠ z := fun h ↦ Finset.disjoint_left.mp hσυ hx (h ▸ hz)
  have hyz : y ≠ z := fun h ↦ Finset.disjoint_left.mp hτυ hy (h ▸ hz)
  have hxw : x ≠ w := fun h ↦ hwσ (h ▸ hx)
  have hyw : y ≠ w := fun h ↦ hwτ (h ▸ hy)
  have hzw : z ≠ w := fun h ↦ hwυ (h ▸ hz)
  have hcard4 : ({x, y, z, w} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]),
      Finset.card_insert_of_notMem (by simp [hyz, hyw]),
      Finset.card_pair hzw]
  rw [isTripleEvenAdj_iff_exists_intersection_fourth (twoFourHypergraph V) hστ hσυ hτυ]
  refine ⟨{x, y, z, w},
    (mem_hypergraphIntersections_twoFourHypergraph_iff _).mpr (Or.inr hcard4),
    ⟨x, Finset.mem_inter.mpr ⟨hx, by simp⟩⟩,
    ⟨y, Finset.mem_inter.mpr ⟨hy, by simp⟩⟩,
    ⟨z, Finset.mem_inter.mpr ⟨hz, by simp⟩⟩,
    {w}, Finset.disjoint_singleton_right.mpr hwσ,
    Finset.disjoint_singleton_right.mpr hwτ,
    Finset.disjoint_singleton_right.mpr hwυ,
    ⟨w, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩⟩

/-- Partition identity `T_{σ, τ, υ} = T_{univ} + T₀ + T_σ + T_τ + T_υ` whenever pairwise disjoint
subsets `σ, τ, υ` cover `Finset.univ`. -/
theorem tripartiteInfoVec_eq_complDiffVec_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    {σ τ υ : Finset V} (hστ : Disjoint σ τ) (hσυ : Disjoint σ υ) (hτυ : Disjoint τ υ)
    (huniv : σ ∪ τ ∪ υ = Finset.univ) :
    tripartiteInfoVec σ τ υ =
      complDiffVec Finset.univ + emptyInfoVec + complDiffVec σ + complDiffVec τ +
        complDiffVec υ := by
  have hσc : σᶜ = τ ∪ υ := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union]
    refine ⟨fun hxσ ↦ ?_, fun h hxσ ↦ h.elim (Finset.disjoint_left.mp hστ hxσ)
      (Finset.disjoint_left.mp hσυ hxσ)⟩
    have hx : x ∈ σ ∪ τ ∪ υ := huniv ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hx with hστx | hυx
    · exact Or.inl ((Finset.mem_union.mp hστx).resolve_left hxσ)
    · exact Or.inr hυx
  have hτc : τᶜ = σ ∪ υ := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union]
    refine ⟨fun hxτ ↦ ?_, fun h hxτ ↦ h.elim (fun hxσ ↦ Finset.disjoint_left.mp hστ hxσ hxτ)
      (Finset.disjoint_left.mp hτυ hxτ)⟩
    have hx : x ∈ σ ∪ τ ∪ υ := huniv ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hx with hστx | hυx
    · exact Or.inl ((Finset.mem_union.mp hστx).resolve_right hxτ)
    · exact Or.inr hυx
  have hυc : υᶜ = σ ∪ τ := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union]
    refine ⟨fun hxυ ↦ ?_, fun h hxυ ↦ h.elim (fun hxσ ↦ Finset.disjoint_left.mp hσυ hxσ hxυ)
      (fun hxτ ↦ Finset.disjoint_left.mp hτυ hxτ hxυ)⟩
    have hx : x ∈ σ ∪ τ ∪ υ := huniv ▸ Finset.mem_univ x
    exact Finset.mem_union.mp ((Finset.mem_union.mp hx).resolve_right hxυ)
  rw [tripartiteInfoVec_def, complDiffVec_def, complDiffVec_def, complDiffVec_def,
    complDiffVec_def, emptyInfoVec_def, Finset.compl_univ, hσc, hτc, hυc, huniv]
  abel

/-- Upper bound `dim 𝒯_H^* ≤ 2^{|V|-1} + 1` for `twoFourHypergraph V` on any nonempty finite
vertex type `V`. -/
theorem finrank_hypergraphInfoSubspace_twoFourHypergraph_le (V : Type*) [Fintype V] [Nonempty V] :
    Module.finrank ℝ (hypergraphInfoSubspace (twoFourHypergraph V)) ≤
      2 ^ (Fintype.card V - 1) + 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let halfSets : Finset (Finset V) := (Finset.univ.erase v₀).powerset.image (insert v₀)
  let genFinset : Finset (EuclideanSpace ℝ (Finset V)) :=
    insert emptyInfoVec (halfSets.image complDiffVec)
  have hmem_span : ∀ σ : Finset V,
      complDiffVec σ ∈ Submodule.span ℝ (genFinset : Set (EuclideanSpace ℝ (Finset V))) := by
    intro σ
    by_cases hv₀ : v₀ ∈ σ
    · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_))
      refine Finset.mem_image.mpr ⟨σ, Finset.mem_image.mpr ⟨σ.erase v₀, ?_,
        Finset.insert_erase hv₀⟩, rfl⟩
      exact Finset.mem_powerset.mpr (Finset.erase_subset_erase v₀ (Finset.subset_univ σ))
    · rw [← neg_neg (complDiffVec σ), ← complDiffVec_compl]
      refine Submodule.neg_mem _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_)))
      have hv₀c : v₀ ∈ σᶜ := Finset.mem_compl.mpr hv₀
      refine Finset.mem_image.mpr ⟨σᶜ, Finset.mem_image.mpr ⟨σᶜ.erase v₀, ?_,
        Finset.insert_erase hv₀c⟩, rfl⟩
      exact Finset.mem_powerset.mpr (Finset.erase_subset_erase v₀ (Finset.subset_univ σᶜ))
  have hT0 : emptyInfoVec ∈ Submodule.span ℝ (genFinset : Set (EuclideanSpace ℝ (Finset V))) :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hle_span : hypergraphInfoSubspace (twoFourHypergraph V) ≤
      Submodule.span ℝ (genFinset : Set (EuclideanSpace ℝ (Finset V))) := by
    rw [hypergraphInfoSubspace_def, Submodule.span_le]
    intro T hT
    rw [SetLike.mem_coe]
    rw [mem_hypergraphInfoGeneratorSet_iff] at hT
    rcases hT with rfl | ⟨σ, rfl⟩ | ⟨σ, τ, hd, hnadj, rfl⟩ | ⟨σ, τ, υ, h12, h13, h23, hnadj, rfl⟩
    · exact hT0
    · exact hmem_span σ
    · by_cases hσ : σ = ∅
      · subst hσ; simpa using hT0
      · by_cases hτ : τ = ∅
        · subst hτ; rw [mutualInfoVec_comm]; simpa using hT0
        · exact False.elim (hnadj (isPairEvenAdj_twoFourHypergraph_of_nonempty hd
            (Finset.nonempty_iff_ne_empty.mpr hσ) (Finset.nonempty_iff_ne_empty.mpr hτ)))
    · by_cases hσ : σ = ∅
      · subst hσ; simpa using hT0
      · by_cases hτ : τ = ∅
        · subst hτ
          have h0 : tripartiteInfoVec σ ∅ υ = emptyInfoVec := by
            rw [tripartiteInfoVec_def, emptyInfoVec_def]; simp; abel
          rw [h0]; exact hT0
        · by_cases hυ : υ = ∅
          · subst hυ
            have h0 : tripartiteInfoVec σ τ ∅ = emptyInfoVec := by
              rw [tripartiteInfoVec_def, emptyInfoVec_def]; simp; abel
            rw [h0]; exact hT0
          · by_cases huniv : σ ∪ τ ∪ υ = Finset.univ
            · rw [tripartiteInfoVec_eq_complDiffVec_of_partition h12 h13 h23 huniv]
              exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
                (Submodule.add_mem _ (hmem_span Finset.univ) hT0) (hmem_span σ))
                (hmem_span τ)) (hmem_span υ)
            · exact False.elim (hnadj (isTripleEvenAdj_twoFourHypergraph_of_union_ne_univ
                h12 h13 h23 (Finset.nonempty_iff_ne_empty.mpr hσ)
                (Finset.nonempty_iff_ne_empty.mpr hτ)
                (Finset.nonempty_iff_ne_empty.mpr hυ) huniv))
  have hcard_half : halfSets.card ≤ 2 ^ (Fintype.card V - 1) := by
    calc
      halfSets.card ≤ (Finset.univ.erase v₀).powerset.card := Finset.card_image_le
      _ = 2 ^ (Fintype.card V - 1) := by
        rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
  have hcard_gen : genFinset.card ≤ 2 ^ (Fintype.card V - 1) + 1 := by
    calc
      genFinset.card ≤ (halfSets.image complDiffVec).card + 1 := Finset.card_insert_le _ _
      _ ≤ halfSets.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ 2 ^ (Fintype.card V - 1) + 1 := Nat.add_le_add_right hcard_half 1
  exact (Submodule.finrank_mono hle_span).trans ((finrank_span_finset_le_card genFinset).trans
    hcard_gen)

private lemma choose_two_four_growth {n : ℕ} (hn : 6 ≤ n) :
    2 ^ (n - 1) + 1 < 2 ^ n - n.choose 2 - n.choose 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : d + 6 - 1 = d + 5 := by omega
  rw [hsub]
  have hstep1 : ∀ k : ℕ, 1 + (k + 6) < 2 ^ (k + 4) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hpow : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]; omega
      omega
  have hstep2 : ∀ k : ℕ, 1 + (k + 6).choose 2 ≤ 2 ^ (k + 4) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hlt := hstep1 k
      have hch : (k + 1 + 6).choose 2 = (k + 6) + (k + 6).choose 2 := by
        rw [show k + 1 + 6 = (k + 6) + 1 by omega, Nat.choose_succ_succ (k + 6) 1,
          Nat.choose_one_right]
      have hpow : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]; omega
      omega
  have hstep3 : ∀ k : ℕ, (k + 6) + (k + 6).choose 3 < 2 ^ (k + 5) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have h2 := hstep2 k
      have hch : (k + 1 + 6).choose 3 = (k + 6).choose 2 + (k + 6).choose 3 := by
        rw [show k + 1 + 6 = (k + 6) + 1 by omega, Nat.choose_succ_succ (k + 6) 2]
      have hpow : 2 ^ (k + 1 + 5) = 2 * 2 ^ (k + 5) := by
        rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ]; omega
      have hpow4 : 2 ^ (k + 5) = 2 * 2 ^ (k + 4) := by
        rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; omega
      omega
  induction d with
  | zero => decide
  | succ d ih =>
    have h3 := hstep3 d
    have hch2 : (d + 1 + 6).choose 2 = (d + 6) + (d + 6).choose 2 := by
      rw [show d + 1 + 6 = (d + 6) + 1 by omega, Nat.choose_succ_succ (d + 6) 1,
        Nat.choose_one_right]
    have hch4 : (d + 1 + 6).choose 4 = (d + 6).choose 3 + (d + 6).choose 4 := by
      rw [show d + 1 + 6 = (d + 6) + 1 by omega, Nat.choose_succ_succ (d + 6) 3]
    have hpow5 : 2 ^ (d + 1 + 5) = 2 * 2 ^ (d + 5) := by
      rw [show d + 1 + 5 = (d + 5) + 1 by omega, pow_succ]; omega
    have hpow6 : 2 ^ (d + 6) = 2 * 2 ^ (d + 5) := by
      rw [show d + 6 = (d + 5) + 1 by omega, pow_succ]; omega
    have hpow7 : 2 ^ (d + 1 + 6) = 2 * 2 ^ (d + 6) := by
      rw [show d + 1 + 6 = (d + 6) + 1 by omega, pow_succ]; omega
    omega

/-- For any finite vertex set `V` with `6 ≤ Fintype.card V`, the hypergraph information subspace
`𝒯_H^*` of `twoFourHypergraph V` is strictly smaller than `hypergraphSafeSubspace`:
`𝒯_H^* < 𝒯_H`. -/
theorem hypergraphInfoSubspace_twoFourHypergraph_lt (V : Type*) [Fintype V]
    (hcard : 6 ≤ Fintype.card V) :
    hypergraphInfoSubspace (twoFourHypergraph V) <
      hypergraphSafeSubspace (twoFourHypergraph V) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle := hypergraphInfoSubspace_le_hypergraphSafeSubspace (twoFourHypergraph V)
  have hdim_lt : Module.finrank ℝ (hypergraphInfoSubspace (twoFourHypergraph V)) <
      Module.finrank ℝ (hypergraphSafeSubspace (twoFourHypergraph V)) := by
    calc
      Module.finrank ℝ (hypergraphInfoSubspace (twoFourHypergraph V))
          ≤ 2 ^ (Fintype.card V - 1) + 1 :=
        finrank_hypergraphInfoSubspace_twoFourHypergraph_le V
      _ < 2 ^ Fintype.card V - (Fintype.card V).choose 2 - (Fintype.card V).choose 4 :=
        choose_two_four_growth hcard
      _ = Module.finrank ℝ (hypergraphSafeSubspace (twoFourHypergraph V)) :=
        (finrank_hypergraphSafeSubspace_twoFourHypergraph V).symm
  exact lt_of_le_of_ne hle fun heq ↦ (ne_of_lt hdim_lt)
    (congrArg (fun W : Submodule ℝ (EuclideanSpace ℝ (Finset V)) ↦ Module.finrank ℝ W) heq)

/-- Concrete `6`-vertex specialization witnessing `𝒯_H^* < 𝒯_H` on `Fin 6`
(`dim 𝒯_H^* ≤ 33 < 34 = dim 𝒯_H`). -/
theorem hypergraphInfoSubspace_twoFourHypergraph_fin6_lt :
    hypergraphInfoSubspace (twoFourHypergraph (Fin 6)) <
      hypergraphSafeSubspace (twoFourHypergraph (Fin 6)) :=
  hypergraphInfoSubspace_twoFourHypergraph_lt (Fin 6) (by decide)

end TwoFourCounterexample

end Papers.arxiv_2508_21276
