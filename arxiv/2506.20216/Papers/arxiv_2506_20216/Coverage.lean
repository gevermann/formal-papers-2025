/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Rosolia, Marc Bataillou Almagro, George
   Iosifidis, Martin Gross, Georgios Paschos, "Speed-Aware Network Design: A Parametric
   Optimization Approach", arXiv:2506.20216, https://arxiv.org/abs/2506.20216v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_20216/README.md.
-/

public import Papers.arxiv_2506_20216.Defs
public import TauCeti.Order.Lattice.Submodular

/-!
# Unique-Item Coverage Function (`I_d`) and Submodularity

Formalization of Section 3.2–3.3 (`\eqref{eq:example-Ud}` and `\eqref{eq:Id_function}`) of
Rosolia et al. (`arXiv:2506.20216v1`):

1. **Subset unique-item count (`β_s`)**: `subsetUniqueItems` (`⋃_{o ∈ s} U_o`) and
   `uniqueItemCount` (`|⋃_{o ∈ s} U_o|`), monotonicity `uniqueItemCount_mono`, lattice
   submodularity `isSubmodular_uniqueItemCount` and `isSubmodular_uniqueItemCount_real` via
   `TauCeti.IsSubmodular`, and diminishing-returns inequality
   `uniqueItemCount_diminishing_returns`.
2. **Multilinear coverage polynomial (`I_d(z)`)**: `coverageFun` (`\eqref{eq:Id_function}`),
   barycentric identity `coverageFun_eq_sum_multilinearWeight` with
   `Optimization.ConcaveClosure.multilinearWeight`, Möbius-extension equivalence
   `coverageFun_eq_evalReal` with `Optimization.PseudoBoolean.evalReal`, exact binary evaluation
   `coverageFun_binary` (`|⋃_{o : z_{od} = 1} U_o|`), singleton evaluation
   `coverageFun_singleton` (`I_d(1_o) = |U_o|`), binary diminishing returns
   `coverageFun_diminishing_returns`, and the two-origin Venn formula `coverageFun_twoOrigins`
   (`\eqref{eq:example-Ud}`).

## Main declarations

- `Papers.arxiv_2506_20216.subsetUniqueItems`, `Papers.arxiv_2506_20216.uniqueItemCount`,
  `Papers.arxiv_2506_20216.isSubmodular_uniqueItemCount`,
  `Papers.arxiv_2506_20216.isSubmodular_uniqueItemCount_real`,
  `Papers.arxiv_2506_20216.uniqueItemCount_submodular`,
  `Papers.arxiv_2506_20216.uniqueItemCount_diminishing_returns`: subset union cardinality and
  submodularity.
- `Papers.arxiv_2506_20216.coverageBool`, `Papers.arxiv_2506_20216.coverageFun`,
  `Papers.arxiv_2506_20216.coverageFun_eq_sum_multilinearWeight`,
  `Papers.arxiv_2506_20216.coverageFun_eq_evalReal`,
  `Papers.arxiv_2506_20216.coverageFun_binary`,
  `Papers.arxiv_2506_20216.coverageFun_singleton`,
  `Papers.arxiv_2506_20216.coverageFun_diminishing_returns`,
  `Papers.arxiv_2506_20216.coverageFun_twoOrigins`: multilinear coverage polynomial `I_d`.

## Source correspondence

Corresponds to Section 3.2 (`\eqref{eq:example-Ud}`–`\eqref{eq:Id_function}`) and the
submodularity discussion in Section 3.3 of `arXiv:2506.20216v1`
(`sec3-model.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open BigOperators Finset Optimization.ConcaveClosure
open PaperLib.Optimization.PseudoBoolean

namespace Papers.arxiv_2506_20216

section Coverage

variable {V : Type*} {Hom : V → V → Type*}
  [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
  {N : TransportNetwork V Hom} {K : Type*} [Fintype K] [DecidableEq K]
  {Item : Type*} [Fintype Item] [DecidableEq Item]

/-! ### 1. Subset Unique-Item Count and Submodularity -/

/-- Union `⋃_{o ∈ s} U_o` of unique items stored at a subset `s ⊆ O` of origin nodes. -/
def subsetUniqueItems (inv : OriginInventory N Item) (s : Finset ↥N.origins) : Finset Item :=
  s.biUnion inv.stock

/-- Definitional unfolding of `subsetUniqueItems`. -/
lemma subsetUniqueItems_def (inv : OriginInventory N Item) (s : Finset ↥N.origins) :
    subsetUniqueItems inv s = s.biUnion inv.stock := rfl

@[simp]
theorem subsetUniqueItems_empty (inv : OriginInventory N Item) :
    subsetUniqueItems inv ∅ = ∅ := by
  simp [subsetUniqueItems]

@[simp]
theorem subsetUniqueItems_singleton (inv : OriginInventory N Item) (o : ↥N.origins) :
    subsetUniqueItems inv {o} = inv.stock o := by
  simp [subsetUniqueItems]

@[simp]
theorem subsetUniqueItems_union (inv : OriginInventory N Item) (s t : Finset ↥N.origins) :
    subsetUniqueItems inv (s ∪ t) = subsetUniqueItems inv s ∪ subsetUniqueItems inv t := by
  ext x
  simp only [subsetUniqueItems_def, Finset.mem_biUnion, Finset.mem_union]
  exact ⟨fun ⟨a, ha, hx⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, hx⟩) (fun h ↦ Or.inr ⟨a, h, hx⟩),
    fun h ↦ h.elim (fun ⟨a, ha, hx⟩ ↦ ⟨a, Or.inl ha, hx⟩) (fun ⟨a, ha, hx⟩ ↦ ⟨a, Or.inr ha, hx⟩)⟩

theorem subsetUniqueItems_inter_subset (inv : OriginInventory N Item) (s t : Finset ↥N.origins) :
    subsetUniqueItems inv (s ∩ t) ⊆ subsetUniqueItems inv s ∩ subsetUniqueItems inv t := by
  intro x hx
  rw [subsetUniqueItems_def, Finset.mem_biUnion] at hx
  rcases hx with ⟨o, ho, hxo⟩
  rw [Finset.mem_inter] at ho
  exact Finset.mem_inter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨o, ho.1, hxo⟩, Finset.mem_biUnion.mpr ⟨o, ho.2, hxo⟩⟩

/-- Unique-item count `β_s = |⋃_{o ∈ s} U_o|` for subset `s ⊆ O`. -/
def uniqueItemCount (inv : OriginInventory N Item) (s : Finset ↥N.origins) : ℕ :=
  (subsetUniqueItems inv s).card

/-- Definitional unfolding of `uniqueItemCount`. -/
lemma uniqueItemCount_def (inv : OriginInventory N Item) (s : Finset ↥N.origins) :
    uniqueItemCount inv s = (subsetUniqueItems inv s).card := rfl

@[simp]
theorem uniqueItemCount_empty (inv : OriginInventory N Item) :
    uniqueItemCount inv ∅ = 0 := by
  simp [uniqueItemCount]

@[simp]
theorem uniqueItemCount_singleton (inv : OriginInventory N Item) (o : ↥N.origins) :
    uniqueItemCount inv {o} = (inv.stock o).card := by
  simp [uniqueItemCount]

/-- Monotonicity of unique-item coverage: `s ⊆ t → β_s ≤ β_t`. -/
theorem uniqueItemCount_mono (inv : OriginInventory N Item) {s t : Finset ↥N.origins}
    (hst : s ⊆ t) : uniqueItemCount inv s ≤ uniqueItemCount inv t :=
  Finset.card_le_card
    (Finset.biUnion_subset.mpr fun _ ho ↦ Finset.subset_biUnion_of_mem inv.stock (hst ho))

/-- **Submodularity** of unique-item coverage: `β_{s ∪ t} + β_{s ∩ t} ≤ β_s + β_t`. -/
theorem uniqueItemCount_submodular (inv : OriginInventory N Item) (s t : Finset ↥N.origins) :
    uniqueItemCount inv (s ∪ t) + uniqueItemCount inv (s ∩ t) ≤
      uniqueItemCount inv s + uniqueItemCount inv t := by
  have hinter : uniqueItemCount inv (s ∩ t) ≤
      (subsetUniqueItems inv s ∩ subsetUniqueItems inv t).card :=
    Finset.card_le_card (subsetUniqueItems_inter_subset inv s t)
  have hunion : (subsetUniqueItems inv (s ∪ t)).card +
      (subsetUniqueItems inv s ∩ subsetUniqueItems inv t).card =
      uniqueItemCount inv s + uniqueItemCount inv t := by
    rw [subsetUniqueItems_union]
    exact Finset.card_union_add_card_inter (subsetUniqueItems inv s) (subsetUniqueItems inv t)
  rw [uniqueItemCount_def (inv := inv) (s ∪ t)]
  linarith

/-- Submodularity in `ℝ`. -/
theorem uniqueItemCount_submodular_real (inv : OriginInventory N Item) (s t : Finset ↥N.origins) :
    (uniqueItemCount inv (s ∪ t) : ℝ) + (uniqueItemCount inv (s ∩ t) : ℝ) ≤
      (uniqueItemCount inv s : ℝ) + (uniqueItemCount inv t : ℝ) := by
  exact_mod_cast uniqueItemCount_submodular inv s t

/-- `uniqueItemCount inv` satisfies `TauCeti.IsSubmodular` on `Finset ↥N.origins`. -/
theorem isSubmodular_uniqueItemCount (inv : OriginInventory N Item) :
    TauCeti.IsSubmodular (uniqueItemCount inv) :=
  (TauCeti.isSubmodular_def _).mpr fun s t ↦ uniqueItemCount_submodular inv s t

/-- Real-valued `uniqueItemCount inv` satisfies `TauCeti.IsSubmodular` on `Finset ↥N.origins`. -/
theorem isSubmodular_uniqueItemCount_real (inv : OriginInventory N Item) :
    TauCeti.IsSubmodular (fun s : Finset ↥N.origins ↦ (uniqueItemCount inv s : ℝ)) :=
  (TauCeti.isSubmodular_def _).mpr fun s t ↦ uniqueItemCount_submodular_real inv s t

/-- **Diminishing returns** of unique-item coverage: adding origin `o ∉ t` to a larger set
`t ⊇ s` produces a smaller marginal coverage gain than adding `o` to `s`. -/
theorem uniqueItemCount_diminishing_returns (inv : OriginInventory N Item)
    {s t : Finset ↥N.origins} (hst : s ⊆ t) {o : ↥N.origins} (ho : o ∉ t) :
    (uniqueItemCount inv (insert o t) : ℝ) - (uniqueItemCount inv t : ℝ) ≤
      (uniqueItemCount inv (insert o s) : ℝ) - (uniqueItemCount inv s : ℝ) := by
  have hos : o ∉ s := fun h ↦ ho (hst h)
  have hunion : insert o s ∪ t = insert o t := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  have hinter : insert o s ∩ t = s := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxs, hxt⟩
      · exact False.elim (ho hxt)
      · exact hxs
    · intro hxs
      exact ⟨Or.inr hxs, hst hxs⟩
  have hsub := uniqueItemCount_submodular_real inv (insert o s) t
  rw [hunion, hinter] at hsub
  linarith

theorem uniqueItemCount_marginal_le_singleton (inv : OriginInventory N Item)
    (s : Finset ↥N.origins) (o : ↥N.origins) :
    (uniqueItemCount inv (insert o s) : ℝ) - (uniqueItemCount inv s : ℝ) ≤
      ((inv.stock o).card : ℝ) := by
  by_cases ho : o ∈ s
  · rw [Finset.insert_eq_of_mem ho, sub_self]
    exact Nat.cast_nonneg _
  · have hdr := uniqueItemCount_diminishing_returns inv (Finset.empty_subset s) ho
    have hsing : uniqueItemCount inv (insert o ∅) = (inv.stock o).card :=
      uniqueItemCount_singleton inv o
    rw [hsing, uniqueItemCount_empty, Nat.cast_zero, sub_zero] at hdr
    exact hdr

/-! ### 2. Coverage Function `I_d(z)` and Barycentric / Pseudo-Boolean Bridges -/

/-- Boolean-cube coverage evaluation `b ↦ |⋃_{o ∈ O_d, b o = true} U_o|` on `{0, 1}^{O}`. -/
noncomputable def coverageBool (D : CommodityDemand N K) (inv : OriginInventory N Item) (d : V)
    (b : ↥N.origins → Bool) : ℝ :=
  (uniqueItemCount inv ((originsFor D d).filter fun o ↦ b o = true) : ℝ)

/-- Definitional unfolding of `coverageBool`. -/
lemma coverageBool_def (D : CommodityDemand N K) (inv : OriginInventory N Item) (d : V)
    (b : ↥N.origins → Bool) :
    coverageBool D inv d b =
      (uniqueItemCount inv ((originsFor D d).filter fun o ↦ b o = true) : ℝ) := rfl

/-- Multilinear Next-Day Delivery coverage function `I_d(z)` (`\eqref{eq:Id_function}`):
`I_d(z) = ∑_{s ∈ P(O_d)} β_s ∏_{i ∈ s} z_i ∏_{j ∈ O_d \ s} (1 - z_j)`. -/
noncomputable def coverageFun (D : CommodityDemand N K) (inv : OriginInventory N Item) (d : V)
    (z : ↥N.origins → ℝ) : ℝ :=
  ∑ s ∈ (originsFor D d).powerset,
    (uniqueItemCount inv s : ℝ) * (∏ i ∈ s, z i) * (∏ j ∈ originsFor D d \ s, (1 - z j))

/-- Definitional unfolding of `coverageFun`. -/
lemma coverageFun_def (D : CommodityDemand N K) (inv : OriginInventory N Item) (d : V)
    (z : ↥N.origins → ℝ) :
    coverageFun D inv d z =
      ∑ s ∈ (originsFor D d).powerset,
        (uniqueItemCount inv s : ℝ) * (∏ i ∈ s, z i) *
          (∏ j ∈ originsFor D d \ s, (1 - z j)) := rfl

/-- Unit-vector indicator `1_o ∈ {0, 1}^{O}` with `1` at origin `o` and `0` elsewhere. -/
def originUnitVec (o : ↥N.origins) : ↥N.origins → ℝ :=
  hypercubeVertex (fun o' : ↥N.origins ↦ decide (o' = o))

/-- Definitional unfolding of `originUnitVec`. -/
lemma originUnitVec_def (o : ↥N.origins) :
    originUnitVec o = hypercubeVertex (fun o' : ↥N.origins ↦ decide (o' = o)) := rfl

@[simp, grind =]
lemma originUnitVec_apply (o o' : ↥N.origins) :
    originUnitVec o o' = if o' = o then 1 else 0 := by
  rw [originUnitVec_def, hypercubeVertex_apply]
  by_cases h : o' = o <;> simp [h]

private lemma sum_bool_prod_eq_one {O : Type*} [DecidableEq O]
    (T : Finset O) (z : O → ℝ) :
    (∑ f : T → Bool, ∏ k : T, if f k then z k.1 else 1 - z k.1) = 1 := by
  let g : T → Bool → ℝ := fun k bit ↦ if bit then z k.1 else 1 - z k.1
  change (∑ f : T → Bool, ∏ k : T, g k (f k)) = 1
  rw [← Fintype.prod_sum g]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [g]

/-- Exact barycentric identity: for EVERY real vector `z : ↥N.origins → ℝ`, the multilinear
coverage polynomial `coverageFun D inv d z` equals
`∑ b : ↥N.origins → Bool, multilinearWeight z b * coverageBool D inv d b`. -/
theorem coverageFun_eq_sum_multilinearWeight (D : CommodityDemand N K)
    (inv : OriginInventory N Item) (d : V) (z : ↥N.origins → ℝ) :
    coverageFun D inv d z =
      ∑ b : ↥N.origins → Bool, multilinearWeight z b * coverageBool D inv d b := by
  classical
  rw [coverageFun_def]
  set Od := originsFor D d
  let φ : (↥N.origins → Bool) → Finset ↥N.origins := fun b ↦ Od.filter fun o ↦ b o = true
  have hfib : (∑ b : ↥N.origins → Bool, multilinearWeight z b * coverageBool D inv d b) =
      ∑ s ∈ Od.powerset,
        ∑ b ∈ Finset.univ.filter (fun b ↦ φ b = s),
          multilinearWeight z b * coverageBool D inv d b := by
    refine (Finset.sum_fiberwise_of_maps_to (fun b _ ↦ Finset.mem_powerset.mpr
      (Finset.filter_subset _ Od)) _).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsOd : s ⊆ Od := Finset.mem_powerset.mp hs
  have hcov : ∀ b ∈ Finset.univ.filter (fun b ↦ φ b = s),
      coverageBool D inv d b = (uniqueItemCount inv s : ℝ) := fun b hb ↦ by
    rw [coverageBool_def]
    exact congrArg (fun t ↦ (uniqueItemCount inv t : ℝ)) (Finset.mem_filter.mp hb).2
  have hsum_cov : (∑ b ∈ Finset.univ.filter (fun b ↦ φ b = s),
      multilinearWeight z b * coverageBool D inv d b) =
      (uniqueItemCount inv s : ℝ) *
        ∑ b ∈ Finset.univ.filter (fun b ↦ φ b = s), multilinearWeight z b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [hcov b hb, mul_comm]
  rw [hsum_cov, mul_assoc]
  congr 1
  let eCompl : (↥(Odᶜ) → Bool) ≃ {b : ↥N.origins → Bool // φ b = s} :=
    { toFun := fun f ↦
        ⟨fun o ↦ if ho : o ∈ Od then decide (o ∈ s) else f ⟨o, Finset.mem_compl.mpr ho⟩, by
        ext o
        simp only [φ, Finset.mem_filter]
        constructor
        · rintro ⟨ho, hdec⟩
          simpa [ho] using hdec
        · intro hos
          have ho : o ∈ Od := hsOd hos
          simp [ho, hos]⟩
      invFun := fun b k ↦ b.1 k.1
      left_inv := fun f ↦ by
        ext ⟨o, ho⟩
        have hnot : o ∉ Od := Finset.mem_compl.mp ho
        simp [hnot]
      right_inv := fun ⟨b, hb⟩ ↦ by
        ext o
        by_cases ho : o ∈ Od
        · have hmem : o ∈ s ↔ b o = true := by
            rw [← hb]
            simp [φ, ho]
          by_cases hbo : b o = true
          · simp [ho, hmem.mpr hbo, hbo]
          · have hbf : b o = false := Bool.eq_false_iff.mpr hbo
            have hns : o ∉ s := fun h ↦ hbo (hmem.mp h)
            simp [ho, hns, hbf]
        · simp [ho] }
  have hbij : (∑ b ∈ Finset.univ.filter (fun b ↦ φ b = s), multilinearWeight z b) =
      ∑ f : ↥(Odᶜ) → Bool, multilinearWeight z (eCompl f).1 := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun b ↦ φ b = s))]
    have hsort : (∑ x : {b : ↥N.origins → Bool // b ∈ Finset.univ.filter (fun b ↦ φ b = s)},
        multilinearWeight z x.1) =
        ∑ x : {b : ↥N.origins → Bool // φ b = s}, multilinearWeight z x.1 := by
      refine Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun u : {b // φ b = s} ↦ u.1) h))
        (fun y _ ↦ ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [hsort]
    exact Fintype.sum_equiv eCompl.symm _ _ fun x ↦ by simp
  rw [hbij]
  have hprod_factor : ∀ f : ↥(Odᶜ) → Bool,
      multilinearWeight z (eCompl f).1 =
        ((∏ i ∈ s, z i) * (∏ j ∈ Od \ s, (1 - z j))) *
          (∏ k : ↥(Odᶜ), if f k then z k.1 else 1 - z k.1) := fun f ↦ by
    rw [multilinearWeight_apply]
    have huniv_split : (Finset.univ : Finset ↥N.origins) = Od ∪ Odᶜ :=
      (Finset.union_compl Od).symm
    have hOd_prod : (∏ x ∈ Od, if (eCompl f).1 x then z x else 1 - z x) =
        (∏ i ∈ s, z i) * ∏ j ∈ Od \ s, (1 - z j) := by
      rw [← Finset.prod_sdiff hsOd, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have ho : i ∈ Od := hsOd hi
        simp [eCompl, ho, hi]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        obtain ⟨ho, hns⟩ := Finset.mem_sdiff.mp hj
        simp [eCompl, ho, hns]
    have hcompl_prod : (∏ k ∈ Odᶜ, if (eCompl f).1 k then z k else 1 - z k) =
        ∏ k : ↥(Odᶜ), if f k then z k.1 else 1 - z k.1 := by
      rw [← Finset.prod_coe_sort Odᶜ]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hnot : k.1 ∉ Od := Finset.mem_compl.mp k.2
      simp [eCompl, hnot]
    rw [huniv_split, Finset.prod_union disjoint_compl_right, hOd_prod, hcompl_prod]
  simp_rw [hprod_factor, ← Finset.mul_sum, sum_bool_prod_eq_one, mul_one]

/-- Exact equivalence with `Optimization.PseudoBoolean.evalReal` via Möbius inversion on
`coverageBool D inv d`. -/
theorem coverageFun_eq_evalReal (D : CommodityDemand N K)
    (inv : OriginInventory N Item) (d : V) (z : ↥N.origins → ℝ) :
    coverageFun D inv d z =
      evalReal (mobiusCoeff (coverageBool D inv d)) z := by
  rw [coverageFun_eq_sum_multilinearWeight, sum_multilinearWeight_mul_eq_evalReal]

/-- At any hypercube vertex `hypercubeVertex b`, `coverageFun D inv d` recovers
`coverageBool D inv d b = |⋃_{o ∈ O_d, b o = true} U_o|`. -/
@[simp]
theorem coverageFun_hypercubeVertex (D : CommodityDemand N K)
    (inv : OriginInventory N Item) (d : V) (b : ↥N.origins → Bool) :
    coverageFun D inv d (hypercubeVertex b) = coverageBool D inv d b := by
  rw [coverageFun_eq_evalReal]
  exact (evalReal_boolIndicator (mobiusCoeff (coverageBool D inv d)) b).trans
    (congrFun (evalCube_mobiusCoeff (coverageBool D inv d)) b)

/-- Exact binary evaluation: for any binary vector `z ∈ {0, 1}^{O}`, `I_d(z)` equals
`|⋃_{o ∈ O_d, z_o = 1} U_o|`. -/
theorem coverageFun_binary (D : CommodityDemand N K) (inv : OriginInventory N Item) (d : V)
    {z : ↥N.origins → ℝ} (hz : ∀ o : ↥N.origins, z o = 0 ∨ z o = 1) :
    coverageFun D inv d z =
      (uniqueItemCount inv ((originsFor D d).filter fun o ↦ z o = 1) : ℝ) := by
  classical
  let b : ↥N.origins → Bool := fun o ↦ decide (z o = 1)
  have hzb : z = hypercubeVertex b := by
    ext o
    rw [hypercubeVertex_apply]
    rcases hz o with h0 | h1
    · simp [b, h0]
    · simp [b, h1]
  have hlhs : coverageFun D inv d z = coverageBool D inv d b := by
    rw [hzb, coverageFun_hypercubeVertex]
  rw [hlhs, coverageBool_def]
  congr 2

@[simp]
theorem coverageFun_zero (D : CommodityDemand N K) (inv : OriginInventory N Item) (d : V) :
    coverageFun D inv d 0 = 0 := by
  have hz : ∀ o : ↥N.origins, (0 : ↥N.origins → ℝ) o = 0 ∨ (0 : ↥N.origins → ℝ) o = 1 :=
    fun _ ↦ Or.inl rfl
  rw [coverageFun_binary D inv d hz]
  have hempty : ((originsFor D d).filter fun o : ↥N.origins ↦ (0 : ↥N.origins → ℝ) o = 1) =
      ∅ := by
    ext o
    simp
  rw [hempty, uniqueItemCount_empty, Nat.cast_zero]

/-- Individual coverage `I_d(1_o)` when taking a short path from `o` and long paths from all
other origins: equals `|U_o|` if `o ∈ O_d` and `0` otherwise. -/
theorem coverageFun_singleton (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) (o : ↥N.origins) :
    coverageFun D inv d (originUnitVec o) =
      if o ∈ originsFor D d then ((inv.stock o).card : ℝ) else 0 := by
  rw [originUnitVec_def, coverageFun_hypercubeVertex, coverageBool_def]
  by_cases ho : o ∈ originsFor D d
  · have hfilt : ((originsFor D d).filter fun o' : ↥N.origins ↦ decide (o' = o) = true) = {o} := by
      ext o'
      simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨ho, rfl⟩⟩
    rw [hfilt, uniqueItemCount_singleton]
    simp [ho]
  · have hfilt : ((originsFor D d).filter fun o' : ↥N.origins ↦ decide (o' = o) = true) = ∅ := by
      ext o'
      simp only [Finset.mem_filter, decide_eq_true_eq, Finset.notMem_empty, iff_false]
      rintro ⟨ho', rfl⟩
      exact ho ho'
    rw [hfilt, uniqueItemCount_empty, Nat.cast_zero]
    simp [ho]

theorem coverageFun_nonneg_of_mem_Icc (D : CommodityDemand N K)
    (inv : OriginInventory N Item) (d : V)
    {z : ↥N.origins → ℝ} (hz : z ∈ Set.pi Set.univ fun _ : ↥N.origins ↦ Set.Icc (0 : ℝ) 1) :
    0 ≤ coverageFun D inv d z := by
  rw [coverageFun_eq_sum_multilinearWeight]
  exact Finset.sum_nonneg fun b _ ↦
    mul_nonneg (multilinearWeight_nonneg hz b) (Nat.cast_nonneg _)

/-- **Binary diminishing returns** (`sec3-model.tex`, Section 3.3): for binary vectors `z ≤ z'`
on `{0, 1}^{O}` and an origin `o₀` with `z o₀ = 0` and `z' o₀ = 0`, activating `o₀` yields a
smaller marginal coverage gain `I_d(z' + e_{o₀}) - I_d(z') ≤ I_d(z + e_{o₀}) - I_d(z)` at `z'`. -/
theorem coverageFun_diminishing_returns (D : CommodityDemand N K)
    (inv : OriginInventory N Item) (d : V) {z z' : ↥N.origins → ℝ}
    (hz : ∀ o, z o = 0 ∨ z o = 1) (hz' : ∀ o, z' o = 0 ∨ z' o = 1)
    (hle : ∀ o, z o ≤ z' o) {o₀ : ↥N.origins} (hzo : z o₀ = 0) (hz'o : z' o₀ = 0) :
    coverageFun D inv d (Function.update z' o₀ 1) - coverageFun D inv d z' ≤
      coverageFun D inv d (Function.update z o₀ 1) - coverageFun D inv d z := by
  classical
  have hzu : ∀ o, Function.update z o₀ 1 o = 0 ∨ Function.update z o₀ 1 o = 1 := fun o ↦ by
    by_cases ho : o = o₀
    · simp [ho]
    · simp [ho, hz o]
  have hz'u : ∀ o, Function.update z' o₀ 1 o = 0 ∨ Function.update z' o₀ 1 o = 1 := fun o ↦ by
    by_cases ho : o = o₀
    · simp [ho]
    · simp [ho, hz' o]
  rw [coverageFun_binary D inv d hzu, coverageFun_binary D inv d hz,
    coverageFun_binary D inv d hz'u, coverageFun_binary D inv d hz']
  by_cases ho₀ : o₀ ∈ originsFor D d
  · let S := (originsFor D d).filter fun o ↦ z o = 1
    let T := (originsFor D d).filter fun o ↦ z' o = 1
    have hST : S ⊆ T := fun o ho ↦ by
      rw [Finset.mem_filter] at ho ⊢
      refine ⟨ho.1, ?_⟩
      rcases hz' o with h0 | h1
      · linarith [hle o]
      · exact h1
    have hoT : o₀ ∉ T := fun h ↦ by
      have := (Finset.mem_filter.mp h).2
      linarith
    have hSu : ((originsFor D d).filter fun o ↦ Function.update z o₀ 1 o = 1) = insert o₀ S := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_insert, S]
      by_cases ho : o = o₀
      · subst ho
        simp [ho₀]
      · simp [ho]
    have hTu : ((originsFor D d).filter fun o ↦ Function.update z' o₀ 1 o = 1) = insert o₀ T := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_insert, T]
      by_cases ho : o = o₀
      · subst ho
        simp [ho₀]
      · simp [ho]
    rw [hSu, hTu]
    exact uniqueItemCount_diminishing_returns inv hST hoT
  · have hSeq : ((originsFor D d).filter fun o ↦ Function.update z o₀ 1 o = 1) =
        (originsFor D d).filter fun o ↦ z o = 1 := by
      refine Finset.filter_congr fun o ho ↦ ?_
      have hne : o ≠ o₀ := fun heq ↦ ho₀ (heq ▸ ho)
      simp [hne]
    have hTeq : ((originsFor D d).filter fun o ↦ Function.update z' o₀ 1 o = 1) =
        (originsFor D d).filter fun o ↦ z' o = 1 := by
      refine Finset.filter_congr fun o ho ↦ ?_
      have hne : o ≠ o₀ := fun heq ↦ ho₀ (heq ▸ ho)
      simp [hne]
    rw [hSeq, hTeq, sub_self, sub_self]

/-- Two-origin Venn coverage identity (`\eqref{eq:example-Ud}`): when `O_d = {o₁, o₂}` with
`o₁ ≠ o₂`, `I_d(z)` equals
`|U_{o₁}| z_{o₁} (1 - z_{o₂}) + |U_{o₂}| z_{o₂} (1 - z_{o₁}) + |U_{o₁} ∪ U_{o₂}| z_{o₁} z_{o₂}`. -/
theorem coverageFun_twoOrigins (D : CommodityDemand N K) (inv : OriginInventory N Item) (d : V)
    {o₁ o₂ : ↥N.origins} (hne : o₁ ≠ o₂) (hOd : originsFor D d = {o₁, o₂})
    (z : ↥N.origins → ℝ) :
    coverageFun D inv d z =
      ((inv.stock o₁).card : ℝ) * z o₁ * (1 - z o₂) +
        ((inv.stock o₂).card : ℝ) * z o₂ * (1 - z o₁) +
        (((inv.stock o₁ ∪ inv.stock o₂).card : ℝ)) * z o₁ * z o₂ := by
  rw [coverageFun_def, hOd]
  have hpow : ({o₁, o₂} : Finset ↥N.origins).powerset = {∅, {o₁}, {o₂}, {o₁, o₂}} := by
    ext s
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hs
      by_cases h1 : o₁ ∈ s <;> by_cases h2 : o₂ ∈ s
      · right; right; right
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
        have hx' := hs hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx'
        exact hx'
      · right; left
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ h1⟩
        have hx' := hs hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx'
        exact hx'.resolve_right fun h ↦ h2 (h ▸ hx)
      · right; right; left
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ h2⟩
        have hx' := hs hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx'
        exact hx'.resolve_left fun h ↦ h1 (h ▸ hx)
      · left
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hx' := hs hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl <;> contradiction
    · rintro (rfl | rfl | rfl | rfl)
      · exact Finset.empty_subset _
      · exact Finset.singleton_subset_iff.mpr (by simp)
      · exact Finset.singleton_subset_iff.mpr (by simp)
      · exact Finset.Subset.rfl
  rw [hpow]
  have hnot1 : (∅ : Finset ↥N.origins) ∉ ({({o₁} : Finset ↥N.origins), {o₂}, {o₁, o₂}} :
      Finset (Finset ↥N.origins)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact Finset.singleton_ne_empty o₁ h.symm
    · exact Finset.singleton_ne_empty o₂ h.symm
    · exact Finset.insert_ne_empty o₁ {o₂} h.symm
  have hnot2 : ({o₁} : Finset ↥N.origins) ∉ ({({o₂} : Finset ↥N.origins), {o₁, o₂}} :
      Finset (Finset ↥N.origins)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hne (Finset.singleton_injective h)
    · have ho₂ : o₂ ∈ ({o₁, o₂} : Finset ↥N.origins) := by simp
      rw [← h, Finset.mem_singleton] at ho₂
      exact hne ho₂.symm
  have hnot3 : ({o₂} : Finset ↥N.origins) ∉ ({({o₁, o₂} : Finset ↥N.origins)} :
      Finset (Finset ↥N.origins)) := by
    simp only [Finset.mem_singleton]
    intro h
    have ho₁ : o₁ ∈ ({o₁, o₂} : Finset ↥N.origins) := by simp
    rw [← h, Finset.mem_singleton] at ho₁
    exact hne ho₁
  rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
    Finset.sum_singleton]
  have hs0 : ({o₁, o₂} : Finset ↥N.origins) \ ∅ = {o₁, o₂} := Finset.sdiff_empty
  have hs1 : ({o₁, o₂} : Finset ↥N.origins) \ {o₁} = {o₂} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, hne1⟩
      · exact False.elim (hne1 rfl)
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hne.symm⟩
  have hs2 : ({o₁, o₂} : Finset ↥N.origins) \ {o₂} = {o₁} := by
    ext x; simp [hne]
  have hs12 : ({o₁, o₂} : Finset ↥N.origins) \ {o₁, o₂} = ∅ := Finset.sdiff_self _
  have hu12 : uniqueItemCount inv {o₁, o₂} = (inv.stock o₁ ∪ inv.stock o₂).card := by
    simp [uniqueItemCount, subsetUniqueItems]
  rw [hs0, hs1, hs2, hs12, uniqueItemCount_empty, uniqueItemCount_singleton,
    uniqueItemCount_singleton, hu12]
  simp only [Nat.cast_zero, zero_mul, Finset.prod_empty, mul_one, zero_add,
    Finset.prod_singleton, Finset.prod_pair hne]
  ring

end Coverage

end Papers.arxiv_2506_20216
