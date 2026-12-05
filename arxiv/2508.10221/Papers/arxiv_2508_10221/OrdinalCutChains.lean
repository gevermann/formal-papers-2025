module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Ginsburg and Bill Sands,
   "Cutsets in ${\mathcal P}(X)$", arXiv:2508.10221 (v1), https://arxiv.org/abs/2508.10221v1.
   Original paper copyright (c) 2025 John Ginsburg and Bill Sands, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Papers.arxiv_2508_10221.Defs

/-!
# Initial-Ordinal Cut Chains and Finite Contrast in Power Sets

This module develops the initial-ordinal helpers, Section 2 Lemma 1 (constructing a maximal chain
`ordinalCutChain A` in $\mathcal{P}(\kappa)$ containing a prescribed subset $A$), Section 2
Lemma 2 (`exists_sdiff_Iio_mem_or_exists_union_Iio_mem` for non-trivial cutsets in
$\mathcal{P}(\kappa)$), and the Section 3 finite level-set contrast benchmark on `Fin 2`,
formalized inside `namespace Papers.arxiv_2508_10221` for John Ginsburg and Bill Sands,
*Cutsets in $\mathcal{P}(X)$* (`arXiv:2508.10221v1`), under standard Lean axioms.

## Main declarations

- Initial-ordinal helpers:
  - `Papers.arxiv_2508_10221.mk_Iio_ord_toType_lt`
  - `Papers.arxiv_2508_10221.mk_Iic_ord_toType_lt`
  - `Papers.arxiv_2508_10221.nonempty_ord_toType_iff`
  - `Papers.arxiv_2508_10221.nonempty_ord_toType_of_aleph0_le`
  - `Papers.arxiv_2508_10221.noMaxOrder_ord_toType`
  - `Papers.arxiv_2508_10221.exists_gt_ord_toType`
- Section 2 Lemma 1 (`ordinalCutChain` maximal chain containing `A`):
  - `Papers.arxiv_2508_10221.empty_mem_ordinalCutChain`
  - `Papers.arxiv_2508_10221.univ_mem_ordinalCutChain`
  - `Papers.arxiv_2508_10221.sdiff_Iio_mem_ordinalCutChain`
  - `Papers.arxiv_2508_10221.union_Iio_mem_ordinalCutChain`
  - `Papers.arxiv_2508_10221.mem_ordinalCutChain_self`
  - `Papers.arxiv_2508_10221.isChain_ordinalCutChain`
  - `Papers.arxiv_2508_10221.isMaxChain_ordinalCutChain`
  - `Papers.arxiv_2508_10221.isMaxChain_ordinalCutChain_and_mem`
- Section 2 Lemma 2:
  - `Papers.arxiv_2508_10221.exists_sdiff_Iio_mem_or_exists_union_Iio_mem`
- Section 3 finite level-set contrast benchmark on `Fin 2`:
  - `Papers.arxiv_2508_10221.isNontrivialCutset_ncard_eq_one_fin_two`
  - `Papers.arxiv_2508_10221.isAntichain_ncard_eq_one_fin_two`
  - `Papers.arxiv_2508_10221.minimal_isCutset_ncard_eq_one_fin_two`
  - `Papers.arxiv_2508_10221.isNontrivialCutset_and_isAntichain_and_minimal_ncard_eq_one_fin_two`
-/

public section

namespace Papers.arxiv_2508_10221

universe u

open Cardinal Set

/-! ### 1. Initial-Ordinal Helpers -/

/-- For every cardinal `κ` and `α : κ.ord.ToType`, the strict initial segment `Set.Iio α` has
cardinality strictly less than `κ`. -/
theorem mk_Iio_ord_toType_lt {κ : Cardinal.{u}} (α : κ.ord.ToType) :
    #(Set.Iio α) < κ := by
  have h := Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at h

/-- For every infinite cardinal `κ` and `α : κ.ord.ToType`, the closed initial segment `Set.Iic α`
has cardinality strictly less than `κ`. -/
theorem mk_Iic_ord_toType_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (α : κ.ord.ToType) :
    #(Set.Iic α) < κ := by
  have h := Cardinal.mk_Iic_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    (by rwa [Cardinal.mk_ord_toType])
  rwa [Cardinal.mk_ord_toType] at h

/-- `κ.ord.ToType` is nonempty if and only if `κ ≠ 0`. -/
theorem nonempty_ord_toType_iff {κ : Cardinal.{u}} :
    Nonempty κ.ord.ToType ↔ κ ≠ 0 := by
  rw [Ordinal.nonempty_toType_iff, ne_eq, Cardinal.ord_eq_zero]

/-- For every infinite cardinal `κ`, `κ.ord.ToType` is nonempty. -/
theorem nonempty_ord_toType_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Nonempty κ.ord.ToType :=
  nonempty_ord_toType_iff.mpr (Cardinal.aleph0_pos.trans_le hκ).ne'

/-- For every infinite cardinal `κ`, `κ.ord.ToType` has no maximum element (since `κ.ord` is a
limit ordinal). -/
theorem noMaxOrder_ord_toType {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    NoMaxOrder κ.ord.ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (Cardinal.isSuccLimit_ord hκ).isSuccPrelimit

/-- For every infinite cardinal `κ` and `α : κ.ord.ToType`, there exists `β : κ.ord.ToType` with
`α < β`. -/
theorem exists_gt_ord_toType {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (α : κ.ord.ToType) :
    ∃ β : κ.ord.ToType, α < β :=
  (noMaxOrder_ord_toType hκ).exists_gt α

/-! ### 2. Section 2 Lemma 1 (`ordinalCutChain` Maximal Chain Containing `A`) -/

/-- `∅` belongs to `ordinalCutChain A`. -/
theorem empty_mem_ordinalCutChain {κ : Cardinal.{u}} (A : Set κ.ord.ToType) :
    ∅ ∈ ordinalCutChain A :=
  mem_ordinalCutChain_iff.mpr (Or.inl rfl)

/-- `Set.univ` belongs to `ordinalCutChain A`. -/
theorem univ_mem_ordinalCutChain {κ : Cardinal.{u}} (A : Set κ.ord.ToType) :
    Set.univ ∈ ordinalCutChain A :=
  mem_ordinalCutChain_iff.mpr (Or.inr (Or.inl rfl))

/-- Every `A \ Set.Iio α` belongs to `ordinalCutChain A`. -/
theorem sdiff_Iio_mem_ordinalCutChain {κ : Cardinal.{u}} (A : Set κ.ord.ToType)
    (α : κ.ord.ToType) : A \ Set.Iio α ∈ ordinalCutChain A :=
  mem_ordinalCutChain_iff.mpr (Or.inr (Or.inr (Or.inl ⟨α, rfl⟩)))

/-- Every `A ∪ Set.Iio α` belongs to `ordinalCutChain A`. -/
theorem union_Iio_mem_ordinalCutChain {κ : Cardinal.{u}} (A : Set κ.ord.ToType)
    (α : κ.ord.ToType) : A ∪ Set.Iio α ∈ ordinalCutChain A :=
  mem_ordinalCutChain_iff.mpr (Or.inr (Or.inr (Or.inr ⟨α, rfl⟩)))

/-- For an infinite cardinal `κ` and `A : Set κ.ord.ToType`, `A` belongs to `ordinalCutChain A`
(witnessed at the least element of `κ.ord.ToType`, whose strict initial segment is empty). -/
theorem mem_ordinalCutChain_self {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (A : Set κ.ord.ToType) :
    A ∈ ordinalCutChain A := by
  have hne : (Set.univ : Set κ.ord.ToType).Nonempty :=
    @Set.univ_nonempty _ (nonempty_ord_toType_of_aleph0_le hκ)
  let α₀ : κ.ord.ToType := wellFounded_lt.min Set.univ hne
  have hIio : Set.Iio α₀ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun β hβ ↦
      wellFounded_lt.not_lt_min Set.univ (mem_univ β) hβ
  refine mem_ordinalCutChain_iff.mpr (Or.inr (Or.inr (Or.inr ⟨α₀, ?_⟩)))
  rw [hIio, union_empty]

/-- For every cardinal `κ` and `A : Set κ.ord.ToType`, `ordinalCutChain A` is a chain under
inclusion. -/
theorem isChain_ordinalCutChain {κ : Cardinal.{u}} (A : Set κ.ord.ToType) :
    IsChain (· ⊆ ·) (ordinalCutChain A) := by
  intro S₁ h₁ S₂ h₂ _
  rcases mem_ordinalCutChain_iff.mp h₁ with rfl | rfl | ⟨α, rfl⟩ | ⟨α, rfl⟩
  · exact Or.inl (empty_subset _)
  · exact Or.inr (subset_univ _)
  · rcases mem_ordinalCutChain_iff.mp h₂ with rfl | rfl | ⟨β, rfl⟩ | ⟨β, rfl⟩
    · exact Or.inr (empty_subset _)
    · exact Or.inl (subset_univ _)
    · rcases le_total α β with hαβ | hβα
      · exact Or.inr (sdiff_subset_sdiff_right (Iio_subset_Iio hαβ))
      · exact Or.inl (sdiff_subset_sdiff_right (Iio_subset_Iio hβα))
    · exact Or.inl (sdiff_subset.trans subset_union_left)
  · rcases mem_ordinalCutChain_iff.mp h₂ with rfl | rfl | ⟨β, rfl⟩ | ⟨β, rfl⟩
    · exact Or.inr (empty_subset _)
    · exact Or.inl (subset_univ _)
    · exact Or.inr (sdiff_subset.trans subset_union_left)
    · rcases le_total α β with hαβ | hβα
      · exact Or.inl (union_subset_union_right A (Iio_subset_Iio hαβ))
      · exact Or.inr (union_subset_union_right A (Iio_subset_Iio hβα))

/-- For every infinite cardinal `κ` and `A : Set κ.ord.ToType`, `ordinalCutChain A` is a
maximal chain in `Set κ.ord.ToType` under inclusion. -/
theorem isMaxChain_ordinalCutChain {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (A : Set κ.ord.ToType) :
    IsMaxChain (· ⊆ ·) (ordinalCutChain A) := by
  refine ⟨isChain_ordinalCutChain A, fun T hT hsub ↦ Subset.antisymm hsub fun S hST ↦ ?_⟩
  have hAT : A ∈ T := hsub (mem_ordinalCutChain_self hκ A)
  rcases hT.total hAT hST with hAS | hSA
  · by_cases hSu : S = Set.univ
    · exact hSu ▸ univ_mem_ordinalCutChain A
    · have hne : Sᶜ.Nonempty := nonempty_compl.mpr hSu
      let β : κ.ord.ToType := wellFounded_lt.min Sᶜ hne
      have hβ_notS : β ∉ S := wellFounded_lt.min_mem Sᶜ hne
      have hIio_sub : Set.Iio β ⊆ S := fun ξ hξ ↦
        by_contra fun hξS ↦ wellFounded_lt.not_lt_min Sᶜ (mem_compl hξS) hξ
      have hsub_β : A ∪ Set.Iio β ⊆ S := union_subset hAS hIio_sub
      by_cases heq : S = A ∪ Set.Iio β
      · exact heq ▸ union_Iio_mem_ordinalCutChain A β
      · obtain ⟨γ, hγS, hγ_not⟩ :=
          exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub_β, Ne.symm heq⟩)
        have hγA : γ ∉ A := fun h ↦ hγ_not (Or.inl h)
        have hβ_le_γ : β ≤ γ := not_lt.mp fun h ↦ hγ_not (Or.inr h)
        have hβ_lt_γ : β < γ := lt_of_le_of_ne hβ_le_γ fun h ↦ hβ_notS (h ▸ hγS)
        have hCγT : A ∪ Set.Iio γ ∈ T := hsub (union_Iio_mem_ordinalCutChain A γ)
        rcases hT.total hST hCγT with hS_le | hC_le
        · rcases hS_le hγS with hA | hlt
          · exact (hγA hA).elim
          · exact (lt_irrefl γ hlt).elim
        · exact (hβ_notS (hC_le (Or.inr hβ_lt_γ))).elim
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · exact empty_mem_ordinalCutChain A
    · let β : κ.ord.ToType := wellFounded_lt.min S hne
      have hβS : β ∈ S := wellFounded_lt.min_mem S hne
      have hsub_β : S ⊆ A \ Set.Iio β := fun ξ hξ ↦
        ⟨hSA hξ, wellFounded_lt.not_lt_min S hξ⟩
      by_cases heq : S = A \ Set.Iio β
      · exact heq ▸ sdiff_Iio_mem_ordinalCutChain A β
      · obtain ⟨γ, hγ_mem, hγ_notS⟩ :=
          exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub_β, heq⟩)
        have hβ_le_γ : β ≤ γ := not_lt.mp hγ_mem.2
        have hβ_lt_γ : β < γ := lt_of_le_of_ne hβ_le_γ fun h ↦ hγ_notS (h ▸ hβS)
        have hDγT : A \ Set.Iio γ ∈ T := hsub (sdiff_Iio_mem_ordinalCutChain A γ)
        rcases hT.total hST hDγT with hS_le | hD_le
        · exact ((hS_le hβS).2 hβ_lt_γ).elim
        · exact (hγ_notS (hD_le ⟨hγ_mem.1, lt_irrefl γ⟩)).elim

/-- For every infinite cardinal `κ` and `A : Set κ.ord.ToType`, `ordinalCutChain A` is a
maximal chain in `Set κ.ord.ToType` containing `A`. -/
theorem isMaxChain_ordinalCutChain_and_mem {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (A : Set κ.ord.ToType) :
    IsMaxChain (· ⊆ ·) (ordinalCutChain A) ∧ A ∈ ordinalCutChain A :=
  ⟨isMaxChain_ordinalCutChain hκ A, mem_ordinalCutChain_self hκ A⟩

/-! ### 3. Section 2 Lemma 2 -/

/-- If `κ` is an infinite cardinal and `C` is a non-trivial cutset in `Set κ.ord.ToType`, then for
every `A : Set κ.ord.ToType`, either `A \ Set.Iio α ∈ C` for some `α : κ.ord.ToType` or
`A ∪ Set.Iio α ∈ C` for some `α : κ.ord.ToType`. -/
theorem exists_sdiff_Iio_mem_or_exists_union_Iio_mem {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {C : Set (Set κ.ord.ToType)} (hC : IsNontrivialCutset C) (A : Set κ.ord.ToType) :
    (∃ α : κ.ord.ToType, A \ Set.Iio α ∈ C) ∨ (∃ α : κ.ord.ToType, A ∪ Set.Iio α ∈ C) := by
  obtain ⟨hcut, huniv, hempty⟩ := Order.isNontrivialCutset_set_iff.mp hC
  obtain ⟨S, hSC, hSchain⟩ := hcut (isMaxChain_ordinalCutChain hκ A)
  rcases mem_ordinalCutChain_iff.mp hSchain with rfl | rfl | ⟨α, rfl⟩ | ⟨α, rfl⟩
  · exact (hempty hSC).elim
  · exact (huniv hSC).elim
  · exact Or.inl ⟨α, hSC⟩
  · exact Or.inr ⟨α, hSC⟩

/-! ### 4. Section 3 Finite Level-Set Contrast Benchmark on `Fin 2` -/

private lemma eq_empty_or_singleton_or_univ_fin_two (S : Set (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Set.univ := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · refine Or.inr (Or.inr (Or.inr (Set.eq_univ_iff_forall.mpr ?_)))
    exact Fin.forall_fin_two.mpr ⟨h0, h1⟩
  · refine Or.inr (Or.inl (Set.ext (Fin.forall_fin_two.mpr ?_)))
    exact ⟨by simp [h0], by simp [h1, h01.symm]⟩
  · refine Or.inr (Or.inr (Or.inl (Set.ext (Fin.forall_fin_two.mpr ?_))))
    exact ⟨by simp [h0, h01], by simp [h1]⟩
  · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr ?_)
    exact Fin.forall_fin_two.mpr ⟨h0, h1⟩

private lemma isMaxChain_pair_fin_two {a b : Fin 2} (hab : a ≠ b) :
    IsMaxChain (· ≤ ·) ({∅, ({a} : Set (Fin 2)), Set.univ} : Set (Set (Fin 2))) := by
  have hall_fin : ∀ x y : Fin 2, x ≠ y → ∀ i : Fin 2, i = x ∨ i = y := by decide
  have hall : ∀ i : Fin 2, i = a ∨ i = b := hall_fin a b hab
  have hchain : IsChain (· ≤ ·) ({∅, ({a} : Set (Fin 2)), Set.univ} : Set (Set (Fin 2))) := by
    intro S₁ h₁ S₂ h₂ _
    rcases h₁ with rfl | rfl | rfl
    · exact Or.inl (Set.empty_subset _)
    · rcases h₂ with rfl | rfl | rfl
      · exact Or.inr (Set.empty_subset _)
      · exact Or.inl Set.Subset.rfl
      · exact Or.inl (Set.subset_univ _)
    · exact Or.inr (Set.subset_univ _)
  refine ⟨hchain, fun T hT hsub ↦ Set.Subset.antisymm hsub fun S hST ↦ ?_⟩
  have haT : ({a} : Set (Fin 2)) ∈ T := hsub (Or.inr (Or.inl rfl))
  by_cases haS : a ∈ S
  · by_cases hbS : b ∈ S
    · have hSu : S = Set.univ := Set.eq_univ_of_forall fun i ↦ by
        rcases hall i with rfl | rfl
        · exact haS
        · exact hbS
      exact hSu ▸ Or.inr (Or.inr rfl)
    · have hSa : S = {a} := Set.ext fun i ↦ by
        rcases hall i with rfl | rfl
        · simp [haS]
        · simp [hbS, hab.symm]
      exact hSa ▸ Or.inr (Or.inl rfl)
  · by_cases hbS : b ∈ S
    · rcases hT.total hST haT with hS_le | ha_le
      · exact (hab (Set.mem_singleton_iff.mp (hS_le hbS)).symm).elim
      · exact (haS (ha_le rfl)).elim
    · have hSe : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i ↦ by
        rcases hall i with rfl | rfl
        · exact haS
        · exact hbS
      exact hSe ▸ Or.inl rfl

/-- On `Fin 2`, the singleton level `{S : Set (Fin 2) | S.ncard = 1}` is a non-trivial cutset in
`Set (Fin 2)`. -/
theorem isNontrivialCutset_ncard_eq_one_fin_two :
    IsNontrivialCutset {S : Set (Fin 2) | S.ncard = 1} := by
  refine Order.isNontrivialCutset_set_iff.mpr ⟨?_, ?_, ?_⟩
  · intro M hM
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    have hsub : M ⊆ {∅, Set.univ} := by
      intro S hSM
      rcases eq_empty_or_singleton_or_univ_fin_two S with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · have hmem : ({0} : Set (Fin 2)) ∈ {S : Set (Fin 2) | S.ncard = 1} ∩ M :=
          ⟨Set.ncard_singleton 0, hSM⟩
        rw [hnot] at hmem
        exact hmem.elim
      · have hmem : ({1} : Set (Fin 2)) ∈ {S : Set (Fin 2) | S.ncard = 1} ∩ M :=
          ⟨Set.ncard_singleton 1, hSM⟩
        rw [hnot] at hmem
        exact hmem.elim
      · exact Or.inr rfl
    have hT : IsMaxChain (· ≤ ·) ({∅, ({0} : Set (Fin 2)), Set.univ} : Set (Set (Fin 2))) :=
      isMaxChain_pair_fin_two (b := 1) (by decide)
    have hMT : M ⊆ {∅, ({0} : Set (Fin 2)), Set.univ} := fun S hS ↦ by
      rcases hsub hS with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    have heq : M = {∅, ({0} : Set (Fin 2)), Set.univ} := hM.2 hT.isChain hMT
    have h0M : ({0} : Set (Fin 2)) ∈ M := heq ▸ Or.inr (Or.inl rfl)
    have hmem : ({0} : Set (Fin 2)) ∈ {S : Set (Fin 2) | S.ncard = 1} ∩ M :=
      ⟨Set.ncard_singleton 0, h0M⟩
    rw [hnot] at hmem
    exact hmem.elim
  · change ¬ (Set.univ : Set (Fin 2)).ncard = 1
    simp
  · change ¬ (∅ : Set (Fin 2)).ncard = 1
    simp

/-- On `Fin 2`, the singleton level `{S : Set (Fin 2) | S.ncard = 1}` is an antichain under
inclusion. -/
theorem isAntichain_ncard_eq_one_fin_two :
    IsAntichain (· ⊆ ·) {S : Set (Fin 2) | S.ncard = 1} := by
  intro A hA B hB hne hAB
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hA
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp hB
  exact hne (congrArg singleton (Set.singleton_subset_singleton.mp hAB))

/-- On `Fin 2`, the singleton level `{S : Set (Fin 2) | S.ncard = 1}` is a minimal cutset in
`Set (Fin 2)`. -/
theorem minimal_isCutset_ncard_eq_one_fin_two :
    Minimal IsCutset {S : Set (Fin 2) | S.ncard = 1} := by
  refine Order.minimal_isCutset_iff.mpr
    ⟨(Order.isNontrivialCutset_iff.mp isNontrivialCutset_ncard_eq_one_fin_two).1,
      fun S₀ hS₀ hcut ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hS₀
  have ha01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hM : IsMaxChain (· ≤ ·) ({∅, ({a} : Set (Fin 2)), Set.univ} : Set (Set (Fin 2))) := by
    rcases ha01 a with rfl | rfl
    · exact isMaxChain_pair_fin_two (b := 1) (by decide)
    · exact isMaxChain_pair_fin_two (b := 0) (by decide)
  obtain ⟨T, hTD, hTM⟩ := hcut hM
  have hT_one : T.ncard = 1 := hTD.1
  rcases hTM with rfl | rfl | rfl
  · simp at hT_one
  · exact hTD.2 rfl
  · simp at hT_one

/-- Finite contrast benchmark: on `Fin 2`, `{S : Set (Fin 2) | S.ncard = 1}` is simultaneously a
non-trivial cutset, an antichain under inclusion, and a minimal cutset. -/
theorem isNontrivialCutset_and_isAntichain_and_minimal_ncard_eq_one_fin_two :
    IsNontrivialCutset {S : Set (Fin 2) | S.ncard = 1} ∧
      IsAntichain (· ⊆ ·) {S : Set (Fin 2) | S.ncard = 1} ∧
      Minimal IsCutset {S : Set (Fin 2) | S.ncard = 1} :=
  ⟨isNontrivialCutset_ncard_eq_one_fin_two, isAntichain_ncard_eq_one_fin_two,
    minimal_isCutset_ncard_eq_one_fin_two⟩

end Papers.arxiv_2508_10221
