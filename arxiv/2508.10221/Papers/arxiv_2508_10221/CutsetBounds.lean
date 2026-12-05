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

public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Papers.arxiv_2508_10221.MinimalCutsets

import Mathlib.SetTheory.Cardinal.Pigeonhole
import Papers.arxiv_2508_10221.OrdinalCutChains
import Papers.arxiv_2508_10221.DenseLinearOrders
import Papers.arxiv_2508_10221.LargeFamilies

/-!
# Chain and Antichain Cardinality Bounds for Non-Trivial Cutsets in Power Sets

This module establishes the infinite pigeonhole extraction engine on initial-ordinal power sets
`Set κ.ord.ToType` and proves that every non-trivial cutset in the power set $\mathcal{P}(X)$ of an
infinite set $X$ of cardinality $\kappa$ contains a chain of cardinality $\kappa^+$ and an antichain
of cardinality $2^\kappa$ (sharpened in the countable case $\kappa = \aleph_0$ to chains and
antichains both of cardinality $2^{\aleph_0}$), together with joint non-vacuity witnesses on minimal
two-point cutsets and finite sharpness on `Fin 2`, formalizing Theorem 1 and Theorem 2 of John
Ginsburg and Bill Sands, *Cutsets in $\mathcal{P}(X)$* (`arXiv:2508.10221v1`), under standard Lean
axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2508_10221`:

- Infinite pigeonhole extraction engine on `Set κ.ord.ToType`:
  - `Papers.arxiv_2508_10221.exists_isChain_of_lt_cof`
  - `Papers.arxiv_2508_10221.exists_isAntichain_of_lt_cof`
- Chain and antichain bounds for arbitrary infinite cardinals:
  - `Papers.arxiv_2508_10221.exists_isChain_ord_toType`
  - `Papers.arxiv_2508_10221.exists_isAntichain_ord_toType`
  - `Papers.arxiv_2508_10221.exists_isChain_of_mk_eq`
  - `Papers.arxiv_2508_10221.exists_isAntichain_of_mk_eq`
  - `Papers.arxiv_2508_10221.exists_isChain_and_isAntichain_of_mk_eq`
  - `Papers.arxiv_2508_10221.exists_isChain_succ`
  - `Papers.arxiv_2508_10221.exists_isAntichain_two_pow`
  - `Papers.arxiv_2508_10221.exists_isChain_and_isAntichain`
- Countable-case continuum sharpening:
  - `Papers.arxiv_2508_10221.exists_isChain_two_pow_aleph0_of_mk_eq`
  - `Papers.arxiv_2508_10221.exists_isChain_and_isAntichain_of_mk_eq_aleph0`
  - `Papers.arxiv_2508_10221.exists_isChain_and_isAntichain_nat`
  - `Papers.arxiv_2508_10221.exists_isChain_and_isAntichain_omega0_toType`
- Joint non-vacuity on minimal two-point cutsets and finite sharpness:
  - `Papers.arxiv_2508_10221.pairCutset_exists_isChain_and_isAntichain`
  - `Papers.arxiv_2508_10221.pairCutset_nat_exists_isChain_and_isAntichain`
  - `Papers.arxiv_2508_10221.mk_le_one_of_isChain_subset_pairCutset_fin_two`

## Source correspondence

- `cutsetsfinal.tex` (`arXiv:2508.10221v1`):
  - Section 2, proof of Theorem 1, cofinality-pigeonhole extraction of uniform initial-segment
    modifications $A \setminus \alpha_0$ or $A \cup \alpha_0$ (lines 144–154):
    `Papers.arxiv_2508_10221.exists_isChain_of_lt_cof`,
    `Papers.arxiv_2508_10221.exists_isAntichain_of_lt_cof`.
  - Abstract (lines 46–48), Section 1, Theorem 1 (lines 60–62), and Section 2, proof of Theorem 1
    (lines 144–154): `Papers.arxiv_2508_10221.exists_isChain_ord_toType`,
    `Papers.arxiv_2508_10221.exists_isAntichain_ord_toType`,
    `Papers.arxiv_2508_10221.exists_isChain_of_mk_eq`,
    `Papers.arxiv_2508_10221.exists_isAntichain_of_mk_eq`,
    `Papers.arxiv_2508_10221.exists_isChain_and_isAntichain_of_mk_eq`,
    `Papers.arxiv_2508_10221.exists_isChain_succ`,
    `Papers.arxiv_2508_10221.exists_isAntichain_two_pow`,
    `Papers.arxiv_2508_10221.exists_isChain_and_isAntichain`.
  - Section 3, Theorem 2 and proof (lines 162–169):
    `Papers.arxiv_2508_10221.exists_isChain_two_pow_aleph0_of_mk_eq`,
    `Papers.arxiv_2508_10221.exists_isChain_and_isAntichain_of_mk_eq_aleph0`,
    `Papers.arxiv_2508_10221.exists_isChain_and_isAntichain_nat`,
    `Papers.arxiv_2508_10221.exists_isChain_and_isAntichain_omega0_toType`.
  - Section 3, minimal two-point cutsets and finite-ground-set contrast (lines 172–184):
    `Papers.arxiv_2508_10221.pairCutset_exists_isChain_and_isAntichain`,
    `Papers.arxiv_2508_10221.pairCutset_nat_exists_isChain_and_isAntichain`,
    `Papers.arxiv_2508_10221.mk_le_one_of_isChain_subset_pairCutset_fin_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_10221

universe u

open Cardinal

/-! ### 1. Cofinality-Pigeonhole Extraction Engine on `Set κ.ord.ToType` -/

private lemma not_sdiff_subset_Iio_of_mk_sdiff_eq {κ : Cardinal.{u}} {X Y : Set κ.ord.ToType}
    (hXY : #↥(X \ Y) = κ) (α₀ : κ.ord.ToType) :
    ¬ X \ Y ⊆ Set.Iio α₀ := by
  intro hsub
  have hle : κ ≤ #(Set.Iio α₀) := hXY.symm.trans_le (Cardinal.mk_le_mk_of_subset hsub)
  exact hle.not_gt (mk_Iio_ord_toType_lt α₀)

/-- Common cofinality-pigeonhole step: given a family `F : Set (Set κ.ord.ToType)` of cardinality
`θ` with `ℵ₀ ≤ κ < θ.ord.cof` and a non-trivial cutset `C`, extracts a subfamily `F' ⊆ F` of
cardinality `θ`, an ordinal bound `α₀ : κ.ord.ToType`, and a monotone modification
`op : Set κ.ord.ToType → Set κ.ord.ToType` (either `· \ Set.Iio α₀` or `· ∪ Set.Iio α₀`) mapping
`F'` into `C` such that `op X ⊆ op Y` implies `X \ Y ⊆ Set.Iio α₀`. -/
private lemma exists_shift_op_of_lt_cof {κ θ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hcof : κ < θ.ord.cof) {C : Set (Set κ.ord.ToType)} (hC : IsNontrivialCutset C)
    {F : Set (Set κ.ord.ToType)} (hF_mk : #F = θ) :
    ∃ (F' : Set (Set κ.ord.ToType)) (α₀ : κ.ord.ToType)
      (op : Set κ.ord.ToType → Set κ.ord.ToType),
      F' ⊆ F ∧ #F' = θ ∧ (∀ S ∈ F', op S ∈ C) ∧ Monotone op ∧
        ∀ ⦃X Y : Set κ.ord.ToType⦄, op X ⊆ op Y → X \ Y ⊆ Set.Iio α₀ := by
  classical
  have hθ_inf : ℵ₀ ≤ #F := by
    rw [hF_mk]
    exact hκ.trans (hcof.le.trans (Ordinal.cof_ord_le θ))
  let tag : F → κ.ord.ToType ⊕ κ.ord.ToType := fun S ↦
    if h : ∃ α : κ.ord.ToType, S.1 \ Set.Iio α ∈ C then
      Sum.inl h.choose
    else
      Sum.inr
        ((exists_sdiff_Iio_mem_or_exists_union_Iio_mem hκ hC S.1).resolve_left h).choose
  have hcod_lt : #(κ.ord.ToType ⊕ κ.ord.ToType) < (#F).ord.cof := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_ord_toType,
      Cardinal.add_eq_self hκ, hF_mk]
    exact hcof
  obtain ⟨z, hz⟩ := Cardinal.infinite_pigeonhole tag hθ_inf hcod_lt
  let F' : Set (Set κ.ord.ToType) := Subtype.val '' (tag ⁻¹' {z})
  have hF'_sub : F' ⊆ F := Subtype.coe_image_subset F (tag ⁻¹' {z})
  have hF'_mk : #F' = θ := by
    rw [Cardinal.mk_image_eq Subtype.val_injective, hz, hF_mk]
  rcases z with α₀ | α₀
  · refine ⟨F', α₀, fun S ↦ S \ Set.Iio α₀, hF'_sub, hF'_mk, ?_,
      fun _ _ h ↦ Set.sdiff_subset_sdiff_left h,
      fun _ _ h x hx ↦ by_contra fun hxα ↦ hx.2 (h ⟨hx.1, hxα⟩).1⟩
    rintro _ ⟨S, hStag, rfl⟩
    have htag_eq : tag S = Sum.inl α₀ := hStag
    dsimp only [tag] at htag_eq
    split_ifs at htag_eq with hex
    · exact Sum.inl.inj htag_eq ▸ hex.choose_spec
  · refine ⟨F', α₀, fun S ↦ S ∪ Set.Iio α₀, hF'_sub, hF'_mk, ?_,
      fun _ _ h ↦ Set.union_subset_union_left _ h,
      fun _ _ h x hx ↦ (h (Or.inl hx.1)).resolve_left hx.2⟩
    rintro _ ⟨S, hStag, rfl⟩
    have htag_eq : tag S = Sum.inr α₀ := hStag
    dsimp only [tag] at htag_eq
    split_ifs at htag_eq with hex
    · exact Sum.inr.inj htag_eq ▸
        ((exists_sdiff_Iio_mem_or_exists_union_Iio_mem hκ hC S.1).resolve_left hex).choose_spec

/-- If `κ` is an infinite cardinal with `κ < θ.ord.cof`, `C` is a non-trivial cutset in
`Set κ.ord.ToType`, and `A` is a chain under inclusion in `Set κ.ord.ToType` of cardinality `θ`
whose strict pairs `Y ⊂ X` satisfy `#↥(X \ Y) = κ`, then `C` contains a chain under inclusion of
cardinality `θ`. -/
theorem exists_isChain_of_lt_cof {κ θ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hcof : κ < θ.ord.cof)
    {C : Set (Set κ.ord.ToType)} (hC : IsNontrivialCutset C) {A : Set (Set κ.ord.ToType)}
    (hA : IsChain (· ⊆ ·) A) (hA_mk : #A = θ)
    (hA_sdiff : ∀ ⦃X Y : Set κ.ord.ToType⦄, X ∈ A → Y ∈ A → Y ⊂ X → #↥(X \ Y) = κ) :
    ∃ A' ⊆ C, IsChain (· ⊆ ·) A' ∧ #A' = θ := by
  obtain ⟨F', α₀, op, hF'A, hF'_mk, hop_mem, hop_mono, hop_sdiff⟩ :=
    exists_shift_op_of_lt_cof hκ hcof hC hA_mk
  have hinj : Set.InjOn op F' := by
    intro X hX Y hY heq
    by_contra hne
    rcases (hA.mono hF'A) hX hY hne with hXY | hYX
    · have hcard : #↥(Y \ X) = κ :=
        hA_sdiff (hF'A hY) (hF'A hX) (ssubset_of_subset_of_ne hXY hne)
      exact not_sdiff_subset_Iio_of_mk_sdiff_eq hcard α₀ (hop_sdiff heq.symm.subset)
    · have hcard : #↥(X \ Y) = κ :=
        hA_sdiff (hF'A hX) (hF'A hY) (ssubset_of_subset_of_ne hYX (Ne.symm hne))
      exact not_sdiff_subset_Iio_of_mk_sdiff_eq hcard α₀ (hop_sdiff heq.subset)
  refine ⟨op '' F', Set.image_subset_iff.mpr hop_mem, ?_, ?_⟩
  · exact (hA.mono hF'A).image_of_map_rel _ _ _ fun _ _ h ↦ hop_mono h
  · rw [Cardinal.mk_image_eq_of_injOn op F' hinj, hF'_mk]

/-- If `κ` is an infinite cardinal with `κ < θ.ord.cof`, `C` is a non-trivial cutset in
`Set κ.ord.ToType`, and `B` is a family in `Set κ.ord.ToType` of cardinality `θ` whose distinct
members `X ≠ Y` satisfy `#↥(X \ Y) = κ`, then `C` contains an antichain under inclusion of
cardinality `θ`. -/
theorem exists_isAntichain_of_lt_cof {κ θ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hcof : κ < θ.ord.cof)
    {C : Set (Set κ.ord.ToType)} (hC : IsNontrivialCutset C) {B : Set (Set κ.ord.ToType)}
    (hB_mk : #B = θ)
    (hB_sdiff : ∀ ⦃X Y : Set κ.ord.ToType⦄, X ∈ B → Y ∈ B → X ≠ Y → #↥(X \ Y) = κ) :
    ∃ B' ⊆ C, IsAntichain (· ⊆ ·) B' ∧ #B' = θ := by
  obtain ⟨F', α₀, op, hF'B, hF'_mk, hop_mem, -, hop_sdiff⟩ :=
    exists_shift_op_of_lt_cof hκ hcof hC hB_mk
  have hnot_sub : ∀ ⦃X Y : Set κ.ord.ToType⦄, X ∈ F' → Y ∈ F' → X ≠ Y → ¬ op X ⊆ op Y :=
    fun X Y hX hY hne hsub ↦
      not_sdiff_subset_Iio_of_mk_sdiff_eq (hB_sdiff (hF'B hX) (hF'B hY) hne) α₀ (hop_sdiff hsub)
  have hinj : Set.InjOn op F' := fun X hX Y hY heq ↦
    by_contra fun hne ↦ hnot_sub hX hY hne heq.subset
  refine ⟨op '' F', Set.image_subset_iff.mpr hop_mem, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne hsub
    exact hnot_sub hX hY (fun h ↦ hne (congrArg op h)) hsub
  · rw [Cardinal.mk_image_eq_of_injOn op F' hinj, hF'_mk]

/-! ### 2. Chain and Antichain Bounds for Arbitrary Infinite Cardinals -/

private lemma exists_isChain_of_orderIso {X Y : Type u} (Φ : Set X ≃o Set Y)
    {C : Set (Set X)} {μ : Cardinal.{u}}
    (hex : ∃ A₀ ⊆ Φ '' C, IsChain (· ⊆ ·) A₀ ∧ #A₀ = μ) :
    ∃ A ⊆ C, IsChain (· ⊆ ·) A ∧ #A = μ := by
  obtain ⟨A₀, hA₀C, hA₀_chain, hA₀_mk⟩ := hex
  refine ⟨Φ.symm '' A₀, ?_, ?_, ?_⟩
  · calc Φ.symm '' A₀
        ⊆ Φ.symm '' (Φ '' C) := Set.image_mono hA₀C
      _ = C := Φ.symm_image_image C
  · exact hA₀_chain.image_of_map_rel _ _ _ fun _ _ h ↦ Φ.symm.monotone h
  · rw [Cardinal.mk_image_eq Φ.symm.injective, hA₀_mk]

private lemma exists_isAntichain_of_orderIso {X Y : Type u} (Φ : Set X ≃o Set Y)
    {C : Set (Set X)} {μ : Cardinal.{u}}
    (hex : ∃ B₀ ⊆ Φ '' C, IsAntichain (· ⊆ ·) B₀ ∧ #B₀ = μ) :
    ∃ B ⊆ C, IsAntichain (· ⊆ ·) B ∧ #B = μ := by
  obtain ⟨B₀, hB₀C, hB₀_anti, hB₀_mk⟩ := hex
  refine ⟨Φ.symm '' B₀, ?_, ?_, ?_⟩
  · calc Φ.symm '' B₀
        ⊆ Φ.symm '' (Φ '' C) := Set.image_mono hB₀C
      _ = C := Φ.symm_image_image C
  · rintro _ ⟨S₁, h₁, rfl⟩ _ ⟨S₂, h₂, rfl⟩ hne hsub
    exact hB₀_anti h₁ h₂ (fun h ↦ hne (congrArg Φ.symm h)) (Φ.symm.le_iff_le.mp hsub)
  · rw [Cardinal.mk_image_eq Φ.symm.injective, hB₀_mk]

/-- For every infinite cardinal `κ`, every non-trivial cutset `C` in `Set κ.ord.ToType` contains a
chain under inclusion of cardinality `Order.succ κ`. -/
theorem exists_isChain_ord_toType {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {C : Set (Set κ.ord.ToType)} (hC : IsNontrivialCutset C) :
    ∃ A ⊆ C, IsChain (· ⊆ ·) A ∧ #A = Order.succ κ := by
  obtain ⟨A₀, hA₀_chain, hA₀_mk, hA₀_sdiff⟩ :=
    exists_isChain_card_succ_and_card_sdiff_eq hκ
  have hcof : κ < (Order.succ κ).ord.cof := by
    rw [(Cardinal.isRegular_succ hκ).cof_ord]
    exact Order.lt_succ κ
  exact exists_isChain_of_lt_cof hκ hcof hC hA₀_chain hA₀_mk hA₀_sdiff

/-- For every infinite cardinal `κ`, every non-trivial cutset `C` in `Set κ.ord.ToType` contains an
antichain under inclusion of cardinality `2 ^ κ`. -/
theorem exists_isAntichain_ord_toType {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {C : Set (Set κ.ord.ToType)} (hC : IsNontrivialCutset C) :
    ∃ B ⊆ C, IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ κ := by
  obtain ⟨B₀, -, hB₀_mk, hB₀_sdiff⟩ :=
    exists_isAntichain_card_two_pow_and_card_sdiff_eq hκ
  exact exists_isAntichain_of_lt_cof hκ (Cardinal.lt_cof_ord_power hκ one_lt_two) hC hB₀_mk
    hB₀_sdiff

/-- Let `X` be an infinite set of cardinality `κ`. Every non-trivial cutset `C` in `Set X` contains
a chain under inclusion of cardinality `Order.succ κ`. -/
theorem exists_isChain_of_mk_eq {X : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hX : #X = κ)
    {C : Set (Set X)} (hC : IsNontrivialCutset C) :
    ∃ A ⊆ C, IsChain (· ⊆ ·) A ∧ #A = Order.succ κ := by
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans (Cardinal.mk_ord_toType κ).symm)
  exact exists_isChain_of_orderIso e.toOrderIsoSet
    (exists_isChain_ord_toType hκ ((Equiv.isNontrivialCutset_image_toOrderIsoSet_iff e).mpr hC))

/-- Let `X` be an infinite set of cardinality `κ`. Every non-trivial cutset `C` in `Set X` contains
an antichain under inclusion of cardinality `2 ^ κ`. -/
theorem exists_isAntichain_of_mk_eq {X : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hX : #X = κ)
    {C : Set (Set X)} (hC : IsNontrivialCutset C) :
    ∃ B ⊆ C, IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ κ := by
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans (Cardinal.mk_ord_toType κ).symm)
  exact exists_isAntichain_of_orderIso e.toOrderIsoSet
    (exists_isAntichain_ord_toType hκ
      ((Equiv.isNontrivialCutset_image_toOrderIsoSet_iff e).mpr hC))

/-- Let `X` be an infinite set of cardinality `κ`. Every non-trivial cutset `C` in `Set X` contains
a chain under inclusion of cardinality `Order.succ κ` and an antichain under inclusion of
cardinality `2 ^ κ`. -/
theorem exists_isChain_and_isAntichain_of_mk_eq {X : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hX : #X = κ) {C : Set (Set X)} (hC : IsNontrivialCutset C) :
    (∃ A ⊆ C, IsChain (· ⊆ ·) A ∧ #A = Order.succ κ) ∧
      (∃ B ⊆ C, IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ κ) :=
  ⟨exists_isChain_of_mk_eq hκ hX hC, exists_isAntichain_of_mk_eq hκ hX hC⟩

/-- For every infinite type `X`, every non-trivial cutset `C` in `Set X` contains a chain under
inclusion of cardinality `Order.succ #X`. -/
theorem exists_isChain_succ {X : Type u} [Infinite X] {C : Set (Set X)}
    (hC : IsNontrivialCutset C) :
    ∃ A ⊆ C, IsChain (· ⊆ ·) A ∧ #A = Order.succ #X :=
  exists_isChain_of_mk_eq (Cardinal.aleph0_le_mk X) rfl hC

/-- For every infinite type `X`, every non-trivial cutset `C` in `Set X` contains an antichain under
inclusion of cardinality `2 ^ #X`. -/
theorem exists_isAntichain_two_pow {X : Type u} [Infinite X] {C : Set (Set X)}
    (hC : IsNontrivialCutset C) :
    ∃ B ⊆ C, IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ #X :=
  exists_isAntichain_of_mk_eq (Cardinal.aleph0_le_mk X) rfl hC

/-- For every infinite type `X`, every non-trivial cutset `C` in `Set X` contains a chain under
inclusion of cardinality `Order.succ #X` and an antichain under inclusion of cardinality `2 ^ #X`.
-/
theorem exists_isChain_and_isAntichain {X : Type u} [Infinite X] {C : Set (Set X)}
    (hC : IsNontrivialCutset C) :
    (∃ A ⊆ C, IsChain (· ⊆ ·) A ∧ #A = Order.succ #X) ∧
      (∃ B ⊆ C, IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ #X) :=
  ⟨exists_isChain_succ hC, exists_isAntichain_two_pow hC⟩

/-! ### 3. Countable-Case Continuum Sharpening -/

private lemma exists_isChain_aleph0_ord_toType_card_two_pow_and_sdiff_eq :
    ∃ A : Set (Set (ℵ₀ : Cardinal.{u}).ord.ToType),
      IsChain (· ⊆ ·) A ∧ #A = 2 ^ ℵ₀ ∧
        ∀ ⦃X Y : Set (ℵ₀ : Cardinal.{u}).ord.ToType⦄,
          X ∈ A → Y ∈ A → Y ⊂ X → #↥(X \ Y) = ℵ₀ := by
  obtain ⟨A₀, hA₀_chain, hA₀_mk, hA₀_sdiff⟩ :=
    exists_isChain_nat_card_two_pow_aleph0_and_card_sdiff_eq
  have hulift_mk : #(ULift.{u} ℕ) = #((ℵ₀ : Cardinal.{u}).ord.ToType) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.mk_ord_toType]
  obtain ⟨e₁⟩ := Cardinal.eq.mp hulift_mk
  let e : ℕ ≃ (ℵ₀ : Cardinal.{u}).ord.ToType := Equiv.ulift.symm.trans e₁
  let Ψ : Set ℕ ≃o Set (ℵ₀ : Cardinal.{u}).ord.ToType := e.toOrderIsoSet
  refine ⟨Ψ '' A₀, hA₀_chain.image_of_map_rel _ _ _ fun _ _ h ↦ Ψ.monotone h, ?_, ?_⟩
  · have heqv : ↥(Ψ '' A₀) ≃ ↥A₀ := (Ψ.toEquiv.image A₀).symm
    have hlift : Cardinal.lift.{0} #(Ψ '' A₀) = Cardinal.lift.{u} #A₀ :=
      Cardinal.lift_mk_eq'.mpr ⟨heqv⟩
    rw [Cardinal.lift_uzero, hA₀_mk, Cardinal.lift_power, Cardinal.lift_ofNat,
      Cardinal.lift_aleph0] at hlift
    exact hlift
  · rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩ hTS
    have hTS_nat : T ⊂ S := Ψ.lt_iff_lt.mp hTS
    have hdiff_eq : (Ψ S : Set (ℵ₀ : Cardinal.{u}).ord.ToType) \ Ψ T = e '' (S \ T) :=
      (Set.image_sdiff e.injective S T).symm
    rw [hdiff_eq]
    have heqv : ↥(e '' (S \ T)) ≃ ↥(S \ T) := (e.image (S \ T)).symm
    have hlift : Cardinal.lift.{0} #↥(e '' (S \ T)) = Cardinal.lift.{u} #↥(S \ T) :=
      Cardinal.lift_mk_eq'.mpr ⟨heqv⟩
    rw [Cardinal.lift_uzero, hA₀_sdiff hS hT hTS_nat, Cardinal.lift_aleph0] at hlift
    exact hlift

/-- For every countably infinite set `X` (`#X = ℵ₀`), every non-trivial cutset `C` in `Set X`
contains a chain under inclusion of continuum cardinality `2 ^ ℵ₀`. -/
theorem exists_isChain_two_pow_aleph0_of_mk_eq {X : Type u} (hX : #X = ℵ₀)
    {C : Set (Set X)} (hC : IsNontrivialCutset C) :
    ∃ A ⊆ C, IsChain (· ⊆ ·) A ∧ #A = 2 ^ ℵ₀ := by
  obtain ⟨A₀, hA₀_chain, hA₀_mk, hA₀_sdiff⟩ :=
    exists_isChain_aleph0_ord_toType_card_two_pow_and_sdiff_eq.{u}
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans (Cardinal.mk_ord_toType (ℵ₀ : Cardinal.{u})).symm)
  have hC' : IsNontrivialCutset (e.toOrderIsoSet '' C) :=
    (Equiv.isNontrivialCutset_image_toOrderIsoSet_iff e).mpr hC
  exact exists_isChain_of_orderIso e.toOrderIsoSet
    (exists_isChain_of_lt_cof le_rfl (Cardinal.lt_cof_ord_power le_rfl one_lt_two) hC'
      hA₀_chain hA₀_mk hA₀_sdiff)

/-- For every countably infinite set `X` (`#X = ℵ₀`), every non-trivial cutset `C` in `Set X`
contains a chain under inclusion of cardinality `2 ^ ℵ₀` as well as an antichain under inclusion of
cardinality `2 ^ ℵ₀`. -/
theorem exists_isChain_and_isAntichain_of_mk_eq_aleph0 {X : Type u} (hX : #X = ℵ₀)
    {C : Set (Set X)} (hC : IsNontrivialCutset C) :
    (∃ A ⊆ C, IsChain (· ⊆ ·) A ∧ #A = 2 ^ ℵ₀) ∧
      (∃ B ⊆ C, IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ ℵ₀) :=
  ⟨exists_isChain_two_pow_aleph0_of_mk_eq hX hC, exists_isAntichain_of_mk_eq le_rfl hX hC⟩

/-- Every non-trivial cutset `C` in `Set ℕ` contains a chain under inclusion of cardinality
`2 ^ ℵ₀` as well as an antichain under inclusion of cardinality `2 ^ ℵ₀`. -/
theorem exists_isChain_and_isAntichain_nat {C : Set (Set ℕ)} (hC : IsNontrivialCutset C) :
    (∃ A ⊆ C, IsChain (· ⊆ ·) A ∧ #A = 2 ^ ℵ₀) ∧
      (∃ B ⊆ C, IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ ℵ₀) :=
  exists_isChain_and_isAntichain_of_mk_eq_aleph0 Cardinal.mk_nat hC

/-- Every non-trivial cutset `C` in `Set Ordinal.omega0.ToType` contains a chain under inclusion of
cardinality `2 ^ ℵ₀` as well as an antichain under inclusion of cardinality `2 ^ ℵ₀`. -/
theorem exists_isChain_and_isAntichain_omega0_toType {C : Set (Set Ordinal.omega0.ToType)}
    (hC : IsNontrivialCutset C) :
    (∃ A ⊆ C, IsChain (· ⊆ ·) A ∧ #A = 2 ^ ℵ₀) ∧
      (∃ B ⊆ C, IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ ℵ₀) := by
  have hmk : #Ordinal.omega0.ToType = ℵ₀ := by
    rw [Cardinal.mk_toType, Ordinal.card_omega0]
  exact exists_isChain_and_isAntichain_of_mk_eq_aleph0 hmk hC

/-! ### 4. Joint Non-Vacuity on Minimal Two-Point Cutsets and Finite Sharpness -/

/-- Joint non-vacuity on infinite types: for distinct elements `x, y` of an infinite type `X`, the
two-point family `pairCutset x y` is simultaneously a non-trivial cutset and a minimal cutset in
`Set X`, and contains both a chain of cardinality `Order.succ #X` and an antichain of cardinality
`2 ^ #X`. -/
theorem pairCutset_exists_isChain_and_isAntichain {X : Type u} [Infinite X] {x y : X}
    (hxy : x ≠ y) :
    IsNontrivialCutset (pairCutset x y) ∧
      Minimal IsCutset (pairCutset x y) ∧
      (∃ A ⊆ pairCutset x y, IsChain (· ⊆ ·) A ∧ #A = Order.succ #X) ∧
      (∃ B ⊆ pairCutset x y, IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ #X) := by
  have hcut : IsNontrivialCutset (pairCutset x y) := isNontrivialCutset_pairCutset hxy
  exact ⟨hcut, minimal_isCutset_pairCutset hxy, exists_isChain_and_isAntichain hcut⟩

/-- Concrete countable joint witness: `pairCutset (0 : ℕ) 1` is simultaneously a non-trivial cutset
and a minimal cutset in `Set ℕ`, and contains both a chain of cardinality `2 ^ ℵ₀` and an antichain
of cardinality `2 ^ ℵ₀`. -/
theorem pairCutset_nat_exists_isChain_and_isAntichain :
    IsNontrivialCutset (pairCutset (0 : ℕ) 1) ∧
      Minimal IsCutset (pairCutset (0 : ℕ) 1) ∧
      (∃ A ⊆ pairCutset (0 : ℕ) 1, IsChain (· ⊆ ·) A ∧ #A = 2 ^ ℵ₀) ∧
      (∃ B ⊆ pairCutset (0 : ℕ) 1, IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ ℵ₀) := by
  have h01 : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
  have hcut : IsNontrivialCutset (pairCutset (0 : ℕ) 1) := isNontrivialCutset_pairCutset h01
  exact ⟨hcut, minimal_isCutset_pairCutset h01, exists_isChain_and_isAntichain_nat hcut⟩

private lemma eq_of_mem_pairCutset_fin_two_of_subset {S₁ S₂ : Set (Fin 2)}
    (h₁ : S₁ ∈ pairCutset (0 : Fin 2) 1) (h₂ : S₂ ∈ pairCutset (0 : Fin 2) 1)
    (hsub : S₁ ⊆ S₂) :
    S₁ = S₂ := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rcases (mem_pairCutset_iff_of_ne h01).mp h₁ with ⟨h0_1, h1_1⟩ | ⟨h1_1, h0_1⟩ <;>
    rcases (mem_pairCutset_iff_of_ne h01).mp h₂ with ⟨h0_2, h1_2⟩ | ⟨h1_2, h0_2⟩
  · exact Set.ext (Fin.forall_fin_two.mpr ⟨iff_of_true h0_1 h0_2, iff_of_false h1_1 h1_2⟩)
  · exact (h0_2 (hsub h0_1)).elim
  · exact (h1_2 (hsub h1_1)).elim
  · exact Set.ext (Fin.forall_fin_two.mpr ⟨iff_of_false h0_1 h0_2, iff_of_true h1_1 h1_2⟩)

/-- Finite sharpness contrast on `Fin 2`: `pairCutset (0 : Fin 2) 1` is a non-trivial cutset in
`Set (Fin 2)`, yet every chain `A ⊆ pairCutset (0 : Fin 2) 1` has cardinality `#A ≤ 1`
(demonstrating that the infinitude hypothesis is essential for the `Order.succ κ` chain bound). -/
theorem mk_le_one_of_isChain_subset_pairCutset_fin_two :
    IsNontrivialCutset (pairCutset (0 : Fin 2) 1) ∧
      ∀ ⦃A : Set (Set (Fin 2))⦄,
        A ⊆ pairCutset (0 : Fin 2) 1 → IsChain (· ⊆ ·) A → #A ≤ 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨isNontrivialCutset_pairCutset h01, fun A hA_sub hA_chain ↦ ?_⟩
  refine Cardinal.le_one_iff_subsingleton.mpr ⟨fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ ↦ Subtype.ext ?_⟩
  rcases hA_chain.total h₁ h₂ with h12 | h21
  · exact eq_of_mem_pairCutset_fin_two_of_subset (hA_sub h₁) (hA_sub h₂) h12
  · exact (eq_of_mem_pairCutset_fin_two_of_subset (hA_sub h₂) (hA_sub h₁) h21).symm

end Papers.arxiv_2508_10221
