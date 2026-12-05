module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown and Ricardo Suárez,
"The countable condensation on linear orders", arXiv:2509.14614 (v1),
https://arxiv.org/abs/2509.14614. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Order.LinearOrder.Condensation.Basic
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.SetTheory.Cardinal.Regular

/-!
# Structural Bounds and Tail/Head Characterizations for Linear Orders Condensing to `1`

This module formalizes the cofinality, cardinality, and tail/head characterizations for linear
orders `L` satisfying `L / ∼_ω ≃o 1` (i.e., `Nonempty (Order.CountableCondensation L ≃o PUnit)`)
from Section 3 and Section 4 of Jennifer Brown and Ricardo Suárez, *"The countable condensation on
linear orders"*, `arXiv:2509.14614v1`:

1. **Monotone sequence and cofinality bounds**: every well-ordered strictly increasing (or
   strictly decreasing) sequence in `L` has ordinal length at most `ω₁`, whence
   `Order.cof L ≤ ℵ₁` and `Order.cof Lᵒᵈ ≤ ℵ₁` (and `(Order.cof L).ord ≤ ω₁`,
   `(Order.cof Lᵒᵈ).ord ≤ ω₁`).
2. **Cardinality bound and `Small.{0}` reduction**: every linear order condensing to `1` modulo
   the countable condensation has cardinality at most `ℵ₁` (and hence is `Small.{0}`), while
   `(ω₁ + 1).ToType` has cardinality `ℵ₁` without condensing to `1`.
3. **Uncountable cofinality dichotomy**: if `L` condenses to `1` and is uncountable, then either
   `Order.cof L = ℵ₁` or `Order.cof Lᵒᵈ = ℵ₁`.
4. **Absence of countable tails and heads**: for `L` condensing to `1`, `Order.cof L = ℵ₁` holds
   if and only if `L` has no countable tail, and `Order.cof Lᵒᵈ = ℵ₁` holds if and only if `L` has
   no countable head.

## Main declarations

- `Papers.«arxiv-2509.14614».dual_countableCondensation_punit`
- `Papers.«arxiv-2509.14614».le_omega_one_of_orderEmbedding_of_countableCondensation_punit`,
  `Papers.«arxiv-2509.14614».le_omega_one_of_dual_orderEmbedding_of_countableCondensation_punit`
- `Papers.«arxiv-2509.14614».ord_cof_le_omega_one_and_ord_cof_dual_le_omega_one`,
  `Papers.«arxiv-2509.14614».cof_le_aleph_one_and_cof_dual_le_aleph_one`
- `Papers.«arxiv-2509.14614».card_le_aleph_one_of_countableCondensation_punit`,
  `Papers.«arxiv-2509.14614».small_zero_of_countableCondensation_punit`,
  `Papers.«arxiv-2509.14614».card_omega_one_add_one_and_not_subsingleton_countableCondensation`
- `Papers.«arxiv-2509.14614».cof_eq_aleph_one_or_cof_dual_eq_aleph_one`,
  `Papers.«arxiv-2509.14614».ord_cof_eq_omega_one_or_ord_cof_dual_eq_omega_one`
- `Papers.«arxiv-2509.14614».cof_eq_aleph_one_iff_not_exists_countable_isTail`,
  `Papers.«arxiv-2509.14614».cof_dual_eq_aleph_one_iff_not_exists_countable_isHead`

## Source correspondence

- `CountableCondensationToArXiv3.tex` (`arXiv:2509.14614v1`):
  - `\label{bound on monotone sequences}` —
    `Papers.«arxiv-2509.14614».le_omega_one_of_orderEmbedding_of_countableCondensation_punit`,
    `Papers.«arxiv-2509.14614».le_omega_one_of_dual_orderEmbedding_of_countableCondensation_punit`.
  - `\label{cf at most omega 1 when L condenses to  1}` —
    `Papers.«arxiv-2509.14614».ord_cof_le_omega_one_and_ord_cof_dual_le_omega_one`,
    `Papers.«arxiv-2509.14614».cof_le_aleph_one_and_cof_dual_le_aleph_one`.
  - `\label{if L condenses to 1 mod cc then L has size at most omega1}` —
    `Papers.«arxiv-2509.14614».card_le_aleph_one_of_countableCondensation_punit`,
    `Papers.«arxiv-2509.14614».small_zero_of_countableCondensation_punit`,
    `Papers.«arxiv-2509.14614».card_omega_one_add_one_and_not_subsingleton_countableCondensation`.
  - `\label{uncountable suborders of U have cf at least omega1}` —
    `Papers.«arxiv-2509.14614».cof_eq_aleph_one_or_cof_dual_eq_aleph_one`,
    `Papers.«arxiv-2509.14614».ord_cof_eq_omega_one_or_ord_cof_dual_eq_omega_one`.
  - `\label{cf omega 1 iff no ctbl tail}` —
    `Papers.«arxiv-2509.14614».cof_eq_aleph_one_iff_not_exists_countable_isTail`.
  - `\label{reverse omega 1 iff no ctbl head}` —
    `Papers.«arxiv-2509.14614».cof_dual_eq_aleph_one_iff_not_exists_countable_isHead`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_14614

open Cardinal Order PaperLib PaperLib.Order
open scoped Ordinal

universe u v

/-! ### 1. Monotone sequence and cofinality bounds -/

section SequenceAndCofinalityBounds

/-- If `L` condenses to `1` modulo the countable condensation, then its order dual `Lᵒᵈ` also
condenses to `1` modulo the countable condensation. -/
theorem dual_countableCondensation_punit {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1})) :
    Nonempty (Order.CountableCondensation Lᵒᵈ ≃o PUnit.{v + 1}) := by
  rw [nonempty_countableCondensation_orderIso_punit_iff] at hcc ⊢
  refine ⟨⟨OrderDual.toDual hcc.1.some⟩, fun x y ↦ ?_⟩
  exact (countableIntervalRel_toDual_iff
    (x := OrderDual.ofDual x) (y := OrderDual.ofDual y)).mpr
    (hcc.2 (OrderDual.ofDual x) (OrderDual.ofDual y))

/-- If `L` condenses to `1` modulo the countable condensation, every strictly increasing
well-ordered sequence `α.ToType ↪o L` has ordinal length `α ≤ ω₁`. -/
theorem le_omega_one_of_orderEmbedding_of_countableCondensation_punit
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    {α : Ordinal.{u}} (hf : Nonempty (α.ToType ↪o L)) :
    α ≤ ω₁ := by
  by_contra! hα
  obtain ⟨f⟩ := hf
  obtain ⟨_, hrel⟩ := (nonempty_countableCondensation_orderIso_punit_iff (L := L)).mp hcc
  have hpos : (0 : Ordinal.{u}) < α := (Ordinal.omega_pos 1).trans hα
  let i₀ : α.ToType := Ordinal.ToType.mk ⟨0, hpos⟩
  let i₁ : α.ToType := Ordinal.ToType.mk ⟨ω₁, hα⟩
  have hcnt : Countable ↥(Set.uIcc (f i₀) (f i₁)) := (hrel (f i₀) (f i₁)).to_subtype
  let g : (ω₁ : Ordinal.{u}).ToType → ↥(Set.uIcc (f i₀) (f i₁)) := fun t ↦
    let j : α.ToType := Ordinal.ToType.mk ⟨t.toOrd.1, t.toOrd.2.trans hα⟩
    ⟨f j, Set.Icc_subset_uIcc
      ⟨f.monotone (Ordinal.ToType.mk.monotone (Subtype.mk_le_mk.mpr zero_le)),
        f.monotone (Ordinal.ToType.mk.monotone t.toOrd.2.le)⟩⟩
  have hginj : Function.Injective g := fun t₁ t₂ h ↦ by
    have hj := f.injective (congrArg Subtype.val h)
    have hj' : (⟨t₁.toOrd.1, t₁.toOrd.2.trans hα⟩ : Set.Iio α) =
        ⟨t₂.toOrd.1, t₂.toOrd.2.trans hα⟩ :=
      (Ordinal.ToType.mk (o := α)).injective hj
    have ho : t₁.toOrd.1 = t₂.toOrd.1 := Subtype.mk.inj hj'
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext ho)
  have : Countable (ω₁ : Ordinal.{u}).ToType := hginj.countable
  have hle : #(ω₁ : Ordinal.{u}).ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_toType, Ordinal.card_omega] at hle
  exact hle.not_gt Cardinal.aleph0_lt_aleph_one

/-- If `L` condenses to `1` modulo the countable condensation, every strictly decreasing sequence
`(α.ToType)ᵒᵈ ↪o L` has ordinal length `α ≤ ω₁`. -/
theorem le_omega_one_of_dual_orderEmbedding_of_countableCondensation_punit
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    {α : Ordinal.{u}} (hf : Nonempty ((α.ToType)ᵒᵈ ↪o L)) :
    α ≤ ω₁ := by
  obtain ⟨f⟩ := hf
  exact le_omega_one_of_orderEmbedding_of_countableCondensation_punit
    (dual_countableCondensation_punit hcc) ⟨f.dual⟩

/-- If `L` condenses to `1` modulo the countable condensation, then `(Order.cof L).ord ≤ ω₁` and
`(Order.cof Lᵒᵈ).ord ≤ ω₁`. -/
theorem ord_cof_le_omega_one_and_ord_cof_dual_le_omega_one
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1})) :
    (Order.cof L).ord ≤ ω₁ ∧ (Order.cof Lᵒᵈ).ord ≤ ω₁ := by
  obtain ⟨f, _⟩ := exists_strictMono_isCofinal_range L
  obtain ⟨g, _⟩ := exists_strictMono_isCofinal_range Lᵒᵈ
  exact ⟨le_omega_one_of_orderEmbedding_of_countableCondensation_punit hcc ⟨f⟩,
    le_omega_one_of_orderEmbedding_of_countableCondensation_punit
      (dual_countableCondensation_punit hcc) ⟨g⟩⟩

/-- If `L` condenses to `1` modulo the countable condensation, then `Order.cof L ≤ ℵ₁` and
`Order.cof Lᵒᵈ ≤ ℵ₁`. -/
theorem cof_le_aleph_one_and_cof_dual_le_aleph_one
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1})) :
    Order.cof L ≤ Cardinal.aleph 1 ∧ Order.cof Lᵒᵈ ≤ Cardinal.aleph 1 := by
  obtain ⟨h₁, h₂⟩ := ord_cof_le_omega_one_and_ord_cof_dual_le_omega_one hcc
  rw [← Cardinal.ord_aleph 1, Cardinal.ord_le_ord] at h₁ h₂
  exact ⟨h₁, h₂⟩

end SequenceAndCofinalityBounds

/-! ### 2. Cardinality bound, `Small.{0}`, and uncountable cofinality dichotomy -/

section CardinalityAndDichotomy

private theorem card_le_of_countableCondensation_punit_of_cof_le
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hcof : Order.cof L ≤ κ) (hcof_dual : Order.cof Lᵒᵈ ≤ κ) :
    #L ≤ κ := by
  obtain ⟨⟨x₀⟩, hrel⟩ := (nonempty_countableCondensation_orderIso_punit_iff (L := L)).mp hcc
  obtain ⟨S₁, hS₁_cof, hS₁_card⟩ := Order.exists_cof_eq L
  obtain ⟨S₂, hS₂_cof, hS₂_card⟩ := Order.exists_cof_eq Lᵒᵈ
  let U₁ : Set L := ⋃ s : ↥S₁, Set.uIcc x₀ s.1
  let U₂ : Set L := ⋃ t : ↥S₂, Set.uIcc (OrderDual.ofDual t.1) x₀
  have huniv : (Set.univ : Set L) = U₁ ∪ U₂ := by
    ext l
    simp only [Set.mem_univ, Set.mem_union, true_iff, U₁, U₂, Set.mem_iUnion, Subtype.exists]
    rcases le_total x₀ l with hxl | hlx
    · obtain ⟨s, hs, hls⟩ := hS₁_cof l
      exact Or.inl ⟨s, hs, Set.Icc_subset_uIcc ⟨hxl, hls⟩⟩
    · obtain ⟨t, ht, htl⟩ := hS₂_cof (OrderDual.toDual l)
      exact Or.inr ⟨t, ht, Set.Icc_subset_uIcc ⟨htl, hlx⟩⟩
  have hU₁ : #↥U₁ ≤ κ := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    have hsup : (⨆ s : ↥S₁, #↥(Set.uIcc x₀ s.1)) ≤ κ :=
      ciSup_le' fun s ↦ (Cardinal.le_aleph0_iff_set_countable.mpr (hrel x₀ s.1)).trans hκ
    exact (mul_le_mul' (hS₁_card.trans_le hcof) hsup).trans_eq (Cardinal.mul_eq_self hκ)
  have hU₂ : #↥U₂ ≤ κ := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    have hsup : (⨆ t : ↥S₂, #↥(Set.uIcc (OrderDual.ofDual t.1) x₀)) ≤ κ :=
      ciSup_le' fun t ↦
        (Cardinal.le_aleph0_iff_set_countable.mpr (hrel (OrderDual.ofDual t.1) x₀)).trans hκ
    exact (mul_le_mul' (hS₂_card.trans_le hcof_dual) hsup).trans_eq (Cardinal.mul_eq_self hκ)
  calc
    #L = #↥(Set.univ : Set L) := Cardinal.mk_univ.symm
    _ = #↥(U₁ ∪ U₂) := by rw [huniv]
    _ ≤ #↥U₁ + #↥U₂ := Cardinal.mk_union_le U₁ U₂
    _ ≤ κ + κ := add_le_add hU₁ hU₂
    _ = κ := Cardinal.add_eq_self hκ

/-- Every linear order condensing to `1` modulo the countable condensation has cardinality at most
`ℵ₁`. -/
theorem card_le_aleph_one_of_countableCondensation_punit
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1})) :
    #L ≤ Cardinal.aleph 1 := by
  obtain ⟨h₁, h₂⟩ := cof_le_aleph_one_and_cof_dual_le_aleph_one hcc
  exact card_le_of_countableCondensation_punit_of_cof_le hcc (Cardinal.aleph0_le_aleph 1) h₁ h₂

/-- Every linear order condensing to `1` modulo the countable condensation is `Small.{0}` (admits
an injection into `(ω₁ : Ordinal.{0}).ToType`). -/
theorem small_zero_of_countableCondensation_punit
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1})) :
    Small.{0} L := by
  have hcard : Cardinal.lift.{0, u} #L ≤ Cardinal.lift.{u, 0} #(ω₁ : Ordinal.{0}).ToType := by
    rw [Cardinal.lift_uzero, Cardinal.mk_toType, Ordinal.card_omega, Cardinal.lift_aleph]
    simpa using card_le_aleph_one_of_countableCondensation_punit hcc
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp hcard
  exact small_of_injective f.injective

/-- Converse-failure witness: `(ω₁ + 1 : Ordinal.{u}).ToType` has cardinality `ℵ₁`, yet its
countable condensation quotient is not a subsingleton (`(ω₁ + 1) / ∼_ω ≄ 1`). -/
theorem card_omega_one_add_one_and_not_subsingleton_countableCondensation :
    #((ω₁ + 1 : Ordinal.{u}).ToType) = Cardinal.aleph 1 ∧
      ¬ Subsingleton (Order.CountableCondensation ((ω₁ + 1 : Ordinal.{u}).ToType)) := by
  refine ⟨?_, ?_⟩
  · rw [Cardinal.mk_toType, Ordinal.card_add_one, Ordinal.card_omega]
    exact Cardinal.add_eq_left (Cardinal.aleph0_le_aleph 1)
      (Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_aleph 1))
  · rw [subsingleton_countableCondensation_iff]
    intro hall
    have hlt : (ω₁ : Ordinal.{u}) < ω₁ + 1 := lt_add_of_pos_right _ zero_lt_one
    have hpos : (0 : Ordinal.{u}) < ω₁ + 1 := (Ordinal.omega_pos 1).trans hlt
    let a₀ : (ω₁ + 1 : Ordinal.{u}).ToType := Ordinal.ToType.mk ⟨0, hpos⟩
    let a₁ : (ω₁ + 1 : Ordinal.{u}).ToType := Ordinal.ToType.mk ⟨ω₁, hlt⟩
    have hcnt : Countable ↥(Set.uIcc a₀ a₁) := (hall a₀ a₁).to_subtype
    let g : (ω₁ : Ordinal.{u}).ToType → ↥(Set.uIcc a₀ a₁) := fun t ↦
      ⟨Ordinal.ToType.mk ⟨t.toOrd.1, t.toOrd.2.trans hlt⟩,
        Set.Icc_subset_uIcc ⟨Ordinal.ToType.mk.monotone (Subtype.mk_le_mk.mpr zero_le),
          Ordinal.ToType.mk.monotone t.toOrd.2.le⟩⟩
    have hginj : Function.Injective g := fun t₁ t₂ h ↦ by
      have hj' : (⟨t₁.toOrd.1, t₁.toOrd.2.trans hlt⟩ : Set.Iio (ω₁ + 1)) =
          ⟨t₂.toOrd.1, t₂.toOrd.2.trans hlt⟩ :=
        (Ordinal.ToType.mk (o := ω₁ + 1)).injective (congrArg Subtype.val h)
      have ho : t₁.toOrd.1 = t₂.toOrd.1 := Subtype.mk.inj hj'
      exact Ordinal.ToType.mk.symm.injective (Subtype.ext ho)
    have : Countable (ω₁ : Ordinal.{u}).ToType := hginj.countable
    have hle : #(ω₁ : Ordinal.{u}).ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0
    rw [Cardinal.mk_toType, Ordinal.card_omega] at hle
    exact hle.not_gt Cardinal.aleph0_lt_aleph_one

/-- Every uncountable linear order condensing to `1` modulo the countable condensation satisfies
`Order.cof L = ℵ₁` or `Order.cof Lᵒᵈ = ℵ₁`. -/
theorem cof_eq_aleph_one_or_cof_dual_eq_aleph_one
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    (hunc : ¬ Countable L) :
    Order.cof L = Cardinal.aleph 1 ∨ Order.cof Lᵒᵈ = Cardinal.aleph 1 := by
  by_contra! hne
  obtain ⟨hle₁, hle₂⟩ := cof_le_aleph_one_and_cof_dual_le_aleph_one hcc
  have hlt₁ : Order.cof L ≤ ℵ₀ :=
    Cardinal.lt_aleph_one_iff.mp (lt_of_le_of_ne hle₁ hne.1)
  have hlt₂ : Order.cof Lᵒᵈ ≤ ℵ₀ :=
    Cardinal.lt_aleph_one_iff.mp (lt_of_le_of_ne hle₂ hne.2)
  have hcard : #L ≤ ℵ₀ :=
    card_le_of_countableCondensation_punit_of_cof_le hcc le_rfl hlt₁ hlt₂
  exact hunc (Cardinal.mk_le_aleph0_iff.mp hcard)

/-- Ordinal cofinality dichotomy: every uncountable linear order condensing to `1` modulo the
countable condensation satisfies `(Order.cof L).ord = ω₁` or `(Order.cof Lᵒᵈ).ord = ω₁`. -/
theorem ord_cof_eq_omega_one_or_ord_cof_dual_eq_omega_one
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    (hunc : ¬ Countable L) :
    (Order.cof L).ord = ω₁ ∨ (Order.cof Lᵒᵈ).ord = ω₁ := by
  rcases cof_eq_aleph_one_or_cof_dual_eq_aleph_one hcc hunc with h | h
  · exact Or.inl (by rw [h, Cardinal.ord_aleph])
  · exact Or.inr (by rw [h, Cardinal.ord_aleph])

end CardinalityAndDichotomy

/-! ### 3. Tail and head characterizations of cofinality `ω₁` -/

section TailAndHeadCofinality

/-- For any linear order `L` condensing to `1` modulo the countable condensation,
`Order.cof L = ℵ₁` holds if and only if `L` has no countable tail. -/
theorem cof_eq_aleph_one_iff_not_exists_countable_isTail
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1})) :
    Order.cof L = Cardinal.aleph 1 ↔ ¬ ∃ T : Set L, Order.IsTail T ∧ T.Countable := by
  refine ⟨?_, ?_⟩
  · rintro hcof ⟨T, ⟨hne, hup⟩, hcnt⟩
    have hcofT : IsCofinal T := hup.isCofinal hne
    have hle : Order.cof L ≤ ℵ₀ :=
      (Order.cof_le hcofT).trans (Cardinal.le_aleph0_iff_set_countable.mpr hcnt)
    rw [hcof] at hle
    exact hle.not_gt Cardinal.aleph0_lt_aleph_one
  · intro hnot
    by_contra hne
    have hle₁ : Order.cof L ≤ Cardinal.aleph 1 :=
      (cof_le_aleph_one_and_cof_dual_le_aleph_one hcc).1
    have hle₀ : Order.cof L ≤ ℵ₀ :=
      Cardinal.lt_aleph_one_iff.mp (lt_of_le_of_ne hle₁ hne)
    obtain ⟨⟨x₀⟩, hrel⟩ := (nonempty_countableCondensation_orderIso_punit_iff (L := L)).mp hcc
    obtain ⟨S, hS_cof, hS_card⟩ := Order.exists_cof_eq L
    have hS_cnt : S.Countable :=
      Cardinal.le_aleph0_iff_set_countable.mp (hS_card.trans_le hle₀)
    have hIci_cnt : (Set.Ici x₀).Countable := by
      refine (hS_cnt.biUnion fun s _ ↦ hrel x₀ s).mono ?_
      intro y hy
      obtain ⟨s, hs, hys⟩ := hS_cof y
      exact Set.mem_biUnion hs (Set.Icc_subset_uIcc ⟨hy, hys⟩)
    exact hnot ⟨Set.Ici x₀, isTail_Ici x₀, hIci_cnt⟩

/-- For any linear order `L` condensing to `1` modulo the countable condensation,
`Order.cof Lᵒᵈ = ℵ₁` holds if and only if `L` has no countable head. -/
theorem cof_dual_eq_aleph_one_iff_not_exists_countable_isHead
    {L : Type u} [LinearOrder L]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1})) :
    Order.cof Lᵒᵈ = Cardinal.aleph 1 ↔ ¬ ∃ H : Set L, Order.IsHead H ∧ H.Countable := by
  rw [cof_eq_aleph_one_iff_not_exists_countable_isTail (dual_countableCondensation_punit hcc)]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨T, hT, hcnt⟩
    refine ⟨OrderDual.toDual ⁻¹' T, ?_, hcnt.preimage OrderDual.toDual.injective⟩
    rwa [← isTail_preimage_ofDual_iff]
  · rintro ⟨H, hH, hcnt⟩
    refine ⟨OrderDual.ofDual ⁻¹' H, isTail_preimage_ofDual_iff.mpr hH,
      hcnt.preimage OrderDual.ofDual.injective⟩

end TailAndHeadCofinality

end Papers.arxiv_2509_14614
