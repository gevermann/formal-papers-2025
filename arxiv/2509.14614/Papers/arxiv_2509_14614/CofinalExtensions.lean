module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown and Ricardo Suárez,
"The countable condensation on linear orders", arXiv:2509.14614 (v1),
https://arxiv.org/abs/2509.14614. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2509_14614.CondensesToOne

import Mathlib.SetTheory.Cardinal.Regular

/-!
# Dedekind-Cut Supremum Extensions and Continuous $\omega_1$-Indexed Interval Decompositions

This module formalizes the continuous $\omega_1$-indexed interval decomposition theorems from
Section 3 of Jennifer Brown and Ricardo Suárez, *"The countable condensation on linear orders"*,
`arXiv:2509.14614v1`:

1. **Forward Dedekind-cut supremum extension**: if a linear order `L` has a first element,
   condenses to `1` modulo the countable condensation (`Nonempty (Order.CountableCondensation L ≃o
   PUnit)`), and satisfies `Order.cof L = ℵ₁`, then `L` embeds into a linear order `L'` with the
   same properties admitting a strictly increasing cofinal sequence
   `y : (ω₁ : Ordinal.{u}).ToType ↪o L'` whose half-open intervals
   `Set.Ico (y α) (y (Order.succ α))` are pairwise disjoint and cover `L'`.
2. **Reverse interval decomposition**: dually, if `L` has a last element, condenses to `1` modulo
   the countable condensation, and satisfies `Order.cof Lᵒᵈ = ℵ₁`, then `L` embeds into a linear
   order `L'` with the same properties admitting a strictly decreasing coinitial sequence
   `y : (ω₁ : Ordinal.{u}).ToType → L'` whose half-open intervals
   `Set.Ioc (y (Order.succ α)) (y α)` are pairwise disjoint and cover `L'`.

## Main declarations

- `Papers.«arxiv-2509.14614».exists_extension_iUnion_Ico_of_cof_eq_aleph_one`
- `Papers.«arxiv-2509.14614».exists_extension_iUnion_Ioc_of_cof_dual_eq_aleph_one`

## Source correspondence

- `CountableCondensationToArXiv3.tex` (`arXiv:2509.14614v1`):
  - `\label{writing L as a disjoint union of intervals}` —
    `Papers.«arxiv-2509.14614».exists_extension_iUnion_Ico_of_cof_eq_aleph_one`.
  - `\label{writing L as a disjoint union of intervals, reverse}` —
    `Papers.«arxiv-2509.14614».exists_extension_iUnion_Ioc_of_cof_dual_eq_aleph_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_14614

open Cardinal Function Order PaperLib PaperLib.Order
open scoped Ordinal

universe u v

private abbrev OmegaOneIdx : Type u := (ω₁ : Ordinal.{u}).ToType

private noncomputable def omegaOneBot : OmegaOneIdx.{u} :=
  Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩

private theorem omegaOneBot_le (α : OmegaOneIdx.{u}) : omegaOneBot.{u} ≤ α := by
  rw [omegaOneBot, ← (Ordinal.ToType.mk (o := ω₁)).apply_symm_apply α]
  exact Ordinal.ToType.mk.monotone
    (show (0 : Ordinal.{u}) ≤ (Ordinal.ToType.mk.symm α).1 from zero_le)

private instance instNoMaxOrderOmegaOneIdx : NoMaxOrder OmegaOneIdx.{u} where
  exists_gt α := by
    have hlt : Order.succ α.toOrd.1 < (ω₁ : Ordinal.{u}) :=
      (Cardinal.isSuccLimit_omega 1).succ_lt α.toOrd.2
    have hlt' : α.toOrd < (⟨Order.succ α.toOrd.1, hlt⟩ : Set.Iio (ω₁ : Ordinal.{u})) :=
      Order.lt_succ α.toOrd.1
    refine ⟨Ordinal.ToType.mk ⟨Order.succ α.toOrd.1, hlt⟩, ?_⟩
    simpa only [Ordinal.ToType.toOrd, OrderIso.apply_symm_apply] using
      Ordinal.ToType.mk.strictMono hlt'

/-- Upper cut `{l : L | ∀ β < α, x β < l}` of a strictly increasing spine `x : OmegaOneIdx ↪o L`. -/
private def spineUpperCut {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L)
    (α : OmegaOneIdx.{u}) : Set L :=
  {l : L | ∀ β < α, x β < l}

private theorem isUpperSet_spineUpperCut {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L)
    (α : OmegaOneIdx.{u}) : IsUpperSet (spineUpperCut x α) :=
  fun _ _ h₁₂ h₁ β hβ ↦ (h₁ β hβ).trans_le h₁₂

private theorem apply_mem_spineUpperCut {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L)
    (α : OmegaOneIdx.{u}) : x α ∈ spineUpperCut x α :=
  fun _ hβ ↦ x.strictMono hβ

private theorem spineUpperCut_anti {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L)
    {α₁ α₂ : OmegaOneIdx.{u}} (h : α₁ ≤ α₂) :
    spineUpperCut x α₂ ⊆ spineUpperCut x α₁ :=
  fun _ hl β hβ ↦ hl β (hβ.trans_le h)

private theorem apply_not_mem_spineUpperCut_of_lt {L : Type u} [LinearOrder L]
    (x : OmegaOneIdx.{u} ↪o L) {α₁ α₂ : OmegaOneIdx.{u}} (h : α₁ < α₂) :
    x α₁ ∉ spineUpperCut x α₂ :=
  fun hmem ↦ lt_irrefl (x α₁) (hmem α₁ h)

private theorem mem_spineUpperCut_iff_forall_le {L : Type u} [LinearOrder L]
    (x : OmegaOneIdx.{u} ↪o L) {α : OmegaOneIdx.{u}} (hα : IsSuccLimit α) {l : L} :
    l ∈ spineUpperCut x α ↔ ∀ β < α, x β ≤ l := by
  refine ⟨fun h β hβ ↦ (h β hβ).le, fun h β hβ ↦ ?_⟩
  exact (x.strictMono (Order.lt_succ β)).trans_le (h (Order.succ β) (hα.succ_lt hβ))

/-- Limit indices `α < ω₁` whose upper cut `spineUpperCut x α` lacks a least element in `L`. -/
private def NeedsCut {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L)
    (α : OmegaOneIdx.{u}) : Prop :=
  IsSuccLimit α ∧ ¬ ∃ m : L, IsLeast (spineUpperCut x α) m

/-- Formal Dedekind-cut completion adjoining missing limit suprema of `x`. -/
private inductive CutExt {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L) : Type u
  | inl (l : L)
  | inr (a : {α : OmegaOneIdx.{u} // NeedsCut x α})

private theorem cutExt_inl_injective {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L) :
    Function.Injective (CutExt.inl (x := x)) :=
  fun _ _ h ↦ CutExt.inl.inj h

private theorem cutExt_inr_injective {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L) :
    Function.Injective (CutExt.inr (x := x)) :=
  fun _ _ h ↦ CutExt.inr.inj h

private def cutExtLE {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L) :
    CutExt x → CutExt x → Prop
  | .inl l₁, .inl l₂ => l₁ ≤ l₂
  | .inl l, .inr a => l ∉ spineUpperCut x a.1
  | .inr a, .inl l => l ∈ spineUpperCut x a.1
  | .inr a₁, .inr a₂ => a₁.1 ≤ a₂.1

private instance instPartialOrderCutExt {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L) :
    PartialOrder (CutExt x) where
  le := cutExtLE x
  le_refl p := by
    rcases p with l | a
    · exact le_rfl
    · exact le_rfl
  le_trans p q r hpq hqr := by
    rcases p with l₁ | a₁ <;> rcases q with l₂ | a₂ <;> rcases r with l₃ | a₃
    · exact hpq.trans hqr
    · exact fun h₁ ↦ hqr (isUpperSet_spineUpperCut x a₃.1 hpq h₁)
    · have hpq' : ¬ ∀ β < a₂.1, x β < l₁ := hpq
      push Not at hpq'
      obtain ⟨β, hβ, hle⟩ := hpq'
      exact (hle.trans_lt (hqr β hβ)).le
    · exact fun h₁ ↦ hpq (spineUpperCut_anti x hqr h₁)
    · exact isUpperSet_spineUpperCut x a₁.1 hqr hpq
    · change a₁.1 ≤ a₃.1
      by_contra! hlt
      exact hqr (spineUpperCut_anti x hlt.le hpq)
    · exact spineUpperCut_anti x hpq hqr
    · exact hpq.trans hqr
  le_antisymm p q hpq hqp := by
    rcases p with l₁ | a₁ <;> rcases q with l₂ | a₂
    · exact congrArg CutExt.inl (le_antisymm hpq hqp)
    · exact (hpq hqp).elim
    · exact (hqp hpq).elim
    · exact congrArg CutExt.inr (Subtype.ext (le_antisymm hpq hqp))

private noncomputable instance instLinearOrderCutExt {L : Type u} [LinearOrder L]
    (x : OmegaOneIdx.{u} ↪o L) : LinearOrder (CutExt x) where
  __ := instPartialOrderCutExt x
  le_total p q := by
    rcases p with l₁ | a₁ <;> rcases q with l₂ | a₂
    · exact le_total l₁ l₂
    · exact (Classical.em (l₁ ∈ spineUpperCut x a₂.1)).symm
    · exact Classical.em (l₂ ∈ spineUpperCut x a₁.1)
    · exact le_total a₁.1 a₂.1
  toDecidableLE := Classical.decRel _

private def cutExtInl {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L) :
    L ↪o CutExt x where
  toFun := CutExt.inl
  inj' := cutExt_inl_injective x
  map_rel_iff' := Iff.rfl

private def cutExtSpine {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L) :
    OmegaOneIdx.{u} ↪o CutExt x :=
  x.trans (cutExtInl x)

private noncomputable def cutLimitLUB {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L)
    (a : {α : OmegaOneIdx.{u} // IsSuccLimit α}) : CutExt x :=
  @dite (CutExt x) (∃ m : L, IsLeast (spineUpperCut x a.1) m) (Classical.propDecidable _)
    (fun h ↦ CutExt.inl (Classical.choose h))
    (fun h ↦ CutExt.inr ⟨a.1, ⟨a.2, h⟩⟩)

private theorem isLUB_cutLimitLUB {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L)
    (a : {α : OmegaOneIdx.{u} // IsSuccLimit α}) :
    IsLUB ((cutExtSpine x) '' Set.Iio a.1) (cutLimitLUB x a) := by
  let x' := cutExtSpine x
  by_cases hex : ∃ m : L, IsLeast (spineUpperCut x a.1) m
  · have hlub_eq : cutLimitLUB x a = CutExt.inl (Classical.choose hex) :=
      dite_eq_left_of_eq_true (eq_true hex)
    rw [hlub_eq]
    have hm : IsLeast (spineUpperCut x a.1) (Classical.choose hex) := Classical.choose_spec hex
    refine ⟨?_, ?_⟩
    · rintro _ ⟨β, hβ, rfl⟩
      exact (hm.1 β hβ).le
    · intro p hp
      have hp' : ∀ β < a.1, x' β ≤ p := fun β hβ ↦ hp ⟨β, hβ, rfl⟩
      rcases p with l | c
      · exact hm.2 ((mem_spineUpperCut_iff_forall_le x a.2).mpr hp')
      · have hlt : a.1 < c.1 := by
          rcases lt_trichotomy a.1 c.1 with h | h | h
          · exact h
          · exact False.elim (c.2.2 (h ▸ hex))
          · exact False.elim (hp' c.1 h (apply_mem_spineUpperCut x c.1))
        have hma : Classical.choose hex ≤ x a.1 := hm.2 (apply_mem_spineUpperCut x a.1)
        exact fun hmc ↦ apply_not_mem_spineUpperCut_of_lt x hlt
          (isUpperSet_spineUpperCut x c.1 hma hmc)
  · have hlub_eq : cutLimitLUB x a = CutExt.inr ⟨a.1, ⟨a.2, hex⟩⟩ :=
      dite_eq_right_of_eq_false (eq_false hex)
    rw [hlub_eq]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨β, hβ, rfl⟩
      exact apply_not_mem_spineUpperCut_of_lt x hβ
    · intro p hp
      have hp' : ∀ β < a.1, x' β ≤ p := fun β hβ ↦ hp ⟨β, hβ, rfl⟩
      rcases p with l | c
      · exact (mem_spineUpperCut_iff_forall_le x a.2).mpr hp'
      · change a.1 ≤ c.1
        by_contra! hca
        exact hp' c.1 hca (apply_mem_spineUpperCut x c.1)

private theorem lt_cutLimitLUB_of_lt {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L)
    (a : {α : OmegaOneIdx.{u} // IsSuccLimit α}) {β : OmegaOneIdx.{u}} (hβ : β < a.1) :
    cutExtSpine x β < cutLimitLUB x a := by
  have hsucc : Order.succ β < a.1 := a.2.succ_lt hβ
  have hlt : cutExtSpine x β < cutExtSpine x (Order.succ β) :=
    (cutExtSpine x).strictMono (Order.lt_succ β)
  exact hlt.trans_le ((isLUB_cutLimitLUB x a).1 ⟨Order.succ β, hsucc, rfl⟩)

private theorem cutLimitLUB_le_apply {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L)
    (a : {α : OmegaOneIdx.{u} // IsSuccLimit α}) :
    cutLimitLUB x a ≤ cutExtSpine x a.1 :=
  (isLUB_cutLimitLUB x a).2 fun _ ⟨_, hβ, h_eq⟩ ↦
    h_eq ▸ ((cutExtSpine x).strictMono hβ).le

private theorem wellFoundedLT_union {α : Type u} [LinearOrder α] {A B : Set α}
    (hA : WellFoundedLT ↥A) (hB : WellFoundedLT ↥B) :
    WellFoundedLT ↥(A ∪ B) := by
  rw [WellFoundedLT, WellFounded.wellFounded_iff_has_min]
  intro S ⟨x₀, hx₀⟩
  let SA : Set ↥A := {a : ↥A | ∃ h : a.1 ∈ A ∪ B, (⟨a.1, h⟩ : ↥(A ∪ B)) ∈ S}
  let SB : Set ↥B := {b : ↥B | ∃ h : b.1 ∈ A ∪ B, (⟨b.1, h⟩ : ↥(A ∪ B)) ∈ S}
  have minA : ∀ (a : ↥A) (haU : a.1 ∈ A ∪ B) (haS : (⟨a.1, haU⟩ : ↥(A ∪ B)) ∈ S),
      (∀ y ∈ SA, ¬ y < a) → (∀ b ∈ SB, a.1 ≤ b.1) →
      ∃ m ∈ S, ∀ z ∈ S, ¬ z < m := fun a haU haS hamin hle ↦
    ⟨⟨a.1, haU⟩, haS, fun z hz hza ↦ z.2.elim
      (fun hzA ↦ hamin ⟨z.1, hzA⟩ ⟨z.2, hz⟩ hza)
      (fun hzB ↦ (hle ⟨z.1, hzB⟩ ⟨z.2, hz⟩).not_gt hza)⟩
  have minB : ∀ (b : ↥B) (hbU : b.1 ∈ A ∪ B) (hbS : (⟨b.1, hbU⟩ : ↥(A ∪ B)) ∈ S),
      (∀ y ∈ SB, ¬ y < b) → (∀ a ∈ SA, b.1 ≤ a.1) →
      ∃ m ∈ S, ∀ z ∈ S, ¬ z < m := fun b hbU hbS hbmin hle ↦
    ⟨⟨b.1, hbU⟩, hbS, fun z hz hzb ↦ z.2.elim
      (fun hzA ↦ (hle ⟨z.1, hzA⟩ ⟨z.2, hz⟩).not_gt hzb)
      (fun hzB ↦ hbmin ⟨z.1, hzB⟩ ⟨z.2, hz⟩ hzb)⟩
  by_cases hSA : SA.Nonempty <;> by_cases hSB : SB.Nonempty
  · obtain ⟨a, ⟨haU, haS⟩, hamin⟩ := hA.has_min SA hSA
    obtain ⟨b, ⟨hbU, hbS⟩, hbmin⟩ := hB.has_min SB hSB
    rcases le_total a.1 b.1 with hab | hba
    · exact minA a haU haS hamin fun y hy ↦ hab.trans (not_lt.mp (hbmin y hy))
    · exact minB b hbU hbS hbmin fun y hy ↦ hba.trans (not_lt.mp (hamin y hy))
  · obtain ⟨a, ⟨haU, haS⟩, hamin⟩ := hA.has_min SA hSA
    exact minA a haU haS hamin fun b hb ↦ (hSB ⟨b, hb⟩).elim
  · obtain ⟨b, ⟨hbU, hbS⟩, hbmin⟩ := hB.has_min SB hSB
    exact minB b hbU hbS hbmin fun a ha ↦ (hSA ⟨a, ha⟩).elim
  · exact x₀.2.elim (fun h ↦ (hSA ⟨⟨x₀.1, h⟩, x₀.2, hx₀⟩).elim)
      (fun h ↦ (hSB ⟨⟨x₀.1, h⟩, x₀.2, hx₀⟩).elim)

private theorem exists_botAnchored_cofinal_spine {L : Type u} [LinearOrder L]
    {x₀ : L} (hx₀ : IsBot x₀) (hcof : Order.cof L = Cardinal.aleph 1) :
    ∃ x : OmegaOneIdx.{u} ↪o L, x omegaOneBot = x₀ ∧ IsCofinal (Set.range x) := by
  classical
  obtain ⟨x_raw, hx_raw⟩ := exists_strictMono_isCofinal_range L
  have hord : (Order.cof L).ord = (ω₁ : Ordinal.{u}) := by rw [hcof, Cardinal.ord_aleph]
  let eIdx : OmegaOneIdx.{u} ≃o (Order.cof L).ord.ToType :=
    Ordinal.ToType.mk.symm.trans
      ((Set.orderIsoOfEq (s := Set.Iio (ω₁ : Ordinal.{u}))
        (t := Set.Iio (Order.cof L).ord) (by rw [hord])).trans Ordinal.ToType.mk)
  let x₁ : OmegaOneIdx.{u} ↪o L := eIdx.toOrderEmbedding.trans x_raw
  have hx₁_cof : IsCofinal (Set.range x₁) := by
    intro l
    obtain ⟨_, ⟨j, rfl⟩, hlj⟩ := hx_raw l
    exact ⟨x₁ (eIdx.symm j), ⟨eIdx.symm j, rfl⟩, by simp [x₁, hlj]⟩
  let xFun : OmegaOneIdx.{u} → L := fun α ↦ if α = omegaOneBot then x₀ else x₁ α
  let x : OmegaOneIdx.{u} ↪o L :=
    OrderEmbedding.ofStrictMono xFun fun α β hlt ↦ by
      have hβ : β ≠ omegaOneBot := fun h ↦ (h ▸ hlt).not_ge (omegaOneBot_le α)
      dsimp only [xFun]
      split_ifs with hα
      · exact (hx₀ (x₁ α)).trans_lt (x₁.strictMono hlt)
      · exact x₁.strictMono hlt
  have hx_bot : x omegaOneBot = x₀ := by
    change xFun omegaOneBot = x₀
    dsimp only [xFun]
    split_ifs with h
    · rfl
    · exact (h rfl).elim
  refine ⟨x, hx_bot, fun l ↦ ?_⟩
  obtain ⟨_, ⟨α, rfl⟩, hlα⟩ := hx₁_cof l
  have hne : Order.succ α ≠ omegaOneBot :=
    fun h ↦ (h ▸ Order.lt_succ α).not_ge (omegaOneBot_le α)
  refine ⟨x (Order.succ α), ⟨Order.succ α, rfl⟩, ?_⟩
  change l ≤ xFun (Order.succ α)
  dsimp only [xFun]
  split_ifs with h
  · exact (hne h).elim
  · exact hlα.trans (x₁.strictMono (Order.lt_succ α)).le

private theorem isBot_cutExt_inl {L : Type u} [LinearOrder L] {x : OmegaOneIdx.{u} ↪o L}
    {x₀ : L} (hx₀ : IsBot x₀) (hx_bot : x omegaOneBot = x₀) :
    IsBot (CutExt.inl x₀ : CutExt x) := by
  intro p
  rcases p with l | a
  · exact hx₀ l
  · change x₀ ∉ spineUpperCut x a.1
    intro hmem
    have hbot_lt : omegaOneBot < a.1 :=
      lt_of_le_of_ne (omegaOneBot_le a.1) fun h ↦
        a.2.1.not_isMin (h ▸ fun z _ ↦ omegaOneBot_le z)
    exact lt_irrefl x₀ (hx_bot ▸ hmem omegaOneBot hbot_lt)

private theorem isCofinal_range_cutExtSpine {L : Type u} [LinearOrder L]
    {x : OmegaOneIdx.{u} ↪o L} (hx_cof : IsCofinal (Set.range x)) :
    IsCofinal (Set.range (cutExtSpine x)) := by
  intro p
  rcases p with l | a
  · obtain ⟨_, ⟨α, rfl⟩, hl⟩ := hx_cof l
    exact ⟨cutExtSpine x α, ⟨α, rfl⟩, hl⟩
  · exact ⟨cutExtSpine x a.1, ⟨a.1, rfl⟩, apply_mem_spineUpperCut x a.1⟩

private theorem cof_cutExt_eq_aleph_one {L : Type u} [LinearOrder L]
    {x : OmegaOneIdx.{u} ↪o L} (hx_cof : IsCofinal (Set.range x)) :
    Order.cof (CutExt x) = Cardinal.aleph 1 := by
  have hcongr := Order.cof_congr_of_strictMono (cutExtSpine x).strictMono
    (isCofinal_range_cutExtSpine hx_cof)
  rw [← hcongr, Ordinal.cof_toType, Cardinal.cof_omega_one]

private theorem nonempty_countableCondensation_cutExt_punit {L : Type u} [LinearOrder L]
    {x : OmegaOneIdx.{u} ↪o L} {x₀ : L} (hx₀ : IsBot x₀) (hx_bot : x omegaOneBot = x₀)
    (hx_cof : IsCofinal (Set.range x)) (hrelL : ∀ a b : L, CountableIntervalRel a b) :
    Nonempty (CountableCondensation (CutExt x) ≃o PUnit.{v + 1}) := by
  have hbot' : IsBot (CutExt.inl x₀ : CutExt x) := isBot_cutExt_inl hx₀ hx_bot
  have hx'_cof : IsCofinal (Set.range (cutExtSpine x)) := isCofinal_range_cutExtSpine hx_cof
  have hIcc_cnt : ∀ γ : OmegaOneIdx.{u},
      (Set.Icc (CutExt.inl x₀ : CutExt x) (cutExtSpine x γ)).Countable := by
    intro γ
    let A : Set (CutExt x) := CutExt.inl '' Set.Icc x₀ (x γ)
    let B : Set (CutExt x) := CutExt.inr '' {a : {α : OmegaOneIdx.{u} // NeedsCut x α} | a.1 ≤ γ}
    have hsub : Set.Icc (CutExt.inl x₀ : CutExt x) (cutExtSpine x γ) ⊆ A ∪ B := by
      rintro (l | a) ⟨h₁, h₂⟩
      · exact Or.inl ⟨l, ⟨h₁, h₂⟩, rfl⟩
      · refine Or.inr ⟨a, ?_, rfl⟩
        change a.1 ≤ γ
        by_contra! hγα
        have h₂' : x γ ∈ spineUpperCut x a.1 := h₂
        exact lt_irrefl (x γ) (h₂' γ hγα)
    have hA_cnt : A.Countable :=
      ((countableIntervalRel_iff_Icc (hx₀ (x γ))).mp (hrelL x₀ (x γ))).image CutExt.inl
    have hB_cnt : B.Countable := by
      have hIio : Countable ↥(Set.Iio (Order.succ γ).toOrd.1) :=
        (Cardinal.countable_Iio_of_lt_omega_one (Order.succ γ).toOrd.2).to_subtype
      let fB : ↥{a : {α : OmegaOneIdx.{u} // NeedsCut x α} | a.1 ≤ γ} →
          ↥(Set.Iio (Order.succ γ).toOrd.1) := fun a ↦
        ⟨a.1.1.toOrd.1, by
          have hlt : a.1.1 < Order.succ γ := a.2.trans_lt (Order.lt_succ γ)
          exact Ordinal.ToType.mk.symm.strictMono hlt⟩
      have hfB : Function.Injective fB := fun a₁ a₂ h ↦ by
        have ho : (fB a₁).1 = (fB a₂).1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext ho)))
      have hdom : ({a : {α : OmegaOneIdx.{u} // NeedsCut x α} | a.1 ≤ γ}).Countable :=
        Set.countable_coe_iff.mp hfB.countable
      exact hdom.image CutExt.inr
    exact (hA_cnt.union hB_cnt).mono hsub
  rw [nonempty_countableCondensation_orderIso_punit_iff]
  refine ⟨⟨CutExt.inl x₀⟩, fun p q ↦ ?_⟩
  obtain ⟨_, ⟨γ₁, rfl⟩, hp⟩ := hx'_cof p
  obtain ⟨_, ⟨γ₂, rfl⟩, hq⟩ := hx'_cof q
  let γ := max γ₁ γ₂
  have hp' : p ∈ Set.Icc (CutExt.inl x₀) (cutExtSpine x γ) :=
    ⟨hbot' p, hp.trans ((cutExtSpine x).monotone (le_max_left γ₁ γ₂))⟩
  have hq' : q ∈ Set.Icc (CutExt.inl x₀) (cutExtSpine x γ) :=
    ⟨hbot' q, hq.trans ((cutExtSpine x).monotone (le_max_right γ₁ γ₂))⟩
  exact (hIcc_cnt γ).mono (Set.uIcc_subset_Icc hp' hq')

private noncomputable def cutExtExtendedSet {L : Type u} [LinearOrder L]
    (x : OmegaOneIdx.{u} ↪o L) : Set (CutExt x) :=
  Set.range (cutExtSpine x) ∪ Set.range (cutLimitLUB x)

private theorem strictMono_cutLimitLUB {L : Type u} [LinearOrder L] (x : OmegaOneIdx.{u} ↪o L) :
    StrictMono (cutLimitLUB x) :=
  fun a₁ a₂ hlt ↦ (cutLimitLUB_le_apply x a₁).trans_lt (lt_cutLimitLUB_of_lt x a₂ hlt)

private theorem nonempty_omegaOneIdx_orderIso_cutExtExtendedSet {L : Type u} [LinearOrder L]
    {x : OmegaOneIdx.{u} ↪o L} {x₀ : L} (hbot' : IsBot (CutExt.inl x₀ : CutExt x))
    (hcc' : Nonempty (CountableCondensation (CutExt x) ≃o PUnit.{1})) :
    Nonempty (OmegaOneIdx.{u} ≃o ↥(cutExtExtendedSet x)) := by
  let x' := cutExtSpine x
  let lub := cutLimitLUB x
  have hlub_strict : StrictMono lub := strictMono_cutLimitLUB x
  have hwfA : WellFoundedLT ↥(Set.range x') := by
    let embA : ↥(Set.range x') ↪o OmegaOneIdx.{u} :=
      OrderEmbedding.ofStrictMono (fun z ↦ Classical.choose z.2) fun z₁ z₂ hlt ↦ by
        have h₁ : x' (Classical.choose z₁.2) = z₁.1 := Classical.choose_spec z₁.2
        have h₂ : x' (Classical.choose z₂.2) = z₂.1 := Classical.choose_spec z₂.2
        exact x'.lt_iff_lt.mp (by rwa [h₁, h₂])
    exact embA.ltEmbedding.wellFounded wellFounded_lt
  have hwfB : WellFoundedLT ↥(Set.range lub) := by
    let embB : ↥(Set.range lub) ↪o OmegaOneIdx.{u} :=
      OrderEmbedding.ofStrictMono (fun z ↦ (Classical.choose z.2).1) fun z₁ z₂ hlt ↦ by
        have h₁ : lub (Classical.choose z₁.2) = z₁.1 := Classical.choose_spec z₁.2
        have h₂ : lub (Classical.choose z₂.2) = z₂.1 := Classical.choose_spec z₂.2
        exact hlub_strict.lt_iff_lt.mp (by rwa [h₁, h₂])
    exact embB.ltEmbedding.wellFounded wellFounded_lt
  have hwfY : WellFoundedLT ↥(cutExtExtendedSet x) := wellFoundedLT_union hwfA hwfB
  let Y : Set (CutExt x) := cutExtExtendedSet x
  have htypeY_ge : (ω₁ : Ordinal.{u}) ≤ typeLT ↥Y := by
    let inclY : OmegaOneIdx.{u} ↪o ↥Y :=
      OrderEmbedding.ofStrictMono (fun α ↦ ⟨x' α, Or.inl ⟨α, rfl⟩⟩) fun _ _ h ↦ x'.strictMono h
    simpa only [Ordinal.type_toType] using inclY.ltEmbedding.ordinal_type_le
  have htypeY_le : typeLT ↥Y ≤ (ω₁ : Ordinal.{u}) := by
    obtain ⟨_, hrelL'⟩ :=
      (nonempty_countableCondensation_orderIso_punit_iff (L := CutExt x)).mp hcc'
    have hlt_ω₁ : ∀ z : ↥Y, Ordinal.typein ((· < ·) : ↥Y → ↥Y → Prop) z < ω₁ := by
      intro z
      rw [Cardinal.lt_omega_iff_card_lt, Ordinal.card_typein]
      have hcnt_z : Countable ↥(Set.uIcc (CutExt.inl x₀) z.1) :=
        (hrelL' (CutExt.inl x₀) z.1).to_subtype
      let fz : {w : ↥Y // w < z} → ↥(Set.uIcc (CutExt.inl x₀) z.1) := fun w ↦
        ⟨w.1.1, Set.Icc_subset_uIcc ⟨hbot' w.1.1, w.2.le⟩⟩
      have hfz : Function.Injective fz := fun w₁ w₂ h ↦ by
        have hw : (fz w₁).1 = (fz w₂).1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext hw)
      have : Countable {w : ↥Y // w < z} := hfz.countable
      exact Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one
    let embY : ↥Y ↪o OmegaOneIdx.{u} :=
      OrderEmbedding.ofStrictMono
        (fun z ↦ Ordinal.ToType.mk ⟨Ordinal.typein ((· < ·) : ↥Y → ↥Y → Prop) z, hlt_ω₁ z⟩)
        fun z₁ z₂ h ↦ Ordinal.ToType.mk.strictMono ((Ordinal.typein_lt_typein (· < ·)).mpr h)
    simpa only [Ordinal.type_toType] using embY.ltEmbedding.ordinal_type_le
  have htypeY : typeLT OmegaOneIdx.{u} = typeLT ↥(cutExtExtendedSet x) :=
    (Ordinal.type_toType _).trans (le_antisymm htypeY_ge htypeY_le)
  obtain ⟨e_rel⟩ := Ordinal.type_eq.mp htypeY
  exact ⟨OrderIso.ofRelIsoLT e_rel⟩

private theorem mem_range_cutLimitLUB_of_isSuccLimit {L : Type u} [LinearOrder L]
    {x : OmegaOneIdx.{u} ↪o L} {x₀ : L} (hx_bot : x omegaOneBot = x₀)
    (hbot' : IsBot (CutExt.inl x₀ : CutExt x))
    (q : ↥(cutExtExtendedSet x)) (hqlim : IsSuccLimit q) :
    q.1 ∈ Set.range (cutLimitLUB x) := by
  let x' := cutExtSpine x
  have hlub_strict : StrictMono (cutLimitLUB x) := strictMono_cutLimitLUB x
  rcases q.2 with ⟨γ, hq⟩ | hmem
  · by_cases hγmin : IsMin γ
    · exfalso
      apply hqlim.not_isMin
      intro w _
      have hγ0 : γ = omegaOneBot := le_antisymm (hγmin (omegaOneBot_le γ)) (omegaOneBot_le γ)
      change q.1 ≤ w.1
      rw [← hq, hγ0, show x' omegaOneBot = CutExt.inl x₀ from congrArg CutExt.inl hx_bot]
      exact hbot' w.1
    · by_cases hγpre : IsSuccPrelimit γ
      · have hγlim : IsSuccLimit γ := ⟨hγmin, hγpre⟩
        rcases lt_or_eq_of_le (cutLimitLUB_le_apply x ⟨γ, hγlim⟩) with hlt | heq
        · exfalso
          refine hqlim.isSuccPrelimit ⟨cutLimitLUB x ⟨γ, hγlim⟩, Or.inr ⟨⟨γ, hγlim⟩, rfl⟩⟩
            ⟨show cutLimitLUB x ⟨γ, hγlim⟩ < q.1 by rwa [← hq], fun w hw₁ hw₂ ↦ ?_⟩
          have hw₁' : cutLimitLUB x ⟨γ, hγlim⟩ < w.1 := hw₁
          have hw₂' : w.1 < x' γ := by change w.1 < q.1 at hw₂; rwa [← hq] at hw₂
          rcases w.2 with ⟨η, hη⟩ | ⟨a, ha⟩
          · exact (hη ▸ hw₁').not_gt
              (lt_cutLimitLUB_of_lt x ⟨γ, hγlim⟩ (x'.lt_iff_lt.mp (hη ▸ hw₂')))
          · rcases le_or_gt a.1 γ with haγ | hγα
            · exact (ha ▸ hw₁').not_ge (hlub_strict.monotone haγ)
            · exact (ha ▸ hw₂').not_gt (lt_cutLimitLUB_of_lt x a hγα)
        · exact ⟨⟨γ, hγlim⟩, heq.trans hq⟩
      · obtain ⟨δ, _, rfl⟩ := Order.not_isSuccPrelimit_iff_succ_eq.mp hγpre
        exfalso
        refine hqlim.isSuccPrelimit ⟨x' δ, Or.inl ⟨δ, rfl⟩⟩
          ⟨show x' δ < q.1 by rw [← hq]; exact x'.strictMono (Order.lt_succ δ), fun w hw₁ hw₂ ↦ ?_⟩
        have hw₁' : x' δ < w.1 := hw₁
        have hw₂' : w.1 < x' (Order.succ δ) := by change w.1 < q.1 at hw₂; rwa [← hq] at hw₂
        rcases w.2 with ⟨η, hη⟩ | ⟨a, ha⟩
        · exact (x'.lt_iff_lt.mp (hη ▸ hw₂')).not_ge
            (Order.succ_le_of_lt (x'.lt_iff_lt.mp (hη ▸ hw₁')))
        · rcases le_or_gt a.1 δ with haδ | hδa
          · exact (ha ▸ hw₁').not_ge ((cutLimitLUB_le_apply x a).trans (x'.monotone haδ))
          · exact (ha ▸ hw₂').not_gt (lt_cutLimitLUB_of_lt x a (a.2.succ_lt hδa))
  · exact hmem

private theorem pairwise_disjoint_Ico_of_strictMono {α ι : Type*} [LinearOrder α] [LinearOrder ι]
    [SuccOrder ι] {f : ι → α} (hf : StrictMono f) :
    Pairwise (Disjoint on fun i : ι ↦ Set.Ico (f i) (f (Order.succ i))) := by
  have hlt : ∀ i j : ι, i < j → Disjoint (Set.Ico (f i) (f (Order.succ i)))
      (Set.Ico (f j) (f (Order.succ j))) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦
      lt_irrefl _ (hz₁.2.trans_le ((hf.monotone (Order.succ_le_of_lt hij)).trans hz₂.1))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

private theorem pairwise_disjoint_Ioc_of_strictAnti {α ι : Type*} [LinearOrder α] [LinearOrder ι]
    [SuccOrder ι] {f : ι → α} (hf : StrictAnti f) :
    Pairwise (Disjoint on fun i : ι ↦ Set.Ioc (f (Order.succ i)) (f i)) := by
  have hlt : ∀ i j : ι, i < j → Disjoint (Set.Ioc (f (Order.succ i)) (f i))
      (Set.Ioc (f (Order.succ j)) (f j)) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦
      lt_irrefl _ (hz₁.1.trans_le (hz₂.2.trans (hf.antitone (Order.succ_le_of_lt hij))))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

/-- If `L` has a first element, condenses to `1` modulo the countable condensation, and satisfies
`Order.cof L = ℵ₁`, then `L` embeds into a linear order `L'` with the same properties admitting a
strictly increasing cofinal sequence `y : (ω₁ : Ordinal.{u}).ToType ↪o L'` such that the intervals
`Set.Ico (y α) (y (Order.succ α))` are pairwise disjoint and cover `L'`. -/
theorem exists_extension_iUnion_Ico_of_cof_eq_aleph_one {L : Type u} [LinearOrder L]
    (hfirst : ∃ b : L, IsBot b)
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    (hcof : Order.cof L = Cardinal.aleph 1) :
    ∃ (L' : Type u) (_ : LinearOrder L'),
      Nonempty (L ↪o L') ∧
      Nonempty (Order.CountableCondensation L' ≃o PUnit.{v + 1}) ∧
      Order.cof L' = Cardinal.aleph 1 ∧
      (∃ b : L', IsBot b) ∧
      ∃ y : (ω₁ : Ordinal.{u}).ToType ↪o L',
        IsCofinal (Set.range y) ∧
        Pairwise (Disjoint on fun α : (ω₁ : Ordinal.{u}).ToType ↦
          Set.Ico (y α) (y (Order.succ α))) ∧
        (⋃ α : (ω₁ : Ordinal.{u}).ToType, Set.Ico (y α) (y (Order.succ α))) = Set.univ := by
  classical
  obtain ⟨x₀, hx₀⟩ := hfirst
  obtain ⟨_, hrelL⟩ := (nonempty_countableCondensation_orderIso_punit_iff (L := L)).mp hcc
  obtain ⟨x, hx_bot, hx_cof⟩ := exists_botAnchored_cofinal_spine hx₀ hcof
  let L' : Type u := CutExt x
  let x' : OmegaOneIdx.{u} ↪o L' := cutExtSpine x
  have hbot' : IsBot (CutExt.inl x₀ : L') := isBot_cutExt_inl hx₀ hx_bot
  have hx'_cof : IsCofinal (Set.range x') := isCofinal_range_cutExtSpine hx_cof
  have hcof' : Order.cof L' = Cardinal.aleph 1 := cof_cutExt_eq_aleph_one hx_cof
  have hcc' : Nonempty (CountableCondensation L' ≃o PUnit.{v + 1}) :=
    nonempty_countableCondensation_cutExt_punit hx₀ hx_bot hx_cof hrelL
  have hcc0 : Nonempty (CountableCondensation L' ≃o PUnit.{1}) :=
    nonempty_countableCondensation_cutExt_punit hx₀ hx_bot hx_cof hrelL
  obtain ⟨eY⟩ := nonempty_omegaOneIdx_orderIso_cutExtExtendedSet hbot' hcc0
  let y : OmegaOneIdx.{u} ↪o L' :=
    eY.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ cutExtExtendedSet x))
  have hy_range : Set.range y = cutExtExtendedSet x := by
    ext z
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eY i).2, fun hz ↦ ⟨eY.symm ⟨z, hz⟩, ?_⟩⟩
    change ((eY (eY.symm ⟨z, hz⟩)).1 : L') = z
    rw [eY.apply_symm_apply]
  have hy_cof : IsCofinal (Set.range y) := hy_range ▸ hx'_cof.mono Set.subset_union_left
  refine ⟨L', inferInstance, ⟨cutExtInl x⟩, hcc', hcof', ⟨CutExt.inl x₀, hbot'⟩, y, hy_cof,
    pairwise_disjoint_Ico_of_strictMono y.strictMono, ?_⟩
  ext l
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
  have hgt_nonempty : {α : OmegaOneIdx.{u} | l < y α}.Nonempty := by
    obtain ⟨_, ⟨γ, rfl⟩, hlγ⟩ := hy_cof l
    exact ⟨Order.succ γ, hlγ.trans_lt (y.strictMono (Order.lt_succ γ))⟩
  obtain ⟨α', hα'_lt, hα'_min_raw⟩ :=
    wellFounded_lt.has_min {α : OmegaOneIdx.{u} | l < y α} hgt_nonempty
  have hα'_min : ∀ β < α', y β ≤ l := fun β hβ ↦
    not_lt.mp fun hlt ↦ hα'_min_raw β hlt hβ
  have hnot_min : ¬ IsMin α' := by
    intro hmin
    have h0 : α' = omegaOneBot := le_antisymm (hmin (omegaOneBot_le α')) (omegaOneBot_le α')
    have hx0_eq : x' omegaOneBot = CutExt.inl x₀ := congrArg CutExt.inl hx_bot
    have hy0 : y omegaOneBot = CutExt.inl x₀ := by
      apply le_antisymm _ (hbot' (y omegaOneBot))
      let z₀ : ↥(cutExtExtendedSet x) := ⟨CutExt.inl x₀, Or.inl ⟨omegaOneBot, hx0_eq⟩⟩
      have hle : eY omegaOneBot ≤ z₀ := by
        simpa only [OrderIso.apply_symm_apply] using eY.monotone (omegaOneBot_le (eY.symm z₀))
      exact Subtype.mk_le_mk.mp hle
    exact hα'_lt.not_ge (h0 ▸ hy0 ▸ hbot' l)
  have hnot_pre : ¬ IsSuccPrelimit α' := by
    intro hpre
    have hq_lim : IsSuccLimit (eY α') := by
      refine ⟨fun hmin ↦ hnot_min fun z hz ↦ eY.map_rel_iff.mp (hmin (eY.monotone hz)),
        fun w hw ↦ ?_⟩
      have hw_lt : eY.symm w < α' := (eY.symm_apply_apply α') ▸ eY.symm.strictMono hw.lt
      refine hpre (eY.symm w) ⟨hw_lt, fun c hc₁ hc₂ ↦ ?_⟩
      have hc₁' : w < eY c := (eY.apply_symm_apply w) ▸ eY.strictMono hc₁
      exact hw.2 hc₁' (eY.strictMono hc₂)
    obtain ⟨a, ha⟩ := mem_range_cutLimitLUB_of_isSuccLimit hx_bot hbot' (eY α') hq_lim
    have hyα' : y α' = cutLimitLUB x a := ha.symm
    have hub : l ∈ upperBounds (x' '' Set.Iio a.1) := by
      rintro _ ⟨β, hβ, rfl⟩
      have hlt_lub : x' β < y α' := by
        have hlt₀ : x' β < cutLimitLUB x a := lt_cutLimitLUB_of_lt x a hβ
        rwa [← hyα'] at hlt₀
      let wβ : ↥(cutExtExtendedSet x) := ⟨x' β, Or.inl ⟨β, rfl⟩⟩
      have hyw : y (eY.symm wβ) = x' β := congrArg Subtype.val (eY.apply_symm_apply wβ)
      have hβ_lt : eY.symm wβ < α' := y.lt_iff_lt.mp (hyw.symm ▸ hlt_lub)
      exact hyw ▸ hα'_min (eY.symm wβ) hβ_lt
    exact hα'_lt.not_ge (hyα' ▸ (isLUB_cutLimitLUB x a).2 hub)
  obtain ⟨β, _, hβ_eq⟩ := Order.not_isSuccPrelimit_iff_succ_eq.mp hnot_pre
  exact ⟨β, hα'_min β (hβ_eq ▸ Order.lt_succ β), by rwa [hβ_eq]⟩

/-- Reverse interval decomposition: if `L` has a last element, condenses to `1` modulo the
countable condensation, and satisfies `Order.cof Lᵒᵈ = ℵ₁`, then `L` embeds into a linear order
`L'` with the same properties admitting a strictly decreasing coinitial sequence
`y : (ω₁ : Ordinal.{u}).ToType → L'` such that the intervals `Set.Ioc (y (Order.succ α)) (y α)`
are pairwise disjoint and cover `L'`. -/
theorem exists_extension_iUnion_Ioc_of_cof_dual_eq_aleph_one {L : Type u} [LinearOrder L]
    (hlast : ∃ t : L, IsTop t)
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    (hcof : Order.cof Lᵒᵈ = Cardinal.aleph 1) :
    ∃ (L' : Type u) (_ : LinearOrder L'),
      Nonempty (L ↪o L') ∧
      Nonempty (Order.CountableCondensation L' ≃o PUnit.{v + 1}) ∧
      Order.cof L'ᵒᵈ = Cardinal.aleph 1 ∧
      (∃ t : L', IsTop t) ∧
      ∃ y : (ω₁ : Ordinal.{u}).ToType → L',
        StrictAnti y ∧
        IsCoinitial (Set.range y) ∧
        Pairwise (Disjoint on fun α : (ω₁ : Ordinal.{u}).ToType ↦
          Set.Ioc (y (Order.succ α)) (y α)) ∧
        (⋃ α : (ω₁ : Ordinal.{u}).ToType, Set.Ioc (y (Order.succ α)) (y α)) = Set.univ := by
  obtain ⟨t₀, ht₀⟩ := hlast
  obtain ⟨M, _, ⟨emb⟩, hccM, hcofM, ⟨bM, hbM⟩, yM, hyM_cof, _, hyM_cov⟩ :=
    exists_extension_iUnion_Ico_of_cof_eq_aleph_one (L := Lᵒᵈ)
      ⟨OrderDual.toDual t₀, ht₀⟩ (dual_countableCondensation_punit hcc) hcof
  have hy_anti : StrictAnti fun α : (ω₁ : Ordinal.{u}).ToType ↦ OrderDual.toDual (yM α) :=
    fun _ _ h ↦ yM.strictMono h
  refine ⟨Mᵒᵈ, inferInstance, ⟨emb.dual⟩, dual_countableCondensation_punit hccM, hcofM,
    ⟨OrderDual.toDual bM, hbM⟩, fun α ↦ OrderDual.toDual (yM α), hy_anti, ?_,
    pairwise_disjoint_Ioc_of_strictAnti hy_anti, ?_⟩
  · intro z
    obtain ⟨w, ⟨α, rfl⟩, hzw⟩ := hyM_cof (OrderDual.ofDual z)
    exact ⟨OrderDual.toDual (yM α), ⟨α, rfl⟩, hzw⟩
  · ext z
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    have hz : OrderDual.ofDual z ∈
        ⋃ α : (ω₁ : Ordinal.{u}).ToType, Set.Ico (yM α) (yM (Order.succ α)) := by
      rw [hyM_cov]
      trivial
    obtain ⟨α, h₁, h₂⟩ := Set.mem_iUnion.mp hz
    exact ⟨α, h₂, h₁⟩

end Papers.arxiv_2509_14614
