module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown, Ricardo Suárez, "Algebraic
   structures arising from the finite condensation on linear orders", arXiv:2505.01936,
   https://arxiv.org/abs/2505.01936, DOI: https://doi.org/10.1007/s11083-026-09738-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Hom.SigmaLex
public import PaperLib.Order.Hom.SumLex
public import Mathlib.Order.Types.Arithmetic
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Linear Order Types and Arithmetic

Linear orders, well-orders, embeddings, order isomorphisms, explicit disjoint sums, paper-local
lexicographic multiplication (`orderTypeLexMul`) on Mathlib's `OrderType`, natural-number scalar
multiplication (`orderTypeNatMul`), indexed lexicographic sums (`orderTypeSigmaLex`), universe
lifting bridges for `OrderType.lift`, and the embedding of ordinals into `OrderType`.

## Main declarations

- `IsWellOrdered`, `isWellOrdered_iff_wellFoundedLT`, `OrderEmbeds`, `OrderIsoRel`
- `explicitSumSet`, `explicitSumRel`, `explicitSumLinearOrder`, `sumLexOrderIsoExplicitSum`
- `orderTypeAdd_le_orderTypeAdd`, `le_orderTypeAdd_left`, `le_orderTypeAdd_right`
- `orderTypeLexMul`, `orderTypeLexMul_def`, `orderTypeLexMul_type`, `orderTypeLexMul_zero_left`,
  `orderTypeLexMul_zero_right`, `orderTypeLexMul_one_left`, `orderTypeLexMul_one_right`,
  `orderTypeLexMul_assoc`, `add_orderTypeLexMul`, `orderTypeLexMul_le_orderTypeLexMul`
- `orderTypeNatMul`, `orderTypeNatMul_def`, `orderTypeNatMul_zero`, `orderTypeNatMul_one`,
  `orderTypeNatMul_succ`, `orderTypeNatMul_eq_nsmul`
- `orderTypeSigmaLex`, `orderTypeSigmaLex_def`, `orderTypeSigmaLex_congr`,
  `orderTypeSigmaLex_congr_right`, `orderTypeSigmaLex_type`, `orderTypeSigmaLex_type_zero`,
  `orderTypeSigmaLex_const`, `orderTypeSigmaLex_const_self`, `orderTypeSigmaLex_bool`
- `orderTypeLift_zero`, `orderTypeLift_one`, `orderTypeLift_add`, `orderTypeLift_lexMul`,
  `orderTypeLift_natMul`, `orderTypeLift_sigmaLex_of_small`, `orderTypeLift_sigmaLex`,
  `orderTypeLift_le_lift_iff`, `orderTypeLift_injective`, `orderTypeLift_inj`
- `ordToOrderType`, `ordToOrderType_def`, `ordToOrderType_type`, `ordToOrderType_injective`,
  `ordToOrderType_inj`, `ordToOrderType_zero`, `ordToOrderType_one`, `ordToOrderType_add`,
  `ordToOrderType_mul_comm`, `ordToOrderType_le_iff`, `ordToOrderType_lift`,
  `ordToOrderType_omega0`, `ordToOrderType_natCast`, `isWellOrdered_toType`,
  `exists_ordToOrderType_eq_of_isWellOrdered`, `two_mul_omega_ne_omega_mul_two`

## Source correspondence

- `linearOrders_arxiv_Sept25.tex` (`arXiv:2505.01936v4`, §2):
  - `\label{d: linear order}` (L140–149): `IsWellOrdered`, `isWellOrdered_iff_wellFoundedLT`,
    `OrderEmbeds`, `OrderIsoRel`, Mathlib `OrderType`, `OrderType.type`, `≤`.
  - Designated representative convention (L151): `ordToOrderType`, `_injective`, `_zero`, `_one`,
    `_add`, `_mul_comm`, `_le_iff`, `_omega0`, `_natCast`,
    `exists_ordToOrderType_eq_of_isWellOrdered`.
  - `\label{d: linear order addition}` (L172–178): `explicitSumSet`, `explicitSumRel`,
    `explicitSumLinearOrder`, `sumLexOrderIsoExplicitSum`, `OrderType.type_lex_sum`,
    `orderTypeAdd_le_orderTypeAdd`, `le_orderTypeAdd_left`, `le_orderTypeAdd_right`.
  - `\label{d: linear order multiplication}` (L180–188): `orderTypeLexMul`,
    `orderTypeLexMul_type`, `orderTypeLexMul_zero_left`, `orderTypeLexMul_zero_right`,
    `orderTypeLexMul_one_left`, `orderTypeLexMul_one_right`, `orderTypeLexMul_assoc`,
    `add_orderTypeLexMul`, `orderTypeLexMul_le_orderTypeLexMul`, `orderTypeNatMul`,
    `two_mul_omega_ne_omega_mul_two`.
  - Indexed sums (L130, L215): `orderTypeSigmaLex`, `orderTypeSigmaLex_type`,
    `orderTypeSigmaLex_const`, `orderTypeSigmaLex_bool`, `orderTypeSigmaLex_congr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01936

universe u v w v₁ v₂

section OrderRelations

/-- A linear order `L` is well-ordered if every nonempty subset of `L` has a least element. -/
def IsWellOrdered (L : Type*) [LinearOrder L] : Prop :=
  ∀ s : Set L, s.Nonempty → ∃ m, IsLeast s m

/-- Definitional characterization of `IsWellOrdered`. -/
theorem isWellOrdered_def (L : Type*) [LinearOrder L] :
    IsWellOrdered L ↔ ∀ s : Set L, s.Nonempty → ∃ m, IsLeast s m := Iff.rfl

/-- A linear order is well-ordered iff `<` is well-founded (`WellFoundedLT`). -/
theorem isWellOrdered_iff_wellFoundedLT (L : Type*) [LinearOrder L] :
    IsWellOrdered L ↔ WellFoundedLT L := by
  rw [isWellOrdered_def, WellFounded.wellFoundedLT_iff_exists_minimal]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨m, hm, hmin⟩ := h s hs; exact ⟨m, hm, fun _ hy _ ↦ hmin hy⟩
  · obtain ⟨m, hm, hmin⟩ := h s hs
    exact ⟨m, hm, fun y hy ↦ by_contra fun hlt ↦
      (not_le.mp hlt).not_ge (hmin hy (not_le.mp hlt).le)⟩

/-- Convert an `IsWellOrdered L` proof into a `WellFoundedLT L` instance. -/
theorem IsWellOrdered.wellFoundedLT {L : Type*} [LinearOrder L] (h : IsWellOrdered L) :
    WellFoundedLT L := (isWellOrdered_iff_wellFoundedLT L).mp h

/-- Any `LinearOrder` with `WellFoundedLT` satisfies `IsWellOrdered`. -/
theorem isWellOrdered_of_wellFoundedLT (L : Type*) [LinearOrder L] [WellFoundedLT L] :
    IsWellOrdered L := (isWellOrdered_iff_wellFoundedLT L).mpr inferInstance

/-- A linear order `L` embeds into `M` (`L ≼ M`) when there exists `L ↪o M`. -/
def OrderEmbeds (L M : Type*) [LinearOrder L] [LinearOrder M] : Prop := Nonempty (L ↪o M)

/-- Definitional equality for `OrderEmbeds`. -/
theorem orderEmbeds_def (L M : Type*) [LinearOrder L] [LinearOrder M] :
    OrderEmbeds L M = Nonempty (L ↪o M) := by rfl

/-- `OrderEmbeds L M` holds iff `Nonempty (L ↪o M)`. -/
@[simp, grind =]
theorem orderEmbeds_iff {L M : Type*} [LinearOrder L] [LinearOrder M] :
    OrderEmbeds L M ↔ Nonempty (L ↪o M) := Iff.rfl

/-- Reflexivity of `OrderEmbeds`. -/
@[refl]
theorem OrderEmbeds.refl (L : Type*) [LinearOrder L] : OrderEmbeds L L := ⟨OrderEmbedding.id L⟩

/-- Transitivity of `OrderEmbeds`. -/
@[trans]
theorem OrderEmbeds.trans {L M N : Type*} [LinearOrder L] [LinearOrder M] [LinearOrder N]
    (h₁ : OrderEmbeds L M) (h₂ : OrderEmbeds M N) : OrderEmbeds L N :=
  let ⟨f⟩ := h₁; let ⟨g⟩ := h₂; ⟨f.trans g⟩

/-- An injective monotone map between linear orders witnesses `OrderEmbeds`. -/
theorem OrderEmbeds.of_monotone_injective {L M : Type*} [LinearOrder L] [LinearOrder M]
    {f : L → M} (hf : Monotone f) (hinj : Function.Injective f) : OrderEmbeds L M :=
  ⟨OrderEmbedding.ofStrictMono f (hf.strictMono_of_injective hinj)⟩

/-- Two linear orders `L` and `M` are order-isomorphic when `Nonempty (L ≃o M)`. -/
def OrderIsoRel (L M : Type*) [LinearOrder L] [LinearOrder M] : Prop := Nonempty (L ≃o M)

/-- Definitional equality for `OrderIsoRel`. -/
theorem orderIsoRel_def (L M : Type*) [LinearOrder L] [LinearOrder M] :
    OrderIsoRel L M = Nonempty (L ≃o M) := by rfl

/-- `OrderIsoRel L M` holds iff `Nonempty (L ≃o M)`. -/
@[simp, grind =]
theorem orderIsoRel_iff {L M : Type*} [LinearOrder L] [LinearOrder M] :
    OrderIsoRel L M ↔ Nonempty (L ≃o M) := Iff.rfl

/-- Reflexivity of `OrderIsoRel`. -/
@[refl]
theorem OrderIsoRel.refl (L : Type*) [LinearOrder L] : OrderIsoRel L L := ⟨OrderIso.refl L⟩

/-- Symmetry of `OrderIsoRel`. -/
@[symm]
theorem OrderIsoRel.symm {L M : Type*} [LinearOrder L] [LinearOrder M]
    (h : OrderIsoRel L M) : OrderIsoRel M L := let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `OrderIsoRel`. -/
@[trans]
theorem OrderIsoRel.trans {L M N : Type*} [LinearOrder L] [LinearOrder M] [LinearOrder N]
    (h₁ : OrderIsoRel L M) (h₂ : OrderIsoRel M N) : OrderIsoRel L N :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Order-isomorphic linear orders embed into one another. -/
theorem OrderIsoRel.orderEmbeds {L M : Type*} [LinearOrder L] [LinearOrder M]
    (h : OrderIsoRel L M) : OrderEmbeds L M := let ⟨e⟩ := h; ⟨e.toOrderEmbedding⟩

end OrderRelations

section ExplicitSum

/-- The subset `(L × {0}) ∪ (M × {1})` inside `(L ⊕ M) × ℕ` for the explicit sum `L + M`. -/
def explicitSumSet (L : Type u) (M : Type v) : Set ((L ⊕ M) × ℕ) :=
  (Set.range Sum.inl ×ˢ ({0} : Set ℕ)) ∪ (Set.range Sum.inr ×ˢ ({1} : Set ℕ))

/-- Definitional formula for `explicitSumSet`. -/
theorem explicitSumSet_def (L : Type u) (M : Type v) :
    explicitSumSet L M =
      (Set.range Sum.inl ×ˢ ({0} : Set ℕ)) ∪ (Set.range Sum.inr ×ˢ ({1} : Set ℕ)) := by rfl

/-- The literal lexicographic strict relation `R` on `↥(explicitSumSet L M)`:
`(l, 0) < (l', 0)` for `l < l'`, `(m, 1) < (m', 1)` for `m < m'`, and `(l, 0) < (m, 1)`. -/
def explicitSumRel {L : Type u} {M : Type v} [LinearOrder L] [LinearOrder M]
    (x y : ↥(explicitSumSet L M)) : Prop :=
  (∃ l l' : L, x.1 = (Sum.inl l, 0) ∧ y.1 = (Sum.inl l', 0) ∧ l < l') ∨
  (∃ m m' : M, x.1 = (Sum.inr m, 1) ∧ y.1 = (Sum.inr m', 1) ∧ m < m') ∨
  (∃ l : L, ∃ m : M, x.1 = (Sum.inl l, 0) ∧ y.1 = (Sum.inr m, 1))

/-- Definitional characterization of `explicitSumRel`. -/
theorem explicitSumRel_def {L : Type u} {M : Type v} [LinearOrder L] [LinearOrder M]
    (x y : ↥(explicitSumSet L M)) :
    explicitSumRel x y ↔
      (∃ l l' : L, x.1 = (Sum.inl l, 0) ∧ y.1 = (Sum.inl l', 0) ∧ l < l') ∨
      (∃ m m' : M, x.1 = (Sum.inr m, 1) ∧ y.1 = (Sum.inr m', 1) ∧ m < m') ∨
      (∃ l : L, ∃ m : M, x.1 = (Sum.inl l, 0) ∧ y.1 = (Sum.inr m, 1)) := Iff.rfl

private lemma mem_explicitSumSet_cases {L : Type u} {M : Type v} (x : ↥(explicitSumSet L M)) :
    (∃ l : L, x.1 = (Sum.inl l, 0)) ∨ (∃ m : M, x.1 = (Sum.inr m, 1)) := by
  rcases x.2 with ⟨⟨l, hl⟩, hk⟩ | ⟨⟨m, hm⟩, hk⟩
  exacts [Or.inl ⟨l, Prod.ext hl.symm hk⟩, Or.inr ⟨m, Prod.ext hm.symm hk⟩]

private lemma explicitSumSet_fst_inj {L : Type u} {M : Type v}
    {x y : ↥(explicitSumSet L M)} (h : x.1.1 = y.1.1) : x = y := by
  rcases mem_explicitSumSet_cases x with ⟨l₁, hx⟩ | ⟨m₁, hx⟩ <;>
    rcases mem_explicitSumSet_cases y with ⟨l₂, hy⟩ | ⟨m₂, hy⟩ <;>
    have h' := (congrArg Prod.fst hx).symm.trans (h.trans (congrArg Prod.fst hy)) <;>
    cases h' <;> exact Subtype.ext (hx.trans hy.symm)

private lemma explicitSumRel_iff_lt {L : Type u} {M : Type v} [LinearOrder L] [LinearOrder M]
    (x y : ↥(explicitSumSet L M)) :
    explicitSumRel x y ↔ (toLex x.1.1 : L ⊕ₗ M) < toLex y.1.1 := by
  rcases mem_explicitSumSet_cases x with ⟨l₁, hx⟩ | ⟨m₁, hx⟩ <;>
    rcases mem_explicitSumSet_cases y with ⟨l₂, hy⟩ | ⟨m₂, hy⟩ <;>
    simp [explicitSumRel, hx, hy]

/-- The linear order structure on `↥(explicitSumSet L M)` induced by `explicitSumRel`. -/
@[instance_reducible]
noncomputable def explicitSumLinearOrder (L : Type u) (M : Type v) [LinearOrder L] [LinearOrder M] :
    LinearOrder ↥(explicitSumSet L M) where
  le x y := explicitSumRel x y ∨ x = y
  lt := explicitSumRel
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hxy hyz := by
    simp only [explicitSumRel_iff_lt] at hxy hyz ⊢
    rcases hxy with h | rfl <;> rcases hyz with h' | rfl
    exacts [Or.inl (h.trans h'), Or.inl h, Or.inl h', Or.inr rfl]
  lt_iff_le_not_ge x y := by
    simp only [explicitSumRel_iff_lt]
    exact ⟨fun h ↦ ⟨Or.inl h, fun hge ↦ hge.elim (fun hyx ↦ (h.trans hyx).false)
        fun hxy ↦ by subst hxy; exact h.false⟩,
      fun ⟨hle, hnge⟩ ↦ hle.elim id fun hxy ↦ (hnge (Or.inr hxy.symm)).elim⟩
  le_antisymm x y hxy hyx := by
    simp only [explicitSumRel_iff_lt] at hxy hyx
    exact hxy.elim (fun h ↦ hyx.elim (fun h' ↦ (h.asymm h').elim) Eq.symm) id
  le_total x y := by
    simp only [explicitSumRel_iff_lt]
    rcases lt_trichotomy (toLex x.1.1 : L ⊕ₗ M) (toLex y.1.1) with h | heq | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr (explicitSumSet_fst_inj (toLex.injective heq))),
      Or.inr (Or.inl h)]
  toDecidableLE := by classical exact inferInstance
  toDecidableLT := by classical exact inferInstance
  toDecidableEq := by classical exact inferInstance

/-- Strict inequality in `explicitSumLinearOrder L M` coincides with `explicitSumRel`. -/
theorem explicitSumLinearOrder_lt_iff {L : Type u} {M : Type v} [LinearOrder L] [LinearOrder M]
    (x y : ↥(explicitSumSet L M)) :
    (explicitSumLinearOrder L M).lt x y ↔ explicitSumRel x y := Iff.rfl

/-- Non-strict inequality in `explicitSumLinearOrder L M`. -/
theorem explicitSumLinearOrder_le_iff {L : Type u} {M : Type v} [LinearOrder L] [LinearOrder M]
    (x y : ↥(explicitSumSet L M)) :
    (explicitSumLinearOrder L M).le x y ↔ explicitSumRel x y ∨ x = y := Iff.rfl

/-- Explicit `OrderIso` from `L ⊕ₗ M` to `↥(explicitSumSet L M)` with `explicitSumRel`. -/
noncomputable def sumLexOrderIsoExplicitSum (L : Type u) (M : Type v)
    [LinearOrder L] [LinearOrder M] :
    @OrderIso (L ⊕ₗ M) ↥(explicitSumSet L M) inferInstance (explicitSumLinearOrder L M).toLE where
  toFun x := match ofLex x with
    | Sum.inl l => ⟨(Sum.inl l, 0), Or.inl ⟨⟨l, rfl⟩, rfl⟩⟩
    | Sum.inr m => ⟨(Sum.inr m, 1), Or.inr ⟨⟨m, rfl⟩, rfl⟩⟩
  invFun y := toLex y.1.1
  left_inv x := by induction x using Lex.rec with | h x => rcases x with l | m <;> rfl
  right_inv y := by
    rcases mem_explicitSumSet_cases y with ⟨l, hy⟩ | ⟨m, hy⟩ <;> exact Subtype.ext (by simp [hy])
  map_rel_iff' {x y} := by
    induction x using Lex.rec with | h x => induction y using Lex.rec with | h y =>
    change explicitSumRel _ _ ∨ _ = _ ↔ toLex x ≤ toLex y
    rw [explicitSumRel_iff_lt]
    rcases x with l₁ | m₁ <;> rcases y with l₂ | m₂ <;> simp [Subtype.ext_iff, le_iff_lt_or_eq]

/-- Applying `sumLexOrderIsoExplicitSum` to a left summand yields `(Sum.inl l, 0)`. -/
theorem sumLexOrderIsoExplicitSum_val_inl (L : Type u) (M : Type v)
    [LinearOrder L] [LinearOrder M] (l : L) :
    (sumLexOrderIsoExplicitSum L M (toLex (Sum.inl l))).1 = (Sum.inl l, 0) := by rfl

/-- Applying `sumLexOrderIsoExplicitSum` to a right summand yields `(Sum.inr m, 1)`. -/
theorem sumLexOrderIsoExplicitSum_val_inr (L : Type u) (M : Type v)
    [LinearOrder L] [LinearOrder M] (m : M) :
    (sumLexOrderIsoExplicitSum L M (toLex (Sum.inr m))).1 = (Sum.inr m, 1) := by rfl

/-- Applying the inverse of `sumLexOrderIsoExplicitSum` extracts `toLex y.1.1`. -/
theorem sumLexOrderIsoExplicitSum_symm_apply (L : Type u) (M : Type v)
    [LinearOrder L] [LinearOrder M] (y : ↥(explicitSumSet L M)) :
    (@RelIso.symm _ _ _ _ (sumLexOrderIsoExplicitSum L M)) y = toLex y.1.1 := by rfl

end ExplicitSum

section OrderTypeArithmetic

/-- Addition of order types is monotone in both arguments under `≤`. -/
theorem orderTypeAdd_le_orderTypeAdd {x₁ x₂ y₁ y₂ : OrderType.{u}}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : x₁ + y₁ ≤ x₂ + y₂ := by
  induction x₁, x₂ using OrderType.inductionOn₂ with | H L₁ L₂ =>
  induction y₁, y₂ using OrderType.inductionOn₂ with | H M₁ M₂ =>
  rw [OrderType.type_le_type_iff] at hx hy
  obtain ⟨f⟩ := hx
  obtain ⟨g⟩ := hy
  rw [← OrderType.type_lex_sum, ← OrderType.type_lex_sum, OrderType.type_le_type_iff]
  exact ⟨OrderEmbedding.sumLexMap f g⟩

/-- Every left summand embeds into the sum `x + y`. -/
theorem le_orderTypeAdd_left (x y : OrderType.{u}) : x ≤ x + y := by
  induction x, y using OrderType.inductionOn₂ with | H L M =>
  rw [← OrderType.type_lex_sum, OrderType.type_le_type_iff]
  exact ⟨OrderEmbedding.sumLexInl L M⟩

/-- Every right summand embeds into the sum `x + y`. -/
theorem le_orderTypeAdd_right (x y : OrderType.{u}) : y ≤ x + y := by
  induction x, y using OrderType.inductionOn₂ with | H L M =>
  rw [← OrderType.type_lex_sum, OrderType.type_le_type_iff]
  exact ⟨OrderEmbedding.sumLexInr L M⟩

/-- Paper-local lexicographic multiplication on `OrderType.{u}`: `orderTypeLexMul x y = y * x`,
matching `L ×ₗ M` (`x` outer, `y` inner) rather than Mathlib's antilexicographic `*`. -/
def orderTypeLexMul (x y : OrderType.{u}) : OrderType.{u} :=
  y * x

/-- Definitional formula for `orderTypeLexMul`. -/
theorem orderTypeLexMul_def (x y : OrderType.{u}) : orderTypeLexMul x y = y * x := by rfl

/-- `orderTypeLexMul` of order types of `L` and `M` is the order type of `L ×ₗ M`. -/
@[simp, grind =]
theorem orderTypeLexMul_type (L M : Type u) [LinearOrder L] [LinearOrder M] :
    orderTypeLexMul (OrderType.type L) (OrderType.type M) = OrderType.type (L ×ₗ M) := by
  rw [orderTypeLexMul_def, OrderType.type_lex_prod]

/-- Left multiplication by `0` gives `0` under `orderTypeLexMul`. -/
@[simp, grind =]
theorem orderTypeLexMul_zero_left (x : OrderType.{u}) :
    orderTypeLexMul (0 : OrderType.{u}) x = 0 := by
  induction x using OrderType.inductionOn with | H L =>
  rw [show (0 : OrderType.{u}) = OrderType.type PEmpty from rfl, orderTypeLexMul_type]
  exact @OrderType.type_of_isEmpty (PEmpty ×ₗ L) _ ⟨fun p ↦ (ofLex p).1.elim⟩

/-- Right multiplication by `0` gives `0` under `orderTypeLexMul`. -/
@[simp, grind =]
theorem orderTypeLexMul_zero_right (x : OrderType.{u}) : orderTypeLexMul x 0 = 0 := by
  induction x using OrderType.inductionOn with | H L =>
  rw [show (0 : OrderType.{u}) = OrderType.type PEmpty from rfl, orderTypeLexMul_type]
  exact @OrderType.type_of_isEmpty (L ×ₗ PEmpty) _ ⟨fun p ↦ (ofLex p).2.elim⟩

/-- Left identity for `orderTypeLexMul`: `orderTypeLexMul 1 x = x`. -/
@[simp, grind =]
theorem orderTypeLexMul_one_left (x : OrderType.{u}) :
    orderTypeLexMul (1 : OrderType.{u}) x = x := by
  rw [orderTypeLexMul_def, mul_one]

/-- Right identity for `orderTypeLexMul`: `orderTypeLexMul x 1 = x`. -/
@[simp, grind =]
theorem orderTypeLexMul_one_right (x : OrderType.{u}) : orderTypeLexMul x 1 = x := by
  rw [orderTypeLexMul_def, one_mul]

/-- Associativity of `orderTypeLexMul`. -/
theorem orderTypeLexMul_assoc (x y z : OrderType.{u}) :
    orderTypeLexMul (orderTypeLexMul x y) z = orderTypeLexMul x (orderTypeLexMul y z) := by
  simp only [orderTypeLexMul_def, mul_assoc]

/-- Right distributivity of `orderTypeLexMul` over `+`. -/
theorem add_orderTypeLexMul (x y z : OrderType.{u}) :
    orderTypeLexMul (x + y) z = orderTypeLexMul x z + orderTypeLexMul y z := by
  simp only [orderTypeLexMul_def, left_distrib]

private def prodLexEmbedding {L₁ L₂ M₁ M₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    [LinearOrder M₁] [LinearOrder M₂] (f : L₁ ↪o L₂) (g : M₁ ↪o M₂) :
    (L₁ ×ₗ M₁) ↪o (L₂ ×ₗ M₂) where
  toFun p := toLex (f (ofLex p).1, g (ofLex p).2)
  inj' _ _ h := ofLex.injective (Prod.ext (f.injective (congrArg Prod.fst (toLex.injective h)))
    (g.injective (congrArg Prod.snd (toLex.injective h))))
  map_rel_iff' {a b} := by
    induction a using Lex.rec with | h a => induction b using Lex.rec with | h b =>
    change toLex (f a.1, g a.2) ≤ toLex (f b.1, g b.2) ↔ toLex a ≤ toLex b
    simp [Prod.Lex.toLex_le_toLex, f.lt_iff_lt, f.injective.eq_iff, g.le_iff_le]

/-- `orderTypeLexMul` is monotone in both arguments under `≤`. -/
theorem orderTypeLexMul_le_orderTypeLexMul {x₁ x₂ y₁ y₂ : OrderType.{u}}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : orderTypeLexMul x₁ y₁ ≤ orderTypeLexMul x₂ y₂ := by
  induction x₁, x₂ using OrderType.inductionOn₂ with | H L₁ L₂ =>
  induction y₁, y₂ using OrderType.inductionOn₂ with | H M₁ M₂ =>
  rw [OrderType.type_le_type_iff] at hx hy
  obtain ⟨f⟩ := hx
  obtain ⟨g⟩ := hy
  rw [orderTypeLexMul_type, orderTypeLexMul_type, OrderType.type_le_type_iff]
  exact ⟨prodLexEmbedding f g⟩

/-- Natural-number left scalar multiplication on `OrderType.{u}`:
`orderTypeLexMul (OrderType.type (ULift.{u} (Fin n))) x`. -/
def orderTypeNatMul (n : ℕ) (x : OrderType.{u}) : OrderType.{u} :=
  orderTypeLexMul (OrderType.type (ULift.{u} (Fin n))) x

/-- Definitional formula for `orderTypeNatMul`. -/
theorem orderTypeNatMul_def (n : ℕ) (x : OrderType.{u}) :
    orderTypeNatMul n x = orderTypeLexMul (OrderType.type (ULift.{u} (Fin n))) x := by rfl

/-- `orderTypeNatMul 0 x = 0`. -/
@[simp, grind =]
theorem orderTypeNatMul_zero (x : OrderType.{u}) : orderTypeNatMul 0 x = 0 := by
  rw [orderTypeNatMul_def, OrderType.type_of_isEmpty, orderTypeLexMul_zero_left]

/-- `orderTypeNatMul 1 x = x`. -/
@[grind =]
theorem orderTypeNatMul_one (x : OrderType.{u}) : orderTypeNatMul 1 x = x := by
  rw [orderTypeNatMul_def, OrderType.type_of_unique, orderTypeLexMul_one_left]

private def finSuccOrderIsoSumLex (n : ℕ) : Fin (n + 1) ≃o Fin n ⊕ₗ PUnit where
  toFun := Fin.lastCases (toLex (Sum.inr PUnit.unit)) (fun i ↦ toLex (Sum.inl i))
  invFun s := match ofLex s with | Sum.inl i => Fin.castSucc i | Sum.inr _ => Fin.last n
  left_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv s := by induction s using Lex.rec with | h s => rcases s with j | ⟨⟨⟩⟩ <;> simp
  map_rel_iff' {a b} := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
    exacts [by simp, by simp [(Fin.castSucc_lt_last j).not_ge],
      by simp [(Fin.castSucc_lt_last i).le], by simp [Fin.castSucc_le_castSucc_iff]]

/-- `orderTypeNatMul (n + 1) x = orderTypeNatMul n x + x`. -/
@[simp, grind =]
theorem orderTypeNatMul_succ (n : ℕ) (x : OrderType.{u}) :
    orderTypeNatMul (n + 1) x = orderTypeNatMul n x + x := by
  have he : ULift.{u} (Fin (n + 1)) ≃o ULift.{u} (Fin n) ⊕ₗ ULift.{u, 0} PUnit :=
    (ULift.orderIso.trans (finSuccOrderIsoSumLex n)).trans
      (OrderIso.sumLexCongr ULift.orderIso.symm ULift.orderIso.symm)
  rw [orderTypeNatMul_def, OrderType.type_congr he, OrderType.type_lex_sum,
    OrderType.type_of_unique (α := ULift.{u, 0} PUnit), add_orderTypeLexMul,
    orderTypeLexMul_one_left, ← orderTypeNatMul_def]

/-- `orderTypeNatMul n x` agrees with `n • x` from the `AddMonoid` structure. -/
theorem orderTypeNatMul_eq_nsmul (n : ℕ) (x : OrderType.{u}) : orderTypeNatMul n x = n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [orderTypeNatMul_succ, ih, succ_nsmul]

end OrderTypeArithmetic

section SigmaLex

/-- Indexed lexicographic sum of `f : I → OrderType.{u}` over a `u`-small linear order `I`. -/
noncomputable def orderTypeSigmaLex {I : Type v} [LinearOrder I] [Small.{u} I]
    (f : I → OrderType.{u}) : OrderType.{u} :=
  OrderType.type (Σₗ s : Shrink.{u} I, (f ((orderIsoShrink.{u} I).symm s)).ToType)

/-- Definitional formula for `orderTypeSigmaLex`. -/
theorem orderTypeSigmaLex_def {I : Type v} [LinearOrder I] [Small.{u} I]
    (f : I → OrderType.{u}) :
    orderTypeSigmaLex f =
      OrderType.type (Σₗ s : Shrink.{u} I, (f ((orderIsoShrink.{u} I).symm s)).ToType) := by rfl

/-- Congruence of `orderTypeSigmaLex` under `e : I₁ ≃o I₂` and pointwise equal fibers. -/
theorem orderTypeSigmaLex_congr {I₁ : Type v₁} {I₂ : Type v₂} [LinearOrder I₁] [LinearOrder I₂]
    [Small.{u} I₁] [Small.{u} I₂] (e : I₁ ≃o I₂)
    {f₁ : I₁ → OrderType.{u}} {f₂ : I₂ → OrderType.{u}}
    (hf : ∀ i, f₁ i = f₂ (e i)) : orderTypeSigmaLex f₁ = orderTypeSigmaLex f₂ := by
  let e' : Shrink.{u} I₁ ≃o Shrink.{u} I₂ :=
    ((orderIsoShrink.{u} I₁).symm.trans e).trans (orderIsoShrink.{u} I₂)
  have hfib : ∀ s : Shrink.{u} I₁, Nonempty ((f₁ ((orderIsoShrink.{u} I₁).symm s)).ToType ≃o
      (f₂ ((orderIsoShrink.{u} I₂).symm (e' s))).ToType) := fun s ↦ by
    have heq : (orderIsoShrink.{u} I₂).symm (e' s) = e ((orderIsoShrink.{u} I₁).symm s) := by
      simp [e']
    rw [heq, ← OrderType.type_eq_type, OrderType.type_toType, OrderType.type_toType]
    exact hf _
  exact OrderType.type_congr (OrderIso.sigmaLexCongr e' fun s ↦ Classical.choice (hfib s))

/-- Congruence of `orderTypeSigmaLex` under pointwise equality of the fiber family. -/
theorem orderTypeSigmaLex_congr_right {I : Type v} [LinearOrder I] [Small.{u} I]
    {f₁ f₂ : I → OrderType.{u}} (hf : ∀ i, f₁ i = f₂ i) :
    orderTypeSigmaLex f₁ = orderTypeSigmaLex f₂ :=
  orderTypeSigmaLex_congr (OrderIso.refl I) hf

private theorem orderTypeSigmaLex_type_shrink {I : Type v} [LinearOrder I] [Small.{u} I]
    (L : I → Type u) [∀ i, LinearOrder (L i)] :
    orderTypeSigmaLex (fun i ↦ OrderType.type (L i)) =
      OrderType.type (Σₗ s : Shrink.{u} I, L ((orderIsoShrink.{u} I).symm s)) :=
  OrderType.type_congr (OrderIso.sigmaLexCongr (OrderIso.refl _)
    fun _ ↦ Classical.choice (OrderType.type_eq_type.mp (OrderType.type_toType _)))

/-- Indexed lexicographic sum of order types `L i : Type u` over `I : Type u`. -/
theorem orderTypeSigmaLex_type {I : Type u} [LinearOrder I] (L : I → Type u)
    [∀ i, LinearOrder (L i)] :
    orderTypeSigmaLex (fun i ↦ OrderType.type (L i)) = OrderType.type (Σₗ i : I, L i) := by
  rw [orderTypeSigmaLex_type_shrink]
  exact OrderType.type_congr
    (OrderIso.sigmaLexCongr (orderIsoShrink.{u} I).symm fun _ ↦ OrderIso.refl _)

/-- Indexed lexicographic sum of order types `L i : Type u` over `I : Type`. -/
theorem orderTypeSigmaLex_type_zero {I : Type} [LinearOrder I] (L : I → Type u)
    [∀ i, LinearOrder (L i)] :
    orderTypeSigmaLex (fun i ↦ OrderType.type (L i)) = OrderType.type (Σₗ i : I, L i) := by
  rw [orderTypeSigmaLex_type_shrink]
  exact OrderType.type_congr
    (OrderIso.sigmaLexCongr (orderIsoShrink.{u} I).symm fun _ ↦ OrderIso.refl _)

/-- Constant indexed lexicographic sum over `I : Type` equals
`orderTypeLexMul (OrderType.type (ULift.{u} I)) x`. -/
theorem orderTypeSigmaLex_const {I : Type} [LinearOrder I] (x : OrderType.{u}) :
    orderTypeSigmaLex (fun _ : I ↦ x) = orderTypeLexMul (OrderType.type (ULift.{u} I)) x := by
  induction x using OrderType.inductionOn with | H M =>
  rw [orderTypeSigmaLex_type_zero (fun _ : I ↦ M), orderTypeLexMul_type]
  exact OrderType.type_congr
    ((OrderIso.sigmaLexCongr ULift.orderIso.{u}.symm fun _ ↦ OrderIso.refl M).trans
      (OrderIso.sigmaLexProdLex (ULift.{u} I) M))

/-- Constant indexed lexicographic sum over `I : Type u` equals
`orderTypeLexMul (OrderType.type I) x`. -/
theorem orderTypeSigmaLex_const_self {I : Type u} [LinearOrder I] (x : OrderType.{u}) :
    orderTypeSigmaLex (fun _ : I ↦ x) = orderTypeLexMul (OrderType.type I) x := by
  induction x using OrderType.inductionOn with | H M =>
  rw [orderTypeSigmaLex_type (fun _ : I ↦ M), orderTypeLexMul_type]
  exact OrderType.type_congr (OrderIso.sigmaLexProdLex I M)

/-- Indexed lexicographic sum over `Bool` (`false < true`) equals `f false + f true`. -/
theorem orderTypeSigmaLex_bool (f : Bool → OrderType.{u}) :
    orderTypeSigmaLex f = f false + f true := by
  let L : Bool → Type u := fun b ↦ (f b).ToType
  have hf : f = fun b ↦ OrderType.type (L b) :=
    funext fun b ↦ (OrderType.type_toType (f b)).symm
  rw [hf, orderTypeSigmaLex_type_zero L, ← OrderType.type_lex_sum]
  exact OrderType.type_congr (OrderIso.boolSigmaLexSumLex L)

end SigmaLex

section Lift

/-- `OrderType.lift` preserves `0`. -/
theorem orderTypeLift_zero : OrderType.lift.{v, u} (0 : OrderType.{u}) = 0 := by
  rw [show (0 : OrderType.{u}) = OrderType.type PEmpty from rfl, ← OrderType.type_ulift]
  exact OrderType.type_of_isEmpty

/-- `OrderType.lift` preserves `1`. -/
theorem orderTypeLift_one : OrderType.lift.{v, u} (1 : OrderType.{u}) = 1 := by
  rw [show (1 : OrderType.{u}) = OrderType.type PUnit from rfl, ← OrderType.type_ulift]
  exact OrderType.type_of_unique

/-- `OrderType.lift` preserves binary addition. -/
theorem orderTypeLift_add (x y : OrderType.{u}) :
    OrderType.lift.{v, u} (x + y) = OrderType.lift.{v, u} x + OrderType.lift.{v, u} y := by
  induction x, y using OrderType.inductionOn₂ with | H L M =>
  rw [← OrderType.type_lex_sum, ← OrderType.type_ulift, ← OrderType.type_ulift,
    ← OrderType.type_ulift, ← OrderType.type_lex_sum]
  exact OrderType.type_congr ((ULift.orderIso (α := L ⊕ₗ M)).trans
    (OrderIso.sumLexCongr (ULift.orderIso (α := L)).symm (ULift.orderIso (α := M)).symm))

/-- `OrderType.lift` preserves paper-local lexicographic multiplication `orderTypeLexMul`. -/
theorem orderTypeLift_lexMul (x y : OrderType.{u}) :
    OrderType.lift.{v, u} (orderTypeLexMul x y) =
      orderTypeLexMul (OrderType.lift.{v, u} x) (OrderType.lift.{v, u} y) := by
  induction x, y using OrderType.inductionOn₂ with | H L M =>
  rw [orderTypeLexMul_type, ← OrderType.type_ulift, ← OrderType.type_ulift,
    ← OrderType.type_ulift, orderTypeLexMul_type]
  exact OrderType.type_congr ((ULift.orderIso (α := L ×ₗ M)).trans
    (Prod.Lex.prodLexCongr (ULift.orderIso (α := L)).symm (ULift.orderIso (α := M)).symm))

/-- `OrderType.lift` commutes with `orderTypeNatMul`. -/
theorem orderTypeLift_natMul (n : ℕ) (x : OrderType.{u}) :
    OrderType.lift.{v, u} (orderTypeNatMul n x) =
      orderTypeNatMul n (OrderType.lift.{v, u} x) := by
  rw [orderTypeNatMul_def, orderTypeLift_lexMul, ← OrderType.type_ulift, orderTypeNatMul_def]
  exact congrArg (orderTypeLexMul · (OrderType.lift.{v, u} x))
    (OrderType.type_congr ((ULift.orderIso (α := ULift.{u} (Fin n))).trans
      ((ULift.orderIso (α := Fin n)).trans (ULift.orderIso (α := Fin n)).symm)))

/-- Universe lifting preserves `orderTypeSigmaLex` for `u`-small `I` remaining
`(max u v)`-small. -/
theorem orderTypeLift_sigmaLex_of_small {I : Type w} [LinearOrder I] [Small.{u} I]
    [Small.{max u v} I] (f : I → OrderType.{u}) :
    OrderType.lift.{v, u} (orderTypeSigmaLex f) =
      orderTypeSigmaLex (fun i ↦ OrderType.lift.{v, u} (f i)) := by
  let e := (orderIsoShrink.{u} I).symm.trans (orderIsoShrink.{max u v} I)
  have hfib : ∀ s : Shrink.{u} I, Nonempty ((f ((orderIsoShrink.{u} I).symm s)).ToType ≃o
      (OrderType.lift.{v, u} (f ((orderIsoShrink.{max u v} I).symm (e s)))).ToType) :=
    fun s ↦ by
      have heq : (orderIsoShrink.{max u v} I).symm (e s) = (orderIsoShrink.{u} I).symm s := by
        simp [e]
      rw [heq]
      exact ⟨ULift.orderIso.symm.trans (Classical.choice (OrderType.type_eq_type.mp
        (by rw [OrderType.type_ulift, OrderType.type_toType, OrderType.type_toType])))⟩
  rw [orderTypeSigmaLex_def, ← OrderType.type_ulift, orderTypeSigmaLex_def]
  exact OrderType.type_congr (ULift.orderIso.trans
    (OrderIso.sigmaLexCongr e fun s ↦ Classical.choice (hfib s)))

/-- Universe lifting commutes with `orderTypeSigmaLex` over index types `I : Type`. -/
theorem orderTypeLift_sigmaLex {I : Type} [LinearOrder I] (f : I → OrderType.{u}) :
    OrderType.lift.{v, u} (orderTypeSigmaLex f) =
      orderTypeSigmaLex (fun i ↦ OrderType.lift.{v, u} (f i)) :=
  orderTypeLift_sigmaLex_of_small f

/-- `OrderType.lift` preserves and reflects `≤`. -/
theorem orderTypeLift_le_lift_iff {x y : OrderType.{u}} :
    OrderType.lift.{v, u} x ≤ OrderType.lift.{v, u} y ↔ x ≤ y := by
  induction x, y using OrderType.inductionOn₂ with | H L M =>
  exact OrderType.lift_type_le_iff.trans OrderType.type_le_type_iff.symm

/-- `OrderType.lift` is injective. -/
theorem orderTypeLift_injective : Function.Injective OrderType.lift.{v, u} := by
  intro x y h
  induction x, y using OrderType.inductionOn₂ with | H L M =>
  exact OrderType.type_eq_type.mpr (OrderType.lift_type_eq_iff.mp h)

/-- Injectivity of `OrderType.lift` in iff form. -/
theorem orderTypeLift_inj {x y : OrderType.{u}} :
    OrderType.lift.{v, u} x = OrderType.lift.{v, u} y ↔ x = y :=
  orderTypeLift_injective.eq_iff

end Lift

section OrdinalBridge

/-- Canonical map sending an ordinal `α : Ordinal.{u}` to `OrderType.type α.ToType`. -/
noncomputable def ordToOrderType (α : Ordinal.{u}) : OrderType.{u} :=
  OrderType.type α.ToType

/-- Definitional formula for `ordToOrderType`. -/
theorem ordToOrderType_def (α : Ordinal.{u}) :
    ordToOrderType α = OrderType.type α.ToType := by rfl

/-- `ordToOrderType (Ordinal.type (· < ·))` recovers `OrderType.type L`. -/
theorem ordToOrderType_type (L : Type u) [LinearOrder L] [WellFoundedLT L] :
    ordToOrderType (Ordinal.type (α := L) (· < ·)) = OrderType.type L :=
  OrderType.type_congr (OrderIso.ofRelIsoLT (Classical.choice
    (Ordinal.type_eq.mp (Ordinal.type_toType (Ordinal.type (α := L) (· < ·))))))

/-- `ordToOrderType` is injective: distinct ordinals have distinct order types. -/
theorem ordToOrderType_injective : Function.Injective ordToOrderType.{u} := by
  intro α β h
  obtain ⟨e⟩ := OrderType.type_eq_type.mp h
  rw [← Ordinal.type_toType α, ← Ordinal.type_toType β]
  exact e.ordinalType_congr

/-- Injectivity of `ordToOrderType` in iff form. -/
@[simp, grind =]
theorem ordToOrderType_inj {α β : Ordinal.{u}} :
    ordToOrderType α = ordToOrderType β ↔ α = β :=
  ordToOrderType_injective.eq_iff

/-- `ordToOrderType` sends `0` to `0`. -/
@[simp, grind =]
theorem ordToOrderType_zero : ordToOrderType (0 : Ordinal.{u}) = 0 :=
  OrderType.type_of_isEmpty

/-- `ordToOrderType` sends `1` to `1`. -/
@[simp, grind =]
theorem ordToOrderType_one : ordToOrderType (1 : Ordinal.{u}) = 1 :=
  OrderType.type_of_unique

/-- `ordToOrderType` preserves ordinal addition. -/
@[simp, grind =]
theorem ordToOrderType_add (α β : Ordinal.{u}) :
    ordToOrderType (α + β) = ordToOrderType α + ordToOrderType β := by
  symm
  simp only [ordToOrderType_def, ← OrderType.type_lex_sum]
  rw [← ordToOrderType_type (α.ToType ⊕ₗ β.ToType), Ordinal.type_lt_sum_lex,
    Ordinal.type_toType, Ordinal.type_toType]
  rfl

/-- `ordToOrderType` sends `β * α` to `orderTypeLexMul (ordToOrderType α) (ordToOrderType β)`. -/
@[simp, grind =]
theorem ordToOrderType_mul_comm (α β : Ordinal.{u}) :
    ordToOrderType (β * α) = orderTypeLexMul (ordToOrderType α) (ordToOrderType β) := by
  symm
  simp only [ordToOrderType_def, orderTypeLexMul_type]
  rw [← ordToOrderType_type (α.ToType ×ₗ β.ToType), Ordinal.type_lt_prod_lex,
    Ordinal.type_toType, Ordinal.type_toType]
  rfl

/-- Ordinal `α ≤ β` holds iff `ordToOrderType α ≤ ordToOrderType β`. -/
theorem ordToOrderType_le_iff (α β : Ordinal.{u}) :
    α ≤ β ↔ ordToOrderType α ≤ ordToOrderType β := by
  nth_rw 1 [← Ordinal.type_toType α, ← Ordinal.type_toType β]
  rw [Ordinal.type_le_iff', ordToOrderType_def, ordToOrderType_def, OrderType.type_le_type_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨OrderEmbedding.ofStrictMono f fun _ _ h ↦ f.map_rel_iff.mpr h⟩,
    fun ⟨f⟩ ↦ ⟨f.ltEmbedding⟩⟩

/-- `ordToOrderType` commutes with universe lifting. -/
@[simp, grind =]
theorem ordToOrderType_lift (α : Ordinal.{u}) :
    ordToOrderType (Ordinal.lift.{v, u} α) = OrderType.lift.{v, u} (ordToOrderType α) := by
  symm
  simp only [ordToOrderType_def, ← OrderType.type_ulift]
  rw [← ordToOrderType_type (ULift.{v} α.ToType), Ordinal.type_lt_ulift, Ordinal.type_toType]
  rfl

/-- `ordToOrderType` sends `Ordinal.omega0` to `OrderType.omega0`. -/
@[simp, grind =]
theorem ordToOrderType_omega0 :
    ordToOrderType (Ordinal.omega0 : Ordinal.{u}) = OrderType.omega0.{u} := by
  rw [← Ordinal.lift_omega0.{u, 0}, ordToOrderType_lift, ← Ordinal.type_nat_lt,
    ordToOrderType_type]
  rfl

/-- `ordToOrderType` sends `(n : Ordinal.{u})` to `OrderType.type (ULift.{u} (Fin n))`. -/
@[simp, grind =]
theorem ordToOrderType_natCast (n : ℕ) :
    ordToOrderType (n : Ordinal.{u}) = OrderType.type (ULift.{u} (Fin n)) := by
  rw [← Ordinal.lift_natCast.{u, 0} n, ← Ordinal.type_fin n, ← Ordinal.type_lt_ulift,
    ordToOrderType_type]

/-- Every canonical ordinal carrier `α.ToType` is well-ordered. -/
theorem isWellOrdered_toType (α : Ordinal.{u}) : IsWellOrdered α.ToType :=
  isWellOrdered_of_wellFoundedLT α.ToType

/-- Every well-ordered linear order in `Type u` has the order type of an ordinal. -/
theorem exists_ordToOrderType_eq_of_isWellOrdered {L : Type u} [LinearOrder L]
    (h : IsWellOrdered L) : ∃ α : Ordinal.{u}, ordToOrderType α = OrderType.type L :=
  let _ := h.wellFoundedLT; ⟨Ordinal.type (α := L) (· < ·), ordToOrderType_type L⟩

/-- Non-commutativity of lexicographic multiplication: `2 · ω ≠ ω · 2` in `OrderType.{0}`. -/
theorem two_mul_omega_ne_omega_mul_two :
    orderTypeLexMul (OrderType.type (Fin 2)) (OrderType.type ℕ) ≠
      orderTypeLexMul (OrderType.type ℕ) (OrderType.type (Fin 2)) := by
  have h2 : OrderType.type (Fin 2) = ordToOrderType (2 : Ordinal.{0}) := by
    rw [← ordToOrderType_type (Fin 2)]; simp
  have hw : OrderType.type ℕ = ordToOrderType Ordinal.omega0 := by
    rw [← Ordinal.type_nat_lt, ordToOrderType_type]
  rw [h2, hw, ← ordToOrderType_mul_comm, ← ordToOrderType_mul_comm,
    ne_eq, ordToOrderType_inj]
  have hright : (2 : Ordinal.{0}) * Ordinal.omega0 = Ordinal.omega0 := by
    refine le_antisymm ?_ (Ordinal.le_mul_right _ (by simp))
    rw [Ordinal.mul_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
    intro b hb; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hb
    change ((2 : ℕ) : Ordinal) * (n : Ordinal) ≤ Ordinal.omega0
    rw [← Ordinal.natCast_mul]; exact (Ordinal.natCast_lt_omega0 (2 * n)).le
  rw [Ordinal.mul_two, hright]
  exact ne_of_gt (lt_add_of_pos_right Ordinal.omega0 Ordinal.omega0_pos)

end OrdinalBridge

end Papers.arxiv_2505_01936
