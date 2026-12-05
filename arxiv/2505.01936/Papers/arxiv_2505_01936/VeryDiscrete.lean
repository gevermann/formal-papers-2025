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

public import PaperLib.Order.LinearOrder.LocallyFiniteBlock.Classification
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_2505_01936.OrderType

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Scattered and Very Discrete Linear Orders

This module develops scattered linear orders, basis index orders, the transfinite hierarchy
`VD_α` (`α < ω₁`) of countable very discrete linear orders, and the backward direction of
Hausdorff's theorem showing that every countable very discrete linear order is scattered.

## Main declarations

- `IsScattered`, `isScattered_def`, `isScattered_iff`,
  `isScattered_iff_not_nonempty_orderEmbedding`, `IsScattered.of_orderEmbedding`,
  `IsScattered.of_orderIso`, `isScattered_congr`, `not_isScattered_rat`,
  `orderTypeIsScattered`, `orderTypeIsScattered_def`, `orderTypeIsScattered_type_iff`,
  `orderTypeIsScattered_lift_iff`
- `IsBasisIndex`, `isBasisIndex_def`, `isBasisIndex_nat`, `isBasisIndex_natDual`,
  `isBasisIndex_int`, `isBasisIndex_fin`, `isBasisIndex_of_orderIso`,
  `IsBasisIndex.countable`, `IsBasisIndex.finite_Icc`, `infinite_nat_subset_orderIso_nat`,
  `infinite_natDual_subset_orderIso_natDual`, `IsBasisIndex.subset_isBasisIndex`
- `veryDiscreteAtStep`, `veryDiscreteAtStep_def`, `veryDiscreteOrderTypes`,
  `mem_veryDiscreteOrderTypes_iff`, `orderTypeIsVeryDiscreteAt`,
  `orderTypeIsVeryDiscreteAt_def`, `orderTypeIsVeryDiscrete`, `orderTypeIsVeryDiscrete_def`,
  `orderTypeIsVeryDiscreteAt_type_iff`, `orderTypeIsVeryDiscrete_type_iff`,
  `orderTypeIsVeryDiscreteAt_lift_iff`, `orderTypeIsVeryDiscrete_lift_iff`
- `IsVeryDiscreteAt`, `isVeryDiscreteAt_def`, `IsVeryDiscrete`, `isVeryDiscrete_def`,
  `isVeryDiscreteAt_lt_omega_one`, `isVeryDiscreteAt_zero_iff`, `isVeryDiscreteAt_pos_iff`,
  `IsVeryDiscreteAt.mono`, `IsVeryDiscreteAt.of_orderIso`, `IsVeryDiscreteAt.of_orderEmbedding`,
  `IsVeryDiscrete.of_orderIso`, `IsVeryDiscrete.of_orderEmbedding`,
  `IsVeryDiscreteAt.sigmaLex`, `IsVeryDiscreteAt.sigmaLex_iSup`, `IsVeryDiscrete.sigmaLex`,
  `IsVeryDiscreteAt.countable`, `IsVeryDiscrete.countable`
- `isVeryDiscreteAt_zero_of_isEmpty`, `isVeryDiscreteAt_zero_of_unique`,
  `isVeryDiscreteAt_one_of_isBasisIndex`, `isVeryDiscreteAt_one_fin`, `isVeryDiscreteAt_one_nat`,
  `isVeryDiscreteAt_one_natDual`, `isVeryDiscreteAt_one_int`, `isVeryDiscrete_of_isEmpty`,
  `isVeryDiscrete_of_unique`, `isVeryDiscrete_fin`, `isVeryDiscrete_nat`,
  `isVeryDiscrete_natDual`, `isVeryDiscrete_int`
- `IsVeryDiscreteAt.isScattered`, `IsVeryDiscrete.isScattered`, `IsBasisIndex.isScattered`,
  `orderTypeIsVeryDiscreteAt_isScattered`, `orderTypeIsVeryDiscrete_isScattered`,
  `not_isVeryDiscrete_rat`

## Source correspondence

- `linearOrders_arxiv_Sept25.tex` (`arXiv:2505.01936v4`, §3):
  - Scattered linear orders (L208): `IsScattered`, `isScattered_iff`,
    `orderTypeIsScattered`, `orderTypeIsScattered_type_iff`.
  - `\label{d: very discrete}` (L210–219): `IsBasisIndex`, `IsBasisIndex.subset_isBasisIndex`,
    `veryDiscreteAtStep`, `veryDiscreteOrderTypes`, `IsVeryDiscreteAt`, `IsVeryDiscrete`,
    `orderTypeIsVeryDiscreteAt`, `orderTypeIsVeryDiscrete`,
    `isVeryDiscreteAt_zero_iff`, `isVeryDiscreteAt_pos_iff`, `IsVeryDiscreteAt.mono`,
    `IsVeryDiscreteAt.of_orderEmbedding`, `IsVeryDiscreteAt.sigmaLex`,
    `IsVeryDiscrete.sigmaLex`, `IsVeryDiscrete.countable`.
  - Backward direction of `\label{Hausdorff's theorem}` (L221–223):
    `IsVeryDiscreteAt.isScattered`, `IsVeryDiscrete.isScattered`,
    `orderTypeIsVeryDiscrete_isScattered`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01936

universe u v

section Scattered

/-- A linear order `L` is scattered if it admits no order embedding from `ℚ`. -/
def IsScattered (L : Type*) [LinearOrder L] : Prop :=
  IsEmpty (ℚ ↪o L)

/-- Definitional equality for `IsScattered`. -/
theorem isScattered_def (L : Type*) [LinearOrder L] :
    IsScattered L = IsEmpty (ℚ ↪o L) := by rfl

/-- A linear order `L` is scattered iff `IsEmpty (ℚ ↪o L)`. -/
@[simp, grind =]
theorem isScattered_iff {L : Type*} [LinearOrder L] :
    IsScattered L ↔ IsEmpty (ℚ ↪o L) := Iff.rfl

/-- A linear order `L` is scattered iff there is no order embedding `ℚ ↪o L`. -/
theorem isScattered_iff_not_nonempty_orderEmbedding {L : Type*} [LinearOrder L] :
    IsScattered L ↔ ¬ Nonempty (ℚ ↪o L) := not_nonempty_iff.symm

/-- Scatteredness is hereditary under order embeddings. -/
theorem IsScattered.of_orderEmbedding {L M : Type*} [LinearOrder L] [LinearOrder M]
    (h : IsScattered M) (f : L ↪o M) : IsScattered L :=
  ⟨fun g ↦ h.false (g.trans f)⟩

/-- Scatteredness is invariant under order isomorphisms. -/
theorem IsScattered.of_orderIso {L M : Type*} [LinearOrder L] [LinearOrder M]
    (h : IsScattered L) (e : L ≃o M) : IsScattered M :=
  h.of_orderEmbedding e.symm.toOrderEmbedding

/-- Order-isomorphic linear orders are simultaneously scattered or non-scattered. -/
theorem isScattered_congr {L M : Type*} [LinearOrder L] [LinearOrder M] (e : L ≃o M) :
    IsScattered L ↔ IsScattered M :=
  ⟨fun h ↦ h.of_orderIso e, fun h ↦ h.of_orderIso e.symm⟩

/-- `ℚ` is not scattered. -/
theorem not_isScattered_rat : ¬ IsScattered ℚ := fun h ↦ h.false (OrderEmbedding.id ℚ)

/-- An order type `x : OrderType.{u}` is scattered if a representative linear order admits no
order embedding from `ℚ`. -/
def orderTypeIsScattered (x : OrderType.{u}) : Prop :=
  OrderType.liftOn x (fun A _ ↦ IsScattered A)
    fun _ _ _ _ h ↦ propext (isScattered_congr (Classical.choice (OrderType.type_eq_type.mp h)))

/-- Definitional characterization of `orderTypeIsScattered`. -/
theorem orderTypeIsScattered_def (x : OrderType.{u}) :
    orderTypeIsScattered x ↔
      OrderType.liftOn x (fun A _ ↦ IsScattered A)
        fun _ _ _ _ h ↦
          propext (isScattered_congr (Classical.choice (OrderType.type_eq_type.mp h))) :=
  Iff.rfl

/-- The order type of `L` is scattered iff `L` is scattered. -/
@[simp, grind =]
theorem orderTypeIsScattered_type_iff {L : Type u} [LinearOrder L] :
    orderTypeIsScattered (OrderType.type L) ↔ IsScattered L := by
  rw [orderTypeIsScattered_def, OrderType.liftOn_type]

/-- Universe lifting preserves and reflects `orderTypeIsScattered`. -/
@[simp, grind =]
theorem orderTypeIsScattered_lift_iff (x : OrderType.{u}) :
    orderTypeIsScattered (OrderType.lift.{v, u} x) ↔ orderTypeIsScattered x := by
  induction x using OrderType.inductionOn with | H L =>
  rw [← OrderType.type_ulift, orderTypeIsScattered_type_iff, orderTypeIsScattered_type_iff]
  exact isScattered_congr ULift.orderIso

end Scattered

section BasisIndex

/-- A linear order `I` is a basis index order for `VD` if it is order-isomorphic to `ℕ`, `ℕᵒᵈ`,
`ℤ`, or `Fin n` for some `n : ℕ`. -/
def IsBasisIndex (I : Type*) [LinearOrder I] : Prop :=
  Nonempty (I ≃o ℕ) ∨ Nonempty (I ≃o ℕᵒᵈ) ∨ Nonempty (I ≃o ℤ) ∨ ∃ n : ℕ, Nonempty (I ≃o Fin n)

/-- Definitional characterization of `IsBasisIndex`. -/
theorem isBasisIndex_def (I : Type*) [LinearOrder I] :
    IsBasisIndex I ↔
      Nonempty (I ≃o ℕ) ∨ Nonempty (I ≃o ℕᵒᵈ) ∨ Nonempty (I ≃o ℤ) ∨
        ∃ n : ℕ, Nonempty (I ≃o Fin n) := Iff.rfl

/-- `ℕ` is a basis index order. -/
theorem isBasisIndex_nat : IsBasisIndex ℕ := Or.inl ⟨OrderIso.refl ℕ⟩

/-- `ℕᵒᵈ` is a basis index order. -/
theorem isBasisIndex_natDual : IsBasisIndex ℕᵒᵈ := Or.inr (Or.inl ⟨OrderIso.refl ℕᵒᵈ⟩)

/-- `ℤ` is a basis index order. -/
theorem isBasisIndex_int : IsBasisIndex ℤ := Or.inr (Or.inr (Or.inl ⟨OrderIso.refl ℤ⟩))

/-- `Fin n` is a basis index order for every `n : ℕ`. -/
theorem isBasisIndex_fin (n : ℕ) : IsBasisIndex (Fin n) :=
  Or.inr (Or.inr (Or.inr ⟨n, ⟨OrderIso.refl (Fin n)⟩⟩))

/-- `IsBasisIndex` is preserved by order isomorphisms. -/
theorem isBasisIndex_of_orderIso {I J : Type*} [LinearOrder I] [LinearOrder J]
    (h : IsBasisIndex I) (e : I ≃o J) : IsBasisIndex J := by
  rcases h with hN | hD | hZ | ⟨n, hF⟩
  · obtain ⟨e'⟩ := hN; exact Or.inl ⟨e.symm.trans e'⟩
  · obtain ⟨e'⟩ := hD; exact Or.inr (Or.inl ⟨e.symm.trans e'⟩)
  · obtain ⟨e'⟩ := hZ; exact Or.inr (Or.inr (Or.inl ⟨e.symm.trans e'⟩))
  · obtain ⟨e'⟩ := hF; exact Or.inr (Or.inr (Or.inr ⟨n, ⟨e.symm.trans e'⟩⟩))

/-- Every basis index order is countable. -/
theorem IsBasisIndex.countable {I : Type*} [LinearOrder I] (h : IsBasisIndex I) : Countable I := by
  rcases h with hN | hD | hZ | ⟨n, hF⟩
  · obtain ⟨e⟩ := hN; exact Countable.of_equiv ℕ e.symm.toEquiv
  · obtain ⟨e⟩ := hD; exact Countable.of_equiv ℕ (e.toEquiv.trans OrderDual.ofDual).symm
  · obtain ⟨e⟩ := hZ; exact Countable.of_equiv ℤ e.symm.toEquiv
  · obtain ⟨e⟩ := hF; exact Countable.of_equiv (Fin n) e.symm.toEquiv

/-- Every closed interval `Set.Icc a b` in a basis index order is finite. -/
theorem IsBasisIndex.finite_Icc {I : Type*} [LinearOrder I] (h : IsBasisIndex I) (a b : I) :
    (Set.Icc a b).Finite := by
  rcases h with hN | hD | hZ | ⟨n, hF⟩
  · obtain ⟨e⟩ := hN
    exact (Set.finite_Icc (e a) (e b)).preimage e.injective.injOn |>.subset
      fun _ hx ↦ ⟨e.monotone hx.1, e.monotone hx.2⟩
  · obtain ⟨e⟩ := hD
    exact ((Set.finite_Icc (OrderDual.ofDual (e b)) (OrderDual.ofDual (e a))).preimage
      (OrderDual.ofDual.injective.comp e.injective).injOn).subset
      fun _ hx ↦ ⟨e.monotone hx.2, e.monotone hx.1⟩
  · obtain ⟨e⟩ := hZ
    exact (Set.finite_Icc (e a) (e b)).preimage e.injective.injOn |>.subset
      fun _ hx ↦ ⟨e.monotone hx.1, e.monotone hx.2⟩
  · obtain ⟨e⟩ := hF
    have hfin : Finite I := Finite.of_equiv (Fin n) e.symm.toEquiv
    exact Set.toFinite _

private noncomputable def orderIsoSubtypeImage {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (S : Set α) : ↥S ≃o ↥(f '' S) where
  toFun x := ⟨f x.1, x.1, x.2, rfl⟩
  invFun y := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  left_inv x :=
    Subtype.ext (f.injective (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : f x.1 ∈ f '' S)).2)
  right_inv y := Subtype.ext (Classical.choose_spec y.2).2
  map_rel_iff' := fun {_ _} ↦ f.le_iff_le

/-- Every infinite subset of `ℕ` is order-isomorphic to `ℕ`. -/
theorem infinite_nat_subset_orderIso_nat {S : Set ℕ} (hS : S.Infinite) :
    Nonempty (↥S ≃o ℕ) := by
  classical
  let f : ℕ ↪o ℤ :=
    PaperLib.Order.orderIsoNatIciOne.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let D : Set ℤ := f '' S
  have hD : D.Infinite := hS.image f.injective.injOn
  have hmin : ∃ m, IsLeast D m := by
    let n₀ : ℕ := Nat.find hS.nonempty
    refine ⟨f n₀, ⟨n₀, Nat.find_spec hS.nonempty, rfl⟩, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact f.monotone (Nat.find_min' hS.nonempty hn)
  obtain ⟨eD⟩ := (PaperLib.Order.infinite_int_subset_orderIso_iciOne_iff hD).mpr hmin
  exact ⟨((orderIsoSubtypeImage f S).trans eD).trans PaperLib.Order.orderIsoNatIciOne.symm⟩

/-- Every infinite subset of `ℕᵒᵈ` is order-isomorphic to `ℕᵒᵈ`. -/
theorem infinite_natDual_subset_orderIso_natDual {S : Set ℕᵒᵈ} (hS : S.Infinite) :
    Nonempty (↥S ≃o ℕᵒᵈ) := by
  classical
  let f : ℕᵒᵈ ↪o ℤ :=
    PaperLib.Order.orderIsoNatDualIicNegOne.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let D : Set ℤ := f '' S
  have hD : D.Infinite := hS.image f.injective.injOn
  have hmax : ∃ M, IsGreatest D M := by
    have hne : (OrderDual.ofDual '' S).Nonempty :=
      let ⟨x, hx⟩ := hS.nonempty; ⟨OrderDual.ofDual x, x, hx, rfl⟩
    let n₀ : ℕ := Nat.find hne
    have hn₀ : OrderDual.toDual n₀ ∈ S := by
      rcases Nat.find_spec hne with ⟨x, hx, hEq⟩
      dsimp only [n₀]; rwa [← hEq, OrderDual.toDual_ofDual]
    refine ⟨f (OrderDual.toDual n₀), ⟨OrderDual.toDual n₀, hn₀, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine f.monotone ?_
    change OrderDual.ofDual (OrderDual.toDual n₀) ≤ OrderDual.ofDual x
    rw [OrderDual.ofDual_toDual]
    exact Nat.find_min' hne ⟨x, hx, rfl⟩
  obtain ⟨eD⟩ := (PaperLib.Order.infinite_int_subset_orderIso_iicNegOne_iff hD).mpr hmax
  exact ⟨((orderIsoSubtypeImage f S).trans eD).trans
    PaperLib.Order.orderIsoNatDualIicNegOne.symm⟩

/-- Every subset of a basis index order is again a basis index order. -/
theorem IsBasisIndex.subset_isBasisIndex {I : Type*} [LinearOrder I] (h : IsBasisIndex I)
    (S : Set I) : IsBasisIndex ↥S := by
  by_cases hfin : S.Finite
  · obtain ⟨e⟩ := PaperLib.Order.nonempty_orderIso_fin_ncard_of_finite hfin
    exact Or.inr (Or.inr (Or.inr ⟨S.ncard, ⟨e⟩⟩))
  · have hinf : S.Infinite := hfin
    rcases h with hN | hD | hZ | ⟨n, hF⟩
    · obtain ⟨e⟩ := hN
      obtain ⟨e'⟩ := infinite_nat_subset_orderIso_nat (hinf.image e.injective.injOn)
      exact Or.inl ⟨(orderIsoSubtypeImage e.toOrderEmbedding S).trans e'⟩
    · obtain ⟨e⟩ := hD
      obtain ⟨e'⟩ := infinite_natDual_subset_orderIso_natDual (hinf.image e.injective.injOn)
      exact Or.inr (Or.inl ⟨(orderIsoSubtypeImage e.toOrderEmbedding S).trans e'⟩)
    · obtain ⟨e⟩ := hZ
      let emb := orderIsoSubtypeImage e.toOrderEmbedding S
      rcases PaperLib.Order.infinite_int_subset_orderIso_trichotomy
          (hinf.image e.injective.injOn) with hU | hIci | hIic
      · obtain ⟨e'⟩ := hU
        exact Or.inr (Or.inr (Or.inl
          ⟨(emb.trans e').trans PaperLib.Order.orderIsoIntUniv.symm⟩))
      · obtain ⟨e'⟩ := hIci
        exact Or.inl ⟨(emb.trans e').trans PaperLib.Order.orderIsoNatIciOne.symm⟩
      · obtain ⟨e'⟩ := hIic
        exact Or.inr (Or.inl
          ⟨(emb.trans e').trans PaperLib.Order.orderIsoNatDualIicNegOne.symm⟩)
    · obtain ⟨e⟩ := hF
      have hI : Finite I := Finite.of_equiv (Fin n) e.symm.toEquiv
      exact False.elim (hinf (Set.toFinite S))

end BasisIndex

section VeryDiscrete

/-- One-step recursion operator defining the `α`-th level `VD_α` of the hierarchy of countable
very discrete linear order types in `OrderType.{0}`. -/
noncomputable def veryDiscreteAtStep (α : Ordinal.{0})
    (rec : ∀ β < α, Set OrderType.{0}) : Set OrderType.{0} :=
  {x : OrderType.{0} |
    α < Ordinal.omega 1 ∧
      if α = 0 then x = 0 ∨ x = 1
      else ∃ (I : Type) (_ : LinearOrder I) (f : I → OrderType.{0}),
        IsBasisIndex I ∧ (∀ i, ∃ (β : Ordinal.{0}) (hβ : β < α), f i ∈ rec β hβ) ∧
          x = orderTypeSigmaLex f}

/-- Definitional membership characterization for `veryDiscreteAtStep`. -/
theorem veryDiscreteAtStep_def (α : Ordinal.{0}) (rec : ∀ β < α, Set OrderType.{0})
    (x : OrderType.{0}) :
    x ∈ veryDiscreteAtStep α rec ↔
      α < Ordinal.omega 1 ∧
        if α = 0 then x = 0 ∨ x = 1
        else ∃ (I : Type) (_ : LinearOrder I) (f : I → OrderType.{0}),
          IsBasisIndex I ∧ (∀ i, ∃ (β : Ordinal.{0}) (hβ : β < α), f i ∈ rec β hβ) ∧
            x = orderTypeSigmaLex f := by
  rw [veryDiscreteAtStep, Set.mem_ofPred_eq]

/-- The `α`-th level `VD_α` (`α < ω₁`) of countable very discrete order types in
`OrderType.{0}`, defined by transfinite recursion via `wellFounded_lt.fix`. -/
noncomputable def veryDiscreteOrderTypes (α : Ordinal.{0}) : Set OrderType.{0} :=
  wellFounded_lt.fix veryDiscreteAtStep α

/-- Fixed-point characterization of membership in `veryDiscreteOrderTypes α`. -/
theorem mem_veryDiscreteOrderTypes_iff {α : Ordinal.{0}} {x : OrderType.{0}} :
    x ∈ veryDiscreteOrderTypes α ↔
      α < Ordinal.omega 1 ∧
        if α = 0 then x = 0 ∨ x = 1
        else ∃ (I : Type) (_ : LinearOrder I) (f : I → OrderType.{0}),
          IsBasisIndex I ∧ (∀ i, ∃ β < α, f i ∈ veryDiscreteOrderTypes β) ∧
            x = orderTypeSigmaLex f := by
  rw [veryDiscreteOrderTypes, wellFounded_lt.fix_eq, veryDiscreteAtStep, Set.mem_ofPred_eq]
  simp only [exists_prop]
  rfl

/-- An order type `x : OrderType.{u}` is very discrete at countable ordinal level `α < ω₁` if `x`
is the universe lift of an order type in `veryDiscreteOrderTypes α`. -/
def orderTypeIsVeryDiscreteAt (α : Ordinal.{0}) (x : OrderType.{u}) : Prop :=
  ∃ x₀ ∈ veryDiscreteOrderTypes α, OrderType.lift.{u, 0} x₀ = x

/-- Definitional formula for `orderTypeIsVeryDiscreteAt`. -/
theorem orderTypeIsVeryDiscreteAt_def (α : Ordinal.{0}) (x : OrderType.{u}) :
    orderTypeIsVeryDiscreteAt α x ↔
      ∃ x₀ ∈ veryDiscreteOrderTypes α, OrderType.lift.{u, 0} x₀ = x := Iff.rfl

/-- A linear order `L : Type u` is very discrete at countable ordinal level `α < ω₁`
(`L ∈ VD_α`) if its order type satisfies `orderTypeIsVeryDiscreteAt α`. -/
def IsVeryDiscreteAt (α : Ordinal.{0}) (L : Type u) [LinearOrder L] : Prop :=
  orderTypeIsVeryDiscreteAt α (OrderType.type L)

/-- An order type `x : OrderType.{u}` is countable very discrete if it satisfies
`orderTypeIsVeryDiscreteAt α` for some countable ordinal `α < ω₁`. -/
def orderTypeIsVeryDiscrete (x : OrderType.{u}) : Prop :=
  ∃ α < Ordinal.omega 1, orderTypeIsVeryDiscreteAt α x

/-- Definitional formula for `orderTypeIsVeryDiscrete`. -/
theorem orderTypeIsVeryDiscrete_def (x : OrderType.{u}) :
    orderTypeIsVeryDiscrete x ↔
      ∃ α < Ordinal.omega 1, orderTypeIsVeryDiscreteAt α x := Iff.rfl

/-- A linear order `L : Type u` is countable very discrete (`L ∈ VD`) if it belongs to `VD_α` for
some countable ordinal `α < ω₁`. -/
def IsVeryDiscrete (L : Type u) [LinearOrder L] : Prop :=
  ∃ α < Ordinal.omega 1, IsVeryDiscreteAt α L

/-- Definitional formula for `IsVeryDiscreteAt`. -/
theorem isVeryDiscreteAt_def (α : Ordinal.{0}) (L : Type u) [LinearOrder L] :
    IsVeryDiscreteAt α L ↔
      ∃ x₀ ∈ veryDiscreteOrderTypes α, OrderType.lift.{u, 0} x₀ = OrderType.type L := Iff.rfl

/-- Definitional formula for `IsVeryDiscrete`. -/
theorem isVeryDiscrete_def (L : Type u) [LinearOrder L] :
    IsVeryDiscrete L ↔ ∃ α < Ordinal.omega 1, IsVeryDiscreteAt α L := Iff.rfl

/-- The order type of `L` satisfies `orderTypeIsVeryDiscreteAt α` iff `IsVeryDiscreteAt α L`. -/
@[simp, grind =]
theorem orderTypeIsVeryDiscreteAt_type_iff {α : Ordinal.{0}} {L : Type u} [LinearOrder L] :
    orderTypeIsVeryDiscreteAt α (OrderType.type L) ↔ IsVeryDiscreteAt α L := Iff.rfl

/-- The order type of `L` satisfies `orderTypeIsVeryDiscrete` iff `IsVeryDiscrete L`. -/
@[simp, grind =]
theorem orderTypeIsVeryDiscrete_type_iff {L : Type u} [LinearOrder L] :
    orderTypeIsVeryDiscrete (OrderType.type L) ↔ IsVeryDiscrete L := by
  simp only [orderTypeIsVeryDiscrete_def, isVeryDiscrete_def, orderTypeIsVeryDiscreteAt_type_iff]

/-- Universe lifting preserves and reflects `orderTypeIsVeryDiscreteAt`. -/
@[simp, grind =]
theorem orderTypeIsVeryDiscreteAt_lift_iff {α : Ordinal.{0}} (x : OrderType.{u}) :
    orderTypeIsVeryDiscreteAt α (OrderType.lift.{v, u} x) ↔ orderTypeIsVeryDiscreteAt α x := by
  constructor
  · rintro ⟨x₀, hx₀, hlift⟩
    rw [← OrderType.lift_lift.{v, u, 0}] at hlift
    exact ⟨x₀, hx₀, orderTypeLift_injective hlift⟩
  · rintro ⟨x₀, hx₀, rfl⟩
    exact ⟨x₀, hx₀, (OrderType.lift_lift.{v, u, 0} x₀).symm⟩

/-- Universe lifting preserves and reflects `orderTypeIsVeryDiscrete`. -/
@[simp, grind =]
theorem orderTypeIsVeryDiscrete_lift_iff (x : OrderType.{u}) :
    orderTypeIsVeryDiscrete (OrderType.lift.{v, u} x) ↔ orderTypeIsVeryDiscrete x := by
  simp only [orderTypeIsVeryDiscrete_def, orderTypeIsVeryDiscreteAt_lift_iff]

private lemma lift_eq_type_iff {x₀ : OrderType.{0}} {L : Type u} [LinearOrder L] :
    OrderType.lift.{u, 0} x₀ = OrderType.type L ↔ Nonempty (x₀.ToType ≃o L) := by
  conv_lhs => rw [← OrderType.type_toType x₀, ← OrderType.type_ulift]
  rw [OrderType.type_eq_type]
  exact ⟨fun ⟨e⟩ ↦ ⟨ULift.orderIso.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨ULift.orderIso.trans e⟩⟩

/-- Any ordinal level `α` witnessing `IsVeryDiscreteAt α L` is countable (`α < ω₁`). -/
theorem isVeryDiscreteAt_lt_omega_one {α : Ordinal.{0}} {L : Type*} [LinearOrder L]
    (h : IsVeryDiscreteAt α L) : α < Ordinal.omega 1 :=
  let ⟨_, hx₀, _⟩ := (isVeryDiscreteAt_def α L).mp h
  (mem_veryDiscreteOrderTypes_iff.mp hx₀).1

/-- Level `0` of the very discrete hierarchy consists precisely of empty and singleton linear
orders. -/
theorem isVeryDiscreteAt_zero_iff {L : Type u} [LinearOrder L] :
    IsVeryDiscreteAt 0 L ↔ IsEmpty L ∨ Nonempty (Unique L) := by
  rw [isVeryDiscreteAt_def]
  constructor
  · rintro ⟨x₀, hx₀, hlift⟩
    have hx := (mem_veryDiscreteOrderTypes_iff.mp hx₀).2
    simp only [↓reduceIte] at hx
    rcases hx with rfl | rfl
    · rw [show (0 : OrderType.{0}) = OrderType.type (Fin 0) from rfl,
        OrderType.type_of_isEmpty, orderTypeLift_zero] at hlift
      exact Or.inl (OrderType.type_eq_zero.mp hlift.symm)
    · rw [show (1 : OrderType.{0}) = OrderType.type (Fin 1) from rfl,
        OrderType.type_of_unique, orderTypeLift_one] at hlift
      exact Or.inr (OrderType.type_eq_one.mp hlift.symm)
  · rintro (hempty | huniq)
    · refine ⟨0, mem_veryDiscreteOrderTypes_iff.mpr ⟨Ordinal.omega_pos 1, by simp⟩, ?_⟩
      rw [show (0 : OrderType.{0}) = OrderType.type (Fin 0) from rfl,
        OrderType.type_of_isEmpty, orderTypeLift_zero]
      exact (OrderType.type_eq_zero.mpr hempty).symm
    · refine ⟨1, mem_veryDiscreteOrderTypes_iff.mpr ⟨Ordinal.omega_pos 1, by simp⟩, ?_⟩
      rw [show (1 : OrderType.{0}) = OrderType.type (Fin 1) from rfl,
        OrderType.type_of_unique, orderTypeLift_one]
      exact (OrderType.type_eq_one.mpr huniq).symm

/-- Characterization of `IsVeryDiscreteAt α L` for nonzero countable ordinals `0 < α < ω₁`. -/
theorem isVeryDiscreteAt_pos_iff {α : Ordinal.{0}} (hpos : 0 < α) (hα : α < Ordinal.omega 1)
    {L : Type u} [LinearOrder L] :
    IsVeryDiscreteAt α L ↔
      ∃ (I : Type) (_ : LinearOrder I) (M : I → Type u) (_ : ∀ i, LinearOrder (M i)),
        IsBasisIndex I ∧ (∀ i, ∃ β < α, IsVeryDiscreteAt β (M i)) ∧
          Nonempty (L ≃o Σₗ i : I, M i) := by
  have hne : α ≠ 0 := hpos.ne'
  rw [isVeryDiscreteAt_def]
  constructor
  · rintro ⟨x₀, hx₀, hlift⟩
    have hx := (mem_veryDiscreteOrderTypes_iff.mp hx₀).2
    simp only [hne, ↓reduceIte] at hx
    rcases hx with ⟨I, instI, f, hI, hf, rfl⟩
    let M : I → Type u := fun i ↦ ULift.{u, 0} (f i).ToType
    have hfib : ∀ i, OrderType.lift.{u, 0} (f i) = OrderType.type (M i) := fun i ↦
      (congrArg OrderType.lift.{u, 0} (OrderType.type_toType (f i))).symm.trans
        OrderType.type_ulift.symm
    refine ⟨I, instI, M, fun _ ↦ inferInstance, hI, fun i ↦ ?_, ?_⟩
    · obtain ⟨β, hβ, hfi⟩ := hf i
      exact ⟨β, hβ, (isVeryDiscreteAt_def β (M i)).mpr ⟨f i, hfi, hfib i⟩⟩
    · rw [orderTypeLift_sigmaLex, funext hfib, orderTypeSigmaLex_type_zero M,
        OrderType.type_eq_type] at hlift
      obtain ⟨e⟩ := hlift
      exact ⟨e.symm⟩
  · rintro ⟨I, instI, M, _, hI, hM, ⟨e⟩⟩
    simp only [isVeryDiscreteAt_def] at hM
    choose β hβ xᵢ hxᵢ hliftᵢ using hM
    refine ⟨orderTypeSigmaLex xᵢ, mem_veryDiscreteOrderTypes_iff.mpr ⟨hα, ?_⟩, ?_⟩
    · simp only [hne, ↓reduceIte]
      exact ⟨I, instI, xᵢ, hI, fun i ↦ ⟨β i, hβ i, hxᵢ i⟩, rfl⟩
    · rw [orderTypeLift_sigmaLex, funext hliftᵢ, orderTypeSigmaLex_type_zero M]
      exact OrderType.type_congr e.symm

/-- `IsVeryDiscreteAt α` is invariant under (possibly cross-universe) order isomorphisms. -/
theorem IsVeryDiscreteAt.of_orderIso {α : Ordinal.{0}} {L : Type u} {M : Type v}
    [LinearOrder L] [LinearOrder M] (h : IsVeryDiscreteAt α L) (e : L ≃o M) :
    IsVeryDiscreteAt α M := by
  rcases (isVeryDiscreteAt_def α L).mp h with ⟨x₀, hx₀, hlift⟩
  obtain ⟨e₀⟩ := lift_eq_type_iff.mp hlift
  exact (isVeryDiscreteAt_def α M).mpr ⟨x₀, hx₀, lift_eq_type_iff.mpr ⟨e₀.trans e⟩⟩

/-- `IsVeryDiscrete` is invariant under (possibly cross-universe) order isomorphisms. -/
theorem IsVeryDiscrete.of_orderIso {L : Type u} {M : Type v} [LinearOrder L] [LinearOrder M]
    (h : IsVeryDiscrete L) (e : L ≃o M) : IsVeryDiscrete M :=
  let ⟨α, hα, hL⟩ := h; ⟨α, hα, hL.of_orderIso e⟩

/-- The classes `VD_α` are monotone in the countable ordinal index `α < ω₁`. -/
theorem IsVeryDiscreteAt.mono {α β : Ordinal.{0}} {L : Type u} [LinearOrder L]
    (hβα : β ≤ α) (hα : α < Ordinal.omega 1) (hL : IsVeryDiscreteAt β L) :
    IsVeryDiscreteAt α L := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact hL
  · exact (isVeryDiscreteAt_pos_iff ((zero_le (a := β)).trans_lt hlt) hα).mpr
      ⟨Fin 1, inferInstance, fun _ ↦ L, fun _ ↦ inferInstance, isBasisIndex_fin 1,
        fun _ ↦ ⟨β, hlt, hL⟩, ⟨(OrderIso.uniqueSigmaLex (fun _ : Fin 1 ↦ L)).symm⟩⟩

/-- Closure of `IsVeryDiscreteAt α` under indexed lexicographic sums over basis index orders. -/
theorem IsVeryDiscreteAt.sigmaLex {α : Ordinal.{0}} (hpos : 0 < α) (hα : α < Ordinal.omega 1)
    {I : Type*} [LinearOrder I] {M : I → Type u} [∀ i, LinearOrder (M i)]
    (hI : IsBasisIndex I) (hM : ∀ i, ∃ β < α, IsVeryDiscreteAt β (M i)) :
    IsVeryDiscreteAt α (Σₗ i : I, M i) := by
  have hreidx : ∀ {J : Type} [LinearOrder J], (I ≃o J) → IsBasisIndex J →
      IsVeryDiscreteAt α (Σₗ i : I, M i) := fun {J} _ e hJ ↦
    ((isVeryDiscreteAt_pos_iff hpos hα).mpr
      ⟨J, inferInstance, fun j ↦ M (e.symm j), fun _ ↦ inferInstance, hJ,
        fun j ↦ hM (e.symm j), ⟨OrderIso.refl _⟩⟩).of_orderIso
      (OrderIso.sigmaLexCongr e.symm fun _ ↦ OrderIso.refl _)
  rcases hI with hN | hD | hZ | ⟨n, hF⟩
  · obtain ⟨e⟩ := hN; exact hreidx e isBasisIndex_nat
  · obtain ⟨e⟩ := hD; exact hreidx e isBasisIndex_natDual
  · obtain ⟨e⟩ := hZ; exact hreidx e isBasisIndex_int
  · obtain ⟨e⟩ := hF; exact hreidx e (isBasisIndex_fin n)

/-- Indexed lexicographic sums over a basis index order of families in `VD_{β i}` lie in
`VD_{(⨆ i, β i) + 1}`. -/
theorem IsVeryDiscreteAt.sigmaLex_iSup {I : Type*} [LinearOrder I] {M : I → Type u}
    [∀ i, LinearOrder (M i)] (hI : IsBasisIndex I) {β : I → Ordinal.{0}}
    (hM : ∀ i, IsVeryDiscreteAt (β i) (M i)) :
    IsVeryDiscreteAt ((⨆ i, β i) + 1) (Σₗ i : I, M i) := by
  have hβ : ∀ i, β i < Ordinal.omega 1 := fun i ↦ isVeryDiscreteAt_lt_omega_one (hM i)
  have hcount : Countable I := hI.countable
  have hsucc : (⨆ i, β i) + 1 < Ordinal.omega 1 :=
    (Cardinal.isSuccLimit_omega 1).add_one_lt (Ordinal.iSup_lt_omega_one hβ)
  have hpos : 0 < (⨆ i, β i) + 1 :=
    (zero_le (a := ⨆ i, β i)).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hbdd : BddAbove (Set.range β) :=
    ⟨Ordinal.omega 1, by rintro _ ⟨i, rfl⟩; exact (hβ i).le⟩
  refine IsVeryDiscreteAt.sigmaLex hpos hsucc hI fun i ↦ ⟨β i, ?_, hM i⟩
  exact (le_ciSup hbdd i).trans_lt (lt_add_of_pos_right _ zero_lt_one)

/-- Closure of `IsVeryDiscrete` under indexed lexicographic sums over basis index orders. -/
theorem IsVeryDiscrete.sigmaLex {I : Type*} [LinearOrder I] {M : I → Type u}
    [∀ i, LinearOrder (M i)] (hI : IsBasisIndex I) (hM : ∀ i, IsVeryDiscrete (M i)) :
    IsVeryDiscrete (Σₗ i : I, M i) := by
  choose β hβ hMβ using hM
  have hcount : Countable I := hI.countable
  have hsucc : (⨆ i, β i) + 1 < Ordinal.omega 1 :=
    (Cardinal.isSuccLimit_omega 1).add_one_lt (Ordinal.iSup_lt_omega_one hβ)
  exact ⟨(⨆ i, β i) + 1, hsucc, IsVeryDiscreteAt.sigmaLex_iSup hI hMβ⟩

private lemma toLex_cast_snd {I : Type*} {M : I → Type*} {p : Σₗ k, M k} {i : I}
    (h : (ofLex p).1 = i) :
    (toLex ⟨i, cast (congrArg M h) (ofLex p).2⟩ : Σₗ k, M k) = p := by
  induction p using Lex.rec with | h p =>
  obtain ⟨j, m⟩ := p
  dsimp only [ofLex_toLex] at h ⊢
  subst h; rfl

private def fiberOrderEmbedding {X I : Type*} {M : I → Type*} [LinearOrder X] [LinearOrder I]
    [∀ i, LinearOrder (M i)] (g : X ↪o Σₗ i : I, M i) (S : Set X) (iStar : I)
    (hconst : ∀ x ∈ S, (ofLex (g x)).1 = iStar) : ↥S ↪o M iStar where
  toFun x := cast (congrArg M (hconst x.1 x.2)) (ofLex (g x.1)).2
  inj' x y hxy := by
    dsimp only at hxy
    apply Subtype.ext
    apply g.injective
    rw [← toLex_cast_snd (hconst x.1 x.2), ← toLex_cast_snd (hconst y.1 y.2), hxy]
  map_rel_iff' {x y} := by
    rw [← (OrderEmbedding.sigmaLexMk (V := M) iStar).le_iff_le]
    change (toLex ⟨iStar, cast (congrArg M (hconst x.1 x.2)) (ofLex (g x.1)).2⟩ : Σₗ k, M k) ≤
      toLex ⟨iStar, cast (congrArg M (hconst y.1 y.2)) (ofLex (g y.1)).2⟩ ↔ x ≤ y
    rw [toLex_cast_snd (hconst x.1 x.2), toLex_cast_snd (hconst y.1 y.2), g.le_iff_le]
    rfl

private lemma sigmaLex_toLex_le_iff_same {I : Type*} {M : I → Type*} [LinearOrder I]
    [∀ i, LinearOrder (M i)] {i₁ i₂ : I} (hi : i₁ = i₂) {m₁ : M i₁} {m₂ : M i₂} :
    (toLex ⟨i₁, m₁⟩ : Σₗ k, M k) ≤ toLex ⟨i₂, m₂⟩ ↔ cast (congrArg M hi) m₁ ≤ m₂ := by
  subst hi; exact (OrderEmbedding.sigmaLexMk (V := M) i₁).map_rel_iff'

/-- `IsVeryDiscreteAt α` is hereditary under order embeddings. -/
theorem IsVeryDiscreteAt.of_orderEmbedding {α : Ordinal.{0}} {L : Type u} {M : Type v}
    [LinearOrder L] [LinearOrder M] (h : IsVeryDiscreteAt α M) (f : L ↪o M) :
    IsVeryDiscreteAt α L := by
  induction α using WellFoundedLT.induction generalizing L M with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hpos
  · rw [isVeryDiscreteAt_zero_iff] at h ⊢
    rcases h with hempty | huniq
    · exact Or.inl ⟨fun x ↦ hempty.false (f x)⟩
    · rcases isEmpty_or_nonempty L with hempty | _
      · exact Or.inl hempty
      · obtain ⟨u⟩ := huniq
        let _ : Unique M := u
        have hsub : Subsingleton L := f.injective.subsingleton
        exact Or.inr (nonempty_unique L)
  · have hα : α < Ordinal.omega 1 := isVeryDiscreteAt_lt_omega_one h
    obtain ⟨I, _, N, _, hI, hN, ⟨eM⟩⟩ := (isVeryDiscreteAt_pos_iff hpos hα).mp h
    let g : L ↪o Σₗ i : I, N i := f.trans eM.toOrderEmbedding
    let I' : Set I := Set.range (fun x : L ↦ (ofLex (g x)).1)
    let Lfib (i : ↥I') : Type u := ↥{x : L | (ofLex (g x)).1 = i.1}
    have hfib : ∀ i : ↥I', ∃ β < α, IsVeryDiscreteAt β (Lfib i) := fun i ↦
      let ⟨β, hβ, hNi⟩ := hN i.1
      ⟨β, hβ, ih β hβ hNi (fiberOrderEmbedding g {x : L | (ofLex (g x)).1 = i.1} i.1
        fun _ hx ↦ hx)⟩
    let eL : L ≃o Σₗ i : ↥I', Lfib i :=
      { toFun := fun x ↦ toLex ⟨⟨(ofLex (g x)).1, x, rfl⟩, ⟨x, rfl⟩⟩
        invFun := fun p ↦ (ofLex p).2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ by
          induction p using Lex.rec with | h p =>
          obtain ⟨⟨i, hi⟩, ⟨x, hx⟩⟩ := p
          dsimp only [ofLex_toLex] at hx ⊢
          subst hx; rfl
        map_rel_iff' := fun {x y} ↦ by
          change (toLex ⟨⟨(ofLex (g x)).1, x, rfl⟩, ⟨x, rfl⟩⟩ : Σₗ i : ↥I', Lfib i) ≤
            toLex ⟨⟨(ofLex (g y)).1, y, rfl⟩, ⟨y, rfl⟩⟩ ↔ x ≤ y
          rcases lt_trichotomy (ofLex (g x)).1 (ofLex (g y)).1 with hlt | heq | hgt
          · exact iff_of_true (Sigma.Lex.le_def.mpr (Or.inl hlt))
              ((g.lt_iff_lt.mp (Sigma.Lex.lt_def.mpr (Or.inl hlt))).le)
          · have hsub : (⟨(ofLex (g x)).1, x, rfl⟩ : ↥I') = ⟨(ofLex (g y)).1, y, rfl⟩ :=
              Subtype.ext heq
            rw [sigmaLex_toLex_le_iff_same hsub]
            have hcast : ∀ {a b : ↥I'} (hab : a = b) (xa : Lfib a),
                (cast (congrArg Lfib hab) xa).1 = xa.1 := fun {_ _} h _ ↦ by subst h; rfl
            change (cast (congrArg Lfib hsub) ⟨x, rfl⟩).1 ≤ y ↔ x ≤ y
            rw [hcast hsub]
          · refine iff_of_false (fun hle ↦ ?_) (fun hxy ↦
                hgt.not_ge ((OrderHom.sigmaLexFst N).monotone (g.monotone hxy)))
            rw [Sigma.Lex.le_def] at hle
            rcases hle with hlt | ⟨heq, _⟩
            · exact hgt.asymm hlt
            · exact hgt.ne' (congrArg Subtype.val heq) }
    have hsigma : IsVeryDiscreteAt α (Σₗ i : ↥I', Lfib i) :=
      IsVeryDiscreteAt.sigmaLex hpos hα (hI.subset_isBasisIndex I') hfib
    exact hsigma.of_orderIso eL.symm

/-- `IsVeryDiscrete` is hereditary under order embeddings. -/
theorem IsVeryDiscrete.of_orderEmbedding {L : Type u} {M : Type v}
    [LinearOrder L] [LinearOrder M] (h : IsVeryDiscrete M) (f : L ↪o M) :
    IsVeryDiscrete L :=
  let ⟨α, hα, hM⟩ := h; ⟨α, hα, hM.of_orderEmbedding f⟩

/-- Every linear order in `VD_α` is countable. -/
theorem IsVeryDiscreteAt.countable {α : Ordinal.{0}} {L : Type u} [LinearOrder L]
    (h : IsVeryDiscreteAt α L) : Countable L := by
  induction α using WellFoundedLT.induction generalizing L with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hpos
  · rcases isVeryDiscreteAt_zero_iff.mp h with hempty | huniq
    · let _ : IsEmpty L := hempty; exact inferInstance
    · obtain ⟨u⟩ := huniq; let _ : Unique L := u; exact inferInstance
  · have hα : α < Ordinal.omega 1 := isVeryDiscreteAt_lt_omega_one h
    obtain ⟨I, _, M, _, hI, hM, ⟨e⟩⟩ := (isVeryDiscreteAt_pos_iff hpos hα).mp h
    have hcountI : Countable I := hI.countable
    have hcountM : ∀ i, Countable (M i) := fun i ↦ let ⟨β, hβ, hMi⟩ := hM i; ih β hβ hMi
    have hcountSigma : Countable (Σₗ i : I, M i) := Countable.of_equiv (Σ i : I, M i) toLex
    exact Countable.of_equiv (Σₗ i : I, M i) e.symm.toEquiv

/-- Every very discrete linear order (`IsVeryDiscrete`) is countable. -/
theorem IsVeryDiscrete.countable {L : Type u} [LinearOrder L] (h : IsVeryDiscrete L) :
    Countable L := let ⟨_, _, hL⟩ := h; hL.countable

/-- Any empty linear order belongs to `VD_0`. -/
theorem isVeryDiscreteAt_zero_of_isEmpty (L : Type*) [LinearOrder L] [IsEmpty L] :
    IsVeryDiscreteAt 0 L := isVeryDiscreteAt_zero_iff.mpr (Or.inl ‹_›)

/-- Any `Unique` linear order belongs to `VD_0`. -/
theorem isVeryDiscreteAt_zero_of_unique (L : Type*) [LinearOrder L] [Unique L] :
    IsVeryDiscreteAt 0 L := isVeryDiscreteAt_zero_iff.mpr (Or.inr ⟨‹_›⟩)

/-- Every basis index order belongs to `VD_1`. -/
theorem isVeryDiscreteAt_one_of_isBasisIndex {I : Type*} [LinearOrder I]
    (hI : IsBasisIndex I) : IsVeryDiscreteAt 1 I := by
  have h1 : (1 : Ordinal.{0}) < Ordinal.omega 1 :=
    Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  have hsigma : IsVeryDiscreteAt 1 (Σₗ _ : I, Unit) :=
    IsVeryDiscreteAt.sigmaLex zero_lt_one h1 hI
      fun _ ↦ ⟨0, zero_lt_one, isVeryDiscreteAt_zero_of_unique Unit⟩
  exact hsigma.of_orderIso (OrderIso.sigmaLexUnique I (fun _ ↦ Unit))

/-- `Fin n` belongs to `VD_1` for every `n : ℕ`. -/
theorem isVeryDiscreteAt_one_fin (n : ℕ) : IsVeryDiscreteAt 1 (Fin n) :=
  isVeryDiscreteAt_one_of_isBasisIndex (isBasisIndex_fin n)

/-- `ℕ` belongs to `VD_1`. -/
theorem isVeryDiscreteAt_one_nat : IsVeryDiscreteAt 1 ℕ :=
  isVeryDiscreteAt_one_of_isBasisIndex isBasisIndex_nat

/-- `ℕᵒᵈ` belongs to `VD_1`. -/
theorem isVeryDiscreteAt_one_natDual : IsVeryDiscreteAt 1 ℕᵒᵈ :=
  isVeryDiscreteAt_one_of_isBasisIndex isBasisIndex_natDual

/-- `ℤ` belongs to `VD_1`. -/
theorem isVeryDiscreteAt_one_int : IsVeryDiscreteAt 1 ℤ :=
  isVeryDiscreteAt_one_of_isBasisIndex isBasisIndex_int

/-- Any empty linear order is very discrete. -/
theorem isVeryDiscrete_of_isEmpty (L : Type*) [LinearOrder L] [IsEmpty L] : IsVeryDiscrete L :=
  ⟨0, Ordinal.omega_pos 1, isVeryDiscreteAt_zero_of_isEmpty L⟩

/-- Any `Unique` linear order is very discrete. -/
theorem isVeryDiscrete_of_unique (L : Type*) [LinearOrder L] [Unique L] : IsVeryDiscrete L :=
  ⟨0, Ordinal.omega_pos 1, isVeryDiscreteAt_zero_of_unique L⟩

/-- `Fin n` is very discrete for every `n : ℕ`. -/
theorem isVeryDiscrete_fin (n : ℕ) : IsVeryDiscrete (Fin n) :=
  ⟨1, Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one, isVeryDiscreteAt_one_fin n⟩

/-- `ℕ` is very discrete. -/
theorem isVeryDiscrete_nat : IsVeryDiscrete ℕ :=
  ⟨1, Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one, isVeryDiscreteAt_one_nat⟩

/-- `ℕᵒᵈ` is very discrete. -/
theorem isVeryDiscrete_natDual : IsVeryDiscrete ℕᵒᵈ :=
  ⟨1, Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one, isVeryDiscreteAt_one_natDual⟩

/-- `ℤ` is very discrete. -/
theorem isVeryDiscrete_int : IsVeryDiscrete ℤ :=
  ⟨1, Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one, isVeryDiscreteAt_one_int⟩

end VeryDiscrete

section BackwardHausdorff

/-- Backward direction of Hausdorff's theorem at rank `α`: every linear order in `VD_α` is
scattered. -/
theorem IsVeryDiscreteAt.isScattered {α : Ordinal.{0}} {L : Type*} [LinearOrder L]
    (h : IsVeryDiscreteAt α L) : IsScattered L := by
  induction α using WellFoundedLT.induction generalizing L with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hpos
  · refine ⟨fun g ↦ ?_⟩
    rcases isVeryDiscreteAt_zero_iff.mp h with hempty | huniq
    · exact hempty.false (g 0)
    · obtain ⟨u⟩ := huniq
      let _ : Unique L := u
      exact zero_ne_one (g.injective (Subsingleton.elim (g 0) (g 1)))
  · have hα : α < Ordinal.omega 1 := isVeryDiscreteAt_lt_omega_one h
    obtain ⟨I, _, M, _, hI, hM, ⟨e⟩⟩ := (isVeryDiscreteAt_pos_iff hpos hα).mp h
    refine ⟨fun g0 ↦ ?_⟩
    let g : ℚ ↪o Σₗ i : I, M i := g0.trans e.toOrderEmbedding
    let i₀ : I := (ofLex (g 0)).1
    let i₁ : I := (ofLex (g 1)).1
    have hfin : Finite (Set.Icc i₀ i₁) := (hI.finite_Icc i₀ i₁).to_subtype
    have hinf : Infinite (Set.Icc (0 : ℚ) 1) := Set.Icc.infinite zero_lt_one
    let proj : Set.Icc (0 : ℚ) 1 → Set.Icc i₀ i₁ := fun q ↦
      ⟨(ofLex (g q.1)).1,
        (OrderHom.sigmaLexFst M).monotone (g.monotone q.2.1),
        (OrderHom.sigmaLexFst M).monotone (g.monotone q.2.2)⟩
    obtain ⟨q₁, q₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite proj
    have heq' : (ofLex (g q₁.1)).1 = (ofLex (g q₂.1)).1 := congrArg Subtype.val heq
    have hpair : ∃ a b : ℚ, a < b ∧ (ofLex (g a)).1 = (ofLex (g b)).1 := by
      rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq12 | hgt
      · exact ⟨q₁.1, q₂.1, hlt, heq'⟩
      · exact False.elim (hne (Subtype.ext heq12))
      · exact ⟨q₂.1, q₁.1, hgt, heq'.symm⟩
    rcases hpair with ⟨a, b, hab, hconst_ab⟩
    let iStar : I := (ofLex (g a)).1
    have hconst : ∀ q ∈ Set.Ioo a b, (ofLex (g q)).1 = iStar := by
      intro q hq
      refine le_antisymm ?_ ((OrderHom.sigmaLexFst M).monotone (g.monotone hq.1.le))
      dsimp only [iStar]
      rw [hconst_ab]
      exact (OrderHom.sigmaLexFst M).monotone (g.monotone hq.2.le)
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    obtain ⟨d, hcd, hdb⟩ := exists_between hcb
    have hnt : Nontrivial (Set.Ioo a b) :=
      ⟨⟨⟨c, hac, hcb⟩, ⟨d, hac.trans hcd, hdb⟩, fun hEq ↦ hcd.ne (congrArg Subtype.val hEq)⟩⟩
    obtain ⟨fRat⟩ := Order.embedding_from_countable_to_dense (α := ℚ) (β := Set.Ioo a b)
    obtain ⟨β, hβ, hMi⟩ := hM iStar
    exact (ih β hβ hMi).false (fRat.trans (fiberOrderEmbedding g (Set.Ioo a b) iStar hconst))

/-- Backward direction of Hausdorff's theorem: every countable very discrete linear order is
scattered. -/
theorem IsVeryDiscrete.isScattered {L : Type*} [LinearOrder L] (h : IsVeryDiscrete L) :
    IsScattered L := let ⟨_, _, hL⟩ := h; hL.isScattered

/-- Every basis index order is scattered. -/
theorem IsBasisIndex.isScattered {I : Type*} [LinearOrder I] (h : IsBasisIndex I) :
    IsScattered I := (isVeryDiscreteAt_one_of_isBasisIndex h).isScattered

/-- Backward direction of Hausdorff's theorem on `OrderType`: every `VD_α` order type is
scattered. -/
theorem orderTypeIsVeryDiscreteAt_isScattered {α : Ordinal.{0}} {x : OrderType.{u}}
    (h : orderTypeIsVeryDiscreteAt α x) : orderTypeIsScattered x := by
  induction x using OrderType.inductionOn with | H L =>
  rw [orderTypeIsScattered_type_iff]
  exact (orderTypeIsVeryDiscreteAt_type_iff.mp h).isScattered

/-- Backward direction of Hausdorff's theorem on `OrderType`: every countable very discrete
order type is scattered. -/
theorem orderTypeIsVeryDiscrete_isScattered {x : OrderType.{u}}
    (h : orderTypeIsVeryDiscrete x) : orderTypeIsScattered x := by
  induction x using OrderType.inductionOn with | H L =>
  rw [orderTypeIsScattered_type_iff]
  exact (orderTypeIsVeryDiscrete_type_iff.mp h).isScattered

/-- `ℚ` is not countable very discrete. -/
theorem not_isVeryDiscrete_rat : ¬ IsVeryDiscrete ℚ := fun h ↦ not_isScattered_rat h.isScattered

end BackwardHausdorff

end Papers.arxiv_2505_01936
