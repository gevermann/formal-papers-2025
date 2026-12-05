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

public import PaperLib.GroupTheory.Semigroup.Regular
public import Papers.arxiv_2505_01936.Condensation
public import Papers.arxiv_2505_01936.OrderType

import Mathlib.Data.Int.Interval

/-!
# Finite Condensation Multiplication and the Left Regular Band `R`

Defines `orderTypeCondense` and `orderTypeTimesF` (`orderTypeCondense (orderTypeLexMul x y)`),
proves right absorption for `ω = OrderType.omega0`, `ω* = omegaDualType`, `ζ = zetaType`,
establishes the 16-entry multiplication table and associativity on `R = {1, ω, ω*, ζ}`
(`basisSetR`, `BasisR`), proves `Semigroup.IsLeftRegularBand BasisR`, constructs the natural
partial order `leftRegularBandOrder` (`a ≤ b ↔ a * b = b`) on any left regular band,
characterizes the 4-element Hasse diagram of `(R, ≤_{·_F})`, and deduces the ordinal subband
`R^ON = {1, ω}` (`BasisRON`).

## Main declarations

- `orderTypeCondense`, `orderTypeCondense_def`, `orderTypeCondense_type`,
  `orderTypeCondense_zero`, `orderTypeCondense_one`
- `orderTypeTimesF`, `orderTypeTimesF_def`, `orderTypeTimesF_type`, `orderTypeTimesF_zero_left`,
  `orderTypeTimesF_zero_right`, `orderTypeTimesF_one_left`, `orderTypeTimesF_one_right`
- `orderTypeOmega0_eq_type_ulift`, `omegaDualType`, `omegaDualType_def`, `zetaType`,
  `zetaType_def`, `orderTypeCondense_omega0`, `orderTypeCondense_omegaDualType`,
  `orderTypeCondense_zetaType`, `one_ne_orderTypeOmega0`, ..., `omegaDualType_ne_zetaType`
- `IsBasisInfiniteType`, `finiteCondensationSetoid_prodLex_iff`,
  `nonempty_orderIso_finiteCondensationQuot_prodLex`, `orderTypeTimesF_of_isBasisInfiniteType`,
  `orderTypeTimesF_omega_like`, `orderTypeTimesF_omega0`, `orderTypeTimesF_omegaDualType`,
  `orderTypeTimesF_zetaType`
- `basisSetR`, `BasisR`, `orderTypeCondense_eq_one_of_mem_basisSetR`,
  `orderTypeTimesF_mem_basisSetR`, `orderTypeTimesF_mul_table`,
  `orderTypeTimesF_assoc_of_mem_basisSetR`, `oneR`, `omegaR`, `omegaDualR`, `zetaR`,
  `instSemigroupBasisR`, `BasisR.mul_table`, `isLeftRegularBand_basisR`,
  `isRightReductive_basisR`
- `leftRegularBandOrder`, `instPartialOrderBasisR`, `instOrderTopBasisR`,
  `BasisR.le_iff_eq_or_eq_top`, `BasisR.hasse_diagram`
- `basisSetRON`, `basisRONSubsemigroup`, `BasisRON`, `isLeftRegularBand_basisRON`,
  `isRightReductive_basisRON`, `oneRON`, `omegaRON`, `instOrderTopBasisRON`,
  `omegaRON_le_oneRON`, `omegaRON_lt_oneRON`, `omegaRON_covBy_oneRON`

## Source correspondence

- `linearOrders_arxiv_Sept25.tex` (`arXiv:2505.01936v4`, §3):
  - `\label{right absorption mod fin in R}` (L227–235): `IsBasisInfiniteType`,
    `finiteCondensationSetoid_prodLex_iff`, `nonempty_orderIso_finiteCondensationQuot_prodLex`,
    `orderTypeTimesF_of_isBasisInfiniteType`, `orderTypeTimesF_omega_like`.
  - `\label{d: timesf}` (L239–241): `orderTypeCondense`, `orderTypeTimesF`,
    `orderTypeCondense_omega0`, `orderTypeCondense_omegaDualType`, `orderTypeCondense_zetaType`.
  - `\label{timesf is associative on R}` (L247–278): `orderTypeTimesF_assoc_of_mem_basisSetR`,
    `instSemigroupBasisR`.
  - `\label{timesf multiplication table}` (L282–297): `orderTypeTimesF_mul_table`,
    `BasisR.mul_table`.
  - `\label{R is a left regular band}` (L301–308): `isLeftRegularBand_basisR`,
    `isRightReductive_basisR`.
  - Poset `(R, \leq_{\timesf})` (L310–326): `leftRegularBandOrder`, `instPartialOrderBasisR`,
    `instOrderTopBasisR`, `BasisR.le_iff_eq_or_eq_top`, `BasisR.hasse_diagram`.
  - Ordinal subband `\RON = \{1, \omega\}` (L330–336): `basisSetRON`, `basisRONSubsemigroup`,
    `BasisRON`, `isLeftRegularBand_basisRON`, `isRightReductive_basisRON`, `instOrderTopBasisRON`,
    `omegaRON_le_oneRON`, `omegaRON_lt_oneRON`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01936

universe u v

section CondensationAndTimesF

/-- The finite condensation `L / ~_F` lifted to `OrderType`. -/
noncomputable def orderTypeCondense (x : OrderType.{u}) : OrderType.{u} :=
  OrderType.liftOn x (fun A _ ↦ OrderType.type (FiniteCondensationQuot A))
    fun _ _ _ _ h ↦ OrderType.type_congr
      (finiteCondensationQuotCongr (Classical.choice (OrderType.type_eq_type.mp h)))

/-- Definitional formula for `orderTypeCondense`. -/
theorem orderTypeCondense_def (x : OrderType.{u}) :
    orderTypeCondense x =
      OrderType.liftOn x (fun A _ ↦ OrderType.type (FiniteCondensationQuot A))
        fun _ _ _ _ h ↦ OrderType.type_congr
          (finiteCondensationQuotCongr (Classical.choice (OrderType.type_eq_type.mp h))) := by
  rfl

/-- The finite condensation of `OrderType.type L` is `OrderType.type (FiniteCondensationQuot L)`.
-/
@[simp, grind =] theorem orderTypeCondense_type (L : Type u) [LinearOrder L] :
    orderTypeCondense (OrderType.type L) = OrderType.type (FiniteCondensationQuot L) :=
  OrderType.liftOn_type _ _

/-- The finite condensation of `0` is `0`. -/
@[simp, grind =] theorem orderTypeCondense_zero : orderTypeCondense (0 : OrderType.{u}) = 0 := by
  rw [← OrderType.type_of_isEmpty (α := PEmpty.{u + 1}), orderTypeCondense_type]
  exact @OrderType.type_of_isEmpty (FiniteCondensationQuot PEmpty.{u + 1}) _
    ⟨fun q ↦ by induction q using CondensationQuot.ind with | h x => exact x.elim⟩

/-- The finite condensation of `1` is `1`. -/
@[simp, grind =] theorem orderTypeCondense_one : orderTypeCondense (1 : OrderType.{u}) = 1 := by
  nth_rw 1 [← OrderType.type_of_unique (α := ULift.{u, 0} PUnit)]
  rw [orderTypeCondense_type]
  obtain ⟨e⟩ := nonempty_orderIso_punit_finiteCondensationQuot_of_finite.{u, 0}
    (L := ULift.{u, 0} PUnit) ⟨⟨PUnit.unit⟩⟩ inferInstance
  exact OrderType.type_eq_one.mpr ⟨e.toEquiv.unique⟩

/-- Multiplication modulo the finite condensation:
`orderTypeTimesF x y = orderTypeCondense (orderTypeLexMul x y)`. -/
noncomputable def orderTypeTimesF (x y : OrderType.{u}) : OrderType.{u} :=
  orderTypeCondense (orderTypeLexMul x y)

/-- Definitional formula for `orderTypeTimesF`. -/
theorem orderTypeTimesF_def (x y : OrderType.{u}) :
    orderTypeTimesF x y = orderTypeCondense (orderTypeLexMul x y) := by rfl

/-- `orderTypeTimesF (OrderType.type L) (OrderType.type M)` is the order type of
`FiniteCondensationQuot (L ×ₗ M)`. -/
@[simp, grind =] theorem orderTypeTimesF_type (L M : Type u) [LinearOrder L] [LinearOrder M] :
    orderTypeTimesF (OrderType.type L) (OrderType.type M) =
      OrderType.type (FiniteCondensationQuot (L ×ₗ M)) := by
  rw [orderTypeTimesF_def, orderTypeLexMul_type, orderTypeCondense_type]

/-- Left multiplication by `0` modulo the finite condensation yields `0`. -/
@[simp, grind =] theorem orderTypeTimesF_zero_left (x : OrderType.{u}) :
    orderTypeTimesF (0 : OrderType.{u}) x = 0 := by
  rw [orderTypeTimesF_def, orderTypeLexMul_zero_left, orderTypeCondense_zero]

/-- Right multiplication by `0` modulo the finite condensation yields `0`. -/
@[simp, grind =] theorem orderTypeTimesF_zero_right (x : OrderType.{u}) :
    orderTypeTimesF x 0 = 0 := by
  rw [orderTypeTimesF_def, orderTypeLexMul_zero_right, orderTypeCondense_zero]

/-- Left multiplication by `1` modulo the finite condensation equals `orderTypeCondense`. -/
@[simp, grind =] theorem orderTypeTimesF_one_left (x : OrderType.{u}) :
    orderTypeTimesF (1 : OrderType.{u}) x = orderTypeCondense x := by
  rw [orderTypeTimesF_def, orderTypeLexMul_one_left]

/-- Right multiplication by `1` modulo the finite condensation equals `orderTypeCondense`. -/
@[simp, grind =] theorem orderTypeTimesF_one_right (x : OrderType.{u}) :
    orderTypeTimesF x 1 = orderTypeCondense x := by
  rw [orderTypeTimesF_def, orderTypeLexMul_one_right]

end CondensationAndTimesF

section BasisTypes

/-- `OrderType.omega0.{u}` is the order type of `ULift.{u} ℕ`. -/
theorem orderTypeOmega0_eq_type_ulift :
    (OrderType.omega0 : OrderType.{u}) = OrderType.type (ULift.{u} ℕ) :=
  OrderType.type_ulift.symm

/-- The order type `ω*` of `ℕᵒᵈ` in universe `u`. -/
def omegaDualType : OrderType.{u} := OrderType.type (ULift.{u} ℕᵒᵈ)
/-- Definitional formula for `omegaDualType`. -/
theorem omegaDualType_def :
    (omegaDualType : OrderType.{u}) = OrderType.type (ULift.{u} ℕᵒᵈ) := by rfl
/-- The order type `ζ` of `ℤ` in universe `u`. -/
def zetaType : OrderType.{u} := OrderType.type (ULift.{u} ℤ)
/-- Definitional formula for `zetaType`. -/
theorem zetaType_def :
    (zetaType : OrderType.{u}) = OrderType.type (ULift.{u} ℤ) := by rfl

private lemma orderTypeCondense_type_ulift_eq_one {X : Type} [LinearOrder X]
    (h : Nonempty (FiniteCondensationQuot X ≃o PUnit.{1})) :
    orderTypeCondense (OrderType.type (ULift.{u} X)) = 1 := by
  rw [orderTypeCondense_type]; obtain ⟨e⟩ := h
  exact OrderType.type_eq_one.mpr
    ⟨((finiteCondensationQuotCongr (ULift.orderIso (α := X))).trans e).toEquiv.unique⟩

/-- The finite condensation of `ω` is `1`. -/
@[simp, grind =] theorem orderTypeCondense_omega0 :
    orderTypeCondense (OrderType.omega0 : OrderType.{u}) = 1 := by
  rw [orderTypeOmega0_eq_type_ulift]
  exact orderTypeCondense_type_ulift_eq_one nonempty_orderIso_punit_finiteCondensationQuot_nat.{0}

/-- The finite condensation of `ω*` is `1`. -/
@[simp, grind =] theorem orderTypeCondense_omegaDualType :
    orderTypeCondense (omegaDualType : OrderType.{u}) = 1 :=
  orderTypeCondense_type_ulift_eq_one nonempty_orderIso_punit_finiteCondensationQuot_natDual.{0}

/-- The finite condensation of `ζ` is `1`. -/
@[simp, grind =] theorem orderTypeCondense_zetaType :
    orderTypeCondense (zetaType : OrderType.{u}) = 1 :=
  orderTypeCondense_type_ulift_eq_one nonempty_orderIso_punit_finiteCondensationQuot_int.{0}

private lemma one_ne_type_ulift_of_nontrivial {X : Type} [LinearOrder X] [Nontrivial X] :
    (1 : OrderType.{u}) ≠ OrderType.type (ULift.{u} X) := by
  intro h; obtain ⟨uniq⟩ := OrderType.type_eq_one.mp h.symm; let _ := uniq
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab (ULift.up.inj (Subsingleton.elim (⟨a⟩ : ULift.{u} X) ⟨b⟩))

private lemma orderTypeOmega0_ne_type_ulift_of_noMinOrder {X : Type} [LinearOrder X]
    [NoMinOrder X] : (OrderType.omega0 : OrderType.{u}) ≠ OrderType.type (ULift.{u} X) := by
  rw [orderTypeOmega0_eq_type_ulift]
  intro h; obtain ⟨e⟩ := OrderType.type_eq_type.mp h
  let e' : ℕ ≃o X := (ULift.orderIso.symm.trans e).trans ULift.orderIso
  obtain ⟨y, hy⟩ := exists_lt (e' ⊥)
  exact not_lt_of_ge bot_le (e'.symm_apply_lt.mpr hy)

/-- `1` and `ω` are distinct order types. -/
theorem one_ne_orderTypeOmega0 : (1 : OrderType.{u}) ≠ OrderType.omega0 := by
  rw [orderTypeOmega0_eq_type_ulift]
  exact one_ne_type_ulift_of_nontrivial
/-- `1` and `ω*` are distinct order types. -/
theorem one_ne_omegaDualType : (1 : OrderType.{u}) ≠ omegaDualType :=
  one_ne_type_ulift_of_nontrivial
/-- `1` and `ζ` are distinct order types. -/
theorem one_ne_zetaType : (1 : OrderType.{u}) ≠ zetaType :=
  one_ne_type_ulift_of_nontrivial
/-- `ω` and `ω*` are distinct order types. -/
theorem orderTypeOmega0_ne_omegaDualType : (OrderType.omega0 : OrderType.{u}) ≠ omegaDualType :=
  orderTypeOmega0_ne_type_ulift_of_noMinOrder
/-- `ω` and `ζ` are distinct order types. -/
theorem orderTypeOmega0_ne_zetaType : (OrderType.omega0 : OrderType.{u}) ≠ zetaType :=
  orderTypeOmega0_ne_type_ulift_of_noMinOrder
/-- `ω*` and `ζ` are distinct order types. -/
theorem omegaDualType_ne_zetaType : (omegaDualType : OrderType.{u}) ≠ zetaType := by
  intro h; obtain ⟨e⟩ := OrderType.type_eq_type.mp h
  let e' : ℕᵒᵈ ≃o ℤ := (ULift.orderIso.symm.trans e).trans ULift.orderIso
  obtain ⟨y, hy⟩ := exists_gt (e' ⊤)
  exact not_lt_of_ge (le_top (a := e'.symm y)) (e'.lt_symm_apply.mpr hy)

end BasisTypes

section RightAbsorption

/-- A linear order `X` has basis infinite type if it is order-isomorphic to `ℕ`, `ℕᵒᵈ`, or `ℤ`. -/
def IsBasisInfiniteType (X : Type*) [LinearOrder X] : Prop :=
  Nonempty (X ≃o ℕ) ∨ Nonempty (X ≃o ℕᵒᵈ) ∨ Nonempty (X ≃o ℤ)
/-- Definitional formula for `IsBasisInfiniteType`. -/
theorem isBasisInfiniteType_def (X : Type*) [LinearOrder X] :
    IsBasisInfiniteType X =
      (Nonempty (X ≃o ℕ) ∨ Nonempty (X ≃o ℕᵒᵈ) ∨ Nonempty (X ≃o ℤ)) := by rfl
/-- Characterization of `IsBasisInfiniteType`. -/
@[simp, grind =] theorem isBasisInfiniteType_iff {X : Type*} [LinearOrder X] :
    IsBasisInfiniteType X ↔ Nonempty (X ≃o ℕ) ∨ Nonempty (X ≃o ℕᵒᵈ) ∨ Nonempty (X ≃o ℤ) := by
  rfl

/-- `IsBasisInfiniteType` transfers backward along an order isomorphism. -/
theorem IsBasisInfiniteType.of_orderIso {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (e : X ≃o Y) (hY : IsBasisInfiniteType Y) : IsBasisInfiniteType X := by
  rw [isBasisInfiniteType_iff] at hY ⊢
  rcases hY with h | h | h <;> obtain ⟨e'⟩ := h
  exacts [Or.inl ⟨e.trans e'⟩, Or.inr (Or.inl ⟨e.trans e'⟩), Or.inr (Or.inr ⟨e.trans e'⟩)]

/-- Order-isomorphic linear orders satisfy `IsBasisInfiniteType` simultaneously. -/
theorem isBasisInfiniteType_congr {X Y : Type*} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) :
    IsBasisInfiniteType X ↔ IsBasisInfiniteType Y :=
  ⟨fun hX ↦ hX.of_orderIso e.symm, fun hY ↦ hY.of_orderIso e⟩
/-- `ℕ` has basis infinite type. -/
theorem IsBasisInfiniteType.nat : IsBasisInfiniteType ℕ := Or.inl ⟨OrderIso.refl ℕ⟩
/-- `ℕᵒᵈ` has basis infinite type. -/
theorem IsBasisInfiniteType.natDual : IsBasisInfiniteType ℕᵒᵈ := Or.inr (Or.inl ⟨OrderIso.refl ℕᵒᵈ⟩)
/-- `ℤ` has basis infinite type. -/
theorem IsBasisInfiniteType.int : IsBasisInfiniteType ℤ := Or.inr (Or.inr ⟨OrderIso.refl ℤ⟩)
/-- `ULift.{v} X` inherits `IsBasisInfiniteType` from `X`. -/
theorem IsBasisInfiniteType.ulift {X : Type*} [LinearOrder X] (hX : IsBasisInfiniteType X) :
    IsBasisInfiniteType (ULift.{v} X) := hX.of_orderIso ULift.orderIso

/-- Any linear order of basis infinite type is nonempty. -/
theorem IsBasisInfiniteType.nonempty {X : Type*} [LinearOrder X] (hX : IsBasisInfiniteType X) :
    Nonempty X := by
  rw [isBasisInfiniteType_iff] at hX; rcases hX with h | h | h <;> obtain ⟨e⟩ := h
  exacts [⟨e.symm 0⟩, ⟨e.symm (OrderDual.toDual 0)⟩, ⟨e.symm 0⟩]

/-- Any linear order of basis infinite type is infinite. -/
theorem IsBasisInfiniteType.infinite {X : Type*} [LinearOrder X] (hX : IsBasisInfiniteType X) :
    Infinite X := by
  rw [isBasisInfiniteType_iff] at hX; rcases hX with h | h | h <;> obtain ⟨e⟩ := h
  exacts [Infinite.of_injective e.symm e.symm.injective,
    Infinite.of_injective e.symm e.symm.injective,
    Infinite.of_injective e.symm e.symm.injective]

private lemma finite_uIcc_of_orderIso_locallyFinite {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    [LocallyFiniteOrder Y] (e : X ≃o Y) (x y : X) : (Set.uIcc x y).Finite := by
  have hsub : Set.uIcc x y ⊆ e ⁻¹' Set.Icc (min (e x) (e y)) (max (e x) (e y)) := fun z hz ↦ by
    rcases Set.mem_uIcc.mp hz with ⟨hxz, hzy⟩ | ⟨hyz, hzx⟩
    · exact ⟨le_trans (min_le_left _ _) (e.monotone hxz),
        le_trans (e.monotone hzy) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (e.monotone hyz),
        le_trans (e.monotone hzx) (le_max_left _ _)⟩
  exact ((Set.finite_Icc _ _).preimage e.injective.injOn).subset hsub

/-- Every closed interval `Set.uIcc x y` in a linear order of basis infinite type is finite. -/
theorem IsBasisInfiniteType.finite_uIcc {X : Type*} [LinearOrder X] (hX : IsBasisInfiniteType X)
    (x y : X) : (Set.uIcc x y).Finite := by
  rw [isBasisInfiniteType_iff] at hX; rcases hX with h | h | h <;> obtain ⟨e⟩ := h
  exacts [finite_uIcc_of_orderIso_locallyFinite e x y,
    finite_uIcc_of_orderIso_locallyFinite e x y, finite_uIcc_of_orderIso_locallyFinite e x y]

private lemma not_finiteCondensationSetoid_prodLex_of_lt {M : Type u} {X : Type v}
    [LinearOrder M] [LinearOrder X] (hX : IsBasisInfiniteType X)
    {m₁ m₂ : M} (hm : m₁ < m₂) (x₁ x₂ : X) :
    ¬ (finiteCondensationSetoid (M ×ₗ X)).r (toLex (m₁, x₁)) (toLex (m₂, x₂)) := by
  rw [finiteCondensationSetoid_iff, Set.uIcc_of_le (Prod.Lex.toLex_le_toLex.mpr (Or.inl hm))]
  intro hfin
  let fIci : ↥(Set.Ici x₁) → ↥(Set.Icc (toLex (m₁, x₁)) (toLex (m₂, x₂))) := fun y ↦
    ⟨toLex (m₁, y.1), Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, y.2⟩),
      Prod.Lex.toLex_le_toLex.mpr (Or.inl hm)⟩
  let fIic : ↥(Set.Iic x₂) → ↥(Set.Icc (toLex (m₁, x₁)) (toLex (m₂, x₂))) := fun y ↦
    ⟨toLex (m₂, y.1), Prod.Lex.toLex_le_toLex.mpr (Or.inl hm),
      Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, y.2⟩)⟩
  have hfinSub : Finite ↥(Set.Icc (toLex (m₁, x₁)) (toLex (m₂, x₂))) := hfin
  have hIci : (Set.Ici x₁).Finite := Set.finite_coe_iff.mp <| Finite.of_injective fIci fun _ _ h ↦
    Subtype.ext (congrArg Prod.snd (toLex.injective (congrArg Subtype.val h)))
  have hIic : (Set.Iic x₂).Finite := Set.finite_coe_iff.mp <| Finite.of_injective fIic fun _ _ h ↦
    Subtype.ext (congrArg Prod.snd (toLex.injective (congrArg Subtype.val h)))
  have huniv : (Set.univ : Set X) ⊆ Set.Iic x₂ ∪ Set.uIcc x₁ x₂ ∪ Set.Ici x₁ := fun x _ ↦ by
    rcases le_total x x₂ with hx₂ | hx₂
    · exact Or.inl (Or.inl hx₂)
    · rcases le_total x x₁ with hx₁ | hx₁
      · exact Or.inl (Or.inr (Set.mem_uIcc.mpr (Or.inr ⟨hx₂, hx₁⟩)))
      · exact Or.inr hx₁
  exact @not_finite X hX.infinite
    (Set.finite_univ_iff.mp (((hIic.union (hX.finite_uIcc x₁ x₂)).union hIci).subset huniv))

private lemma subset_image_Icc_prodLex {M : Type u} {X : Type v} [LinearOrder M] [LinearOrder X]
    (m : M) (a b : X) :
    Set.Icc (toLex (m, a) : M ×ₗ X) (toLex (m, b)) ⊆ (fun x ↦ toLex (m, x)) '' Set.Icc a b := by
  intro z ⟨hlo, hhi⟩; induction z using Lex.rec with | h z =>
  have hfst : z.1 = m := le_antisymm
    ((Prod.Lex.toLex_le_toLex.mp hhi).elim (fun h ↦ h.le) (fun h ↦ h.1.le))
    ((Prod.Lex.toLex_le_toLex.mp hlo).elim (fun h ↦ h.le) (fun h ↦ h.1.le))
  exact ⟨z.2,
    ⟨(Prod.Lex.toLex_le_toLex.mp hlo).elim (fun h ↦ False.elim (h.ne' hfst)) (fun h ↦ h.2),
     (Prod.Lex.toLex_le_toLex.mp hhi).elim (fun h ↦ False.elim (h.ne hfst)) (fun h ↦ h.2)⟩,
    congrArg toLex (Prod.ext hfst.symm rfl)⟩

/-- In `M ×ₗ X` with `X` of basis infinite type, two elements are equivalent under
`finiteCondensationSetoid` iff they share the same first coordinate in `M`. -/
theorem finiteCondensationSetoid_prodLex_iff (M : Type u) (X : Type v)
    [LinearOrder M] [LinearOrder X] (hX : IsBasisInfiniteType X) {p q : M ×ₗ X} :
    (finiteCondensationSetoid (M ×ₗ X)).r p q ↔ (ofLex p).1 = (ofLex q).1 := by
  induction p using Lex.rec with | h p => induction q using Lex.rec with | h q =>
  rcases p with ⟨m₁, x₁⟩; rcases q with ⟨m₂, x₂⟩; simp only [ofLex_toLex]
  refine ⟨fun hrel ↦ by_contra fun hne ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_finiteCondensationSetoid_prodLex_of_lt hX hlt x₁ x₂ hrel
    · exact not_finiteCondensationSetoid_prodLex_of_lt hX hgt x₂ x₁
        ((finiteCondensationSetoid (M ×ₗ X)).symm hrel)
  · rintro rfl; rw [finiteCondensationSetoid_iff]
    rcases le_total x₁ x₂ with h | h
    · have hlex : (toLex (m₁, x₁) : M ×ₗ X) ≤ toLex (m₁, x₂) :=
        Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, h⟩)
      rw [Set.uIcc_of_le hlex]
      exact ((hX.finite_uIcc x₁ x₂).image _).subset
        ((subset_image_Icc_prodLex m₁ x₁ x₂).trans (Set.image_mono (Set.uIcc_of_le h).symm.subset))
    · have hlex : (toLex (m₁, x₂) : M ×ₗ X) ≤ toLex (m₁, x₁) :=
        Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, h⟩)
      rw [Set.uIcc_of_ge hlex]
      exact ((hX.finite_uIcc x₁ x₂).image _).subset
        ((subset_image_Icc_prodLex m₁ x₂ x₁).trans (Set.image_mono (Set.uIcc_of_ge h).symm.subset))

/-- Right absorption modulo the finite condensation: for any linear order `M` and any `X` of basis
infinite type (`ω`, `ω*`, or `ℤ`), `(M ×ₗ X) / ~_F ≃o M`. -/
theorem nonempty_orderIso_finiteCondensationQuot_prodLex (M : Type u) (X : Type v)
    [LinearOrder M] [LinearOrder X] (hX : IsBasisInfiniteType X) :
    Nonempty (FiniteCondensationQuot (M ×ₗ X) ≃o M) := by
  obtain ⟨x₀⟩ := hX.nonempty
  have hrel : ∀ p q : M ×ₗ X,
      (finiteCondensationSetoid (M ×ₗ X)).r p q ↔ (ofLex p).1 = (ofLex q).1 :=
    fun _ _ ↦ finiteCondensationSetoid_prodLex_iff M X hX
  let e : FiniteCondensationQuot (M ×ₗ X) ≃ M :=
    { toFun := CondensationQuot.lift (fun p ↦ (ofLex p).1) fun _ _ hpq ↦ (hrel _ _).mp hpq
      invFun := fun m ↦ finiteCondensationMap (M ×ₗ X) (toLex (m, x₀))
      left_inv := fun q ↦ by
        induction q using CondensationQuot.ind with | h p =>
        dsimp only
        rw [CondensationQuot.lift_mk, finiteCondensationMap_apply]
        exact CondensationQuot.sound ((hrel _ _).mpr (by simp))
      right_inv := fun _ ↦ by
        dsimp only
        rw [finiteCondensationMap_apply, CondensationQuot.lift_mk, ofLex_toLex] }
  refine ⟨⟨e, fun {p q} ↦ ?_⟩⟩
  induction p using CondensationQuot.ind with | h p =>
  induction q using CondensationQuot.ind with | h q =>
  induction p using Lex.rec with | h p => induction q using Lex.rec with | h q =>
  simp only [e, Equiv.coe_fn_mk, CondensationQuot.lift_mk, ofLex_toLex]
  rw [← finiteCondensationMap_apply, ← finiteCondensationMap_apply]
  refine ⟨fun hpq ↦ ?_, fun hpq ↦ ?_⟩
  · rcases eq_or_lt_of_le hpq with heq | hlt
    · rw [finiteCondensationMap_apply, finiteCondensationMap_apply]
      exact le_of_eq (CondensationQuot.sound ((hrel _ _).mpr heq))
    · exact (finiteCondensationMap (M ×ₗ X)).monotone
        (Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt))
  · rw [finiteCondensationMap_def] at hpq
    rcases condensationMap_le_iff.mp hpq with h | hlt
    · exact ((hrel _ _).mp h).le
    · have hlt' := hlt _ ((finiteCondensationSetoid _).refl _) _
        ((finiteCondensationSetoid _).refl _)
      exact (Prod.Lex.toLex_lt_toLex.mp hlt').elim (fun h ↦ h.le) (fun h ↦ h.1.le)

/-- Right absorption in `OrderType` for any order `X` of basis infinite type. -/
theorem orderTypeTimesF_of_isBasisInfiniteType (x : OrderType.{u}) {X : Type u} [LinearOrder X]
    (hX : IsBasisInfiniteType X) : orderTypeTimesF x (OrderType.type X) = x := by
  induction x using OrderType.inductionOn with | H M =>
  rw [orderTypeTimesF_type]
  exact OrderType.type_eq_type.mpr (nonempty_orderIso_finiteCondensationQuot_prodLex M X hX)

/-- Right absorption in `OrderType`: `x ·_F y = x` whenever `y ∈ {ω, ω*, ζ}`. -/
theorem orderTypeTimesF_omega_like (x y : OrderType.{u})
    (hy : y = OrderType.omega0 ∨ y = omegaDualType ∨ y = zetaType) :
    orderTypeTimesF x y = x := by
  rcases hy with rfl | rfl | rfl
  · rw [orderTypeOmega0_eq_type_ulift]
    exact orderTypeTimesF_of_isBasisInfiniteType x IsBasisInfiniteType.nat.ulift
  · exact orderTypeTimesF_of_isBasisInfiniteType x IsBasisInfiniteType.natDual.ulift
  · exact orderTypeTimesF_of_isBasisInfiniteType x IsBasisInfiniteType.int.ulift

/-- Right absorption by `ω` modulo the finite condensation. -/
@[simp, grind =] theorem orderTypeTimesF_omega0 (x : OrderType.{u}) :
    orderTypeTimesF x OrderType.omega0 = x :=
  orderTypeTimesF_omega_like x OrderType.omega0 (Or.inl rfl)
/-- Right absorption by `ω*` modulo the finite condensation. -/
@[simp, grind =] theorem orderTypeTimesF_omegaDualType (x : OrderType.{u}) :
    orderTypeTimesF x omegaDualType = x :=
  orderTypeTimesF_omega_like x omegaDualType (Or.inr (Or.inl rfl))
/-- Right absorption by `ζ` modulo the finite condensation. -/
@[simp, grind =] theorem orderTypeTimesF_zetaType (x : OrderType.{u}) :
    orderTypeTimesF x zetaType = x :=
  orderTypeTimesF_omega_like x zetaType (Or.inr (Or.inr rfl))

end RightAbsorption

section BasisRSetAndSemigroup

/-- The 4-element basis set `R = {1, ω, ω*, ζ}` inside `OrderType.{u}`. -/
def basisSetR : Set OrderType.{u} := {1, OrderType.omega0, omegaDualType, zetaType}
/-- Definitional formula for `basisSetR`. -/
theorem basisSetR_def :
    (basisSetR : Set OrderType.{u}) = {1, OrderType.omega0, omegaDualType, zetaType} := by rfl
/-- Membership characterization for `basisSetR`. -/
@[simp, grind =] theorem mem_basisSetR_iff {x : OrderType.{u}} :
    x ∈ basisSetR ↔
      x = 1 ∨ x = OrderType.omega0 ∨ x = omegaDualType ∨ x = zetaType := by
  simp only [basisSetR_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Every element of `R = {1, ω, ω*, ζ}` condenses to `1`. -/
theorem orderTypeCondense_eq_one_of_mem_basisSetR {x : OrderType.{u}} (hx : x ∈ basisSetR) :
    orderTypeCondense x = 1 := by
  rcases mem_basisSetR_iff.mp hx with rfl | rfl | rfl | rfl <;> simp

/-- `R = {1, ω, ω*, ζ}` is closed under multiplication modulo the finite condensation. -/
theorem orderTypeTimesF_mem_basisSetR {x y : OrderType.{u}}
    (hx : x ∈ basisSetR) (hy : y ∈ basisSetR) : orderTypeTimesF x y ∈ basisSetR := by
  rcases mem_basisSetR_iff.mp hy with rfl | rfl | rfl | rfl
  · rw [orderTypeTimesF_one_right, orderTypeCondense_eq_one_of_mem_basisSetR hx]; simp
  · simpa using hx
  · simpa using hx
  · simpa using hx

/-- All 16 entries of the multiplication table for `R = {1, ω, ω*, ζ}` in `OrderType`. -/
theorem orderTypeTimesF_mul_table :
    (orderTypeTimesF (1 : OrderType.{u}) 1 = 1 ∧
      orderTypeTimesF (1 : OrderType.{u}) OrderType.omega0 = 1 ∧
      orderTypeTimesF (1 : OrderType.{u}) omegaDualType = 1 ∧
      orderTypeTimesF (1 : OrderType.{u}) zetaType = 1) ∧
    (orderTypeTimesF (OrderType.omega0 : OrderType.{u}) 1 = 1 ∧
      orderTypeTimesF (OrderType.omega0 : OrderType.{u}) OrderType.omega0 = OrderType.omega0 ∧
      orderTypeTimesF (OrderType.omega0 : OrderType.{u}) omegaDualType = OrderType.omega0 ∧
      orderTypeTimesF (OrderType.omega0 : OrderType.{u}) zetaType = OrderType.omega0) ∧
    (orderTypeTimesF (omegaDualType : OrderType.{u}) 1 = 1 ∧
      orderTypeTimesF (omegaDualType : OrderType.{u}) OrderType.omega0 = omegaDualType ∧
      orderTypeTimesF (omegaDualType : OrderType.{u}) omegaDualType = omegaDualType ∧
      orderTypeTimesF (omegaDualType : OrderType.{u}) zetaType = omegaDualType) ∧
    (orderTypeTimesF (zetaType : OrderType.{u}) 1 = 1 ∧
      orderTypeTimesF (zetaType : OrderType.{u}) OrderType.omega0 = zetaType ∧
      orderTypeTimesF (zetaType : OrderType.{u}) omegaDualType = zetaType ∧
      orderTypeTimesF (zetaType : OrderType.{u}) zetaType = zetaType) := by simp

/-- Associativity of `·_F` on `R = {1, ω, ω*, ζ}`. -/
theorem orderTypeTimesF_assoc_of_mem_basisSetR {x y z : OrderType.{u}}
    (hx : x ∈ basisSetR) (hy : y ∈ basisSetR) (hz : z ∈ basisSetR) :
    orderTypeTimesF (orderTypeTimesF x y) z =
      orderTypeTimesF x (orderTypeTimesF y z) := by
  rcases mem_basisSetR_iff.mp hz with rfl | rfl | rfl | rfl
  · rw [orderTypeTimesF_one_right, orderTypeTimesF_one_right,
      orderTypeCondense_eq_one_of_mem_basisSetR (orderTypeTimesF_mem_basisSetR hx hy),
      orderTypeCondense_eq_one_of_mem_basisSetR hy, orderTypeTimesF_one_right,
      orderTypeCondense_eq_one_of_mem_basisSetR hx]
  · simp
  · simp
  · simp

/-- The bundled basis type `R = {1, ω, ω*, ζ}` over `OrderType.{u}`. -/
@[ext]
structure BasisR : Type (u + 1) where
  /-- The underlying `OrderType` element in `basisSetR`. -/
  val : OrderType.{u}
  /-- Membership of `val` in `basisSetR`. -/
  mem : val ∈ basisSetR

/-- Semigroup structure on `BasisR` given by multiplication modulo the finite condensation. -/
noncomputable instance instSemigroupBasisR : Semigroup BasisR.{u} where
  mul x y := ⟨orderTypeTimesF x.1 y.1, orderTypeTimesF_mem_basisSetR x.2 y.2⟩
  mul_assoc x y z := BasisR.ext (orderTypeTimesF_assoc_of_mem_basisSetR x.2 y.2 z.2)

/-- Definitional formula for multiplication in `BasisR`. -/
theorem BasisR.mul_def (x y : BasisR.{u}) :
    x * y = ⟨orderTypeTimesF x.1 y.1, orderTypeTimesF_mem_basisSetR x.2 y.2⟩ := by rfl
/-- Underlying `OrderType` value of a product in `BasisR`. -/
@[simp, grind =] theorem BasisR.val_mul (x y : BasisR.{u}) :
    (x * y).1 = orderTypeTimesF x.1 y.1 := by rfl

/-- The element `1` in `BasisR`. -/
def oneR : BasisR.{u} := ⟨1, mem_basisSetR_iff.mpr (Or.inl rfl)⟩
/-- The element `ω` in `BasisR`. -/
def omegaR : BasisR.{u} := ⟨OrderType.omega0, mem_basisSetR_iff.mpr (Or.inr (Or.inl rfl))⟩
/-- The element `ω*` in `BasisR`. -/
def omegaDualR : BasisR.{u} :=
  ⟨omegaDualType, mem_basisSetR_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
/-- The element `ζ` in `BasisR`. -/
def zetaR : BasisR.{u} := ⟨zetaType, mem_basisSetR_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- Underlying order type of `oneR`. -/
@[simp, grind =] theorem oneR_val : (oneR : BasisR.{u}).1 = 1 := by rfl
/-- Underlying order type of `omegaR`. -/
@[simp, grind =] theorem omegaR_val : (omegaR : BasisR.{u}).1 = OrderType.omega0 := by rfl
/-- Underlying order type of `omegaDualR`. -/
@[simp, grind =] theorem omegaDualR_val : (omegaDualR : BasisR.{u}).1 = omegaDualType := by rfl
/-- Underlying order type of `zetaR`. -/
@[simp, grind =] theorem zetaR_val : (zetaR : BasisR.{u}).1 = zetaType := by rfl

/-- `oneR ≠ omegaR` in `BasisR`. -/
theorem oneR_ne_omegaR : (oneR : BasisR.{u}) ≠ omegaR :=
  fun h ↦ one_ne_orderTypeOmega0 (congrArg BasisR.val h)
/-- `oneR ≠ omegaDualR` in `BasisR`. -/
theorem oneR_ne_omegaDualR : (oneR : BasisR.{u}) ≠ omegaDualR :=
  fun h ↦ one_ne_omegaDualType (congrArg BasisR.val h)
/-- `oneR ≠ zetaR` in `BasisR`. -/
theorem oneR_ne_zetaR : (oneR : BasisR.{u}) ≠ zetaR :=
  fun h ↦ one_ne_zetaType (congrArg BasisR.val h)
/-- `omegaR ≠ omegaDualR` in `BasisR`. -/
theorem omegaR_ne_omegaDualR : (omegaR : BasisR.{u}) ≠ omegaDualR :=
  fun h ↦ orderTypeOmega0_ne_omegaDualType (congrArg BasisR.val h)
/-- `omegaR ≠ zetaR` in `BasisR`. -/
theorem omegaR_ne_zetaR : (omegaR : BasisR.{u}) ≠ zetaR :=
  fun h ↦ orderTypeOmega0_ne_zetaType (congrArg BasisR.val h)
/-- `omegaDualR ≠ zetaR` in `BasisR`. -/
theorem omegaDualR_ne_zetaR : (omegaDualR : BasisR.{u}) ≠ zetaR :=
  fun h ↦ omegaDualType_ne_zetaType (congrArg BasisR.val h)

/-- `BasisR` is nontrivial. -/
noncomputable instance instNontrivialBasisR : Nontrivial BasisR.{u} :=
  ⟨⟨oneR, omegaR, oneR_ne_omegaR⟩⟩

/-- Exhaustive 4-way case analysis on elements of `BasisR`. -/
theorem BasisR.eq_cases (x : BasisR.{u}) :
    x = oneR ∨ x = omegaR ∨ x = omegaDualR ∨ x = zetaR := by
  rcases mem_basisSetR_iff.mp x.2 with h | h | h | h
  exacts [Or.inl (BasisR.ext h), Or.inr (Or.inl (BasisR.ext h)),
    Or.inr (Or.inr (Or.inl (BasisR.ext h))), Or.inr (Or.inr (Or.inr (BasisR.ext h)))]

/-- `oneR` is a left absorbing element in `BasisR`. -/
@[simp, grind =] theorem oneR_mul (x : BasisR.{u}) : oneR * x = oneR :=
  BasisR.ext (by simp [orderTypeCondense_eq_one_of_mem_basisSetR x.2])
/-- `oneR` is a right absorbing element in `BasisR`. -/
@[simp, grind =] theorem mul_oneR (x : BasisR.{u}) : x * oneR = oneR :=
  BasisR.ext (by simp [orderTypeCondense_eq_one_of_mem_basisSetR x.2])
/-- Right absorption by `omegaR` in `BasisR`. -/
@[simp, grind =] theorem mul_omegaR (x : BasisR.{u}) : x * omegaR = x := BasisR.ext (by simp)
/-- Right absorption by `omegaDualR` in `BasisR`. -/
@[simp, grind =] theorem mul_omegaDualR (x : BasisR.{u}) : x * omegaDualR = x :=
  BasisR.ext (by simp)
/-- Right absorption by `zetaR` in `BasisR`. -/
@[simp, grind =] theorem mul_zetaR (x : BasisR.{u}) : x * zetaR = x := BasisR.ext (by simp)

/-- All 16 entries of the multiplication table on `BasisR`. -/
theorem BasisR.mul_table :
    ((oneR : BasisR.{u}) * oneR = oneR ∧ (oneR : BasisR.{u}) * omegaR = oneR ∧
      (oneR : BasisR.{u}) * omegaDualR = oneR ∧ (oneR : BasisR.{u}) * zetaR = oneR) ∧
    ((omegaR : BasisR.{u}) * oneR = oneR ∧ (omegaR : BasisR.{u}) * omegaR = omegaR ∧
      (omegaR : BasisR.{u}) * omegaDualR = omegaR ∧ (omegaR : BasisR.{u}) * zetaR = omegaR) ∧
    ((omegaDualR : BasisR.{u}) * oneR = oneR ∧ (omegaDualR : BasisR.{u}) * omegaR = omegaDualR ∧
      (omegaDualR : BasisR.{u}) * omegaDualR = omegaDualR ∧
      (omegaDualR : BasisR.{u}) * zetaR = omegaDualR) ∧
    ((zetaR : BasisR.{u}) * oneR = oneR ∧ (zetaR : BasisR.{u}) * omegaR = zetaR ∧
      (zetaR : BasisR.{u}) * omegaDualR = zetaR ∧ (zetaR : BasisR.{u}) * zetaR = zetaR) := by simp

/-- `(BasisR, ·_F)` is a left regular band (`x * x = x` and `e * f * e = e * f`). -/
theorem isLeftRegularBand_basisR : Semigroup.IsLeftRegularBand BasisR.{u} := by
  rw [Semigroup.isLeftRegularBand_iff, Semigroup.isBand_iff]
  refine ⟨fun x ↦ ?_, fun e f ↦ ?_⟩
  · rcases BasisR.eq_cases x with rfl | rfl | rfl | rfl <;> simp
  · rcases BasisR.eq_cases e with rfl | rfl | rfl | rfl <;> simp

/-- As a left regular band, `BasisR` is right reductive. -/
theorem isRightReductive_basisR : Semigroup.IsRightReductive BasisR.{u} :=
  isLeftRegularBand_basisR.isRightReductive

end BasisRSetAndSemigroup

section NaturalOrderAndHasse

/-- The natural partial order on a left regular band `S`, given by `a ≤ b ↔ a * b = b`. -/
@[instance_reducible]
def leftRegularBandOrder {S : Type*} [Semigroup S] (hS : Semigroup.IsLeftRegularBand S) :
    PartialOrder S where
  le a b := a * b = b
  le_refl a := hS.isBand a
  le_trans a b c hab hbc := by rw [← hbc, ← mul_assoc, hab]
  le_antisymm a b hab hba := calc
    a = b * a := hba.symm
    _ = a * b * a := by rw [hab]
    _ = a * b := hS.2 a b
    _ = b := hab

/-- Characterization of `≤` in `leftRegularBandOrder`. -/
theorem leftRegularBandOrder_le_iff {S : Type*} [Semigroup S]
    (hS : Semigroup.IsLeftRegularBand S) {a b : S} :
    (leftRegularBandOrder hS).le a b ↔ a * b = b := by rfl

/-- Characterization of `<` in `leftRegularBandOrder`. -/
theorem leftRegularBandOrder_lt_iff {S : Type*} [Semigroup S]
    (hS : Semigroup.IsLeftRegularBand S) {a b : S} :
    (leftRegularBandOrder hS).lt a b ↔ a * b = b ∧ a ≠ b := by
  let _ : PartialOrder S := leftRegularBandOrder hS
  change a < b ↔ a * b = b ∧ a ≠ b
  exact ⟨fun h ↦ ⟨h.le, h.ne⟩, fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne⟩

/-- Partial order on `BasisR` induced by its left regular band structure (`x ≤ y ↔ x * y = y`). -/
noncomputable instance instPartialOrderBasisR : PartialOrder BasisR.{u} :=
  leftRegularBandOrder isLeftRegularBand_basisR

/-- Characterization of `≤` on `BasisR`. -/
@[simp, grind =] theorem BasisR.le_iff (x y : BasisR.{u}) : x ≤ y ↔ x * y = y := by rfl

/-- `oneR` (order type `1`) is the top element of `BasisR`. -/
noncomputable instance instOrderTopBasisR : OrderTop BasisR.{u} where
  top := oneR
  le_top x := (BasisR.le_iff x oneR).mpr (mul_oneR x)

/-- The top element of `BasisR` is `oneR`. -/
@[simp, grind =] theorem BasisR.top_eq_oneR : (⊤ : BasisR.{u}) = oneR := by rfl

/-- In `BasisR`, `x ≤ y` holds iff `x = y` or `y = ⊤`. -/
theorem BasisR.le_iff_eq_or_eq_top (x y : BasisR.{u}) : x ≤ y ↔ x = y ∨ y = ⊤ := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) (fun htop ↦ htop ▸ le_top)⟩
  rw [BasisR.le_iff] at hxy; rcases BasisR.eq_cases y with rfl | rfl | rfl | rfl
  · exact Or.inr rfl
  · rw [mul_omegaR] at hxy; exact Or.inl hxy
  · rw [mul_omegaDualR] at hxy; exact Or.inl hxy
  · rw [mul_zetaR] at hxy; exact Or.inl hxy

/-- In `BasisR`, `x < y` holds iff `x ≠ ⊤` and `y = ⊤`. -/
theorem BasisR.lt_iff_ne_top_and_eq_top (x y : BasisR.{u}) : x < y ↔ x ≠ ⊤ ∧ y = ⊤ := by
  rw [lt_iff_le_and_ne, BasisR.le_iff_eq_or_eq_top]
  exact ⟨fun ⟨h, hne⟩ ↦ h.elim (fun heq ↦ False.elim (hne heq)) fun heq ↦ ⟨heq ▸ hne, heq⟩,
    fun ⟨hne, heq⟩ ↦ ⟨Or.inr heq, heq ▸ hne⟩⟩

/-- The non-top elements of `BasisR` are precisely `ω`, `ω*`, and `ζ`. -/
theorem BasisR.ne_top_iff_eq_omegaR_or (x : BasisR.{u}) :
    x ≠ ⊤ ↔ x = omegaR ∨ x = omegaDualR ∨ x = zetaR := by
  rcases BasisR.eq_cases x with rfl | rfl | rfl | rfl
  · refine ⟨fun h ↦ False.elim (h rfl), ?_⟩
    rintro (h | h | h) _
    exacts [oneR_ne_omegaR h, oneR_ne_omegaDualR h, oneR_ne_zetaR h]
  exacts [⟨fun _ ↦ Or.inl rfl, fun _ ↦ oneR_ne_omegaR.symm⟩,
    ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ oneR_ne_omegaDualR.symm⟩,
    ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ oneR_ne_zetaR.symm⟩]

/-- Every non-top element of `BasisR` is minimal. -/
theorem BasisR.isMin_of_ne_top {x : BasisR.{u}} (hx : x ≠ ⊤) : IsMin x := fun y hyx ↦
  ((BasisR.le_iff_eq_or_eq_top y x).mp hyx).elim (fun h ↦ h ▸ le_rfl) fun h ↦ False.elim (hx h)

/-- `⊤` covers every non-top element of `BasisR`. -/
theorem BasisR.covBy_top_of_ne_top {x : BasisR.{u}} (hx : x ≠ ⊤) : x ⋖ (⊤ : BasisR.{u}) :=
  ⟨lt_top_iff_ne_top.mpr hx, fun z hxz hzt ↦
    hzt.ne ((BasisR.lt_iff_ne_top_and_eq_top x z).mp hxz).2⟩

/-- Complete Hasse diagram characterization of `(BasisR, ≤)`: `⊤ = oneR` lies above every element,
`ω`, `ω*`, `ζ` cover `BasisR \ {⊤}`, are minimal, are covered by `⊤`, and are pairwise
incomparable. -/
theorem BasisR.hasse_diagram :
    (∀ x : BasisR.{u}, x ≤ ⊤) ∧
      (∀ x : BasisR.{u}, x ≠ ⊤ ↔ x = omegaR ∨ x = omegaDualR ∨ x = zetaR) ∧
      (IsMin (omegaR : BasisR.{u}) ∧ IsMin (omegaDualR : BasisR.{u}) ∧
        IsMin (zetaR : BasisR.{u})) ∧
      ((omegaR : BasisR.{u}) ⋖ ⊤ ∧ (omegaDualR : BasisR.{u}) ⋖ ⊤ ∧ (zetaR : BasisR.{u}) ⋖ ⊤) ∧
      (¬ (omegaR : BasisR.{u}) ≤ omegaDualR ∧ ¬ (omegaDualR : BasisR.{u}) ≤ omegaR ∧
        ¬ (omegaR : BasisR.{u}) ≤ zetaR ∧ ¬ (zetaR : BasisR.{u}) ≤ omegaR ∧
        ¬ (omegaDualR : BasisR.{u}) ≤ zetaR ∧ ¬ (zetaR : BasisR.{u}) ≤ omegaDualR) :=
  ⟨fun _ ↦ le_top, BasisR.ne_top_iff_eq_omegaR_or,
    ⟨BasisR.isMin_of_ne_top oneR_ne_omegaR.symm, BasisR.isMin_of_ne_top oneR_ne_omegaDualR.symm,
      BasisR.isMin_of_ne_top oneR_ne_zetaR.symm⟩,
    ⟨BasisR.covBy_top_of_ne_top oneR_ne_omegaR.symm,
      BasisR.covBy_top_of_ne_top oneR_ne_omegaDualR.symm,
      BasisR.covBy_top_of_ne_top oneR_ne_zetaR.symm⟩,
    ⟨fun h ↦ omegaR_ne_omegaDualR ((mul_omegaDualR omegaR).symm.trans h),
      fun h ↦ omegaR_ne_omegaDualR ((mul_omegaR omegaDualR).symm.trans h).symm,
      fun h ↦ omegaR_ne_zetaR ((mul_zetaR omegaR).symm.trans h),
      fun h ↦ omegaR_ne_zetaR ((mul_omegaR zetaR).symm.trans h).symm,
      fun h ↦ omegaDualR_ne_zetaR ((mul_zetaR omegaDualR).symm.trans h),
      fun h ↦ omegaDualR_ne_zetaR ((mul_omegaDualR zetaR).symm.trans h).symm⟩⟩

end NaturalOrderAndHasse

section OrdinalBasisRON

/-- The set `R^ON = {1, ω}` of ordinal elements in `R`. -/
def basisSetRON : Set OrderType.{u} := {1, OrderType.omega0}
/-- Definitional formula for `basisSetRON`. -/
theorem basisSetRON_def :
    (basisSetRON : Set OrderType.{u}) = {1, OrderType.omega0} := by rfl
/-- Membership characterization for `basisSetRON`. -/
@[simp, grind =] theorem mem_basisSetRON_iff {x : OrderType.{u}} :
    x ∈ basisSetRON ↔ x = 1 ∨ x = OrderType.omega0 := by
  simp only [basisSetRON_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- `basisSetRON` is a subset of `basisSetR`. -/
theorem basisSetRON_subset_basisSetR : (basisSetRON : Set OrderType.{u}) ⊆ basisSetR := by
  intro x hx; rcases mem_basisSetRON_iff.mp hx with rfl | rfl <;> simp

/-- `R^ON = {1, ω}` is closed under multiplication modulo the finite condensation. -/
theorem orderTypeTimesF_mem_basisSetRON {x y : OrderType.{u}}
    (hx : x ∈ basisSetRON) (hy : y ∈ basisSetRON) : orderTypeTimesF x y ∈ basisSetRON := by
  rcases mem_basisSetRON_iff.mp hy with rfl | rfl
  · rcases mem_basisSetRON_iff.mp hx with rfl | rfl <;> simp
  · simpa using hx

/-- The subsemigroup `R^ON = {1, ω}` inside `BasisR`. -/
def basisRONSubsemigroup : Subsemigroup BasisR.{u} where
  carrier := {oneR, omegaR}
  mul_mem' {a b} ha hb := by
    rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rw [oneR_mul]; exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff] at hb'; subst hb'; rw [oneR_mul]; exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff] at ha'; subst ha'; rw [mul_oneR]; exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff] at ha' hb'; subst ha' hb'
      rw [mul_omegaR]; exact Set.mem_insert_of_mem _ rfl

/-- Definitional carrier of `basisRONSubsemigroup`. -/
theorem basisRONSubsemigroup_carrier_def :
    (basisRONSubsemigroup.{u} : Set BasisR.{u}) = {oneR, omegaR} := by rfl
/-- Membership characterization for `basisRONSubsemigroup`. -/
@[simp, grind =] theorem mem_basisRONSubsemigroup_iff {x : BasisR.{u}} :
    x ∈ basisRONSubsemigroup ↔ x = oneR ∨ x = omegaR := by
  rw [← SetLike.mem_coe, basisRONSubsemigroup_carrier_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- The bundled ordinal basis type `R^ON = {1, ω}` as the carrier of `basisRONSubsemigroup`. -/
abbrev BasisRON : Type (u + 1) := ↥(basisRONSubsemigroup : Subsemigroup BasisR.{u})

/-- Any subsemigroup of a left regular band is a left regular band. -/
theorem isLeftRegularBand_subsemigroup {S : Type*} [Semigroup S]
    (hS : Semigroup.IsLeftRegularBand S) (T : Subsemigroup S) :
    Semigroup.IsLeftRegularBand T := by
  rw [Semigroup.isLeftRegularBand_iff, Semigroup.isBand_iff]
  exact ⟨fun x ↦ Subtype.ext (hS.isBand x.1), fun e f ↦ Subtype.ext (hS.2 e.1 f.1)⟩

/-- `(R^ON, ·_F)` is a left regular band. -/
theorem isLeftRegularBand_basisRON : Semigroup.IsLeftRegularBand BasisRON.{u} :=
  isLeftRegularBand_subsemigroup isLeftRegularBand_basisR basisRONSubsemigroup

/-- As a left regular band, `BasisRON` is right reductive. -/
theorem isRightReductive_basisRON : Semigroup.IsRightReductive BasisRON.{u} :=
  isLeftRegularBand_basisRON.isRightReductive

/-- The element `1` in `BasisRON`. -/
def oneRON : BasisRON.{u} := ⟨oneR, mem_basisRONSubsemigroup_iff.mpr (Or.inl rfl)⟩
/-- The element `ω` in `BasisRON`. -/
def omegaRON : BasisRON.{u} := ⟨omegaR, mem_basisRONSubsemigroup_iff.mpr (Or.inr rfl)⟩
/-- Underlying `BasisR` element of `oneRON`. -/
@[simp, grind =] theorem oneRON_val : (oneRON : BasisRON.{u}).1 = oneR := by rfl
/-- Underlying `BasisR` element of `omegaRON`. -/
@[simp, grind =] theorem omegaRON_val : (omegaRON : BasisRON.{u}).1 = omegaR := by rfl
/-- `oneRON` and `omegaRON` are distinct in `BasisRON`. -/
theorem oneRON_ne_omegaRON : (oneRON : BasisRON.{u}) ≠ omegaRON :=
  fun h ↦ oneR_ne_omegaR (congrArg Subtype.val h)
/-- `omegaRON` and `oneRON` are distinct in `BasisRON`. -/
theorem omegaRON_ne_oneRON : (omegaRON : BasisRON.{u}) ≠ oneRON := oneRON_ne_omegaRON.symm

/-- `BasisRON` is nontrivial. -/
noncomputable instance instNontrivialBasisRON : Nontrivial BasisRON.{u} :=
  ⟨⟨oneRON, omegaRON, oneRON_ne_omegaRON⟩⟩

/-- Exhaustive 2-way case analysis on elements of `BasisRON`. -/
theorem BasisRON.eq_cases (x : BasisRON.{u}) : x = oneRON ∨ x = omegaRON := by
  rcases mem_basisRONSubsemigroup_iff.mp x.2 with h | h
  exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext h)]

/-- Characterization of `≤` on `BasisRON` via multiplication. -/
@[simp, grind =] theorem BasisRON.le_iff (x y : BasisRON.{u}) : x ≤ y ↔ x * y = y := by
  rw [← Subtype.coe_le_coe, BasisR.le_iff]
  change (x * y : BasisRON.{u}).1 = y.1 ↔ x * y = y
  exact Subtype.ext_iff.symm

/-- The inherited `PartialOrder` on `BasisRON` agrees with `leftRegularBandOrder`. -/
theorem BasisRON.partialOrder_eq_leftRegularBandOrder :
    (inferInstance : PartialOrder BasisRON.{u}) =
      leftRegularBandOrder isLeftRegularBand_basisRON := by
  ext x y; rw [BasisRON.le_iff x y, leftRegularBandOrder_le_iff]

/-- `oneRON` (order type `1`) is the top element of `BasisRON`. -/
noncomputable instance instOrderTopBasisRON : OrderTop BasisRON.{u} where
  top := oneRON
  le_top x := (BasisRON.le_iff x oneRON).mpr (Subtype.ext (by simp))

/-- The top element of `BasisRON` is `oneRON`. -/
@[simp, grind =] theorem BasisRON.top_eq_oneRON : (⊤ : BasisRON.{u}) = oneRON := by rfl
/-- In `BasisRON`, `ω ≤ 1`. -/
theorem omegaRON_le_oneRON : (omegaRON : BasisRON.{u}) ≤ oneRON := le_top
/-- In `BasisRON`, `ω < 1`. -/
theorem omegaRON_lt_oneRON : (omegaRON : BasisRON.{u}) < oneRON :=
  lt_of_le_of_ne omegaRON_le_oneRON omegaRON_ne_oneRON
/-- In `BasisRON`, `1` covers `ω` (`ω ⋖ 1`). -/
theorem omegaRON_covBy_oneRON : (omegaRON : BasisRON.{u}) ⋖ oneRON :=
  ⟨omegaRON_lt_oneRON, fun z hlo hhi ↦ by
    rcases BasisRON.eq_cases z with rfl | rfl <;> [exact hhi.false; exact hlo.false]⟩

end OrdinalBasisRON

end Papers.arxiv_2505_01936
