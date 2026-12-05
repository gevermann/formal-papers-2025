module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown and Ricardo Suárez,
"The countable condensation on linear orders", arXiv:2509.14614 (v1),
https://arxiv.org/abs/2509.14614. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.Data.Rat.Encodable

/-!
# The $\omega_1$-Lengthened Rational Line $U$

This module constructs the $\omega_1$-lengthened rational line $U$
(`Papers.«arxiv-2509.14614».OmegaOneRationalLine`) and proves its foundational order-theoretic and
interval-decomposition properties from Section 3 of Brown and Suárez (`arXiv:2509.14614v1`):

1. **Cross-universe $\omega_1$ carrier transport** (`omegaOneToTypeOrderIso`,
   `instOrderBotOmegaOneToType`, `instNoMaxOrderOmegaOneToType`, `instNontrivialOmegaOneToType`):
   canonical order isomorphism `(ω₁ : Ordinal.{u}).ToType ≃o (ω₁ : Ordinal.{0}).ToType`
   commuting with `⊥` and `Order.succ`.
2. **The $\omega_1$-lengthened rational line $U$** (`OmegaOneRationalLine`): the linear order
   obtained by inserting a copy of $\mathbb{Q}$ between each consecutive pair in
   $\omega_1^* + \omega_1$, equipped with its five canonical order embeddings `uPos`, `uNeg`
   (and anti-monotone index map `uNegOf`), `qPos`, `qNeg`, and `qMid`, exhaustive five-way
   decomposition (`cases_on`, `univ_eq_union`), pairwise disjointness, gap and ray identities, and
   countability of the central closed interval $[-u_0, u_0]$.

## Main declarations

- `omegaOneToTypeOrderIso`, `instOrderBotOmegaOneToType`, `instNoMaxOrderOmegaOneToType`,
  `instNontrivialOmegaOneToType`
- `OmegaOneRationalLine`, `OmegaOneRationalLine.zeroIdx`, `OmegaOneRationalLine.uPos`,
  `OmegaOneRationalLine.uNeg`, `OmegaOneRationalLine.uNegOf`, `OmegaOneRationalLine.qPos`,
  `OmegaOneRationalLine.qNeg`, `OmegaOneRationalLine.qMid`
- `OmegaOneRationalLine.cases_on`, `OmegaOneRationalLine.univ_eq_union`,
  `OmegaOneRationalLine.Ioo_uPos_succ_eq_range_qPos`,
  `OmegaOneRationalLine.Ioo_uNegOf_succ_eq_range_qNeg`,
  `OmegaOneRationalLine.Ioo_uNegOf_uPos_zeroIdx`,
  `OmegaOneRationalLine.Ici_uPos_zeroIdx_eq_iUnion`,
  `OmegaOneRationalLine.Iic_uNegOf_zeroIdx_eq_iUnion`,
  `OmegaOneRationalLine.countable_Icc_uNegOf_uPos_zeroIdx`

## Source correspondence

- `CountableCondensationToArXiv3.tex` (`arXiv:2509.14614v1`,
  Section 3, `\label{d: alternate rational long line}`): `OmegaOneRationalLine`, `uPos`, `uNeg`,
  `uNegOf`, `qPos`, `qNeg`, `qMid`, `univ_eq_union`, `uNegOf_lt_uPos`, `qNeg_lt_qNeg_of_lt`,
  `qNeg_lt_qMid`, `qMid_lt_qPos`, `qPos_lt_qPos_of_lt`, `uPos_lt_qPos`, `qPos_lt_uPos_succ`,
  `uNegOf_succ_lt_qNeg`, `qNeg_lt_uNegOf`, `uNegOf_zeroIdx_lt_qMid`, `qMid_lt_uPos_zeroIdx`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14614

open Cardinal
open scoped Ordinal

universe u

/-! ### 1. Cross-universe carrier helpers for $\omega_1$ -/

private theorem lift_omega_one : Ordinal.lift.{u, 0} (ω₁ : Ordinal.{0}) = (ω₁ : Ordinal.{u}) :=
  by rw [Ordinal.lift_omega, Ordinal.lift_one]

private noncomputable def iioOmegaOneOrderIso :
    Set.Iio (ω₁ : Ordinal.{0}) ≃o Set.Iio (ω₁ : Ordinal.{u}) := by
  let f : Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{u}) := fun x ↦
    ⟨Ordinal.lift.{u, 0} x.1, lift_omega_one.{u} ▸ Ordinal.lift_lt.mpr x.2⟩
  have hinj : Function.Injective f := fun x y h ↦
    Subtype.ext (Ordinal.lift_inj.mp (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := fun y ↦ by
    have hy : y.1 < Ordinal.lift.{u, 0} (ω₁ : Ordinal.{0}) := lift_omega_one.{u}.symm ▸ y.2
    obtain ⟨x, hx, hlift⟩ := Ordinal.lt_lift_iff.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hlift⟩
  exact
    { Equiv.ofBijective f ⟨hinj, hsurj⟩ with
      map_rel_iff' := fun {x y} ↦ by
        change Ordinal.lift.{u, 0} x.1 ≤ Ordinal.lift.{u, 0} y.1 ↔ x ≤ y
        exact Ordinal.lift_le }

/-- Canonical cross-universe order isomorphism between the representative carrier of
$\omega_1$ in `Type u` and the `Type 0` carrier `(ω₁ : Ordinal.{0}).ToType`. -/
@[no_expose]
noncomputable def omegaOneToTypeOrderIso :
    (ω₁ : Ordinal.{u}).ToType ≃o (ω₁ : Ordinal.{0}).ToType :=
  Ordinal.ToType.mk.symm.trans (iioOmegaOneOrderIso.{u}.symm.trans Ordinal.ToType.mk)

/-- `OrderBot` structure on `(ω₁ : Ordinal.{u}).ToType`, with least element corresponding to
`0 < ω₁`. -/
noncomputable scoped instance instOrderBotOmegaOneToType :
    OrderBot (ω₁ : Ordinal.{u}).ToType where
  bot := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩
  bot_le α := by
    rw [← Ordinal.ToType.mk.symm.le_iff_le, OrderIso.symm_apply_apply]
    exact Subtype.mk_le_mk.mpr (Ordinal.bot_eq_zero ▸ bot_le)

/-- `(ω₁ : Ordinal.{u}).ToType` has no greatest element since $\omega_1$ is a limit ordinal. -/
scoped instance instNoMaxOrderOmegaOneToType : NoMaxOrder (ω₁ : Ordinal.{u}).ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (Cardinal.isSuccLimit_omega 1).isSuccPrelimit

/-- `(ω₁ : Ordinal.{u}).ToType` is nontrivial since $0 < 1 < \omega_1$. -/
scoped instance instNontrivialOmegaOneToType : Nontrivial (ω₁ : Ordinal.{u}).ToType := by
  refine ⟨⟨Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩,
    Ordinal.ToType.mk ⟨1, Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one⟩, ?_⟩⟩
  intro h
  exact zero_ne_one (congrArg Subtype.val (Ordinal.ToType.mk.injective h))

/-- `omegaOneToTypeOrderIso` commutes with `Order.succ`. -/
@[simp]
theorem omegaOneToTypeOrderIso_succ (α : (ω₁ : Ordinal.{u}).ToType) :
    omegaOneToTypeOrderIso (Order.succ α) = Order.succ (omegaOneToTypeOrderIso α) :=
  omegaOneToTypeOrderIso.map_succ α

/-- `omegaOneToTypeOrderIso.symm` commutes with `Order.succ`. -/
@[simp]
theorem omegaOneToTypeOrderIso_symm_succ (α : (ω₁ : Ordinal.{0}).ToType) :
    omegaOneToTypeOrderIso.symm (Order.succ α) = Order.succ (omegaOneToTypeOrderIso.symm α) :=
  omegaOneToTypeOrderIso.symm.map_succ α

/-! ### 2. The $\omega_1$-lengthened rational line $U$ -/

/-- The $\omega_1$-lengthened rational line $U$, obtained by inserting an isomorphic copy of
$\mathbb{Q}$ between each pair of consecutive elements in $\omega_1^* + \omega_1$:
$$U = \{-u_\alpha : \alpha < \omega_1\} \cup \{u_\alpha : \alpha < \omega_1\} \cup
  \bigcup_{\alpha < \omega_1} \mathbb{Q}(\alpha) \cup
  \bigcup_{\alpha < \omega_1} \mathbb{Q}(-\alpha) \cup \mathbb{Q}(\mathrm{mid}).$$ -/
def OmegaOneRationalLine : Type :=
  (((ω₁ : Ordinal.{0}).ToType)ᵒᵈ ×ₗ (ℚ ⊕ₗ Unit)) ⊕ₗ
    (ℚ ⊕ₗ ((ω₁ : Ordinal.{0}).ToType ×ₗ (Unit ⊕ₗ ℚ)))

/-- Canonical `LinearOrder` structure on `OmegaOneRationalLine`. -/
noncomputable instance instLinearOrderOmegaOneRationalLine :
    LinearOrder OmegaOneRationalLine :=
  inferInstanceAs
    (LinearOrder ((((ω₁ : Ordinal.{0}).ToType)ᵒᵈ ×ₗ (ℚ ⊕ₗ Unit)) ⊕ₗ
      (ℚ ⊕ₗ ((ω₁ : Ordinal.{0}).ToType ×ₗ (Unit ⊕ₗ ℚ)))))

namespace OmegaOneRationalLine

private abbrev OmegaOneNegPart : Type := ((ω₁ : Ordinal.{0}).ToType)ᵒᵈ ×ₗ (ℚ ⊕ₗ Unit)
private abbrev OmegaOnePosPart : Type := (ω₁ : Ordinal.{0}).ToType ×ₗ (Unit ⊕ₗ ℚ)
private abbrev OmegaOneRaw : Type := OmegaOneNegPart ⊕ₗ (ℚ ⊕ₗ OmegaOnePosPart)

private def toRaw (x : OmegaOneRationalLine) : OmegaOneRaw := x
private def ofRaw (x : OmegaOneRaw) : OmegaOneRationalLine := x

private theorem ofRaw_lt_ofRaw {x y : OmegaOneRaw} : ofRaw x < ofRaw y ↔ x < y := Iff.rfl

/-- Least index $0 \in \omega_1$ in `(ω₁ : Ordinal.{0}).ToType`. -/
noncomputable def zeroIdx : (ω₁ : Ordinal.{0}).ToType :=
  Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩

/-- Definitional expansion of `OmegaOneRationalLine.zeroIdx`. -/
theorem zeroIdx_def : zeroIdx = Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩ := rfl

/-- `zeroIdx` coincides with `⊥` in `(ω₁ : Ordinal.{0}).ToType`. -/
@[simp] theorem zeroIdx_eq_bot : zeroIdx = (⊥ : (ω₁ : Ordinal.{0}).ToType) := rfl

/-- `zeroIdx` is the least element of `(ω₁ : Ordinal.{0}).ToType`. -/
theorem isBot_zeroIdx : IsBot zeroIdx := isBot_bot

/-- Every index in `(ω₁ : Ordinal.{0}).ToType` is greater than or equal to `zeroIdx`. -/
theorem zeroIdx_le (α : (ω₁ : Ordinal.{0}).ToType) : zeroIdx ≤ α := bot_le

/-- Canonical order embedding $\alpha \mapsto u_\alpha$ of $\omega_1$ into
`OmegaOneRationalLine`. -/
noncomputable def uPos : (ω₁ : Ordinal.{0}).ToType ↪o OmegaOneRationalLine where
  toFun α := toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inl ()))))))
  inj' α β h :=
    congrArg Prod.fst
      (toLex.injective (Sum.inr.inj (toLex.injective (Sum.inr.inj (toLex.injective h)))))
  map_rel_iff' {α β} := by
    change (toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inl ())))))) : OmegaOneRaw) ≤
      toLex (Sum.inr (toLex (Sum.inr (toLex (β, toLex (Sum.inl ())))))) ↔ α ≤ β
    simp [Prod.Lex.le_iff, ← le_iff_lt_or_eq]

/-- Canonical order embedding of $\omega_1^*$ into `OmegaOneRationalLine` sending
`toDual α` to $-u_\alpha$. -/
noncomputable def uNeg : ((ω₁ : Ordinal.{0}).ToType)ᵒᵈ ↪o OmegaOneRationalLine where
  toFun d := toLex (Sum.inl (toLex (d, toLex (Sum.inr ()))))
  inj' d₁ d₂ h := congrArg Prod.fst (toLex.injective (Sum.inl.inj (toLex.injective h)))
  map_rel_iff' {d₁ d₂} := by
    change (toLex (Sum.inl (toLex (d₁, toLex (Sum.inr ())))) : OmegaOneRaw) ≤
      toLex (Sum.inl (toLex (d₂, toLex (Sum.inr ())))) ↔ d₁ ≤ d₂
    simp [Prod.Lex.le_iff, ← le_iff_lt_or_eq]

/-- The negative spine point $-u_\alpha \in U$ indexed directly by $\alpha < \omega_1$. -/
noncomputable def uNegOf (α : (ω₁ : Ordinal.{0}).ToType) : OmegaOneRationalLine :=
  uNeg (OrderDual.toDual α)

/-- Definitional expansion of `OmegaOneRationalLine.uNegOf`. -/
theorem uNegOf_def (α : (ω₁ : Ordinal.{0}).ToType) : uNegOf α = uNeg (OrderDual.toDual α) := rfl

@[simp, grind =]
theorem uNeg_toDual (α : (ω₁ : Ordinal.{0}).ToType) : uNeg (OrderDual.toDual α) = uNegOf α := rfl

@[simp, grind =]
theorem uNegOf_le_uNegOf_iff {α β : (ω₁ : Ordinal.{0}).ToType} : uNegOf β ≤ uNegOf α ↔ α ≤ β := by
  rw [uNegOf_def, uNegOf_def, uNeg.le_iff_le, OrderDual.toDual_le_toDual]

@[simp, grind =]
theorem uNegOf_lt_uNegOf_iff {α β : (ω₁ : Ordinal.{0}).ToType} : uNegOf β < uNegOf α ↔ α < β := by
  rw [uNegOf_def, uNegOf_def, uNeg.lt_iff_lt, OrderDual.toDual_lt_toDual]

@[simp, grind =]
theorem uNegOf_inj {α β : (ω₁ : Ordinal.{0}).ToType} : uNegOf α = uNegOf β ↔ α = β := by
  rw [uNegOf_def, uNegOf_def, uNeg.injective.eq_iff, OrderDual.toDual.injective.eq_iff]

/-- The map $\alpha \mapsto -u_\alpha$ is strictly anti-monotone. -/
theorem uNegOf_strictAnti : StrictAnti uNegOf := fun _ _ h ↦ uNegOf_lt_uNegOf_iff.mpr h

@[simp]
theorem range_uNeg : Set.range uNeg = Set.range uNegOf := by
  ext x
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨OrderDual.ofDual d, hd⟩, fun ⟨α, hα⟩ ↦ ⟨OrderDual.toDual α, hα⟩⟩

/-- Canonical order embedding of $\mathbb{Q}(\alpha)$ into the gap $(u_\alpha, u_{\alpha+1})$ of
`OmegaOneRationalLine`. -/
noncomputable def qPos (α : (ω₁ : Ordinal.{0}).ToType) : ℚ ↪o OmegaOneRationalLine where
  toFun q := toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inr q))))))
  inj' q₁ q₂ h := Sum.inr.inj <| toLex.injective <| congrArg Prod.snd <|
    toLex.injective (Sum.inr.inj (toLex.injective (Sum.inr.inj (toLex.injective h))))
  map_rel_iff' {q₁ q₂} := by
    change (toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inr q₁)))))) : OmegaOneRaw) ≤
      toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inr q₂)))))) ↔ q₁ ≤ q₂
    simp [Prod.Lex.le_iff]

/-- Canonical order embedding of $\mathbb{Q}(-\alpha)$ into the gap $(-u_{\alpha+1}, -u_\alpha)$ of
`OmegaOneRationalLine`. -/
noncomputable def qNeg (α : (ω₁ : Ordinal.{0}).ToType) : ℚ ↪o OmegaOneRationalLine where
  toFun q := toLex (Sum.inl (toLex (OrderDual.toDual α, toLex (Sum.inl q))))
  inj' q₁ q₂ h := Sum.inl.inj <| toLex.injective <| congrArg Prod.snd <|
    toLex.injective (Sum.inl.inj (toLex.injective h))
  map_rel_iff' {q₁ q₂} := by
    change (toLex (Sum.inl (toLex (OrderDual.toDual α, toLex (Sum.inl q₁)))) : OmegaOneRaw) ≤
      toLex (Sum.inl (toLex (OrderDual.toDual α, toLex (Sum.inl q₂)))) ↔ q₁ ≤ q₂
    simp [Prod.Lex.le_iff]

/-- Canonical order embedding of the central rational copy $\mathbb{Q}(\mathrm{mid})$ into the gap
$(-u_0, u_0)$ of `OmegaOneRationalLine`. -/
def qMid : ℚ ↪o OmegaOneRationalLine where
  toFun q := toLex (Sum.inr (toLex (Sum.inl q)))
  inj' q₁ q₂ h := Sum.inl.inj (toLex.injective (Sum.inr.inj (toLex.injective h)))
  map_rel_iff' {q₁ q₂} := by
    change (toLex (Sum.inr (toLex (Sum.inl q₁))) : OmegaOneRaw) ≤
      toLex (Sum.inr (toLex (Sum.inl q₂))) ↔ q₁ ≤ q₂
    simp

/-- `OmegaOneRationalLine` is inhabited by `qMid 0`. -/
instance instInhabited : Inhabited OmegaOneRationalLine := ⟨qMid 0⟩

/-- `OmegaOneRationalLine` is nontrivial. -/
instance instNontrivial : Nontrivial OmegaOneRationalLine :=
  ⟨⟨qMid 0, qMid 1, fun h ↦ absurd (qMid.injective h) (by decide)⟩⟩

/-- Five-way case analysis principle decomposing any element of `OmegaOneRationalLine` into one of
`-u_α`, `u_α`, `qPos α q`, `qNeg α q`, or `qMid q`. -/
@[elab_as_elim]
theorem cases_on {motive : OmegaOneRationalLine → Prop} (x : OmegaOneRationalLine)
    (huNeg : ∀ α : (ω₁ : Ordinal.{0}).ToType, motive (uNegOf α))
    (huPos : ∀ α : (ω₁ : Ordinal.{0}).ToType, motive (uPos α))
    (hqPos : ∀ (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ), motive (qPos α q))
    (hqNeg : ∀ (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ), motive (qNeg α q))
    (hqMid : ∀ q : ℚ, motive (qMid q)) :
    motive x := by
  let r : OmegaOneRaw := toRaw x
  change motive (ofRaw r)
  induction r using Lex.rec with | h s =>
  rcases s with neg | midPos
  · induction neg using Lex.rec with | h np =>
    rcases np with ⟨d, qu⟩
    induction qu using Lex.rec with | h qu' =>
    rcases qu' with q | ⟨⟩
    · exact hqNeg (OrderDual.ofDual d) q
    · exact huNeg (OrderDual.ofDual d)
  · induction midPos using Lex.rec with | h mp =>
    rcases mp with q | pos
    · exact hqMid q
    · induction pos using Lex.rec with | h pp =>
      rcases pp with ⟨α, uq⟩
      induction uq using Lex.rec with | h uq' =>
      rcases uq' with ⟨⟩ | q
      · exact huPos α
      · exact hqPos α q

/-- Exhaustive point-set decomposition of `OmegaOneRationalLine` into its five defining families
$\{-u_\alpha\} \cup \{u_\alpha\} \cup \bigcup_\alpha \mathbb{Q}(\alpha) \cup
\bigcup_\alpha \mathbb{Q}(-\alpha) \cup \mathbb{Q}(\mathrm{mid})$. -/
theorem univ_eq_union :
    (Set.univ : Set OmegaOneRationalLine) =
      Set.range uNegOf ∪ Set.range uPos ∪
        (⋃ α : (ω₁ : Ordinal.{0}).ToType, Set.range (qPos α)) ∪
        (⋃ α : (ω₁ : Ordinal.{0}).ToType, Set.range (qNeg α)) ∪
        Set.range qMid := by
  ext x
  refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
  induction x using cases_on with
  | huNeg α => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨α, rfl⟩)))
  | huPos α => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨α, rfl⟩)))
  | hqPos α q => exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨α, q, rfl⟩)))
  | hqNeg α q => exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨α, q, rfl⟩))
  | hqMid q => exact Or.inr ⟨q, rfl⟩

/-! #### Pointwise distinctness and pairwise disjointness of the five families -/

@[simp] theorem uNegOf_ne_uPos (α β : (ω₁ : Ordinal.{0}).ToType) : uNegOf α ≠ uPos β :=
  fun h ↦ by cases h

@[simp] theorem uNegOf_ne_qPos (α β : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) : uNegOf α ≠ qPos β q :=
  fun h ↦ by cases h

@[simp] theorem uNegOf_ne_qNeg (α β : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) : uNegOf α ≠ qNeg β q :=
  fun h ↦ by cases h

@[simp] theorem uNegOf_ne_qMid (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) : uNegOf α ≠ qMid q :=
  fun h ↦ by cases h

@[simp] theorem uPos_ne_qPos (α β : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) : uPos α ≠ qPos β q :=
  fun h ↦ by cases h

@[simp] theorem uPos_ne_qNeg (α β : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) : uPos α ≠ qNeg β q :=
  fun h ↦ by cases h

@[simp] theorem uPos_ne_qMid (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) : uPos α ≠ qMid q :=
  fun h ↦ by cases h

@[simp] theorem qPos_ne_qNeg (α β : (ω₁ : Ordinal.{0}).ToType) (q₁ q₂ : ℚ) :
    qPos α q₁ ≠ qNeg β q₂ :=
  fun h ↦ by cases h

@[simp] theorem qPos_ne_qMid (α : (ω₁ : Ordinal.{0}).ToType) (q₁ q₂ : ℚ) : qPos α q₁ ≠ qMid q₂ :=
  fun h ↦ by cases h

@[simp] theorem qNeg_ne_qMid (α : (ω₁ : Ordinal.{0}).ToType) (q₁ q₂ : ℚ) : qNeg α q₁ ≠ qMid q₂ :=
  fun h ↦ by cases h

/-- `qPos α q₁` and `qPos β q₂` coincide if and only if both their indices and rational coordinates
are equal. -/
theorem qPos_eq_qPos_iff {α β : (ω₁ : Ordinal.{0}).ToType} {q₁ q₂ : ℚ} :
    qPos α q₁ = qPos β q₂ ↔ α = β ∧ q₁ = q₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hq⟩ ↦ hα ▸ hq ▸ rfl⟩
  have h1 := toLex.injective
    (Sum.inr.inj (toLex.injective (Sum.inr.inj (toLex.injective (congrArg toRaw h)))))
  exact ⟨congrArg Prod.fst h1, Sum.inr.inj (toLex.injective (congrArg Prod.snd h1))⟩

/-- `qNeg α q₁` and `qNeg β q₂` coincide if and only if both their indices and rational coordinates
are equal. -/
theorem qNeg_eq_qNeg_iff {α β : (ω₁ : Ordinal.{0}).ToType} {q₁ q₂ : ℚ} :
    qNeg α q₁ = qNeg β q₂ ↔ α = β ∧ q₁ = q₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hq⟩ ↦ hα ▸ hq ▸ rfl⟩
  have h1 := toLex.injective (Sum.inl.inj (toLex.injective (congrArg toRaw h)))
  exact ⟨OrderDual.toDual.injective (congrArg Prod.fst h1),
    Sum.inl.inj (toLex.injective (congrArg Prod.snd h1))⟩

/-- Disjointness of $\{-u_\alpha\}$ and $\{u_\alpha\}$. -/
theorem disjoint_range_uNegOf_range_uPos : Disjoint (Set.range uNegOf) (Set.range uPos) :=
  Set.disjoint_left.mpr fun _ ⟨α, hα⟩ ⟨β, hβ⟩ ↦ uNegOf_ne_uPos α β (hα.trans hβ.symm)

/-- Disjointness of $\{-u_\alpha\}$ and $\bigcup_\alpha \mathbb{Q}(\alpha)$. -/
theorem disjoint_range_uNegOf_iUnion_range_qPos :
    Disjoint (Set.range uNegOf) (⋃ α : (ω₁ : Ordinal.{0}).ToType, Set.range (qPos α)) :=
  Set.disjoint_left.mpr fun _ ⟨α, hα⟩ hx ↦
    let ⟨β, q, hβ⟩ := Set.mem_iUnion.mp hx; uNegOf_ne_qPos α β q (hα.trans hβ.symm)

/-- Disjointness of $\{-u_\alpha\}$ and $\bigcup_\alpha \mathbb{Q}(-\alpha)$. -/
theorem disjoint_range_uNegOf_iUnion_range_qNeg :
    Disjoint (Set.range uNegOf) (⋃ α : (ω₁ : Ordinal.{0}).ToType, Set.range (qNeg α)) :=
  Set.disjoint_left.mpr fun _ ⟨α, hα⟩ hx ↦
    let ⟨β, q, hβ⟩ := Set.mem_iUnion.mp hx; uNegOf_ne_qNeg α β q (hα.trans hβ.symm)

/-- Disjointness of $\{-u_\alpha\}$ and $\mathbb{Q}(\mathrm{mid})$. -/
theorem disjoint_range_uNegOf_range_qMid : Disjoint (Set.range uNegOf) (Set.range qMid) :=
  Set.disjoint_left.mpr fun _ ⟨α, hα⟩ ⟨q, hq⟩ ↦ uNegOf_ne_qMid α q (hα.trans hq.symm)

/-- Disjointness of $\{u_\alpha\}$ and $\bigcup_\alpha \mathbb{Q}(\alpha)$. -/
theorem disjoint_range_uPos_iUnion_range_qPos :
    Disjoint (Set.range uPos) (⋃ α : (ω₁ : Ordinal.{0}).ToType, Set.range (qPos α)) :=
  Set.disjoint_left.mpr fun _ ⟨α, hα⟩ hx ↦
    let ⟨β, q, hβ⟩ := Set.mem_iUnion.mp hx; uPos_ne_qPos α β q (hα.trans hβ.symm)

/-- Disjointness of $\{u_\alpha\}$ and $\bigcup_\alpha \mathbb{Q}(-\alpha)$. -/
theorem disjoint_range_uPos_iUnion_range_qNeg :
    Disjoint (Set.range uPos) (⋃ α : (ω₁ : Ordinal.{0}).ToType, Set.range (qNeg α)) :=
  Set.disjoint_left.mpr fun _ ⟨α, hα⟩ hx ↦
    let ⟨β, q, hβ⟩ := Set.mem_iUnion.mp hx; uPos_ne_qNeg α β q (hα.trans hβ.symm)

/-- Disjointness of $\{u_\alpha\}$ and $\mathbb{Q}(\mathrm{mid})$. -/
theorem disjoint_range_uPos_range_qMid : Disjoint (Set.range uPos) (Set.range qMid) :=
  Set.disjoint_left.mpr fun _ ⟨α, hα⟩ ⟨q, hq⟩ ↦ uPos_ne_qMid α q (hα.trans hq.symm)

/-- Disjointness of $\bigcup_\alpha \mathbb{Q}(\alpha)$ and $\bigcup_\alpha \mathbb{Q}(-\alpha)$. -/
theorem disjoint_iUnion_range_qPos_iUnion_range_qNeg :
    Disjoint (⋃ α : (ω₁ : Ordinal.{0}).ToType, Set.range (qPos α))
      (⋃ α : (ω₁ : Ordinal.{0}).ToType, Set.range (qNeg α)) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    let ⟨α, q₁, hα⟩ := Set.mem_iUnion.mp hx₁
    let ⟨β, q₂, hβ⟩ := Set.mem_iUnion.mp hx₂
    qPos_ne_qNeg α β q₁ q₂ (hα.trans hβ.symm)

/-- Disjointness of $\bigcup_\alpha \mathbb{Q}(\alpha)$ and $\mathbb{Q}(\mathrm{mid})$. -/
theorem disjoint_iUnion_range_qPos_range_qMid :
    Disjoint (⋃ α : (ω₁ : Ordinal.{0}).ToType, Set.range (qPos α)) (Set.range qMid) :=
  Set.disjoint_left.mpr fun _ hx ⟨q₂, hq₂⟩ ↦
    let ⟨α, q₁, hα⟩ := Set.mem_iUnion.mp hx; qPos_ne_qMid α q₁ q₂ (hα.trans hq₂.symm)

/-- Disjointness of $\bigcup_\alpha \mathbb{Q}(-\alpha)$ and $\mathbb{Q}(\mathrm{mid})$. -/
theorem disjoint_iUnion_range_qNeg_range_qMid :
    Disjoint (⋃ α : (ω₁ : Ordinal.{0}).ToType, Set.range (qNeg α)) (Set.range qMid) :=
  Set.disjoint_left.mpr fun _ hx ⟨q₂, hq₂⟩ ↦
    let ⟨α, q₁, hα⟩ := Set.mem_iUnion.mp hx; qNeg_ne_qMid α q₁ q₂ (hα.trans hq₂.symm)

/-- Distinct indices yield disjoint positive rational copies $\mathbb{Q}(\alpha)$. -/
theorem pairwise_disjoint_range_qPos :
    Pairwise (fun α β : (ω₁ : Ordinal.{0}).ToType ↦
      Disjoint (Set.range (qPos α)) (Set.range (qPos β))) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦
    hne (qPos_eq_qPos_iff (q₁ := q₁) (q₂ := q₂) |>.mp (h₁.trans h₂.symm)).1

/-- Distinct indices yield disjoint negative rational copies $\mathbb{Q}(-\alpha)$. -/
theorem pairwise_disjoint_range_qNeg :
    Pairwise (fun α β : (ω₁ : Ordinal.{0}).ToType ↦
      Disjoint (Set.range (qNeg α)) (Set.range (qNeg β))) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦
    hne (qNeg_eq_qNeg_iff (q₁ := q₁) (q₂ := q₂) |>.mp (h₁.trans h₂.symm)).1

/-! #### Ordering laws and gap characterizations -/

/-- Every negative spine point $-u_\alpha$ lies strictly below every positive spine point
$u_\beta$. -/
@[simp]
theorem uNegOf_lt_uPos (α β : (ω₁ : Ordinal.{0}).ToType) : uNegOf α < uPos β :=
  ofRaw_lt_ofRaw.mpr (Sum.Lex.inl_lt_inr _ _)

/-- For $\alpha < \beta$, every point of $\mathbb{Q}(-\beta)$ lies strictly below every point of
$\mathbb{Q}(-\alpha)$. -/
theorem qNeg_lt_qNeg_of_lt {α β : (ω₁ : Ordinal.{0}).ToType} (h : α < β) (q₁ q₂ : ℚ) :
    qNeg β q₁ < qNeg α q₂ := by
  change (toLex (Sum.inl (toLex (OrderDual.toDual β, toLex (Sum.inl q₁)))) : OmegaOneRaw) <
    toLex (Sum.inl (toLex (OrderDual.toDual α, toLex (Sum.inl q₂))))
  exact Sum.Lex.inl_lt_inl_iff.mpr
    (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (OrderDual.toDual_lt_toDual.mpr h)))

/-- Every point of $\mathbb{Q}(-\alpha)$ lies strictly below every point of
$\mathbb{Q}(\mathrm{mid})$. -/
@[simp]
theorem qNeg_lt_qMid (α : (ω₁ : Ordinal.{0}).ToType) (q₁ q₂ : ℚ) : qNeg α q₁ < qMid q₂ :=
  ofRaw_lt_ofRaw.mpr (Sum.Lex.inl_lt_inr _ _)

/-- Every point of $\mathbb{Q}(\mathrm{mid})$ lies strictly below every point of
$\mathbb{Q}(\alpha)$. -/
@[simp]
theorem qMid_lt_qPos (α : (ω₁ : Ordinal.{0}).ToType) (q₁ q₂ : ℚ) : qMid q₁ < qPos α q₂ := by
  change (toLex (Sum.inr (toLex (Sum.inl q₁))) : OmegaOneRaw) <
    toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inr q₂))))))
  exact Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)

/-- For $\alpha < \beta$, every point of $\mathbb{Q}(\alpha)$ lies strictly below every point of
$\mathbb{Q}(\beta)$. -/
theorem qPos_lt_qPos_of_lt {α β : (ω₁ : Ordinal.{0}).ToType} (h : α < β) (q₁ q₂ : ℚ) :
    qPos α q₁ < qPos β q₂ := by
  change (toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inr q₁)))))) : OmegaOneRaw) <
    toLex (Sum.inr (toLex (Sum.inr (toLex (β, toLex (Sum.inr q₂))))))
  exact Sum.Lex.inr_lt_inr_iff.mpr
    (Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)))

/-- $u_\alpha$ lies strictly below every point of $\mathbb{Q}(\alpha)$. -/
@[simp]
theorem uPos_lt_qPos (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) : uPos α < qPos α q := by
  change (toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inl ())))))) : OmegaOneRaw) <
    toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inr q))))))
  exact Sum.Lex.inr_lt_inr_iff.mpr
    (Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,
      Sum.Lex.inl_lt_inr _ _⟩)))

/-- For $\alpha < \beta$, every point of $\mathbb{Q}(\alpha)$ lies strictly below $u_\beta$. -/
theorem qPos_lt_uPos_of_lt {α β : (ω₁ : Ordinal.{0}).ToType} (h : α < β) (q : ℚ) :
    qPos α q < uPos β := by
  change (toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inr q)))))) : OmegaOneRaw) <
    toLex (Sum.inr (toLex (Sum.inr (toLex (β, toLex (Sum.inl ()))))))
  exact Sum.Lex.inr_lt_inr_iff.mpr
    (Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)))

/-- Every point of $\mathbb{Q}(\alpha)$ lies strictly below $u_{\alpha+1}$. -/
theorem qPos_lt_uPos_succ (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) :
    qPos α q < uPos (Order.succ α) := qPos_lt_uPos_of_lt (Order.lt_succ α) q

/-- Every negative spine point $-u_\alpha$ lies strictly below every point of
$\mathbb{Q}(\mathrm{mid})$. -/
@[simp]
theorem uNegOf_lt_qMid (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) : uNegOf α < qMid q :=
  ofRaw_lt_ofRaw.mpr (Sum.Lex.inl_lt_inr _ _)

/-- Every point of $\mathbb{Q}(\mathrm{mid})$ lies strictly below every positive spine point
$u_\alpha$. -/
@[simp]
theorem qMid_lt_uPos (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) : qMid q < uPos α := by
  change (toLex (Sum.inr (toLex (Sum.inl q))) : OmegaOneRaw) <
    toLex (Sum.inr (toLex (Sum.inr (toLex (α, toLex (Sum.inl ()))))))
  exact Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)

/-- The open interval $(u_\alpha, u_{\alpha+1})$ in `OmegaOneRationalLine` is exactly
$\mathbb{Q}(\alpha)$. -/
theorem Ioo_uPos_succ_eq_range_qPos (α : (ω₁ : Ordinal.{0}).ToType) :
    Set.Ioo (uPos α) (uPos (Order.succ α)) = Set.range (qPos α) := by
  ext x; simp only [Set.mem_Ioo, Set.mem_range]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, ?_⟩
  · induction x using cases_on with
    | huNeg β => exact absurd (hlo.trans (uNegOf_lt_uPos β α)) (lt_irrefl _)
    | huPos β =>
      exact absurd (uPos.lt_iff_lt.mp hhi)
        (not_lt_of_ge (Order.succ_le_of_lt (uPos.lt_iff_lt.mp hlo)))
    | hqPos β q =>
      have hαβ : α ≤ β := not_lt.mp fun hβα ↦ lt_asymm hlo (qPos_lt_uPos_of_lt hβα q)
      have hβs : β < Order.succ α :=
        not_le.mp fun hsβ ↦ lt_asymm hhi ((uPos.le_iff_le.mpr hsβ).trans_lt (uPos_lt_qPos β q))
      exact ⟨q, (le_antisymm hαβ (Order.le_of_lt_succ hβs)) ▸ rfl⟩
    | hqNeg β q => exact absurd hlo (not_lt_of_gt ((qNeg_lt_qMid β q 0).trans (qMid_lt_uPos α 0)))
    | hqMid q => exact absurd hlo (not_lt_of_gt (qMid_lt_uPos α q))
  · rintro ⟨q, rfl⟩; exact ⟨uPos_lt_qPos α q, qPos_lt_uPos_succ α q⟩

/-- The half-open interval $[u_\alpha, u_{\alpha+1})$ is $\{u_\alpha\} \cup \mathbb{Q}(\alpha)$. -/
theorem Ico_uPos_succ_eq (α : (ω₁ : Ordinal.{0}).ToType) :
    Set.Ico (uPos α) (uPos (Order.succ α)) = insert (uPos α) (Set.range (qPos α)) := by
  rw [← Ioo_uPos_succ_eq_range_qPos, Set.insert_left_Ioo (uPos.lt_iff_lt.mpr (Order.lt_succ α))]

/-- For $\alpha < \beta$, $-u_\beta$ lies strictly below every point of $\mathbb{Q}(-\alpha)$. -/
theorem uNegOf_lt_qNeg_of_lt {α β : (ω₁ : Ordinal.{0}).ToType} (h : α < β) (q : ℚ) :
    uNegOf β < qNeg α q := by
  change (toLex (Sum.inl (toLex (OrderDual.toDual β, toLex (Sum.inr ())))) : OmegaOneRaw) <
    toLex (Sum.inl (toLex (OrderDual.toDual α, toLex (Sum.inl q))))
  exact Sum.Lex.inl_lt_inl_iff.mpr
    (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (OrderDual.toDual_lt_toDual.mpr h)))

/-- $-u_{\alpha+1}$ lies strictly below every point of $\mathbb{Q}(-\alpha)$. -/
theorem uNegOf_succ_lt_qNeg (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) :
    uNegOf (Order.succ α) < qNeg α q := uNegOf_lt_qNeg_of_lt (Order.lt_succ α) q

/-- Every point of $\mathbb{Q}(-\alpha)$ lies strictly below $-u_\alpha$. -/
@[simp]
theorem qNeg_lt_uNegOf (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) : qNeg α q < uNegOf α := by
  change (toLex (Sum.inl (toLex (OrderDual.toDual α, toLex (Sum.inl q)))) : OmegaOneRaw) <
    toLex (Sum.inl (toLex (OrderDual.toDual α, toLex (Sum.inr ()))))
  exact Sum.Lex.inl_lt_inl_iff.mpr
    (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Sum.Lex.inl_lt_inr _ _⟩))

/-- The open interval $(-u_{\alpha+1}, -u_\alpha)$ in `OmegaOneRationalLine` is exactly
$\mathbb{Q}(-\alpha)$. -/
theorem Ioo_uNegOf_succ_eq_range_qNeg (α : (ω₁ : Ordinal.{0}).ToType) :
    Set.Ioo (uNegOf (Order.succ α)) (uNegOf α) = Set.range (qNeg α) := by
  ext x; simp only [Set.mem_Ioo, Set.mem_range]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, ?_⟩
  · induction x using cases_on with
    | huNeg β =>
      exact absurd (uNegOf_lt_uNegOf_iff.mp hlo)
        (not_lt_of_ge (Order.succ_le_of_lt (uNegOf_lt_uNegOf_iff.mp hhi)))
    | huPos β => exact absurd (hhi.trans (uNegOf_lt_uPos α β)) (lt_irrefl _)
    | hqPos β q => exact absurd hhi (not_lt_of_gt ((uNegOf_lt_uPos α β).trans (uPos_lt_qPos β q)))
    | hqNeg β q =>
      have hβs : β < Order.succ α := not_le.mp fun hsβ ↦
        lt_asymm hlo ((qNeg_lt_uNegOf β q).trans_le (uNegOf_le_uNegOf_iff.mpr hsβ))
      have hαβ : α ≤ β := not_lt.mp fun hβα ↦ lt_asymm hhi (uNegOf_lt_qNeg_of_lt hβα q)
      exact ⟨q, (le_antisymm hαβ (Order.le_of_lt_succ hβs)) ▸ rfl⟩
    | hqMid q => exact absurd hhi (not_lt_of_gt (uNegOf_lt_qMid α q))
  · rintro ⟨q, rfl⟩; exact ⟨uNegOf_succ_lt_qNeg α q, qNeg_lt_uNegOf α q⟩

/-- The half-open interval $(-u_{\alpha+1}, -u_\alpha]$ is $\{-u_\alpha\} \cup
\mathbb{Q}(-\alpha)$. -/
theorem Ioc_uNegOf_succ_eq (α : (ω₁ : Ordinal.{0}).ToType) :
    Set.Ioc (uNegOf (Order.succ α)) (uNegOf α) = insert (uNegOf α) (Set.range (qNeg α)) := by
  rw [← Ioo_uNegOf_succ_eq_range_qNeg,
    Set.insert_right_Ioo (uNegOf_lt_uNegOf_iff.mpr (Order.lt_succ α))]

/-- $-u_0$ lies strictly below every point of $\mathbb{Q}(\mathrm{mid})$. -/
theorem uNegOf_zeroIdx_lt_qMid (q : ℚ) : uNegOf zeroIdx < qMid q := uNegOf_lt_qMid zeroIdx q

/-- Every point of $\mathbb{Q}(\mathrm{mid})$ lies strictly below $u_0$. -/
theorem qMid_lt_uPos_zeroIdx (q : ℚ) : qMid q < uPos zeroIdx := qMid_lt_uPos zeroIdx q

/-- The open interval $(-u_0, u_0)$ in `OmegaOneRationalLine` is $\mathbb{Q}(\mathrm{mid})$. -/
theorem Ioo_uNegOf_uPos_zeroIdx : Set.Ioo (uNegOf zeroIdx) (uPos zeroIdx) = Set.range qMid := by
  ext x; simp only [Set.mem_Ioo, Set.mem_range]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, ?_⟩
  · induction x using cases_on with
    | huNeg α => exact absurd hlo (not_lt_of_ge (uNegOf_le_uNegOf_iff.mpr (zeroIdx_le α)))
    | huPos α => exact absurd hhi (not_lt_of_ge (uPos.le_iff_le.mpr (zeroIdx_le α)))
    | hqPos α q =>
      exact absurd hhi
        (not_lt_of_gt ((uPos.le_iff_le.mpr (zeroIdx_le α)).trans_lt (uPos_lt_qPos α q)))
    | hqNeg α q =>
      exact absurd hlo
        (not_lt_of_gt ((qNeg_lt_uNegOf α q).trans_le (uNegOf_le_uNegOf_iff.mpr (zeroIdx_le α))))
    | hqMid q => exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩; exact ⟨uNegOf_zeroIdx_lt_qMid q, qMid_lt_uPos_zeroIdx q⟩

/-! #### Upper and lower ray decompositions -/

/-- The upper ray $[u_0, \infty)$ in `OmegaOneRationalLine` is the union over $\alpha < \omega_1$
of $\{u_\alpha\} \cup \mathbb{Q}(\alpha)$. -/
theorem Ici_uPos_zeroIdx_eq_iUnion :
    Set.Ici (uPos zeroIdx) =
      ⋃ α : (ω₁ : Ordinal.{0}).ToType, insert (uPos α) (Set.range (qPos α)) := by
  ext x; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_range]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · induction x using cases_on with
    | huNeg α => exact absurd hx (not_le_of_gt (uNegOf_lt_uPos α zeroIdx))
    | huPos α => exact ⟨α, Or.inl rfl⟩
    | hqPos α q => exact ⟨α, Or.inr ⟨q, rfl⟩⟩
    | hqNeg α q =>
      exact absurd hx (not_le_of_gt ((qNeg_lt_qMid α q 0).trans (qMid_lt_uPos_zeroIdx 0)))
    | hqMid q => exact absurd hx (not_le_of_gt (qMid_lt_uPos_zeroIdx q))
  · rintro ⟨α, rfl | ⟨q, rfl⟩⟩
    · exact uPos.le_iff_le.mpr (zeroIdx_le α)
    · exact (uPos.le_iff_le.mpr (zeroIdx_le α)).trans (uPos_lt_qPos α q).le

/-- The lower ray $(-\infty, -u_0]$ in `OmegaOneRationalLine` is the union over
$\alpha < \omega_1$ of $\{-u_\alpha\} \cup \mathbb{Q}(-\alpha)$. -/
theorem Iic_uNegOf_zeroIdx_eq_iUnion :
    Set.Iic (uNegOf zeroIdx) =
      ⋃ α : (ω₁ : Ordinal.{0}).ToType, insert (uNegOf α) (Set.range (qNeg α)) := by
  ext x; simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_range]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · induction x using cases_on with
    | huNeg α => exact ⟨α, Or.inl rfl⟩
    | huPos α => exact absurd hx (not_le_of_gt (uNegOf_lt_uPos zeroIdx α))
    | hqPos α q =>
      exact absurd hx (not_le_of_gt ((uNegOf_lt_uPos zeroIdx α).trans (uPos_lt_qPos α q)))
    | hqNeg α q => exact ⟨α, Or.inr ⟨q, rfl⟩⟩
    | hqMid q => exact absurd hx (not_le_of_gt (uNegOf_zeroIdx_lt_qMid q))
  · rintro ⟨α, rfl | ⟨q, rfl⟩⟩
    · exact uNegOf_le_uNegOf_iff.mpr (zeroIdx_le α)
    · exact (qNeg_lt_uNegOf α q).le.trans (uNegOf_le_uNegOf_iff.mpr (zeroIdx_le α))

/-- The closed central interval $[-u_0, u_0]$ in `OmegaOneRationalLine` is countable. -/
theorem countable_Icc_uNegOf_uPos_zeroIdx :
    (Set.Icc (uNegOf zeroIdx) (uPos zeroIdx)).Countable := by
  have hsub : Set.Icc (uNegOf zeroIdx) (uPos zeroIdx) ⊆
      insert (uNegOf zeroIdx) (insert (uPos zeroIdx) (Set.Ioo (uNegOf zeroIdx) (uPos zeroIdx))) :=
    fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
  rw [Ioo_uNegOf_uPos_zeroIdx] at hsub
  exact ((Set.countable_range qMid).insert _ |>.insert _).mono hsub

end OmegaOneRationalLine

end Papers.arxiv_2509_14614
