module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown and Ricardo Suárez,
"The countable condensation on linear orders", arXiv:2509.14614 (v1),
https://arxiv.org/abs/2509.14614. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2509_14614.RationalLongLine
public import PaperLib.Order.LinearOrder.Condensation.Basic

import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Self-Duality, Cardinality, Countable Condensation, and Partition Embeddings for $U$

This module establishes the self-duality, cardinality, countable condensation, and
successor-interval partition embedding theorems for the $\omega_1$-lengthened rational line
`OmegaOneRationalLine` ($U$) from Section 3 of Jennifer Brown and Ricardo Suárez, *"The countable
condensation on linear orders"* (`arXiv:2509.14614v1`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Order-reversal self-duality and cardinality of $U$**
   (`OmegaOneRationalLine.dualOrderIso`, `OmegaOneRationalLine.card_omegaOneRationalLine`,
   `OmegaOneRationalLine.not_countable_omegaOneRationalLine`): canonical order isomorphism
   $U^* \simeq_o U$ exchanging $u_\alpha$ with $-u_\alpha$, $q \in \mathbb{Q}(\alpha)$ with
   $-q \in \mathbb{Q}(-\alpha)$, and $q \in \mathbb{Q}(\mathrm{mid})$ with
   $-q \in \mathbb{Q}(\mathrm{mid})$, together with $\#U = \aleph_1$ and uncountability of $U$.
2. **Countable condensation of $U$**
   (`countableIntervalRel_omegaOneRationalLine`,
   `nonempty_countableCondensation_omegaOneRationalLine_orderIso_punit`, Proposition 3.5): every
   closed interval in $U$ is countable, so $U / {\sim_\omega} \simeq_o 1$.
3. **Countable condensation of suborders of $U$**
   (`subsingleton_countableCondensation_of_orderEmbedding`,
   `nonempty_countableCondensation_orderIso_punit_of_orderEmbedding`, Proposition 3.6): every
   linear order embedding into $U$ condenses to at most one equivalence class modulo $\sim_\omega$,
   and to `PUnit` when nonempty.
4. **Successor-interval partition embeddings into $U$**
   (`exists_orderEmbedding_Ici_uPos_zeroIdx_of_iUnion_Ico`,
   `nonempty_orderEmbedding_omegaOneRationalLine_of_iUnion_Ico`,
   `exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_iUnion_Ioc`,
   `nonempty_orderEmbedding_omegaOneRationalLine_of_iUnion_Ioc`, Propositions 3.12 and 3.15):
   any linear order $L$ with $L / {\sim_\omega} \simeq_o 1$ partitioned by half-open intervals
   $[x_\alpha, x_{\alpha + 1})$ along a strictly increasing $\omega_1$-sequence embeds into
   $[u_0, \infty) \subseteq U$, and dually a partition by $(x_{\alpha + 1}, x_\alpha]$ along a
   strictly decreasing $\omega_1$-sequence embeds into $(-\infty, -u_0] \subseteq U$.

## Main declarations

- `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso_toDual_uPos`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso_toDual_uNegOf`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso_toDual_qPos`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso_toDual_qNeg`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso_toDual_qMid`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso_symm_uPos`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso_symm_uNegOf`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso_symm_qPos`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso_symm_qNeg`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.dualOrderIso_symm_qMid`
- `Papers.«arxiv-2509.14614».OmegaOneRationalLine.card_omegaOneRationalLine`,
  `Papers.«arxiv-2509.14614».OmegaOneRationalLine.not_countable_omegaOneRationalLine`
- `Papers.«arxiv-2509.14614».countableIntervalRel_omegaOneRationalLine`,
  `Papers.«arxiv-2509.14614».nonempty_countableCondensation_omegaOneRationalLine_orderIso_punit`
- `Papers.«arxiv-2509.14614».subsingleton_countableCondensation_of_orderEmbedding`,
  `Papers.«arxiv-2509.14614».nonempty_countableCondensation_orderIso_punit_of_orderEmbedding`
- `Papers.«arxiv-2509.14614».exists_orderEmbedding_Ici_uPos_zeroIdx_of_iUnion_Ico`,
  `Papers.«arxiv-2509.14614».nonempty_orderEmbedding_omegaOneRationalLine_of_iUnion_Ico`,
  `Papers.«arxiv-2509.14614».exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_iUnion_Ioc`,
  `Papers.«arxiv-2509.14614».nonempty_orderEmbedding_omegaOneRationalLine_of_iUnion_Ioc`

## Source correspondence

- `CountableCondensationToArXiv3.tex` (`arXiv:2509.14614v1`,
  Section 3):
  - `\label{d: alternate rational long line}` — `OmegaOneRationalLine.dualOrderIso`,
    `OmegaOneRationalLine.card_omegaOneRationalLine`,
    `OmegaOneRationalLine.not_countable_omegaOneRationalLine`.
  - Proposition 3.5 (`\label{U condenses to 1 under cc}`) —
    `countableIntervalRel_omegaOneRationalLine`,
    `nonempty_countableCondensation_omegaOneRationalLine_orderIso_punit`.
  - Proposition 3.6 (`\label{things in U condense to 1 under cc}`) —
    `subsingleton_countableCondensation_of_orderEmbedding`,
    `nonempty_countableCondensation_orderIso_punit_of_orderEmbedding`.
  - Proposition 3.12 (`\label{L' embeds into U}`) —
    `exists_orderEmbedding_Ici_uPos_zeroIdx_of_iUnion_Ico`,
    `nonempty_orderEmbedding_omegaOneRationalLine_of_iUnion_Ico`.
  - Proposition 3.15 (`\label{L' embeds into U, reverse}`) —
    `exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_iUnion_Ioc`,
    `nonempty_orderEmbedding_omegaOneRationalLine_of_iUnion_Ioc`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_14614

open Cardinal Order PaperLib PaperLib.Order
open scoped Ordinal Papers.arxiv_2509_14614

universe u v

private theorem countable_rat : Countable ℚ :=
  Function.Injective.countable fun _ _ h ↦ Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

namespace OmegaOneRationalLine

/-! ### 1. Order-reversal self-duality and cardinality of $U$ -/

private abbrev OmegaOneNegPart : Type := ((ω₁ : Ordinal.{0}).ToType)ᵒᵈ ×ₗ (ℚ ⊕ₗ Unit)
private abbrev OmegaOnePosPart : Type := (ω₁ : Ordinal.{0}).ToType ×ₗ (Unit ⊕ₗ ℚ)
private abbrev OmegaOneRaw : Type := OmegaOneNegPart ⊕ₗ (ℚ ⊕ₗ OmegaOnePosPart)

private def unitDualOrderIso : Unitᵒᵈ ≃o Unit where
  toFun _ := ()
  invFun _ := OrderDual.toDual ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := iff_of_true trivial trivial

private def negRatOrderIso : ℚᵒᵈ ≃o ℚ where
  toFun q := -(OrderDual.ofDual q)
  invFun q := OrderDual.toDual (-q)
  left_inv q := OrderDual.rec (fun _ ↦ congrArg OrderDual.toDual (neg_neg _)) q
  right_inv q := neg_neg q
  map_rel_iff' {a b} := by
    change -(OrderDual.ofDual a) ≤ -(OrderDual.ofDual b) ↔ a ≤ b
    exact neg_le_neg_iff

private def prodLexDualOrderIso (α β : Type*) [Preorder α] [Preorder β] :
    (α ×ₗ β)ᵒᵈ ≃o αᵒᵈ ×ₗ βᵒᵈ where
  toFun x := toLex (OrderDual.toDual (ofLex (OrderDual.ofDual x)).1,
    OrderDual.toDual (ofLex (OrderDual.ofDual x)).2)
  invFun y := OrderDual.toDual (toLex (OrderDual.ofDual (ofLex y).1,
    OrderDual.ofDual (ofLex y).2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    change toLex (OrderDual.toDual (ofLex (OrderDual.ofDual x)).1,
        OrderDual.toDual (ofLex (OrderDual.ofDual x)).2) ≤
      toLex (OrderDual.toDual (ofLex (OrderDual.ofDual y)).1,
        OrderDual.toDual (ofLex (OrderDual.ofDual y)).2) ↔
      OrderDual.ofDual y ≤ OrderDual.ofDual x
    rw [Prod.Lex.le_iff, Prod.Lex.le_iff, ofLex_toLex, ofLex_toLex,
      OrderDual.toDual_lt_toDual, OrderDual.toDual_le_toDual]
    exact or_congr_right (and_congr_left' eq_comm)

private noncomputable def rawDualOrderIso : OmegaOneRawᵒᵈ ≃o OmegaOneRaw :=
  let unitSumRatDual : (Unit ⊕ₗ ℚ)ᵒᵈ ≃o (ℚ ⊕ₗ Unit) :=
    (OrderIso.sumLexDualAntidistrib Unit ℚ).trans
      (OrderIso.sumLexCongr negRatOrderIso unitDualOrderIso)
  let ratSumUnitDual : (ℚ ⊕ₗ Unit)ᵒᵈ ≃o (Unit ⊕ₗ ℚ) :=
    (OrderIso.sumLexDualAntidistrib ℚ Unit).trans
      (OrderIso.sumLexCongr unitDualOrderIso negRatOrderIso)
  let posPartDual : OmegaOnePosPartᵒᵈ ≃o OmegaOneNegPart :=
    (prodLexDualOrderIso _ _).trans
      (Prod.Lex.prodLexCongr (OrderIso.refl _) unitSumRatDual)
  let negPartDual : OmegaOneNegPartᵒᵈ ≃o OmegaOnePosPart :=
    (prodLexDualOrderIso _ _).trans
      (Prod.Lex.prodLexCongr (OrderIso.dualDual (ω₁ : Ordinal.{0}).ToType).symm ratSumUnitDual)
  (OrderIso.sumLexDualAntidistrib OmegaOneNegPart (ℚ ⊕ₗ OmegaOnePosPart)).trans <|
    (OrderIso.sumLexCongr (OrderIso.sumLexDualAntidistrib ℚ OmegaOnePosPart)
      (OrderIso.refl _)).trans <|
      (OrderIso.sumLexAssoc _ _ _).trans <|
        OrderIso.sumLexCongr posPartDual (OrderIso.sumLexCongr negRatOrderIso negPartDual)

/-- Canonical order-reversing self-duality isomorphism $U^* \simeq_o U$ exchanging $u_\alpha$ with
$-u_\alpha$, $q \in \mathbb{Q}(\alpha)$ with $-q \in \mathbb{Q}(-\alpha)$, and
$q \in \mathbb{Q}(\mathrm{mid})$ with $-q \in \mathbb{Q}(\mathrm{mid})$. -/
noncomputable def dualOrderIso : OmegaOneRationalLineᵒᵈ ≃o OmegaOneRationalLine :=
  rawDualOrderIso

@[simp, grind =]
theorem dualOrderIso_toDual_uPos (α : (ω₁ : Ordinal.{0}).ToType) :
    dualOrderIso (OrderDual.toDual (uPos α)) = uNegOf α := Eq.symm rfl

@[simp, grind =]
theorem dualOrderIso_toDual_uNegOf (α : (ω₁ : Ordinal.{0}).ToType) :
    dualOrderIso (OrderDual.toDual (uNegOf α)) = uPos α := Eq.symm rfl

@[simp, grind =]
theorem dualOrderIso_toDual_qPos (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) :
    dualOrderIso (OrderDual.toDual (qPos α q)) = qNeg α (-q) := Eq.symm rfl

@[simp, grind =]
theorem dualOrderIso_toDual_qNeg (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) :
    dualOrderIso (OrderDual.toDual (qNeg α q)) = qPos α (-q) := Eq.symm rfl

@[simp, grind =]
theorem dualOrderIso_toDual_qMid (q : ℚ) :
    dualOrderIso (OrderDual.toDual (qMid q)) = qMid (-q) := Eq.symm rfl

@[simp, grind =]
theorem dualOrderIso_symm_uPos (α : (ω₁ : Ordinal.{0}).ToType) :
    dualOrderIso.symm (uPos α) = OrderDual.toDual (uNegOf α) :=
  dualOrderIso.symm_apply_eq.mpr (dualOrderIso_toDual_uNegOf α).symm

@[simp, grind =]
theorem dualOrderIso_symm_uNegOf (α : (ω₁ : Ordinal.{0}).ToType) :
    dualOrderIso.symm (uNegOf α) = OrderDual.toDual (uPos α) :=
  dualOrderIso.symm_apply_eq.mpr (dualOrderIso_toDual_uPos α).symm

@[simp, grind =]
theorem dualOrderIso_symm_qPos (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) :
    dualOrderIso.symm (qPos α q) = OrderDual.toDual (qNeg α (-q)) := by
  rw [dualOrderIso.symm_apply_eq, dualOrderIso_toDual_qNeg, neg_neg]

@[simp, grind =]
theorem dualOrderIso_symm_qNeg (α : (ω₁ : Ordinal.{0}).ToType) (q : ℚ) :
    dualOrderIso.symm (qNeg α q) = OrderDual.toDual (qPos α (-q)) := by
  rw [dualOrderIso.symm_apply_eq, dualOrderIso_toDual_qPos, neg_neg]

@[simp, grind =]
theorem dualOrderIso_symm_qMid (q : ℚ) :
    dualOrderIso.symm (qMid q) = OrderDual.toDual (qMid (-q)) := by
  rw [dualOrderIso.symm_apply_eq, dualOrderIso_toDual_qMid, neg_neg]

/-- The $\omega_1$-lengthened rational line $U$ has cardinality $\aleph_1$. -/
theorem card_omegaOneRationalLine : #OmegaOneRationalLine = Cardinal.aleph 1 := by
  have : Countable ℚ := countable_rat
  have hIdx : #(ω₁ : Ordinal.{0}).ToType = ℵ₁ := by
    rw [Cardinal.mk_toType, Ordinal.card_omega]
  have hAleph : ℵ₀ ≤ (ℵ₁ : Cardinal.{0}) := Cardinal.aleph0_le_aleph 1
  have hRat : #ℚ ≤ ℵ₁ := Cardinal.mk_le_aleph0.trans hAleph
  have hUnit : #Unit ≤ ℵ₁ := by
    rw [Cardinal.mk_unit]
    exact Cardinal.one_le_aleph0.trans hAleph
  apply le_antisymm
  · have eRaw : OmegaOneRationalLine ≃
        (((ω₁ : Ordinal.{0}).ToType × (ℚ ⊕ Unit)) ⊕
          (ℚ ⊕ ((ω₁ : Ordinal.{0}).ToType × (Unit ⊕ ℚ)))) :=
      (Equiv.refl OmegaOneRaw).trans <| ofLex.trans <| Equiv.sumCongr
        (ofLex.trans (Equiv.prodCongr OrderDual.ofDual ofLex))
        (ofLex.trans (Equiv.sumCongr (Equiv.refl ℚ)
          (ofLex.trans (Equiv.prodCongr (Equiv.refl _) ofLex))))
    rw [Cardinal.mk_congr eRaw]
    simp only [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id, hIdx]
    have hQU : #ℚ + #Unit ≤ ℵ₁ := Cardinal.add_le_of_le hAleph hRat hUnit
    have hUQ : #Unit + #ℚ ≤ ℵ₁ := Cardinal.add_le_of_le hAleph hUnit hRat
    have hNeg : ℵ₁ * (#ℚ + #Unit) ≤ ℵ₁ := Cardinal.mul_le_of_le hAleph le_rfl hQU
    have hPos : ℵ₁ * (#Unit + #ℚ) ≤ ℵ₁ := Cardinal.mul_le_of_le hAleph le_rfl hUQ
    exact Cardinal.add_le_of_le hAleph hNeg (Cardinal.add_le_of_le hAleph hRat hPos)
  · rw [← hIdx]
    exact Cardinal.mk_le_of_injective uPos.injective

/-- The $\omega_1$-lengthened rational line $U$ is uncountable. -/
theorem not_countable_omegaOneRationalLine : ¬ Countable OmegaOneRationalLine := by
  intro h
  have hle : #OmegaOneRationalLine ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [card_omegaOneRationalLine] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

end OmegaOneRationalLine

/-! ### 2. Countable condensation of $U$ and its suborders (Propositions 3.5 and 3.6) -/

private theorem countable_Iic_omegaOneToType (β : (ω₁ : Ordinal.{0}).ToType) :
    (Set.Iic β).Countable := by
  let b : Set.Iio (ω₁ : Ordinal.{0}) := Ordinal.ToType.mk.symm β
  have hcnt : (insert b.1 (Set.Iio b.1)).Countable :=
    (Cardinal.countable_Iio_of_lt_omega_one b.2).insert b.1
  have hinj : Function.Injective (fun γ : (ω₁ : Ordinal.{0}).ToType ↦
      (Ordinal.ToType.mk.symm γ).1) :=
    Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective
  have hsub : Set.Iic β ⊆ (fun γ : (ω₁ : Ordinal.{0}).ToType ↦
      (Ordinal.ToType.mk.symm γ).1) ⁻¹' insert b.1 (Set.Iio b.1) := by
    intro γ hγ
    have hle : (Ordinal.ToType.mk.symm γ).1 ≤ b.1 :=
      Subtype.mk_le_mk.mp (Ordinal.ToType.mk.symm.le_iff_le.mpr hγ)
    exact eq_or_lt_of_le hle
  exact (hcnt.preimage hinj).mono hsub

private theorem countableIntervalRel_uPos_zeroIdx_uPos (β : (ω₁ : Ordinal.{0}).ToType) :
    CountableIntervalRel
      (OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx)
      (OmegaOneRationalLine.uPos β) := by
  have : Countable ℚ := countable_rat
  rw [countableIntervalRel_iff_Icc
    (OmegaOneRationalLine.uPos.le_iff_le.mpr (OmegaOneRationalLine.zeroIdx_le β))]
  have hsub : Set.Icc (OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx)
      (OmegaOneRationalLine.uPos β) ⊆
      ⋃ α : ↥(Set.Iic β), insert (OmegaOneRationalLine.uPos α.1)
        (Set.range (OmegaOneRationalLine.qPos α.1)) := by
    intro z ⟨hz_lo, hz_hi⟩
    have hz_ray : z ∈ Set.Ici (OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx) := hz_lo
    rw [OmegaOneRationalLine.Ici_uPos_zeroIdx_eq_iUnion, Set.mem_iUnion] at hz_ray
    obtain ⟨α, hα⟩ := hz_ray
    have hαβ : α ≤ β := by
      rcases hα with rfl | ⟨q, rfl⟩
      · exact OmegaOneRationalLine.uPos.le_iff_le.mp hz_hi
      · exact OmegaOneRationalLine.uPos.le_iff_le.mp
          ((OmegaOneRationalLine.uPos_lt_qPos α q).le.trans hz_hi)
    exact Set.mem_iUnion.mpr ⟨⟨α, hαβ⟩, hα⟩
  have : Countable ↥(Set.Iic β) := Set.countable_coe_iff.mpr (countable_Iic_omegaOneToType β)
  exact (Set.countable_iUnion fun α : ↥(Set.Iic β) ↦
    (Set.countable_range (OmegaOneRationalLine.qPos α.1)).insert _).mono hsub

private theorem countableIntervalRel_to_uPos_zeroIdx (x : OmegaOneRationalLine) :
    CountableIntervalRel x (OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx) := by
  have hmid_cnt : CountableIntervalRel
      (OmegaOneRationalLine.uNegOf OmegaOneRationalLine.zeroIdx)
      (OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx) := by
    rw [countableIntervalRel_iff_Icc
      (OmegaOneRationalLine.uNegOf_lt_uPos _ _).le]
    exact OmegaOneRationalLine.countable_Icc_uNegOf_uPos_zeroIdx
  induction x using OmegaOneRationalLine.cases_on with
  | huPos β =>
    exact countableIntervalRel_symm (countableIntervalRel_uPos_zeroIdx_uPos β)
  | hqPos β q =>
    have h1 : CountableIntervalRel
        (OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx)
        (OmegaOneRationalLine.qPos β q) := by
      have hle1 : OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx ≤
          OmegaOneRationalLine.qPos β q :=
        (OmegaOneRationalLine.uPos.le_iff_le.mpr (OmegaOneRationalLine.zeroIdx_le β)).trans
          (OmegaOneRationalLine.uPos_lt_qPos β q).le
      have hle2 : OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx ≤
          OmegaOneRationalLine.uPos (Order.succ β) :=
        OmegaOneRationalLine.uPos.le_iff_le.mpr (OmegaOneRationalLine.zeroIdx_le _)
      rw [countableIntervalRel_iff_Icc hle1]
      exact ((countableIntervalRel_iff_Icc hle2).mp
        (countableIntervalRel_uPos_zeroIdx_uPos (Order.succ β))).mono
        (Set.Icc_subset_Icc_right (OmegaOneRationalLine.qPos_lt_uPos_succ β q).le)
    exact countableIntervalRel_symm h1
  | huNeg β =>
    have hneg : CountableIntervalRel (OmegaOneRationalLine.uNegOf β)
        (OmegaOneRationalLine.uNegOf OmegaOneRationalLine.zeroIdx) := by
      have hpos := countableIntervalRel_uPos_zeroIdx_uPos β
      rw [← OmegaOneRationalLine.dualOrderIso.symm.countableIntervalRel_iff] at hpos
      rw [OmegaOneRationalLine.dualOrderIso_symm_uPos,
        OmegaOneRationalLine.dualOrderIso_symm_uPos, countableIntervalRel_toDual_iff] at hpos
      exact countableIntervalRel_symm hpos
    exact countableIntervalRel_trans hneg hmid_cnt
  | hqNeg β q =>
    have hpos_s := countableIntervalRel_uPos_zeroIdx_uPos (Order.succ β)
    rw [← OmegaOneRationalLine.dualOrderIso.symm.countableIntervalRel_iff,
      OmegaOneRationalLine.dualOrderIso_symm_uPos,
      OmegaOneRationalLine.dualOrderIso_symm_uPos, countableIntervalRel_toDual_iff] at hpos_s
    have hle_s : OmegaOneRationalLine.uNegOf (Order.succ β) ≤
        OmegaOneRationalLine.uNegOf OmegaOneRationalLine.zeroIdx :=
      OmegaOneRationalLine.uNegOf_le_uNegOf_iff.mpr (OmegaOneRationalLine.zeroIdx_le _)
    have hle_q : OmegaOneRationalLine.qNeg β q ≤
        OmegaOneRationalLine.uNegOf OmegaOneRationalLine.zeroIdx :=
      (OmegaOneRationalLine.qNeg_lt_uNegOf β q).le.trans
        (OmegaOneRationalLine.uNegOf_le_uNegOf_iff.mpr (OmegaOneRationalLine.zeroIdx_le β))
    have hneg_q : CountableIntervalRel (OmegaOneRationalLine.qNeg β q)
        (OmegaOneRationalLine.uNegOf OmegaOneRationalLine.zeroIdx) := by
      rw [countableIntervalRel_iff_Icc hle_q]
      exact ((countableIntervalRel_iff_Icc hle_s).mp (countableIntervalRel_symm hpos_s)).mono
        (Set.Icc_subset_Icc_left (OmegaOneRationalLine.uNegOf_succ_lt_qNeg β q).le)
    exact countableIntervalRel_trans hneg_q hmid_cnt
  | hqMid q =>
    have hle_q : OmegaOneRationalLine.qMid q ≤
        OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx :=
      (OmegaOneRationalLine.qMid_lt_uPos_zeroIdx q).le
    rw [countableIntervalRel_iff_Icc hle_q]
    exact OmegaOneRationalLine.countable_Icc_uNegOf_uPos_zeroIdx.mono
      (Set.Icc_subset_Icc_left (OmegaOneRationalLine.uNegOf_zeroIdx_lt_qMid q).le)

/-- **Proposition 3.5** (`\label{U condenses to 1 under cc}`): every pair of points in the
$\omega_1$-lengthened rational line $U$ has a countable closed interval between them. -/
theorem countableIntervalRel_omegaOneRationalLine (x y : OmegaOneRationalLine) :
    CountableIntervalRel x y :=
  countableIntervalRel_trans (countableIntervalRel_to_uPos_zeroIdx x)
    (countableIntervalRel_symm (countableIntervalRel_to_uPos_zeroIdx y))

/-- **Proposition 3.5** (`\label{U condenses to 1 under cc}`): the countable condensation quotient
of the $\omega_1$-lengthened rational line $U$ is order-isomorphic to the one-element linear order
`PUnit`. -/
theorem nonempty_countableCondensation_omegaOneRationalLine_orderIso_punit :
    Nonempty (CountableCondensation OmegaOneRationalLine ≃o PUnit.{v + 1}) :=
  nonempty_countableCondensation_orderIso_punit_iff.mpr
    ⟨inferInstance, countableIntervalRel_omegaOneRationalLine⟩

/-- **Proposition 3.6** (`\label{things in U condense to 1 under cc}`): every linear order
admitting an order embedding into `OmegaOneRationalLine` has at most one equivalence class
under the countable condensation. -/
theorem subsingleton_countableCondensation_of_orderEmbedding {L : Type u} [LinearOrder L]
    (h : Nonempty (L ↪o OmegaOneRationalLine)) :
    Subsingleton (CountableCondensation L) := by
  obtain ⟨f⟩ := h
  have : Subsingleton (CountableCondensation OmegaOneRationalLine) :=
    subsingleton_countableCondensation_iff.mpr countableIntervalRel_omegaOneRationalLine
  exact f.countableCondensationMap.injective.subsingleton

/-- **Proposition 3.6** (`\label{things in U condense to 1 under cc}`): every nonempty linear
order admitting an order embedding into `OmegaOneRationalLine` condenses to `PUnit` modulo the
countable condensation. -/
theorem nonempty_countableCondensation_orderIso_punit_of_orderEmbedding {L : Type u}
    [LinearOrder L] [Nonempty L] (h : Nonempty (L ↪o OmegaOneRationalLine)) :
    Nonempty (CountableCondensation L ≃o PUnit.{v + 1}) := by
  have hsub := subsingleton_countableCondensation_of_orderEmbedding h
  exact nonempty_countableCondensation_orderIso_punit_iff.mpr
    ⟨inferInstance, subsingleton_countableCondensation_iff.mp hsub⟩

/-! ### 3. Embeddings into $U$ from successor-interval partitions (Propositions 3.12 and 3.15) -/

/-- **Proposition 3.12** (`\label{L' embeds into U}`): if `CountableCondensation L` is isomorphic
to `PUnit` and `L` is covered by the half-open successor intervals `[x α, x (succ α))` of an order
embedding `x : (ω₁ : Ordinal.{u}).ToType ↪o L`, then `L` embeds into the upper ray `[u_0, ∞)` of
`OmegaOneRationalLine`. -/
theorem exists_orderEmbedding_Ici_uPos_zeroIdx_of_iUnion_Ico {L : Type u} [LinearOrder L]
    (hcc : Nonempty (CountableCondensation L ≃o PUnit.{v + 1}))
    {x : (ω₁ : Ordinal.{u}).ToType ↪o L}
    (hcov : (⋃ α : (ω₁ : Ordinal.{u}).ToType, Set.Ico (x α) (x (Order.succ α))) = Set.univ) :
    ∃ f : L ↪o OmegaOneRationalLine,
      ∀ l : L, OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx ≤ f l := by
  classical
  have hrel : ∀ a b : L, CountableIntervalRel a b :=
    (nonempty_countableCondensation_orderIso_punit_iff.mp hcc).2
  let x' : (ω₁ : Ordinal.{0}).ToType ↪o L :=
    omegaOneToTypeOrderIso.{u}.symm.toOrderEmbedding.trans x
  have hx'_succ : ∀ α : (ω₁ : Ordinal.{0}).ToType,
      x' (Order.succ α) = x (Order.succ (omegaOneToTypeOrderIso.{u}.symm α)) := fun α ↦ by
    change x (omegaOneToTypeOrderIso.{u}.symm (Order.succ α)) = _
    rw [omegaOneToTypeOrderIso_symm_succ]
  have hcov' : ∀ l : L, ∃ α : (ω₁ : Ordinal.{0}).ToType,
      l ∈ Set.Ico (x' α) (x' (Order.succ α)) := fun l ↦ by
    have hl : l ∈ ⋃ β : (ω₁ : Ordinal.{u}).ToType, Set.Ico (x β) (x (Order.succ β)) :=
      hcov.symm ▸ Set.mem_univ l
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.mp hl
    refine ⟨omegaOneToTypeOrderIso.{u} β, ?_⟩
    rw [hx'_succ]
    simpa only [x', RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding, Function.comp_apply,
      OrderIso.symm_apply_apply] using hβ
  have hidx_le : ∀ {l m : L} {α β : (ω₁ : Ordinal.{0}).ToType},
      l ∈ Set.Ico (x' α) (x' (Order.succ α)) →
      m ∈ Set.Ico (x' β) (x' (Order.succ β)) → l ≤ m → α ≤ β := by
    intro l m α β hl hm hlm
    by_contra! hβα
    have hle : x' (Order.succ β) ≤ x' α := x'.le_iff_le.mpr (Order.succ_le_of_lt hβα)
    exact not_lt_of_ge (hle.trans (hl.1.trans hlm)) hm.2
  have hcnt : ∀ α : (ω₁ : Ordinal.{0}).ToType,
      Countable ↥(Set.Ioo (x' α) (x' (Order.succ α))) := fun α ↦ by
    have hle : x' α ≤ x' (Order.succ α) := x'.le_iff_le.mpr (Order.le_succ α)
    have hIcc : (Set.Icc (x' α) (x' (Order.succ α))).Countable :=
      (countableIntervalRel_iff_Icc hle).mp (hrel (x' α) (x' (Order.succ α)))
    exact Set.countable_coe_iff.mpr (hIcc.mono Set.Ioo_subset_Icc_self)
  let g : ∀ α : (ω₁ : Ordinal.{0}).ToType, ↥(Set.Ioo (x' α) (x' (Order.succ α))) ↪o ℚ :=
    fun α ↦
      have : Countable ↥(Set.Ioo (x' α) (x' (Order.succ α))) := hcnt α
      Classical.choice (embedding_from_countable_to_dense
        ↥(Set.Ioo (x' α) (x' (Order.succ α))) ℚ)
  let step : ∀ (α : (ω₁ : Ordinal.{0}).ToType) (l : L),
      l ∈ Set.Ico (x' α) (x' (Order.succ α)) → OmegaOneRationalLine :=
    fun α l hα ↦
      if hl : l = x' α then
        OmegaOneRationalLine.uPos α
      else
        OmegaOneRationalLine.qPos α (g α ⟨l, lt_of_le_of_ne hα.1 (Ne.symm hl), hα.2⟩)
  have hstep_bounds : ∀ (α : (ω₁ : Ordinal.{0}).ToType) (l : L)
      (hα : l ∈ Set.Ico (x' α) (x' (Order.succ α))),
      OmegaOneRationalLine.uPos α ≤ step α l hα ∧
        step α l hα < OmegaOneRationalLine.uPos (Order.succ α) := by
    intro α l hα
    dsimp only [step]
    split_ifs with hl
    · exact ⟨le_rfl, OmegaOneRationalLine.uPos.lt_iff_lt.mpr (Order.lt_succ α)⟩
    · exact ⟨(OmegaOneRationalLine.uPos_lt_qPos α _).le,
        OmegaOneRationalLine.qPos_lt_uPos_succ α _⟩
  have hstep_lt : ∀ {l m : L} (hlm : l < m) {α β : (ω₁ : Ordinal.{0}).ToType}
      (hα : l ∈ Set.Ico (x' α) (x' (Order.succ α)))
      (hβ : m ∈ Set.Ico (x' β) (x' (Order.succ β))),
      step α l hα < step β m hβ := by
    intro l m hlm α β hα hβ
    rcases eq_or_lt_of_le (hidx_le hα hβ hlm.le) with rfl | hlt
    · dsimp only [step]
      split_ifs with hl_eq hm_eq hm_eq'
      · exact absurd (hl_eq ▸ hlm) (hm_eq ▸ lt_irrefl _)
      · exact OmegaOneRationalLine.uPos_lt_qPos α _
      · exact absurd (hm_eq' ▸ hlm) (not_lt_of_ge hα.1)
      · exact (OmegaOneRationalLine.qPos α).lt_iff_lt.mpr ((g α).lt_iff_lt.mpr hlm)
    · have hFl_hi : step α l hα < OmegaOneRationalLine.uPos (Order.succ α) :=
        (hstep_bounds α l hα).2
      have hsucc_le : OmegaOneRationalLine.uPos (Order.succ α) ≤ OmegaOneRationalLine.uPos β :=
        OmegaOneRationalLine.uPos.le_iff_le.mpr (Order.succ_le_of_lt hlt)
      exact hFl_hi.trans_le (hsucc_le.trans (hstep_bounds β m hβ).1)
  let F : L → OmegaOneRationalLine := fun l ↦
    step (Classical.choose (hcov' l)) l (Classical.choose_spec (hcov' l))
  have hF_strictMono : StrictMono F := fun l m hlm ↦
    hstep_lt hlm (Classical.choose_spec (hcov' l)) (Classical.choose_spec (hcov' m))
  refine ⟨OrderEmbedding.ofStrictMono F hF_strictMono, fun l ↦ ?_⟩
  simp only [OrderEmbedding.coe_ofStrictMono, F]
  exact (OmegaOneRationalLine.uPos.le_iff_le.mpr
    (OmegaOneRationalLine.zeroIdx_le (Classical.choose (hcov' l)))).trans
    (hstep_bounds (Classical.choose (hcov' l)) l (Classical.choose_spec (hcov' l))).1

/-- **Proposition 3.12** (`\label{L' embeds into U}`): if `CountableCondensation L` is isomorphic
to `PUnit` and `L` admits a cofinal strictly increasing $\omega_1$-sequence whose successor
intervals `[x α, x (succ α))` cover `L`, then `L` is order-isomorphic to a suborder of
`OmegaOneRationalLine`. -/
theorem nonempty_orderEmbedding_omegaOneRationalLine_of_iUnion_Ico {L : Type u} [LinearOrder L]
    (hcc : Nonempty (CountableCondensation L ≃o PUnit.{v + 1}))
    (hx : ∃ x : (ω₁ : Ordinal.{u}).ToType ↪o L,
      IsCofinal (Set.range x) ∧
        (⋃ α : (ω₁ : Ordinal.{u}).ToType, Set.Ico (x α) (x (Order.succ α))) = Set.univ) :
    Nonempty (L ↪o OmegaOneRationalLine) := by
  obtain ⟨x, _, hcov⟩ := hx
  obtain ⟨f, _⟩ := exists_orderEmbedding_Ici_uPos_zeroIdx_of_iUnion_Ico (x := x) hcc hcov
  exact ⟨f⟩

/-- **Proposition 3.15** (`\label{L' embeds into U, reverse}`): if `CountableCondensation L` is
isomorphic to `PUnit` and `L` is covered by the half-open predecessor intervals
`(x (succ α), x α]` of a strictly decreasing $\omega_1$-sequence
`x : (ω₁ : Ordinal.{u}).ToType → L`, then `L` embeds into the lower ray `(-∞, -u_0]` of
`OmegaOneRationalLine`. -/
theorem exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_iUnion_Ioc {L : Type u} [LinearOrder L]
    (hcc : Nonempty (CountableCondensation L ≃o PUnit.{v + 1}))
    {x : (ω₁ : Ordinal.{u}).ToType → L} (hanti : StrictAnti x)
    (hcov : (⋃ α : (ω₁ : Ordinal.{u}).ToType, Set.Ioc (x (Order.succ α)) (x α)) = Set.univ) :
    ∃ f : L ↪o OmegaOneRationalLine,
      ∀ l : L, f l ≤ OmegaOneRationalLine.uNegOf OmegaOneRationalLine.zeroIdx := by
  have hcc_dual : Nonempty (CountableCondensation Lᵒᵈ ≃o PUnit.{1}) := by
    rw [nonempty_countableCondensation_orderIso_punit_iff] at hcc ⊢
    refine ⟨⟨OrderDual.toDual hcc.1.some⟩, fun a b ↦ ?_⟩
    exact (countableIntervalRel_toDual_iff
      (x := OrderDual.ofDual a) (y := OrderDual.ofDual b)).mpr
      (hcc.2 (OrderDual.ofDual a) (OrderDual.ofDual b))
  let xDual : (ω₁ : Ordinal.{u}).ToType ↪o Lᵒᵈ :=
    OrderEmbedding.ofStrictMono (fun α ↦ OrderDual.toDual (x α)) hanti
  have hcov_dual :
      (⋃ α : (ω₁ : Ordinal.{u}).ToType,
        Set.Ico (xDual α) (xDual (Order.succ α))) = Set.univ := by
    ext d
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hd : OrderDual.ofDual d ∈
        ⋃ α : (ω₁ : Ordinal.{u}).ToType, Set.Ioc (x (Order.succ α)) (x α) :=
      hcov.symm ▸ Set.mem_univ _
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hd
    exact Set.mem_iUnion.mpr ⟨α, hα.2, hα.1⟩
  obtain ⟨fDual, hfDual⟩ :=
    exists_orderEmbedding_Ici_uPos_zeroIdx_of_iUnion_Ico hcc_dual hcov_dual
  let f : L ↪o OmegaOneRationalLine :=
    OrderEmbedding.ofStrictMono
      (fun l ↦ OmegaOneRationalLine.dualOrderIso (OrderDual.toDual (fDual (OrderDual.toDual l))))
      fun a b hab ↦ OmegaOneRationalLine.dualOrderIso.lt_iff_lt.mpr
        (OrderDual.toDual_lt_toDual.mpr
          (fDual.lt_iff_lt.mpr (OrderDual.toDual_lt_toDual.mpr hab)))
  refine ⟨f, fun l ↦ ?_⟩
  have hge : OrderDual.toDual (fDual (OrderDual.toDual l)) ≤
      OrderDual.toDual (OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx) :=
    OrderDual.toDual_le_toDual.mpr (hfDual (OrderDual.toDual l))
  have hle := OmegaOneRationalLine.dualOrderIso.monotone hge
  rwa [OmegaOneRationalLine.dualOrderIso_toDual_uPos] at hle

/-- **Proposition 3.15** (`\label{L' embeds into U, reverse}`): if `CountableCondensation L` is
isomorphic to `PUnit` and `L` admits a coinitial strictly decreasing $\omega_1$-sequence whose
intervals `(x (succ α), x α]` cover `L`, then `L` is order-isomorphic to a suborder of
`OmegaOneRationalLine`. -/
theorem nonempty_orderEmbedding_omegaOneRationalLine_of_iUnion_Ioc {L : Type u} [LinearOrder L]
    (hcc : Nonempty (CountableCondensation L ≃o PUnit.{v + 1}))
    (hx : ∃ x : (ω₁ : Ordinal.{u}).ToType → L,
      StrictAnti x ∧ IsCoinitial (Set.range x) ∧
        (⋃ α : (ω₁ : Ordinal.{u}).ToType, Set.Ioc (x (Order.succ α)) (x α)) = Set.univ) :
    Nonempty (L ↪o OmegaOneRationalLine) := by
  obtain ⟨x, hanti, _, hcov⟩ := hx
  obtain ⟨f, _⟩ := exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_iUnion_Ioc (x := x) hcc hanti hcov
  exact ⟨f⟩

end Papers.arxiv_2509_14614
