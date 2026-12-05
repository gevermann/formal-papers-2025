module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown and Ricardo Suárez,
"The countable condensation on linear orders", arXiv:2509.14614 (v1),
https://arxiv.org/abs/2509.14614. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2509_14614.CofinalExtensions
public import Papers.arxiv_2509_14614.CondensesToOne
public import Papers.arxiv_2509_14614.Preliminaries
public import Papers.arxiv_2509_14614.RationalLongLine
public import Papers.arxiv_2509_14614.RationalLongLineCondensation

import Mathlib.Data.Rat.Encodable

/-!
# Universality of the $\omega_1$-Lengthened Rational Line and Characterization of Right Identities

This module establishes the main universality theorem of Section 3 and the five-way characterization
of right identities for multiplication modulo the countable condensation from Section 4 of Jennifer
Brown and Ricardo Suárez, *The countable condensation on linear orders* (`arXiv:2509.14614v1`),
inside `namespace Papers.«arxiv-2509.14614»`:

1. **Bounded-endpoint embeddings of uncountable chains condensing to $1$**
   (`Papers.«arxiv-2509.14614».exists_orderEmbedding_Ici_uPos_zeroIdx_of_isBot_of_cof_eq_aleph_one`,
   `nonempty_orderEmbedding_omegaOneRationalLine_of_isBot_of_cof_eq_aleph_one`,
   `exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_isTop_of_cof_dual_eq_aleph_one`,
   `nonempty_orderEmbedding_omegaOneRationalLine_of_isTop_of_cof_dual_eq_aleph_one`, together with
   the unconditional joint-hypothesis witnesses
   `Papers.«arxiv-2509.14614».witness_isBot_countableCondensation_punit_cof_aleph_one` and
   `Papers.«arxiv-2509.14614».witness_isTop_countableCondensation_punit_cof_dual_aleph_one`):
   every linear order $L$ with a first element, $L / {\sim_\omega} \cong 1$, and
   $\mathrm{cf}(L) = \aleph_1$ embeds into the upper ray $[u_0, \infty)$ of the
   $\omega_1$-lengthened rational line $U$, and dually every linear order $L$ with a last element,
   $L / {\sim_\omega} \cong 1$, and $\mathrm{cf}^*(L) = \aleph_1$ embeds into $(-\infty, -u_0]$.
2. **Universality of $U$ for linear orders condensing to $1$**
   (`Papers.«arxiv-2509.14614».subsingleton_countableCondensation_iff_orderEmbedding`,
   `Papers.«arxiv-2509.14614».nonempty_countableCondensation_orderIso_punit_iff_orderEmbedding`):
   a nonempty linear order $L$ satisfies $L / {\sim_\omega} \cong 1$ if and only if $L$ embeds
   order-isomorphically into $U$ (`Papers.«arxiv-2509.14614».OmegaOneRationalLine`), and a
   general (possibly empty) linear order $L$ has at most one equivalence class modulo $\sim_\omega$
   if and only if $L$ embeds into $U$.
3. **Characterization of right identities modulo $\sim_\omega$**
   (`Papers.«arxiv-2509.14614».countableCondensationProdLexOrderIsoOfNoCountableTailOrHead`,
   `Papers.«arxiv-2509.14614».rightIdentity_countableCondensation_tfae`,
   `Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_orderIso_iff`):
   five-way equivalence characterizing linear orders $L$ satisfying
   $(M \times_{\mathrm{lex}} L) / {\sim_\omega} \cong M$ for all linear orders $M$ as the
   uncountable suborders of $U$.

## Main declarations

- `Papers.«arxiv-2509.14614».exists_orderEmbedding_Ici_uPos_zeroIdx_of_isBot_of_cof_eq_aleph_one`,
  `nonempty_orderEmbedding_omegaOneRationalLine_of_isBot_of_cof_eq_aleph_one`
- `Papers.«arxiv-2509.14614».witness_isBot_countableCondensation_punit_cof_aleph_one`
- `exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_isTop_of_cof_dual_eq_aleph_one`,
  `nonempty_orderEmbedding_omegaOneRationalLine_of_isTop_of_cof_dual_eq_aleph_one`
- `Papers.«arxiv-2509.14614».witness_isTop_countableCondensation_punit_cof_dual_aleph_one`
- `Papers.«arxiv-2509.14614».subsingleton_countableCondensation_iff_orderEmbedding`,
  `Papers.«arxiv-2509.14614».nonempty_countableCondensation_orderIso_punit_iff_orderEmbedding`
- `Papers.«arxiv-2509.14614».countableIntervalRel_prodLex_iff_of_no_countable_tail_or_head`,
  `Papers.«arxiv-2509.14614».countableCondensationProdLexOrderIsoOfNoCountableTailOrHead`,
  `Papers.«arxiv-2509.14614».countableCondensationProdLexOrderIsoOfNoCountableTailOrHead_mk`,
  `Papers.«arxiv-2509.14614».rightIdentity_countableCondensation_tfae`,
  `Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_orderIso_iff`

## Source correspondence

- `CountableCondensationToArXiv3.tex` (`arXiv:2509.14614v1`):
  - Section 3 (`\label{s: universal set for cc}`, lines 393–434):
    - Proposition 3.9 (`\label{L embeds into U, case cf(L)=omega1 with first element}`):
      `exists_orderEmbedding_Ici_uPos_zeroIdx_of_isBot_of_cof_eq_aleph_one`,
      `nonempty_orderEmbedding_omegaOneRationalLine_of_isBot_of_cof_eq_aleph_one`.
    - Proposition 3.12 (`\label{L embeds into U, case cf*(L)=omega1 with last element}`):
      `exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_isTop_of_cof_dual_eq_aleph_one`,
      `nonempty_orderEmbedding_omegaOneRationalLine_of_isTop_of_cof_dual_eq_aleph_one`.
    - Theorem 3.13 (`\label{main result, universal set}`):
      `Papers.«arxiv-2509.14614».subsingleton_countableCondensation_iff_orderEmbedding`,
      `nonempty_countableCondensation_orderIso_punit_iff_orderEmbedding`.
  - Section 4
    (`\label{s: The universal set U and multiplication modulo the countable condensation}`,
    lines 487–514):
    - Theorem 4.5 (`\label{TFAE for right identity mod cc}`):
      `Papers.«arxiv-2509.14614».countableIntervalRel_prodLex_iff_of_no_countable_tail_or_head`,
      `Papers.«arxiv-2509.14614».countableCondensationProdLexOrderIsoOfNoCountableTailOrHead`,
      `Papers.«arxiv-2509.14614».rightIdentity_countableCondensation_tfae`,
      `Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_orderIso_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_14614

open Cardinal Order PaperLib PaperLib.Order
open scoped Ordinal Papers.arxiv_2509_14614

universe u v w

/-! ### 1. Embeddings into rays of $U$ for bounded-endpoint chains of cofinality $\aleph_1$ -/

private theorem cof_le_one_of_isTop {α : Type u} [LinearOrder α] {t : α} (ht : IsTop t) :
    Order.cof α ≤ 1 := by
  have hcof : IsCofinal ({t} : Set α) := fun a ↦ ⟨t, rfl, ht a⟩
  exact (Order.cof_le hcof).trans_eq (Cardinal.mk_singleton t)

private theorem not_countable_omega_one_toType :
    ¬ Countable (ω₁ : Ordinal.{u}).ToType := by
  intro h
  have hle : #(ω₁ : Ordinal.{u}).ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_toType, Ordinal.card_omega] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge hle

/-- If `L` has a least element, condenses to `1` modulo the countable condensation, and satisfies
`Order.cof L = ℵ₁`, then `L` embeds order-isomorphically into the upper ray `[u_0, ∞)` of
`Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
theorem exists_orderEmbedding_Ici_uPos_zeroIdx_of_isBot_of_cof_eq_aleph_one
    {L : Type u} [LinearOrder L]
    (hfirst : ∃ b : L, IsBot b)
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    (hcof : Order.cof L = Cardinal.aleph 1) :
    ∃ f : L ↪o OmegaOneRationalLine,
      ∀ l : L, OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx ≤ f l := by
  obtain ⟨L', _, ⟨ι⟩, hcc', _, _, y, _, _, hcov⟩ :=
    exists_extension_iUnion_Ico_of_cof_eq_aleph_one hfirst hcc hcof
  have hcc₀ : Nonempty (Order.CountableCondensation L' ≃o PUnit.{1}) :=
    nonempty_countableCondensation_orderIso_punit_iff.mpr
      (nonempty_countableCondensation_orderIso_punit_iff.mp hcc')
  obtain ⟨g, hg⟩ := exists_orderEmbedding_Ici_uPos_zeroIdx_of_iUnion_Ico (x := y) hcc₀ hcov
  exact ⟨ι.trans g, fun l ↦ hg (ι l)⟩

/-- Every linear order `L` with a first element such that `L / ∼_ω ≅ 1` and `Order.cof L = ℵ₁` is
order-isomorphic to a suborder of `Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
theorem nonempty_orderEmbedding_omegaOneRationalLine_of_isBot_of_cof_eq_aleph_one
    {L : Type u} [LinearOrder L]
    (hfirst : ∃ b : L, IsBot b)
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    (hcof : Order.cof L = Cardinal.aleph 1) :
    Nonempty (L ↪o OmegaOneRationalLine) := by
  obtain ⟨f, _⟩ :=
    exists_orderEmbedding_Ici_uPos_zeroIdx_of_isBot_of_cof_eq_aleph_one hfirst hcc hcof
  exact ⟨f⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`exists_orderEmbedding_Ici_uPos_zeroIdx_of_isBot_of_cof_eq_aleph_one`: `(ω₁ : Ordinal.{u}).ToType`
has a least element, condenses to `PUnit`, and has cofinality `ℵ₁`. -/
theorem witness_isBot_countableCondensation_punit_cof_aleph_one :
    (∃ b : (ω₁ : Ordinal.{u}).ToType, IsBot b) ∧
      Nonempty (CountableCondensation (ω₁ : Ordinal.{u}).ToType ≃o PUnit.{v + 1}) ∧
      Order.cof (ω₁ : Ordinal.{u}).ToType = Cardinal.aleph 1 := by
  have hcc : Nonempty (Order.CountableCondensation (ω₁ : Ordinal.{u}).ToType ≃o PUnit.{v + 1}) :=
    nonempty_countableCondensation_omega_one_orderIso_punit
  have hcof_le : Order.cof ((ω₁ : Ordinal.{u}).ToType)ᵒᵈ ≤ 1 :=
    cof_le_one_of_isTop (t := OrderDual.toDual (⊥ : (ω₁ : Ordinal.{u}).ToType)) fun x ↦
      isBot_bot (OrderDual.ofDual x)
  have hcof_ne : Order.cof ((ω₁ : Ordinal.{u}).ToType)ᵒᵈ ≠ Cardinal.aleph 1 := fun h ↦
    (Cardinal.one_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one).not_ge (h ▸ hcof_le)
  exact ⟨⟨⊥, isBot_bot⟩, hcc,
    (cof_eq_aleph_one_or_cof_dual_eq_aleph_one hcc
      not_countable_omega_one_toType).resolve_right hcof_ne⟩

/-- If `L` has a greatest element, condenses to `1` modulo the countable condensation, and
satisfies `Order.cof Lᵒᵈ = ℵ₁`, then `L` embeds order-isomorphically into the lower ray
`(-∞, -u_0]` of `Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
theorem exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_isTop_of_cof_dual_eq_aleph_one
    {L : Type u} [LinearOrder L]
    (hlast : ∃ t : L, IsTop t)
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    (hcof : Order.cof Lᵒᵈ = Cardinal.aleph 1) :
    ∃ f : L ↪o OmegaOneRationalLine,
      ∀ l : L, f l ≤ OmegaOneRationalLine.uNegOf OmegaOneRationalLine.zeroIdx := by
  obtain ⟨L', _, ⟨ι⟩, hcc', _, _, y, hy_anti, _, _, hcov⟩ :=
    exists_extension_iUnion_Ioc_of_cof_dual_eq_aleph_one hlast hcc hcof
  have hcc₀ : Nonempty (Order.CountableCondensation L' ≃o PUnit.{1}) :=
    nonempty_countableCondensation_orderIso_punit_iff.mpr
      (nonempty_countableCondensation_orderIso_punit_iff.mp hcc')
  obtain ⟨g, hg⟩ :=
    exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_iUnion_Ioc (x := y) hcc₀ hy_anti hcov
  exact ⟨ι.trans g, fun l ↦ hg (ι l)⟩

/-- Every linear order `L` with a last element such that `L / ∼_ω ≅ 1` and `Order.cof Lᵒᵈ = ℵ₁` is
order-isomorphic to a suborder of `Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
theorem nonempty_orderEmbedding_omegaOneRationalLine_of_isTop_of_cof_dual_eq_aleph_one
    {L : Type u} [LinearOrder L]
    (hlast : ∃ t : L, IsTop t)
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}))
    (hcof : Order.cof Lᵒᵈ = Cardinal.aleph 1) :
    Nonempty (L ↪o OmegaOneRationalLine) := by
  obtain ⟨f, _⟩ :=
    exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_isTop_of_cof_dual_eq_aleph_one hlast hcc hcof
  exact ⟨f⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_isTop_of_cof_dual_eq_aleph_one`:
`((ω₁ : Ordinal.{u}).ToType)ᵒᵈ` has a greatest element, condenses to `PUnit`, and has dual
cofinality `ℵ₁`. -/
theorem witness_isTop_countableCondensation_punit_cof_dual_aleph_one :
    (∃ t : ((ω₁ : Ordinal.{u}).ToType)ᵒᵈ, IsTop t) ∧
      Nonempty (CountableCondensation ((ω₁ : Ordinal.{u}).ToType)ᵒᵈ ≃o PUnit.{v + 1}) ∧
      Order.cof (((ω₁ : Ordinal.{u}).ToType)ᵒᵈ)ᵒᵈ = Cardinal.aleph 1 := by
  have htop : IsTop (OrderDual.toDual (⊥ : (ω₁ : Ordinal.{u}).ToType)) := fun x ↦
    isBot_bot (OrderDual.ofDual x)
  have hcc :
      Nonempty (Order.CountableCondensation ((ω₁ : Ordinal.{u}).ToType)ᵒᵈ ≃o PUnit.{v + 1}) :=
    dual_countableCondensation_punit nonempty_countableCondensation_omega_one_orderIso_punit
  have hunc : ¬ Countable ((ω₁ : Ordinal.{u}).ToType)ᵒᵈ := fun _ ↦
    not_countable_omega_one_toType (OrderDual.toDual.injective.countable)
  have hcof_le : Order.cof ((ω₁ : Ordinal.{u}).ToType)ᵒᵈ ≤ 1 := cof_le_one_of_isTop htop
  have hcof_ne : Order.cof ((ω₁ : Ordinal.{u}).ToType)ᵒᵈ ≠ Cardinal.aleph 1 := fun h ↦
    (Cardinal.one_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one).not_ge (h ▸ hcof_le)
  exact ⟨⟨OrderDual.toDual ⊥, htop⟩, hcc,
    (cof_eq_aleph_one_or_cof_dual_eq_aleph_one hcc hunc).resolve_left hcof_ne⟩

/-! ### 2. Universality of `OmegaOneRationalLine` for linear orders condensing to $1$ -/

/-- A (possibly empty) linear order `L` has at most one equivalence class modulo the countable
condensation if and only if `L` admits an order embedding into
`Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
theorem subsingleton_countableCondensation_iff_orderEmbedding {L : Type u} [LinearOrder L] :
    Subsingleton (Order.CountableCondensation L) ↔
      Nonempty (L ↪o OmegaOneRationalLine) := by
  refine ⟨fun hsub ↦ ?_, subsingleton_countableCondensation_of_orderEmbedding⟩
  rcases isEmpty_or_nonempty L with hE | hNE
  · exact ⟨OrderEmbedding.ofIsEmpty⟩
  · obtain ⟨x₀⟩ := hNE
    let Lneg := ↥(Set.Iic x₀)
    let Lpos := ↥(Set.Ici x₀)
    have hsub_neg : Subsingleton (Order.CountableCondensation Lneg) :=
      (ordConnectedCountableCondensationEmb (Set.Iic x₀)).injective.subsingleton
    have hsub_pos : Subsingleton (Order.CountableCondensation Lpos) :=
      (ordConnectedCountableCondensationEmb (Set.Ici x₀)).injective.subsingleton
    have hne_neg : Nonempty Lneg := ⟨⟨x₀, le_rfl⟩⟩
    have hne_pos : Nonempty Lpos := ⟨⟨x₀, le_rfl⟩⟩
    have hcc_neg : Nonempty (Order.CountableCondensation Lneg ≃o PUnit.{1}) :=
      nonempty_countableCondensation_orderIso_punit_iff.mpr
        ⟨hne_neg, subsingleton_countableCondensation_iff.mp hsub_neg⟩
    have hcc_pos : Nonempty (Order.CountableCondensation Lpos ≃o PUnit.{1}) :=
      nonempty_countableCondensation_orderIso_punit_iff.mpr
        ⟨hne_pos, subsingleton_countableCondensation_iff.mp hsub_pos⟩
    have htop_neg : IsTop (⟨x₀, le_rfl⟩ : Lneg) := fun z ↦ z.2
    have hbot_pos : IsBot (⟨x₀, le_rfl⟩ : Lpos) := fun z ↦ z.2
    have hex_neg : ∃ fNeg : Lneg ↪o OmegaOneRationalLine,
        ∀ z : Lneg, fNeg z ≤ OmegaOneRationalLine.uNegOf OmegaOneRationalLine.zeroIdx := by
      by_cases hcnt : Countable Lneg
      · obtain ⟨g⟩ := nonempty_orderEmbedding_rat Lneg
        exact ⟨g.trans (OmegaOneRationalLine.qNeg OmegaOneRationalLine.zeroIdx),
          fun _ ↦ (OmegaOneRationalLine.qNeg_lt_uNegOf _ _).le⟩
      · have hcof_le : Order.cof Lneg ≤ 1 := cof_le_one_of_isTop htop_neg
        have hcof_ne : Order.cof Lneg ≠ Cardinal.aleph 1 := fun h ↦
          (Cardinal.one_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one).not_ge (h ▸ hcof_le)
        have hcof_dual : Order.cof Lnegᵒᵈ = Cardinal.aleph 1 :=
          (cof_eq_aleph_one_or_cof_dual_eq_aleph_one hcc_neg hcnt).resolve_left hcof_ne
        exact exists_orderEmbedding_Iic_uNegOf_zeroIdx_of_isTop_of_cof_dual_eq_aleph_one
          ⟨⟨x₀, le_rfl⟩, htop_neg⟩ hcc_neg hcof_dual
    have hex_pos : ∃ fPos : Lpos ↪o OmegaOneRationalLine,
        ∀ z : Lpos, OmegaOneRationalLine.uPos OmegaOneRationalLine.zeroIdx ≤ fPos z := by
      by_cases hcnt : Countable Lpos
      · obtain ⟨g⟩ := nonempty_orderEmbedding_rat Lpos
        exact ⟨g.trans (OmegaOneRationalLine.qPos OmegaOneRationalLine.zeroIdx),
          fun _ ↦ (OmegaOneRationalLine.uPos_lt_qPos _ _).le⟩
      · have htop_dual : IsTop (OrderDual.toDual (⟨x₀, le_rfl⟩ : Lpos)) := hbot_pos
        have hcof_le : Order.cof Lposᵒᵈ ≤ 1 := cof_le_one_of_isTop htop_dual
        have hcof_ne : Order.cof Lposᵒᵈ ≠ Cardinal.aleph 1 := fun h ↦
          (Cardinal.one_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one).not_ge (h ▸ hcof_le)
        have hcof_pos : Order.cof Lpos = Cardinal.aleph 1 :=
          (cof_eq_aleph_one_or_cof_dual_eq_aleph_one hcc_pos hcnt).resolve_right hcof_ne
        exact exists_orderEmbedding_Ici_uPos_zeroIdx_of_isBot_of_cof_eq_aleph_one
          ⟨⟨x₀, le_rfl⟩, hbot_pos⟩ hcc_pos hcof_pos
    obtain ⟨fNeg, hfNeg⟩ := hex_neg
    obtain ⟨fPos, hfPos⟩ := hex_pos
    classical
    refine ⟨OrderEmbedding.ofStrictMono
      (fun l ↦ if hl : l < x₀ then fNeg ⟨l, hl.le⟩ else fPos ⟨l, not_lt.mp hl⟩)
      fun a b hab ↦ ?_⟩
    dsimp only
    split_ifs with ha hb hb'
    · exact fNeg.strictMono hab
    · exact (hfNeg ⟨a, ha.le⟩).trans_lt
        ((OmegaOneRationalLine.uNegOf_lt_uPos _ _).trans_le (hfPos ⟨b, not_lt.mp hb⟩))
    · exact absurd ((not_lt.mp ha).trans_lt hab) (not_lt_of_gt hb')
    · exact fPos.strictMono hab

/-- **Universality of the $\omega_1$-lengthened rational line $U$**: for any nonempty linear order
`L`, `L / ∼_ω ≅ 1` holds if and only if `L` is order-isomorphic to a suborder of
`Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
theorem nonempty_countableCondensation_orderIso_punit_iff_orderEmbedding
    {L : Type u} [LinearOrder L] [Nonempty L] :
    Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}) ↔
      Nonempty (L ↪o OmegaOneRationalLine) := by
  rw [nonempty_countableCondensation_orderIso_punit_iff,
    ← subsingleton_countableCondensation_iff, subsingleton_countableCondensation_iff_orderEmbedding]
  exact and_iff_right inferInstance

/-! ### 3. Five-way characterization of right identities modulo $\sim_\omega$ -/

/-- When `L` condenses to `1` modulo the countable condensation and has either no countable tail or
no countable head, two points in `M ×ₗ L` are equivalent modulo the countable condensation if and
only if their first coordinates in `M` agree. -/
theorem countableIntervalRel_prodLex_iff_of_no_countable_tail_or_head
    {L : Type u} [LinearOrder L] {M : Type v} [LinearOrder M]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{w + 1}))
    (htailhead :
      (¬ ∃ T : Set L, Order.IsTail T ∧ T.Countable) ∨
      (¬ ∃ H : Set L, Order.IsHead H ∧ H.Countable))
    (p q : M ×ₗ L) :
    Order.CountableIntervalRel p q ↔ (ofLex p).1 = (ofLex q).1 := by
  obtain ⟨_, hrelL⟩ := nonempty_countableCondensation_orderIso_punit_iff.mp hcc
  have aux : ∀ {a b : M ×ₗ L}, a ≤ b →
      (Order.CountableIntervalRel a b ↔ (ofLex a).1 = (ofLex b).1) := by
    intro a b hab
    induction a using Lex.rec with | h pa =>
    induction b using Lex.rec with | h pb =>
    rcases pa with ⟨m₁, l₁⟩
    rcases pb with ⟨m₂, l₂⟩
    dsimp only [ofLex_toLex]
    have hm : m₁ ≤ m₂ := Prod.Lex.monotone_fst _ _ hab
    rcases hm.eq_or_lt with rfl | hlt
    · refine iff_of_true ?_ rfl
      rw [countableIntervalRel_iff_Icc hab]
      have hl : l₁ ≤ l₂ := by
        simpa only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or] using hab
      have hsub : Set.Icc (toLex (m₁, l₁)) (toLex (m₁, l₂)) ⊆
          (fun z ↦ toLex (m₁, z)) '' Set.Icc l₁ l₂ := by
        intro r hr
        induction r using Lex.rec with | h pr =>
        rcases pr with ⟨m, z⟩
        have hm₁ : m₁ ≤ m := Prod.Lex.monotone_fst _ _ hr.1
        have hm₂ : m ≤ m₁ := Prod.Lex.monotone_fst _ _ hr.2
        obtain rfl := le_antisymm hm₂ hm₁
        refine ⟨z, ⟨?_, ?_⟩, rfl⟩
        · simpa only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or] using hr.1
        · simpa only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or] using hr.2
      exact (((countableIntervalRel_iff_Icc hl).mp (hrelL l₁ l₂)).image _).mono hsub
    · refine iff_of_false (fun hcnt ↦ ?_) hlt.ne
      rw [countableIntervalRel_iff_Icc hab] at hcnt
      rcases htailhead with hnot_tail | hnot_head
      · refine hnot_tail ⟨Set.Ici l₁, isTail_Ici l₁, ?_⟩
        have hinj : Function.Injective (fun z : L ↦ (toLex (m₁, z) : M ×ₗ L)) :=
          fun _ _ h ↦ (Prod.mk.inj (toLex.injective h)).2
        refine Set.countable_of_injective_of_countable_image hinj.injOn (hcnt.mono ?_)
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hz⟩),
          Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)⟩
      · refine hnot_head ⟨Set.Iic l₂, isHead_Iic l₂, ?_⟩
        have hinj : Function.Injective (fun z : L ↦ (toLex (m₂, z) : M ×ₗ L)) :=
          fun _ _ h ↦ (Prod.mk.inj (toLex.injective h)).2
        refine Set.countable_of_injective_of_countable_image hinj.injOn (hcnt.mono ?_)
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt),
          Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hz⟩)⟩
  rcases le_total p q with hpq | hqp
  · exact aux hpq
  · rw [countableIntervalRel_comm, eq_comm]
    exact aux hqp

/-- Canonical order isomorphism `(M ×ₗ L) / ∼_ω ≃o M` induced by first-coordinate projection
whenever `L / ∼_ω ≅ 1` and `L` has either no countable tail or no countable head. -/
noncomputable def countableCondensationProdLexOrderIsoOfNoCountableTailOrHead
    {L : Type u} [LinearOrder L] (M : Type v) [LinearOrder M]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{w + 1}))
    (htailhead :
      (¬ ∃ T : Set L, Order.IsTail T ∧ T.Countable) ∨
      (¬ ∃ H : Set L, Order.IsHead H ∧ H.Countable)) :
    Order.CountableCondensation (M ×ₗ L) ≃o M :=
  countableCondensationOrderIsoOfSurjective
    { toFun := fun p ↦ (ofLex p).1
      monotone' := Prod.Lex.monotone_fst_ofLex }
    (fun m ↦
      let ⟨l₀⟩ := (nonempty_countableCondensation_orderIso_punit_iff.mp hcc).1
      ⟨toLex (m, l₀), rfl⟩)
    (countableIntervalRel_prodLex_iff_of_no_countable_tail_or_head hcc htailhead)

/-- Evaluating
`Papers.«arxiv-2509.14614».countableCondensationProdLexOrderIsoOfNoCountableTailOrHead` on a class
`Order.countableCondensationMk p` returns `(ofLex p).1`. -/
@[simp, grind =]
theorem countableCondensationProdLexOrderIsoOfNoCountableTailOrHead_mk
    {L : Type u} [LinearOrder L] (M : Type v) [LinearOrder M]
    (hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{w + 1}))
    (htailhead :
      (¬ ∃ T : Set L, Order.IsTail T ∧ T.Countable) ∨
      (¬ ∃ H : Set L, Order.IsHead H ∧ H.Countable))
    (p : M ×ₗ L) :
    countableCondensationProdLexOrderIsoOfNoCountableTailOrHead M hcc htailhead
      (countableCondensationMk p) = (ofLex p).1 :=
  countableCondensationOrderIsoOfSurjective_mk _ _ _ p

private theorem exists_strictMono_of_cof_eq_aleph_one {L : Type u} [LinearOrder L]
    (hcof : Order.cof L = Cardinal.aleph 1) :
    ∃ f : (ω₁ : Ordinal.{0}).ToType → L, StrictMono f := by
  obtain ⟨g, _⟩ := exists_strictMono_isCofinal_range L
  have hord : (Order.cof L).ord = (ω₁ : Ordinal.{u}) := by rw [hcof, Cardinal.ord_aleph]
  let eOrd : (ω₁ : Ordinal.{u}).ToType ≃o (Order.cof L).ord.ToType :=
    Ordinal.ToType.mk.symm.trans
      ((Set.orderIsoOfEq (s := Set.Iio (ω₁ : Ordinal.{u}))
        (t := Set.Iio (Order.cof L).ord) (by rw [hord])).trans Ordinal.ToType.mk)
  let emb : (ω₁ : Ordinal.{0}).ToType ↪o L :=
    omegaOneToTypeOrderIso.{u}.symm.toOrderEmbedding.trans (eOrd.toOrderEmbedding.trans g)
  exact ⟨emb, emb.strictMono⟩

/-- Multi-universe characterization of right identities modulo the countable condensation:
`(M ×ₗ L) / ∼_ω ≅ M` holds for every linear order `M : Type v` if and only if `L` embeds into
`Papers.«arxiv-2509.14614».OmegaOneRationalLine` and `L` is uncountable. -/
theorem nonempty_countableCondensation_prodLex_orderIso_iff
    {L : Type u} [LinearOrder L] :
    (∀ (M : Type v) [LinearOrder M], Nonempty (Order.CountableCondensation (M ×ₗ L) ≃o M)) ↔
      Nonempty (L ↪o OmegaOneRationalLine) ∧ ¬ Countable L := by
  refine ⟨fun h ↦ ?_, fun ⟨hemb, hunc⟩ M _ ↦ ?_⟩
  · obtain ⟨e₁⟩ := h PUnit.{v + 1}
    have hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}) :=
      ⟨(Prod.Lex.uniqueProd PUnit.{v + 1} L).symm.countableCondensationCongr.trans e₁⟩
    have hne : Nonempty L := (nonempty_countableCondensation_orderIso_punit_iff.mp hcc).1
    have hemb : Nonempty (L ↪o OmegaOneRationalLine) :=
      (nonempty_countableCondensation_orderIso_punit_iff_orderEmbedding (L := L)).mp hcc
    refine ⟨hemb, fun hcnt ↦ ?_⟩
    obtain ⟨eQ⟩ := h (ULift.{v} ℚ)
    have : Countable (ULift.{v} ℚ) := Equiv.ulift.countable_iff.mpr inferInstance
    have : Nontrivial (ULift.{v} ℚ) := Equiv.ulift.symm.injective.nontrivial
    exact (isEmpty_countableCondensation_prodLex_orderIso_of_countable (ULift.{v} ℚ) L).false eQ
  · have : Nonempty L := not_isEmpty_iff.mp fun _ ↦ hunc inferInstance
    have hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{1}) :=
      nonempty_countableCondensation_orderIso_punit_of_orderEmbedding hemb
    have hcof := cof_eq_aleph_one_or_cof_dual_eq_aleph_one hcc hunc
    have hth :
        (¬ ∃ T : Set L, Order.IsTail T ∧ T.Countable) ∨
        (¬ ∃ H : Set L, Order.IsHead H ∧ H.Countable) :=
      hcof.imp (cof_eq_aleph_one_iff_not_exists_countable_isTail hcc).mp
        (cof_dual_eq_aleph_one_iff_not_exists_countable_isHead hcc).mp
    exact ⟨countableCondensationProdLexOrderIsoOfNoCountableTailOrHead M hcc hth⟩

/-- **Five-way characterization of right identities for multiplication modulo the countable
condensation**: for any linear order `L : Type u`, the following are equivalent:
1. `(M ×ₗ L) / ∼_ω ≅ M` for every linear order `M : Type u`;
2. `L / ∼_ω ≅ 1` and (`Order.cof L = ℵ₁` or `Order.cof Lᵒᵈ = ℵ₁`);
3. `L / ∼_ω ≅ 1` and (`L` has no countable tail or `L` has no countable head);
4. `L` embeds into `Papers.«arxiv-2509.14614».OmegaOneRationalLine` and admits a strictly monotone
   or strictly anti-monotone sequence of length `ω₁`;
5. `L` is isomorphic to an uncountable suborder of
   `Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
theorem rightIdentity_countableCondensation_tfae (L : Type u) [LinearOrder L] :
    List.TFAE [
      ∀ (M : Type u) [LinearOrder M], Nonempty (Order.CountableCondensation (M ×ₗ L) ≃o M),
      Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}) ∧
        (Order.cof L = Cardinal.aleph 1 ∨ Order.cof Lᵒᵈ = Cardinal.aleph 1),
      Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}) ∧
        ((¬ ∃ T : Set L, Order.IsTail T ∧ T.Countable) ∨
          (¬ ∃ H : Set L, Order.IsHead H ∧ H.Countable)),
      Nonempty (L ↪o OmegaOneRationalLine) ∧
        ∃ f : (ω₁ : Ordinal.{0}).ToType → L, StrictMono f ∨ StrictAnti f,
      Nonempty (L ↪o OmegaOneRationalLine) ∧ ¬ Countable L] := by
  tfae_have 1 → 5 := nonempty_countableCondensation_prodLex_orderIso_iff.mp
  tfae_have 5 → 2 := fun ⟨hemb, hunc⟩ ↦ by
    have : Nonempty L := not_isEmpty_iff.mp fun _ ↦ hunc inferInstance
    have hcc : Nonempty (Order.CountableCondensation L ≃o PUnit.{v + 1}) :=
      (nonempty_countableCondensation_orderIso_punit_iff_orderEmbedding (L := L)).mpr hemb
    exact ⟨hcc, cof_eq_aleph_one_or_cof_dual_eq_aleph_one hcc hunc⟩
  tfae_have 2 → 3 := fun ⟨hcc, hcof⟩ ↦
    ⟨hcc, hcof.imp (cof_eq_aleph_one_iff_not_exists_countable_isTail hcc).mp
      (cof_dual_eq_aleph_one_iff_not_exists_countable_isHead hcc).mp⟩
  tfae_have 3 → 1 := fun ⟨hcc, hth⟩ M _ ↦
    ⟨countableCondensationProdLexOrderIsoOfNoCountableTailOrHead M hcc hth⟩
  tfae_have 2 → 4 := fun ⟨hcc, hcof⟩ ↦ by
    have : Nonempty L := (nonempty_countableCondensation_orderIso_punit_iff.mp hcc).1
    have hemb : Nonempty (L ↪o OmegaOneRationalLine) :=
      (nonempty_countableCondensation_orderIso_punit_iff_orderEmbedding (L := L)).mp hcc
    refine ⟨hemb, ?_⟩
    rcases hcof with hc | hc_dual
    · obtain ⟨f, hf⟩ := exists_strictMono_of_cof_eq_aleph_one hc
      exact ⟨f, Or.inl hf⟩
    · obtain ⟨g, hg⟩ := exists_strictMono_of_cof_eq_aleph_one (L := Lᵒᵈ) hc_dual
      exact ⟨fun α ↦ OrderDual.ofDual (g α), Or.inr fun _ _ h ↦ hg h⟩
  tfae_have 4 → 5 := fun ⟨hemb, ⟨f, hf⟩⟩ ↦ by
    refine ⟨hemb, fun hcnt ↦ ?_⟩
    have hinj : Function.Injective f := hf.elim StrictMono.injective StrictAnti.injective
    have : Countable (ω₁ : Ordinal.{0}).ToType := hinj.countable
    have hle : #(ω₁ : Ordinal.{0}).ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0
    rw [Cardinal.mk_toType, Ordinal.card_omega] at hle
    exact Cardinal.aleph0_lt_aleph_one.not_ge hle
  tfae_finish

end Papers.arxiv_2509_14614
