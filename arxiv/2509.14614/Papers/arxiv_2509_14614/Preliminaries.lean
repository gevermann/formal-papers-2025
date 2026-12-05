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
public import PaperLib.Order.LinearOrder.Condensation.OrderType
public import PaperLib.Order.LinearOrder.Condensation.Product
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Preliminaries, Ordinal Condensations, and Right Absorption of $\omega_1$

This module formalizes Section 2, the ordinal and rational preliminaries of Section 3, and the
right-absorption lemma for $\omega_1$ and $\omega_1^*$ from Section 4 of Jennifer Brown and
Ricardo Suárez, *The countable condensation on linear orders* (`arXiv:2509.14614v1`):

1. **General condensations, countable condensation, and well-order inheritance**
   (`Papers.«arxiv-2509.14614».IsCondensation`, `Papers.«arxiv-2509.14614».Condensation`,
   `Papers.«arxiv-2509.14614».CountableIntervalRel`,
   `Papers.«arxiv-2509.14614».countableIntervalRel_iff_card_uIcc_le_aleph0`,
   `Papers.«arxiv-2509.14614».countableCondensation`,
   `Papers.«arxiv-2509.14614».CountableCondensation`,
   `Papers.«arxiv-2509.14614».wellFoundedLT_countableCondensation`): 1:1 recalls of Definitions 2.1
   and 2.2 and Lemma 2.3 from `PaperLib.Order.Condensation.Basic`.
2. **Ordinal endomorphism induced by the countable condensation**
   (`Papers.«arxiv-2509.14614».countableCondensationType`,
   `Papers.«arxiv-2509.14614».countableCondensationType_le_of_lt`,
   `Papers.«arxiv-2509.14614».monotone_countableCondensationType`): since well-orderedness is
   inherited by the countable condensation quotient, sending an ordinal $\alpha$ to the ordinal
   order type of $\alpha / {\sim_\omega}$ defines a weakly order-preserving map on `Ordinal.{u}`
   with $\mathrm{o.t.}(\alpha / {\sim_\omega}) \le \alpha$.
3. **Countable condensations of countable chains, $\omega_1$, ordinals $> \omega_1$, and
   $\omega_2$, and Cantor universality**
   (`Papers.«arxiv-2509.14614».subsingleton_countableCondensation_of_countable`,
   `Papers.«arxiv-2509.14614».nonempty_countableCondensation_of_countable`,
   `Papers.«arxiv-2509.14614».countableIntervalRel_omega_one_toType`,
   `Papers.«arxiv-2509.14614».nonempty_countableCondensation_omega_one_orderIso_punit`,
   `Papers.«arxiv-2509.14614».countableCondensationType_omega_one`,
   `Papers.«arxiv-2509.14614».nonempty_countableCondensation_omega_one_add_one_orderIso_fin_two`,
   `Papers.«arxiv-2509.14614».countableCondensationType_omega_one_add_one`,
   `Papers.«arxiv-2509.14614».two_le_countableCondensationType_of_omega_one_lt`,
   `Papers.«arxiv-2509.14614».nontrivial_countableCondensation_of_omega_one_lt`,
   `Papers.«arxiv-2509.14614».nonempty_countableCondensation_omega_two_orderIso`,
   `Papers.«arxiv-2509.14614».countableCondensationType_omega_two`,
   `Papers.«arxiv-2509.14614».nonempty_orderEmbedding_rat`): every countable linear order
   condenses to $1$, $\omega_1 / {\sim_\omega} \cong 1$, $\lvert \alpha / {\sim_\omega} \rvert
   \ge 2$ for every ordinal $\alpha > \omega_1$ (with $(\omega_1 + 1) / {\sim_\omega} \cong 2$),
   $\omega_2 / {\sim_\omega} \cong \omega_2$, and Cantor's universality of $\mathbb{Q}$ for
   countable linear orders.
4. **Right absorption of $\omega_1$ and $\omega_1^*$ under lexicographic multiplication modulo
   $\sim_\omega$** (`Papers.«arxiv-2509.14614».countableCondensationProdLexOmegaOneOrderIso`,
   `Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_omega_one_orderIso`,
   `Papers.«arxiv-2509.14614».countableCondensationProdLexOmegaOneDualOrderIso`,
   `Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_omega_one_dual_orderIso`,
   `Papers.«arxiv-2509.14614».isEmpty_countableCondensation_prodLex_orderIso_of_countable`):
   for every linear order $M$, both $(M \times_{\mathrm{lex}} \omega_1) / {\sim_\omega}$ and
   $(M \times_{\mathrm{lex}} \omega_1^*) / {\sim_\omega}$ are canonically order-isomorphic to $M$,
   whereas right absorption fails whenever $\omega_1$ is replaced by a countable linear order on a
   nontrivial countable chain $M$.

## Main declarations

- `Papers.«arxiv-2509.14614».IsCondensation`, `Papers.«arxiv-2509.14614».Condensation`
- `Papers.«arxiv-2509.14614».CountableIntervalRel`,
  `Papers.«arxiv-2509.14614».countableIntervalRel_iff_card_uIcc_le_aleph0`,
  `Papers.«arxiv-2509.14614».countableCondensation`,
  `Papers.«arxiv-2509.14614».CountableCondensation`,
  `Papers.«arxiv-2509.14614».wellFoundedLT_countableCondensation`
- `Papers.«arxiv-2509.14614».countableCondensationType`,
  `Papers.«arxiv-2509.14614».countableCondensationType_def`,
  `Papers.«arxiv-2509.14614».countableCondensationType_le_self`,
  `Papers.«arxiv-2509.14614».countableCondensationType_zero`,
  `Papers.«arxiv-2509.14614».countableCondensationType_one`,
  `Papers.«arxiv-2509.14614».countableCondensationType_typeLT`,
  `Papers.«arxiv-2509.14614».countableCondensationType_le_of_lt`,
  `Papers.«arxiv-2509.14614».monotone_countableCondensationType`
- `Papers.«arxiv-2509.14614».subsingleton_countableCondensation_of_countable`,
  `Papers.«arxiv-2509.14614».nonempty_countableCondensation_of_countable`,
  `Papers.«arxiv-2509.14614».countableIntervalRel_omega_one_toType`,
  `Papers.«arxiv-2509.14614».nonempty_countableCondensation_omega_one_orderIso_punit`,
  `Papers.«arxiv-2509.14614».countableCondensationType_omega_one`
- `Papers.«arxiv-2509.14614».nonempty_countableCondensation_omega_one_add_one_orderIso_fin_two`,
  `Papers.«arxiv-2509.14614».countableCondensationType_omega_one_add_one`,
  `Papers.«arxiv-2509.14614».two_le_countableCondensationType_of_omega_one_lt`,
  `Papers.«arxiv-2509.14614».nontrivial_countableCondensation_of_omega_one_lt`
- `Papers.«arxiv-2509.14614».nonempty_countableCondensation_omega_two_orderIso`,
  `Papers.«arxiv-2509.14614».countableCondensationType_omega_two`
- `Papers.«arxiv-2509.14614».nonempty_orderEmbedding_rat`
- `Papers.«arxiv-2509.14614».countableIntervalRel_prodLex_omega_one_iff`,
  `Papers.«arxiv-2509.14614».countableCondensationProdLexOmegaOneOrderIso`,
  `Papers.«arxiv-2509.14614».countableCondensationProdLexOmegaOneOrderIso_mk`,
  `Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_omega_one_orderIso`,
  `Papers.«arxiv-2509.14614».countableIntervalRel_prodLex_omega_one_dual_iff`,
  `Papers.«arxiv-2509.14614».countableCondensationProdLexOmegaOneDualOrderIso`,
  `Papers.«arxiv-2509.14614».countableCondensationProdLexOmegaOneDualOrderIso_mk`,
  `Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_omega_one_dual_orderIso`,
  `Papers.«arxiv-2509.14614».isEmpty_countableCondensation_prodLex_orderIso_of_countable`

## Source correspondence

- `CountableCondensationToArXiv3.tex` (`arXiv:2509.14614v1`):
  - Section 2 (`\label{s: preliminaries}`):
    - Definition 2.1 (`\label{d: condensation}`):
      `Papers.«arxiv-2509.14614».IsCondensation`, `Papers.«arxiv-2509.14614».Condensation`.
    - Definition/Lemma 2.2 (`\label{countable condensation}`):
      `Papers.«arxiv-2509.14614».CountableIntervalRel`,
      `Papers.«arxiv-2509.14614».countableIntervalRel_iff_card_uIcc_le_aleph0`,
      `Papers.«arxiv-2509.14614».countableCondensation`,
      `Papers.«arxiv-2509.14614».CountableCondensation`.
    - Lemma 2.3 (`\label{well ordered-ness inherited for cc}`):
      `Papers.«arxiv-2509.14614».wellFoundedLT_countableCondensation`.
    - Proposition 2.4 (`\label{cc is an endomorphism on ON}`):
      `Papers.«arxiv-2509.14614».countableCondensationType`,
      `Papers.«arxiv-2509.14614».countableCondensationType_le_self`,
      `Papers.«arxiv-2509.14614».countableCondensationType_le_of_lt`,
      `Papers.«arxiv-2509.14614».monotone_countableCondensationType`.
  - Section 3 (`\label{s: universal set for cc}`, lines 204–238):
    - Line 206 (countable linear orders condense to $1$):
      `Papers.«arxiv-2509.14614».subsingleton_countableCondensation_of_countable`,
      `Papers.«arxiv-2509.14614».nonempty_countableCondensation_of_countable`.
    - Lemma 3.1 (`\label{omega_1 mod cc is 1}`):
      `Papers.«arxiv-2509.14614».countableIntervalRel_omega_one_toType`,
      `Papers.«arxiv-2509.14614».nonempty_countableCondensation_omega_one_orderIso_punit`,
      `Papers.«arxiv-2509.14614».countableCondensationType_omega_one`.
    - Inline claims after Lemma 3.1 (line 216, $\lvert \alpha / {\sim_\omega} \rvert \ge 2$ for
      $\alpha > \omega_1$ and $(\omega_1 + 1) / {\sim_\omega} \cong 2$):
      `Papers.«arxiv-2509.14614».two_le_countableCondensationType_of_omega_one_lt`,
      `Papers.«arxiv-2509.14614».nontrivial_countableCondensation_of_omega_one_lt`,
      `Papers.«arxiv-2509.14614».nonempty_countableCondensation_omega_one_add_one_orderIso_fin_two`,
      `Papers.«arxiv-2509.14614».countableCondensationType_omega_one_add_one`.
    - Proposition 3.2 (`\label{omega2 condenses to itself mod cc}`):
      `Papers.«arxiv-2509.14614».nonempty_countableCondensation_omega_two_orderIso`,
      `Papers.«arxiv-2509.14614».countableCondensationType_omega_two`.
    - Theorem 3.3 (`\label{rationals are universal}`, Cantor):
      `Papers.«arxiv-2509.14614».nonempty_orderEmbedding_rat`
      (wrapping `Order.embedding_from_countable_to_dense`).
  - Section 4
    (`\label{s: The universal set U and multiplication modulo the countable condensation}`,
    lines 447–462):
    - Lemma 4.2 (`\label{right absorption for countable condensation}`):
      `Papers.«arxiv-2509.14614».countableIntervalRel_prodLex_omega_one_iff`,
      `Papers.«arxiv-2509.14614».countableCondensationProdLexOmegaOneOrderIso`,
      `Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_omega_one_orderIso`.
    - Dual remark and countable failure remark after Lemma 4.2 (line 461):
      `Papers.«arxiv-2509.14614».countableIntervalRel_prodLex_omega_one_dual_iff`,
      `Papers.«arxiv-2509.14614».countableCondensationProdLexOmegaOneDualOrderIso`,
      `Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_omega_one_dual_orderIso`,
      `Papers.«arxiv-2509.14614».isEmpty_countableCondensation_prodLex_orderIso_of_countable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14614

open Cardinal PaperLib
open scoped Ordinal

universe u v

/-! ### 1. Section 2: General condensations, countable condensation, and well-order inheritance -/

/-- **Definition 2.1** (`\label{d: condensation}`): a setoid `s` on a linear order `L` is a
condensation when every equivalence class `{y : L | s.r x y}` is order-convex (`Set.OrdConnected`).
-/
abbrev IsCondensation {L : Type u} [LinearOrder L] (s : Setoid L) : Prop :=
  Order.IsCondensation s

/-- **Definition 2.1** (`\label{d: condensation}`): bundled condensation of a linear order `L`,
whose quotient `c.Quotient` carries the induced quotient linear order. -/
abbrev Condensation (L : Type u) [LinearOrder L] : Type u :=
  Order.Condensation L

/-- **Definition/Lemma 2.2** (`\label{countable condensation}`): two elements `x, y` of a linear
order `L` satisfy `CountableIntervalRel x y` ($x \sim_\omega y$) when the closed interval
$[\{x, y\}]$ (`Set.uIcc x y`) between them is countable. -/
abbrev CountableIntervalRel {L : Type u} [LinearOrder L] (x y : L) : Prop :=
  Order.CountableIntervalRel x y

/-- **Definition/Lemma 2.2** (`\label{countable condensation}`): two elements `x, y` of a linear
order `L` satisfy $x \sim_\omega y$ if and only if `#↥(Set.uIcc x y) ≤ ℵ₀`. -/
theorem countableIntervalRel_iff_card_uIcc_le_aleph0 {L : Type u} [LinearOrder L] {x y : L} :
    CountableIntervalRel x y ↔ #↥(Set.uIcc x y) ≤ ℵ₀ :=
  Order.countableIntervalRel_iff_card_uIcc_le_aleph0

/-- **Definition/Lemma 2.2** (`\label{countable condensation}`): the countable condensation
$\sim_\omega$ on a linear order `L`, whose equivalence relation is `CountableIntervalRel`. -/
abbrev countableCondensation (L : Type u) [LinearOrder L] : Condensation L :=
  Order.countableCondensation L

/-- **Definition/Lemma 2.2** (`\label{countable condensation}`): the quotient linear order
$L / {\sim_\omega}$ of `L` modulo the countable condensation. -/
abbrev CountableCondensation (L : Type u) [LinearOrder L] : Type u :=
  Order.CountableCondensation L

/-- **Lemma 2.3** (`\label{well ordered-ness inherited for cc}`): if `L` is well-ordered, then its
countable condensation quotient $L / {\sim_\omega}$ is also well-ordered. -/
theorem wellFoundedLT_countableCondensation (L : Type u) [LinearOrder L] [WellFoundedLT L] :
    WellFoundedLT (CountableCondensation L) :=
  Order.instWellFoundedLTCountableCondensation L

/-! ### 2. Section 2 (Prop. 2.4): Ordinal endomorphism induced by the countable condensation -/

/-- The ordinal order type $\mathrm{o.t.}(\alpha / {\sim_\omega})$ of the countable condensation
quotient of $\alpha$. -/
noncomputable def countableCondensationType (α : Ordinal.{u}) : Ordinal.{u} :=
  typeLT (CountableCondensation α.ToType)

/-- Definitional expansion of `countableCondensationType`. -/
theorem countableCondensationType_def (α : Ordinal.{u}) :
    countableCondensationType α = typeLT (CountableCondensation α.ToType) :=
  rfl

/-- Condensing a well-order modulo $\sim_\omega$ never increases its ordinal order type:
$\mathrm{o.t.}(\alpha / {\sim_\omega}) \le \alpha$. -/
theorem countableCondensationType_le_self (α : Ordinal.{u}) :
    countableCondensationType α ≤ α :=
  (Order.typeLT_countableCondensation_le (L := α.ToType)).trans_eq (Ordinal.type_toType α)

/-- The countable condensation of the ordinal $0$ has ordinal order type $0$. -/
@[simp]
theorem countableCondensationType_zero : countableCondensationType (0 : Ordinal.{u}) = 0 :=
  Ordinal.type_eq_zero_of_empty _

/-- The countable condensation of the ordinal $1$ has ordinal order type $1$. -/
@[simp]
theorem countableCondensationType_one : countableCondensationType (1 : Ordinal.{u}) = 1 :=
  Ordinal.type_eq_one_of_unique _

/-- Evaluating `countableCondensationType` on `typeLT L` for any well-ordered linear order `L`
recovers `typeLT (CountableCondensation L)`. -/
theorem countableCondensationType_typeLT (L : Type u) [LinearOrder L] [WellFoundedLT L] :
    countableCondensationType (typeLT L) = typeLT (CountableCondensation L) := by
  obtain ⟨e⟩ := Ordinal.type_eq.mp (Ordinal.type_toType (typeLT L))
  exact (OrderIso.ofRelIsoLT e).countableCondensationCongr.ordinalType_congr

/-- **Proposition 2.4** (`\label{cc is an endomorphism on ON}`): if $\alpha < \beta$ are ordinals,
then $\mathrm{o.t.}(\alpha / {\sim_\omega}) \le \mathrm{o.t.}(\beta / {\sim_\omega})$. -/
theorem countableCondensationType_le_of_lt {α β : Ordinal.{u}} (h : α < β) :
    countableCondensationType α ≤ countableCondensationType β := by
  have hle : typeLT α.ToType ≤ typeLT β.ToType := by
    simpa only [Ordinal.type_toType] using h.le
  obtain ⟨f₀⟩ := Ordinal.type_le_iff'.mp hle
  let f : α.ToType ↪o β.ToType :=
    OrderEmbedding.ofStrictMono f₀ fun _ _ hxy ↦ f₀.map_rel_iff.mpr hxy
  exact f.countableCondensationMap.ltEmbedding.ordinal_type_le

/-- **Proposition 2.4** (`\label{cc is an endomorphism on ON}`): the map
$\alpha \mapsto \mathrm{o.t.}(\alpha / {\sim_\omega})$ is weakly order-preserving on ordinals. -/
theorem monotone_countableCondensationType : Monotone countableCondensationType.{u} :=
  fun _ _ h ↦ h.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) countableCondensationType_le_of_lt

/-! ### 3. Section 3 & Section 4: Countable chains, $\omega_1$, right absorption, $\omega_2$, and
Cantor universality -/

/-- **Section 3 (line 206)**: every countable linear order `L` condenses to at most one
equivalence class modulo the countable condensation (`Subsingleton (CountableCondensation L)`). -/
theorem subsingleton_countableCondensation_of_countable
    {L : Type u} [LinearOrder L] [Countable L] :
    Subsingleton (CountableCondensation L) :=
  Order.subsingleton_countableCondensation

/-- **Section 3 (line 206)**: every nonempty countable linear order `L` condenses to `1` modulo
the countable condensation ($L / {\sim_\omega} \cong 1$). -/
theorem nonempty_countableCondensation_of_countable
    {L : Type u} [LinearOrder L] [Countable L] [Nonempty L] :
    Nonempty (CountableCondensation L ≃o PUnit.{v + 1}) :=
  Order.nonempty_countableCondensation_orderIso_punit

private theorem countable_Iio_omega_one_toType (y : (ω₁ : Ordinal.{u}).ToType) :
    (Set.Iio y).Countable := by
  have hlt : Ordinal.typein (α := (ω₁ : Ordinal.{u}).ToType) (· < ·) y < ω₁ :=
    Ordinal.typein_lt_self y
  have hcard : #↥(Set.Iio y) ≤ ℵ₀ := by
    have hc : (Ordinal.typein (α := (ω₁ : Ordinal.{u}).ToType) (· < ·) y).card < ℵ₁ :=
      Cardinal.lt_omega_iff_card_lt.mp hlt
    rwa [Cardinal.lt_aleph_one_iff, Ordinal.card_typein] at hc
  exact Cardinal.le_aleph0_iff_set_countable.mp hcard

private theorem countable_Iic_omega_one_toType (y : (ω₁ : Ordinal.{u}).ToType) :
    (Set.Iic y).Countable :=
  ((countable_Iio_omega_one_toType y).insert y).mono fun _ hz ↦ hz.eq_or_lt

private theorem not_countable_Ici_omega_one_toType (a : (ω₁ : Ordinal.{u}).ToType) :
    ¬ (Set.Ici a).Countable := by
  intro hIci
  have huniv : (Set.univ : Set (ω₁ : Ordinal.{u}).ToType).Countable :=
    ((countable_Iio_omega_one_toType a).union hIci).mono fun x _ ↦ lt_or_ge x a
  have : Countable (ω₁ : Ordinal.{u}).ToType := Set.countable_univ_iff.mp huniv
  have hle : #((ω₁ : Ordinal.{u}).ToType) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_toType, Ordinal.card_omega] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge hle

/-- Every pair of elements in the representative linear order of $\omega_1$ has a countable closed
interval between them. -/
theorem countableIntervalRel_omega_one_toType (x y : (ω₁ : Ordinal.{u}).ToType) :
    CountableIntervalRel x y := by
  dsimp only [CountableIntervalRel]
  rcases le_total x y with hxy | hyx
  · rw [Order.countableIntervalRel_iff_Icc hxy]
    exact (countable_Iic_omega_one_toType y).mono Set.Icc_subset_Iic_self
  · rw [Order.countableIntervalRel_comm, Order.countableIntervalRel_iff_Icc hyx]
    exact (countable_Iic_omega_one_toType x).mono Set.Icc_subset_Iic_self

/-- **Lemma 3.1** (`\label{omega_1 mod cc is 1}`): the countable condensation quotient of $\omega_1$
is order-isomorphic to the singleton linear order `PUnit` ($\omega_1 / {\sim_\omega} \cong 1$). -/
theorem nonempty_countableCondensation_omega_one_orderIso_punit :
    Nonempty (CountableCondensation (ω₁ : Ordinal.{u}).ToType ≃o PUnit.{v + 1}) := by
  have : Nonempty (ω₁ : Ordinal.{u}).ToType :=
    Ordinal.nonempty_toType_iff.mpr (Ordinal.omega_pos 1).ne'
  exact Order.nonempty_countableCondensation_orderIso_punit_iff.mpr
    ⟨inferInstance, countableIntervalRel_omega_one_toType⟩

/-- **Lemma 3.1** (`\label{omega_1 mod cc is 1}`): the ordinal order type of
$\omega_1 / {\sim_\omega}$ is $1$. -/
@[simp]
theorem countableCondensationType_omega_one :
    countableCondensationType (ω₁ : Ordinal.{u}) = 1 := by
  obtain ⟨e⟩ := nonempty_countableCondensation_omega_one_orderIso_punit.{u, u}
  have : Unique (CountableCondensation (ω₁ : Ordinal.{u}).ToType) := e.toEquiv.unique
  exact Ordinal.type_eq_one_of_unique _

private def omegaOneAddOneProj : ((ω₁ : Ordinal.{u}).ToType ⊕ₗ PUnit.{u + 1}) →o Fin 2 where
  toFun p := (ofLex p).elim (fun _ ↦ 0) (fun _ ↦ 1)
  monotone' p q hpq := by
    induction p using Lex.rec with | h p =>
    induction q using Lex.rec with | h q =>
    rcases p with a | u <;> rcases q with b | v
    · exact le_rfl
    · exact Fin.zero_le 1
    · exact (Sum.Lex.not_inr_le_inl hpq).elim
    · exact le_rfl

private theorem countableIntervalRel_omegaOneSumPUnit_iff
    (p q : (ω₁ : Ordinal.{u}).ToType ⊕ₗ PUnit.{u + 1}) :
    CountableIntervalRel p q ↔ omegaOneAddOneProj p = omegaOneAddOneProj q := by
  dsimp only [CountableIntervalRel]
  induction p using Lex.rec with | h p =>
  induction q using Lex.rec with | h q =>
  rcases p with a | ⟨⟩ <;> rcases q with b | ⟨⟩
  · refine iff_of_true ?_ rfl
    have hsub : Set.uIcc (toLex (Sum.inl a) : (ω₁ : Ordinal.{u}).ToType ⊕ₗ PUnit.{u + 1})
        (toLex (Sum.inl b)) ⊆
        (fun x ↦ toLex (Sum.inl x)) '' Set.uIcc a b := by
      intro z hz
      induction z using Lex.rec with | h z =>
      rcases z with c | ⟨⟩
      · refine ⟨c, ?_, rfl⟩
        rcases le_total a b with hab | hba
        · rw [Set.uIcc_of_le (Sum.Lex.inl_le_inl_iff.mpr hab)] at hz
          rw [Set.uIcc_of_le hab]
          exact ⟨Sum.Lex.inl_le_inl_iff.mp hz.1, Sum.Lex.inl_le_inl_iff.mp hz.2⟩
        · rw [Set.uIcc_of_ge (Sum.Lex.inl_le_inl_iff.mpr hba)] at hz
          rw [Set.uIcc_of_ge hba]
          exact ⟨Sum.Lex.inl_le_inl_iff.mp hz.1, Sum.Lex.inl_le_inl_iff.mp hz.2⟩
      · exfalso
        rcases le_total a b with hab | hba
        · rw [Set.uIcc_of_le (Sum.Lex.inl_le_inl_iff.mpr hab)] at hz
          exact Sum.Lex.not_inr_le_inl hz.2
        · rw [Set.uIcc_of_ge (Sum.Lex.inl_le_inl_iff.mpr hba)] at hz
          exact Sum.Lex.not_inr_le_inl hz.2
    exact ((countableIntervalRel_omega_one_toType a b).image _).mono hsub
  · refine iff_of_false (fun hcnt ↦ not_countable_Ici_omega_one_toType a ?_) Fin.zero_ne_one
    rw [Order.countableIntervalRel_iff_Icc (Sum.Lex.inl_le_inr a PUnit.unit)] at hcnt
    have hinj : Function.Injective
        (fun z : (ω₁ : Ordinal.{u}).ToType ↦
          (toLex (Sum.inl z) : (ω₁ : Ordinal.{u}).ToType ⊕ₗ PUnit.{u + 1})) :=
      toLex.injective.comp Sum.inl_injective
    refine Set.countable_of_injective_of_countable_image hinj.injOn (hcnt.mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨Sum.Lex.inl_le_inl_iff.mpr hz, Sum.Lex.inl_le_inr z PUnit.unit⟩
  · refine iff_of_false (fun hcnt ↦ not_countable_Ici_omega_one_toType b ?_) Fin.zero_ne_one.symm
    have hcnt' := Order.countableIntervalRel_symm hcnt
    rw [Order.countableIntervalRel_iff_Icc (Sum.Lex.inl_le_inr b PUnit.unit)] at hcnt'
    have hinj : Function.Injective
        (fun z : (ω₁ : Ordinal.{u}).ToType ↦
          (toLex (Sum.inl z) : (ω₁ : Ordinal.{u}).ToType ⊕ₗ PUnit.{u + 1})) :=
      toLex.injective.comp Sum.inl_injective
    refine Set.countable_of_injective_of_countable_image hinj.injOn (hcnt'.mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨Sum.Lex.inl_le_inl_iff.mpr hz, Sum.Lex.inl_le_inr z PUnit.unit⟩
  · exact iff_of_true (Order.countableIntervalRel_refl _) rfl

/-- The countable condensation quotient of $\omega_1 + 1$ is order-isomorphic to the two-element
chain `Fin 2` ($(\omega_1 + 1) / {\sim_\omega} \cong 2$). -/
theorem nonempty_countableCondensation_omega_one_add_one_orderIso_fin_two :
    Nonempty (CountableCondensation ((ω₁ : Ordinal.{u}) + 1).ToType ≃o Fin 2) := by
  have hne : Nonempty (ω₁ : Ordinal.{u}).ToType :=
    Ordinal.nonempty_toType_iff.mpr (Ordinal.omega_pos 1).ne'
  obtain ⟨x₀⟩ := hne
  have hsurj : Function.Surjective (omegaOneAddOneProj.{u}) := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | _ | k
    · exact ⟨toLex (Sum.inl x₀), rfl⟩
    · exact ⟨toLex (Sum.inr PUnit.unit), rfl⟩
    · omega
  have htype :
      typeLT (((ω₁ : Ordinal.{u}) + 1).ToType) =
        typeLT ((ω₁ : Ordinal.{u}).ToType ⊕ₗ PUnit.{u + 1}) := by
    rw [Ordinal.type_toType, Ordinal.type_lt_sum_lex, Ordinal.type_toType,
      Ordinal.type_eq_one_of_unique]
  obtain ⟨erel⟩ := Ordinal.type_eq.mp htype
  let e₀ : ((ω₁ : Ordinal.{u}) + 1).ToType ≃o ((ω₁ : Ordinal.{u}).ToType ⊕ₗ PUnit.{u + 1}) :=
    OrderIso.ofRelIsoLT erel
  exact ⟨e₀.countableCondensationCongr.trans
    (Order.countableCondensationOrderIsoOfSurjective omegaOneAddOneProj hsurj
      countableIntervalRel_omegaOneSumPUnit_iff)⟩

private def finTwoOrderIsoPUnitSumLex : Fin 2 ≃o PUnit.{u + 1} ⊕ₗ PUnit.{u + 1} where
  toFun i := if i = 0 then toLex (Sum.inl PUnit.unit) else toLex (Sum.inr PUnit.unit)
  invFun p := (ofLex p).elim (fun _ ↦ 0) (fun _ ↦ 1)
  left_inv := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | _ | k
    · rfl
    · rfl
    · omega
  right_inv p := by
    induction p using Lex.rec with | h p =>
    rcases p with ⟨⟩ | ⟨⟩ <;> rfl
  map_rel_iff' {i j} := by
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;>
      try omega
    all_goals simp

/-- The ordinal order type of $(\omega_1 + 1) / {\sim_\omega}$ is $2$. -/
@[simp]
theorem countableCondensationType_omega_one_add_one :
    countableCondensationType ((ω₁ : Ordinal.{u}) + 1) = 2 := by
  obtain ⟨e⟩ := nonempty_countableCondensation_omega_one_add_one_orderIso_fin_two.{u}
  rw [countableCondensationType_def,
    (e.trans finTwoOrderIsoPUnitSumLex.{u}).ordinalType_congr, Ordinal.type_lt_sum_lex,
    Ordinal.type_eq_one_of_unique, one_add_one_eq_two]

/-- For every ordinal $\alpha > \omega_1$, the ordinal order type of $\alpha / {\sim_\omega}$ is at
least $2$. -/
theorem two_le_countableCondensationType_of_omega_one_lt {α : Ordinal.{u}} (h : ω₁ < α) :
    2 ≤ countableCondensationType α := by
  have hle : ω₁ + 1 ≤ α := by simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt h
  simpa only [countableCondensationType_omega_one_add_one] using
    monotone_countableCondensationType hle

/-- For every ordinal $\alpha > \omega_1$, the countable condensation quotient
$\alpha / {\sim_\omega}$ has at least two distinct elements. -/
theorem nontrivial_countableCondensation_of_omega_one_lt {α : Ordinal.{u}} (h : ω₁ < α) :
    Nontrivial (CountableCondensation α.ToType) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  have hle : countableCondensationType α ≤ 1 := by
    rw [countableCondensationType_def]
    rcases isEmpty_or_nonempty (CountableCondensation α.ToType) with hE | hN
    · rw [Ordinal.type_eq_zero_of_empty]
      exact zero_le
    · obtain ⟨q₀⟩ := hN
      have : Unique (CountableCondensation α.ToType) := uniqueOfSubsingleton q₀
      exact (Ordinal.type_eq_one_of_unique _).le
  exact (two_le_countableCondensationType_of_omega_one_lt h).not_gt
    (hle.trans_lt (by norm_num))

/-- Two elements of $M \times_{\mathrm{lex}} \omega_1$ lie in the same countable condensation class
if and only if they have the same first coordinate in $M$. -/
@[scoped simp, scoped grind =]
theorem countableIntervalRel_prodLex_omega_one_iff {M : Type u} [LinearOrder M]
    (p q : M ×ₗ (ω₁ : Ordinal.{v}).ToType) :
    CountableIntervalRel p q ↔ (ofLex p).1 = (ofLex q).1 := by
  dsimp only [CountableIntervalRel]
  have aux : ∀ {a b : M ×ₗ (ω₁ : Ordinal.{v}).ToType}, a ≤ b →
      (Order.CountableIntervalRel a b ↔ (ofLex a).1 = (ofLex b).1) := by
    intro a b hab
    induction a using Lex.rec with | h pa =>
    induction b using Lex.rec with | h pb =>
    rcases pa with ⟨m₁, x₁⟩
    rcases pb with ⟨m₂, x₂⟩
    dsimp only [ofLex_toLex]
    have hm : m₁ ≤ m₂ := Prod.Lex.monotone_fst _ _ hab
    rcases hm.eq_or_lt with rfl | hlt
    · refine iff_of_true ?_ rfl
      rw [Order.countableIntervalRel_iff_Icc hab]
      have hx : x₁ ≤ x₂ := by
        simpa only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or] using hab
      have hsub : Set.Icc (toLex (m₁, x₁)) (toLex (m₁, x₂)) ⊆
          (fun z ↦ toLex (m₁, z)) '' Set.Icc x₁ x₂ := by
        intro r hr
        induction r using Lex.rec with | h pr =>
        rcases pr with ⟨m, z⟩
        have hm₁ : m₁ ≤ m := Prod.Lex.monotone_fst _ _ hr.1
        have hm₂ : m ≤ m₁ := Prod.Lex.monotone_fst _ _ hr.2
        obtain rfl := le_antisymm hm₂ hm₁
        refine ⟨z, ⟨?_, ?_⟩, rfl⟩
        · simpa only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or] using hr.1
        · simpa only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or] using hr.2
      exact (((Order.countableIntervalRel_iff_Icc hx).mp
        (countableIntervalRel_omega_one_toType x₁ x₂)).image _).mono hsub
    · refine iff_of_false (fun hcnt ↦ not_countable_Ici_omega_one_toType x₁ ?_) hlt.ne
      rw [Order.countableIntervalRel_iff_Icc hab] at hcnt
      have hinj : Function.Injective
          (fun z : (ω₁ : Ordinal.{v}).ToType ↦
            (toLex (m₁, z) : M ×ₗ (ω₁ : Ordinal.{v}).ToType)) :=
        fun _ _ h ↦ (Prod.mk.inj (toLex.injective h)).2
      refine Set.countable_of_injective_of_countable_image hinj.injOn (hcnt.mono ?_)
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hz⟩),
        Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)⟩
  rcases le_total p q with hpq | hqp
  · exact aux hpq
  · rw [Order.countableIntervalRel_comm, eq_comm]
    exact aux hqp

/-- Canonical order isomorphism $(M \times_{\mathrm{lex}} \omega_1) / {\sim_\omega} \simeq_o M$
witnessing right absorption of $\omega_1$ under lexicographic multiplication modulo the countable
condensation, induced by first-coordinate projection. -/
noncomputable def countableCondensationProdLexOmegaOneOrderIso (M : Type u) [LinearOrder M] :
    CountableCondensation (M ×ₗ (ω₁ : Ordinal.{v}).ToType) ≃o M :=
  Order.countableCondensationOrderIsoOfSurjective
    { toFun := fun p ↦ (ofLex p).1
      monotone' := Prod.Lex.monotone_fst_ofLex }
    (fun m ↦
      let ⟨x₀⟩ := Ordinal.nonempty_toType_iff.mpr (Ordinal.omega_pos (1 : Ordinal.{v})).ne'
      ⟨toLex (m, x₀), rfl⟩)
    countableIntervalRel_prodLex_omega_one_iff

/-- Evaluating `countableCondensationProdLexOmegaOneOrderIso` on the condensation class of `p`
returns its first coordinate `(ofLex p).1`. -/
@[simp, grind =]
theorem countableCondensationProdLexOmegaOneOrderIso_mk (M : Type u) [LinearOrder M]
    (p : M ×ₗ (ω₁ : Ordinal.{v}).ToType) :
    countableCondensationProdLexOmegaOneOrderIso M (Order.countableCondensationMk p) =
      (ofLex p).1 :=
  rfl

/-- **Lemma 4.2** (`\label{right absorption for countable condensation}`): right absorption of
$\omega_1$ modulo the countable condensation; for every linear order $M$,
$(M \times_{\mathrm{lex}} \omega_1) / {\sim_\omega} \cong M$. -/
theorem nonempty_countableCondensation_prodLex_omega_one_orderIso (M : Type u) [LinearOrder M] :
    Nonempty (CountableCondensation (M ×ₗ (ω₁ : Ordinal.{v}).ToType) ≃o M) :=
  ⟨countableCondensationProdLexOmegaOneOrderIso M⟩

/-- Two elements of $M \times_{\mathrm{lex}} \omega_1^*$ lie in the same countable condensation
class if and only if they have the same first coordinate in $M$. -/
@[scoped simp, scoped grind =]
theorem countableIntervalRel_prodLex_omega_one_dual_iff {M : Type u} [LinearOrder M]
    (p q : M ×ₗ ((ω₁ : Ordinal.{v}).ToType)ᵒᵈ) :
    CountableIntervalRel p q ↔ (ofLex p).1 = (ofLex q).1 := by
  dsimp only [CountableIntervalRel]
  have aux : ∀ {a b : M ×ₗ ((ω₁ : Ordinal.{v}).ToType)ᵒᵈ}, a ≤ b →
      (Order.CountableIntervalRel a b ↔ (ofLex a).1 = (ofLex b).1) := by
    intro a b hab
    induction a using Lex.rec with | h pa =>
    induction b using Lex.rec with | h pb =>
    rcases pa with ⟨m₁, x₁⟩
    rcases pb with ⟨m₂, x₂⟩
    dsimp only [ofLex_toLex]
    have hm : m₁ ≤ m₂ := Prod.Lex.monotone_fst _ _ hab
    rcases hm.eq_or_lt with rfl | hlt
    · refine iff_of_true ?_ rfl
      rw [Order.countableIntervalRel_iff_Icc hab]
      have hx : x₁ ≤ x₂ := by
        simpa only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or] using hab
      have hsub : Set.Icc (toLex (m₁, x₁)) (toLex (m₁, x₂)) ⊆
          (fun z ↦ toLex (m₁, z)) '' Set.Icc x₁ x₂ := by
        intro r hr
        induction r using Lex.rec with | h pr =>
        rcases pr with ⟨m, z⟩
        have hm₁ : m₁ ≤ m := Prod.Lex.monotone_fst _ _ hr.1
        have hm₂ : m ≤ m₁ := Prod.Lex.monotone_fst _ _ hr.2
        obtain rfl := le_antisymm hm₂ hm₁
        refine ⟨z, ⟨?_, ?_⟩, rfl⟩
        · simpa only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or] using hr.1
        · simpa only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and, false_or] using hr.2
      have hcnt_x : Order.CountableIntervalRel x₁ x₂ := by
        rw [← OrderDual.toDual_ofDual x₁, ← OrderDual.toDual_ofDual x₂,
          Order.countableIntervalRel_toDual_iff]
        exact countableIntervalRel_omega_one_toType _ _
      exact (((Order.countableIntervalRel_iff_Icc hx).mp hcnt_x).image _).mono hsub
    · refine iff_of_false
        (fun hcnt ↦ not_countable_Ici_omega_one_toType (OrderDual.ofDual x₂) ?_) hlt.ne
      rw [Order.countableIntervalRel_iff_Icc hab] at hcnt
      have hinj : Function.Injective
          (fun z : (ω₁ : Ordinal.{v}).ToType ↦
            (toLex (m₂, OrderDual.toDual z) : M ×ₗ ((ω₁ : Ordinal.{v}).ToType)ᵒᵈ)) :=
        fun _ _ h ↦ OrderDual.toDual.injective ((Prod.mk.inj (toLex.injective h)).2)
      refine Set.countable_of_injective_of_countable_image hinj.injOn (hcnt.mono ?_)
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt),
        Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hz⟩)⟩
  rcases le_total p q with hpq | hqp
  · exact aux hpq
  · rw [Order.countableIntervalRel_comm, eq_comm]
    exact aux hqp

/-- Canonical order isomorphism $(M \times_{\mathrm{lex}} \omega_1^*) / {\sim_\omega} \simeq_o M$
witnessing right absorption of the reverse ordinal $\omega_1^*$ under lexicographic multiplication
modulo the countable condensation. -/
noncomputable def countableCondensationProdLexOmegaOneDualOrderIso (M : Type u) [LinearOrder M] :
    CountableCondensation (M ×ₗ ((ω₁ : Ordinal.{v}).ToType)ᵒᵈ) ≃o M :=
  Order.countableCondensationOrderIsoOfSurjective
    { toFun := fun p ↦ (ofLex p).1
      monotone' := Prod.Lex.monotone_fst_ofLex }
    (fun m ↦
      let ⟨x₀⟩ := Ordinal.nonempty_toType_iff.mpr (Ordinal.omega_pos (1 : Ordinal.{v})).ne'
      ⟨toLex (m, OrderDual.toDual x₀), rfl⟩)
    countableIntervalRel_prodLex_omega_one_dual_iff

/-- Evaluating `countableCondensationProdLexOmegaOneDualOrderIso` on the condensation class of `p`
returns its first coordinate `(ofLex p).1`. -/
@[simp, grind =]
theorem countableCondensationProdLexOmegaOneDualOrderIso_mk (M : Type u) [LinearOrder M]
    (p : M ×ₗ ((ω₁ : Ordinal.{v}).ToType)ᵒᵈ) :
    countableCondensationProdLexOmegaOneDualOrderIso M (Order.countableCondensationMk p) =
      (ofLex p).1 :=
  rfl

/-- Right absorption of $\omega_1^*$ modulo the countable condensation: for every linear order $M$,
$(M \times_{\mathrm{lex}} \omega_1^*) / {\sim_\omega} \cong M$. -/
theorem nonempty_countableCondensation_prodLex_omega_one_dual_orderIso
    (M : Type u) [LinearOrder M] :
    Nonempty (CountableCondensation (M ×ₗ ((ω₁ : Ordinal.{v}).ToType)ᵒᵈ) ≃o M) :=
  ⟨countableCondensationProdLexOmegaOneDualOrderIso M⟩

/-- Sharpness of uncountability in right absorption: if $L$ is countable and $M$ is a nontrivial
countable linear order, then $(M \times_{\mathrm{lex}} L) / {\sim_\omega}$ has at most one element
and therefore cannot be order-isomorphic to $M$. -/
theorem isEmpty_countableCondensation_prodLex_orderIso_of_countable
    (M : Type u) (L : Type v) [LinearOrder M] [Countable M] [Nontrivial M]
    [LinearOrder L] [Countable L] :
    IsEmpty (CountableCondensation (M ×ₗ L) ≃o M) := by
  refine ⟨fun e ↦ ?_⟩
  have : Countable (M ×ₗ L) := ofLex.countable_iff.mpr inferInstance
  have : Subsingleton M := e.symm.toEquiv.subsingleton
  exact false_of_nontrivial_of_subsingleton M

private theorem omega_one_mul_omega_two :
    (ω₁ : Ordinal.{u}) * Ordinal.omega.{u} 2 = Ordinal.omega.{u} 2 := by
  refine le_antisymm
    ((Ordinal.mul_le_iff_of_isSuccLimit (Cardinal.isSuccLimit_omega 2)).mpr fun b hb ↦ ?_)
    (Ordinal.le_mul_right _ (Ordinal.omega_pos 1))
  have hb_card : b.card ≤ ℵ₁ :=
    Ordinal.card_le_aleph_iff.mpr (by simpa only [one_add_one_eq_two] using hb)
  have hmul_card : ((ω₁ : Ordinal.{u}) * b).card ≤ ℵ₁ := by
    rw [Ordinal.card_mul, Ordinal.card_omega]
    exact (mul_le_mul_right hb_card ℵ₁).trans_eq
      (Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1))
  have hlt : (ω₁ : Ordinal.{u}) * b < Ordinal.omega.{u} 2 := by
    simpa only [one_add_one_eq_two] using Ordinal.card_le_aleph_iff.mp hmul_card
  exact hlt.le

/-- **Proposition 3.2** (`\label{omega2 condenses to itself mod cc}`): the countable condensation
quotient of the second uncountable ordinal $\omega_2$ is order-isomorphic to $\omega_2$ itself
($\omega_2 / {\sim_\omega} \cong \omega_2$). -/
theorem nonempty_countableCondensation_omega_two_orderIso :
    Nonempty (CountableCondensation (Ordinal.omega.{u} 2).ToType ≃o
      (Ordinal.omega.{u} 2).ToType) := by
  have htype :
      typeLT (Ordinal.omega.{u} 2).ToType =
        typeLT ((Ordinal.omega.{u} 2).ToType ×ₗ (ω₁ : Ordinal.{u}).ToType) := by
    rw [Ordinal.type_lt_prod_lex, Ordinal.type_toType, Ordinal.type_toType,
      omega_one_mul_omega_two]
  obtain ⟨erel⟩ := Ordinal.type_eq.mp htype
  let e : (Ordinal.omega.{u} 2).ToType ≃o
      (Ordinal.omega.{u} 2).ToType ×ₗ (ω₁ : Ordinal.{u}).ToType :=
    OrderIso.ofRelIsoLT erel
  exact ⟨e.countableCondensationCongr.trans
    (countableCondensationProdLexOmegaOneOrderIso (Ordinal.omega.{u} 2).ToType)⟩

/-- **Proposition 3.2** (`\label{omega2 condenses to itself mod cc}`): the ordinal order type of
$\omega_2 / {\sim_\omega}$ is $\omega_2$. -/
@[simp]
theorem countableCondensationType_omega_two :
    countableCondensationType (Ordinal.omega.{u} 2) = Ordinal.omega.{u} 2 := by
  obtain ⟨e⟩ := nonempty_countableCondensation_omega_two_orderIso.{u}
  rw [countableCondensationType_def, e.ordinalType_congr, Ordinal.type_toType]

/-- **Theorem 3.3** (`\label{rationals are universal}`, Cantor): every countable linear order
embeds order-isomorphically into a suborder of $\mathbb{Q}$. -/
theorem nonempty_orderEmbedding_rat (L : Type u) [LinearOrder L] [Countable L] :
    Nonempty (L ↪o ℚ) :=
  Order.embedding_from_countable_to_dense L ℚ

end Papers.arxiv_2509_14614
