module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown and Ricardo Suárez,
"The countable condensation on linear orders", arXiv:2509.14614 (v1),
https://arxiv.org/abs/2509.14614. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.Regular
public import Papers.arxiv_2509_14614.UniversalSet

/-!
# The Left-Regular Band of Right Identities and the Semigroup of Suborders of $U$

This module formalizes Definition 4.1 (`\label{d: multiplication mod the countable condensation}`)
and all results of Section 5 (`\label{s: left-regular band}`) of Jennifer Brown and Ricardo Suárez,
*The countable condensation on linear orders* (`arXiv:2509.14614v1`), inside
`namespace Papers.«arxiv-2509.14614»` at the level of linear order types
(`Order.LinearOrderType.{u}`):

1. **Right identities for multiplication $\cdot_\omega$ on `Order.LinearOrderType`**
   (`Papers.«arxiv-2509.14614».ccMul`,
   `Papers.«arxiv-2509.14614».countableCondensation_eq_one_iff`,
   `Papers.«arxiv-2509.14614».IsRightIdentityCC`,
   `Papers.«arxiv-2509.14614».isRightIdentityCC_iff`):
   using the countable condensation operator $\sigma \mapsto \sigma / {\sim_\omega}$
   (`Order.LinearOrderType.countableCondensation`) and condensed product
   $\sigma \cdot_\omega \tau := (\sigma \cdot \tau) / {\sim_\omega}$
   (`Papers.«arxiv-2509.14614».ccMul`, recalling `Order.LinearOrderType.ccMul` from
   `PaperLib.Order.Condensation.Product`), characterization of right identities via
   `Papers.«arxiv-2509.14614».OmegaOneRationalLine`, and explicit intended-domain right identities
   $\omega_1$, $\omega_1^*$, and $U$.
2. **The infinite non-commutative left-regular band $\mathcal{S}$ of right identities**
   (`Papers.«arxiv-2509.14614».RightIdentities`,
   `Papers.«arxiv-2509.14614».RightIdentities.instSemigroup`,
   `Papers.«arxiv-2509.14614».isLeftRegularBand_rightIdentities`,
   `Papers.«arxiv-2509.14614».instInfiniteRightIdentities`,
   `Papers.«arxiv-2509.14614».exists_mul_ne_mul_rightIdentities`): $\mathcal{S}$ is closed under
   $\cdot_\omega$ with $x \cdot_\omega y = x$, forming an infinite non-commutative left-regular
   band (and left-zero semigroup).
3. **Countable second factors and the semigroup $\mathcal{X}$ of suborders of $U$**
   (`Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_orderIso_punit_of_countable`,
   `Papers.«arxiv-2509.14614».ccMul_eq_one_of_countable`,
   `Papers.«arxiv-2509.14614».NonemptySubordersOfU`,
   `Papers.«arxiv-2509.14614».SubordersOfU`,
   `Papers.«arxiv-2509.14614».NonemptySubordersOfU.mul_eq_one_of_countable`,
   `Papers.«arxiv-2509.14614».NonemptySubordersOfU.mul_eq_left_of_not_countable`,
   `Papers.«arxiv-2509.14614».NonemptySubordersOfU.mul_self_eq_one_and_ne`,
   `Papers.«arxiv-2509.14614».SubordersOfU.zero_mul`,
   `Papers.«arxiv-2509.14614».SubordersOfU.mul_zero`,
   `Papers.«arxiv-2509.14614».SubordersOfU.mul_eq_one_of_countable`,
   `Papers.«arxiv-2509.14614».SubordersOfU.mul_eq_left_of_not_countable`,
   `Papers.«arxiv-2509.14614».not_isBand_nonemptySubordersOfU`,
   `Papers.«arxiv-2509.14614».not_isBand_subordersOfU`): whenever $L_1$ embeds into $U$ and $L_2$
   is countable (and both are nonempty), $(L_1 \times_{\mathrm{lex}} L_2) / {\sim_\omega} \cong 1$;
   both the nonempty suborders of $U$ and all suborders of $U$ form semigroups under $\cdot_\omega$
   that fail to be bands, obeying the full multiplication table of Section 5.

## Main declarations

- `Papers.«arxiv-2509.14614».ccMul`,
  `Papers.«arxiv-2509.14614».countableCondensation_eq_one_iff`,
  `Papers.«arxiv-2509.14614».IsRightIdentityCC`, `Papers.«arxiv-2509.14614».isRightIdentityCC_iff`
- `Papers.«arxiv-2509.14614».isRightIdentityCC_omega_one`,
  `Papers.«arxiv-2509.14614».isRightIdentityCC_omega_one_dual`,
  `Papers.«arxiv-2509.14614».isRightIdentityCC_omegaOneRationalLine`
- `Papers.«arxiv-2509.14614».RightIdentities`,
  `Papers.«arxiv-2509.14614».RightIdentities.mul_eq_left`,
  `Papers.«arxiv-2509.14614».RightIdentities.instSemigroup`,
  `Papers.«arxiv-2509.14614».isLeftRegularBand_rightIdentities`,
  `Papers.«arxiv-2509.14614».instInfiniteRightIdentities`,
  `Papers.«arxiv-2509.14614».exists_mul_ne_mul_rightIdentities`
- `Papers.«arxiv-2509.14614».nonempty_countableCondensation_prodLex_orderIso_punit_of_countable`,
  `Papers.«arxiv-2509.14614».ccMul_eq_one_of_countable`
- `Papers.«arxiv-2509.14614».NonemptySubordersOfU`,
  `Papers.«arxiv-2509.14614».NonemptySubordersOfU.instSemigroup`,
  `Papers.«arxiv-2509.14614».NonemptySubordersOfU.mul_eq_one_of_countable`,
  `Papers.«arxiv-2509.14614».NonemptySubordersOfU.mul_eq_left_of_not_countable`,
  `Papers.«arxiv-2509.14614».NonemptySubordersOfU.mul_self_eq_one_and_ne`,
  `Papers.«arxiv-2509.14614».SubordersOfU`,
  `Papers.«arxiv-2509.14614».SubordersOfU.instSemigroup`,
  `Papers.«arxiv-2509.14614».SubordersOfU.zero_mul`,
  `Papers.«arxiv-2509.14614».SubordersOfU.mul_zero`,
  `Papers.«arxiv-2509.14614».SubordersOfU.mul_eq_one_of_countable`,
  `Papers.«arxiv-2509.14614».SubordersOfU.mul_eq_left_of_not_countable`,
  `Papers.«arxiv-2509.14614».not_isBand_nonemptySubordersOfU`,
  `Papers.«arxiv-2509.14614».not_isBand_subordersOfU`

## Source correspondence

- `CountableCondensationToArXiv3.tex` (`arXiv:2509.14614v1`):
  - Introduction (`\label{s: introduction}`, line 137, infinitude of right identities):
    `Papers.«arxiv-2509.14614».instInfiniteRightIdentities`.
  - Section 4 (`\label{d: multiplication mod the countable condensation}`, lines 440–445):
    `Papers.«arxiv-2509.14614».ccMul` (recalling `Order.LinearOrderType.ccMul` from
    `PaperLib.Order.Condensation.Product`), `Papers.«arxiv-2509.14614».IsRightIdentityCC`,
    `Papers.«arxiv-2509.14614».isRightIdentityCC_iff`,
    `Papers.«arxiv-2509.14614».isRightIdentityCC_omega_one`,
    `Papers.«arxiv-2509.14614».isRightIdentityCC_omega_one_dual`,
    `Papers.«arxiv-2509.14614».isRightIdentityCC_omegaOneRationalLine`.
  - Section 5 (`\label{s: left-regular band}`, lines 516–685):
    - Definition 5.1 (`\label{d: semigroup}`): provided by Mathlib's `Semigroup` and
      `Semigroup.IsBand` / `Semigroup.IsLeftRegularBand` in
      `PaperLib.GroupTheory.Semigroup.Regular`.
    - Theorem 5.2 (`\label{big left-regular band}`):
      `Papers.«arxiv-2509.14614».RightIdentities`,
      `Papers.«arxiv-2509.14614».RightIdentities.mul_eq_left`,
      `Papers.«arxiv-2509.14614».RightIdentities.instSemigroup`,
      `Papers.«arxiv-2509.14614».isLeftRegularBand_rightIdentities`,
      `Papers.«arxiv-2509.14614».exists_mul_ne_mul_rightIdentities`.
    - Non-idempotence remark after Theorem 5.2 (line 571):
      `Papers.«arxiv-2509.14614».NonemptySubordersOfU.mul_self_eq_one_and_ne`,
      `Papers.«arxiv-2509.14614».not_isBand_nonemptySubordersOfU`,
      `Papers.«arxiv-2509.14614».not_isBand_subordersOfU`.
    - Lemma 5.3 (`\label{countable second term}`):
      `nonempty_countableCondensation_prodLex_orderIso_punit_of_countable`,
      `Papers.«arxiv-2509.14614».ccMul_eq_one_of_countable`,
      `Papers.«arxiv-2509.14614».NonemptySubordersOfU.mul_eq_one_of_countable`,
      `Papers.«arxiv-2509.14614».SubordersOfU.mul_eq_one_of_countable`.
    - Theorem 5.4 (`\label{suborders of U is a semigroup}`) and multiplication table
      (lines 591–684): `Papers.«arxiv-2509.14614».suborder_of_U_ccMul`,
      `Papers.«arxiv-2509.14614».singleton_suborder_of_U`,
      `Papers.«arxiv-2509.14614».ccMul_assoc_of_suborders`,
      `Papers.«arxiv-2509.14614».NonemptySubordersOfU`,
      `Papers.«arxiv-2509.14614».NonemptySubordersOfU.instSemigroup`,
      `Papers.«arxiv-2509.14614».NonemptySubordersOfU.mul_eq_left_of_not_countable`,
      `Papers.«arxiv-2509.14614».SubordersOfU`,
      `Papers.«arxiv-2509.14614».SubordersOfU.instSemigroup`,
      `Papers.«arxiv-2509.14614».SubordersOfU.zero_mul`,
      `Papers.«arxiv-2509.14614».SubordersOfU.mul_zero`,
      `Papers.«arxiv-2509.14614».SubordersOfU.mul_eq_left_of_not_countable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_14614

open Cardinal Order PaperLib PaperLib.Order
open scoped Ordinal Papers.arxiv_2509_14614

universe u v

/-! ### 1. Countable second-factor collapse at the linear-order level -/

/-- **Lemma 5.3** (`\label{countable second term}`): if `L₁` embeds into
`Papers.«arxiv-2509.14614».OmegaOneRationalLine` and `L₂` is countable (with both `L₁` and `L₂`
nonempty), then the countable condensation of the lexicographic product `L₁ ×ₗ L₂` is
order-isomorphic to `PUnit` (`(L₁ L₂) / ∼_ω ≅ 1`). Note that `L₂` need not be assumed to embed
into `OmegaOneRationalLine` separately, as every countable linear order already embeds into `ℚ` and
hence into `OmegaOneRationalLine`. -/
theorem nonempty_countableCondensation_prodLex_orderIso_punit_of_countable
    {L₁ : Type u} {L₂ : Type v} [LinearOrder L₁] [LinearOrder L₂]
    [Nonempty L₁] [Nonempty L₂] [Countable L₂]
    (h₁ : Nonempty (L₁ ↪o OmegaOneRationalLine)) :
    Nonempty (Order.CountableCondensation (L₁ ×ₗ L₂) ≃o PUnit) := by
  have hcc₁ : Nonempty (Order.CountableCondensation L₁ ≃o PUnit.{1}) :=
    nonempty_countableCondensation_orderIso_punit_of_orderEmbedding h₁
  obtain ⟨_, hrel₁⟩ := nonempty_countableCondensation_orderIso_punit_iff.mp hcc₁
  refine nonempty_countableCondensation_orderIso_punit_iff.mpr ⟨inferInstance, fun p q ↦ ?_⟩
  rw [countableIntervalRel_iff]
  have hsub : Set.uIcc p q ⊆
      toLex '' (Set.uIcc (ofLex p).1 (ofLex q).1 ×ˢ (Set.univ : Set L₂)) := by
    intro r hr
    refine ⟨ofLex r, ⟨?_, trivial⟩, toLex_ofLex r⟩
    exact (Prod.Lex.monotone_fst_ofLex (α := L₁) (β := L₂)).image_uIcc_subset ⟨r, hr, rfl⟩
  exact (((hrel₁ (ofLex p).1 (ofLex q).1).prod Set.countable_univ).image toLex).mono hsub

/-! ### 2. Universality and countable collapse on `Order.LinearOrderType` -/

/-- **Definition 4.1** (`\label{d: multiplication mod the countable condensation}`): multiplication
modulo the countable condensation on `Order.LinearOrderType.{u}`,
$\sigma \cdot_\omega \tau := (\sigma \cdot \tau) / {\sim_\omega}$. -/
noncomputable abbrev ccMul (σ τ : LinearOrderType.{u}) : LinearOrderType.{u} :=
  LinearOrderType.ccMul σ τ

/-- A linear order type `σ` condenses to `1` modulo the countable condensation if and only if
`σ ≠ 0` and `σ.ToType` embeds into `Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
theorem countableCondensation_eq_one_iff {σ : LinearOrderType.{u}} :
    σ.countableCondensation = 1 ↔
      σ ≠ 0 ∧ Nonempty (σ.ToType ↪o OmegaOneRationalLine) := by
  rw [LinearOrderType.countableCondensation_eq_mk_toType, LinearOrderType.mk_eq_one_iff]
  refine ⟨fun ⟨hU⟩ ↦ ?_, fun ⟨hne, hemb⟩ ↦ ?_⟩
  · have hcc : Nonempty (Order.CountableCondensation σ.ToType ≃o PUnit.{1}) :=
      ⟨OrderIso.ofUnique _ _⟩
    have hne_ty : Nonempty σ.ToType :=
      (nonempty_countableCondensation_orderIso_punit_iff.mp hcc).1
    exact ⟨LinearOrderType.nonempty_toType_iff.mp hne_ty,
      (nonempty_countableCondensation_orderIso_punit_iff_orderEmbedding (L := σ.ToType)).mp hcc⟩
  · have : Nonempty σ.ToType := LinearOrderType.nonempty_toType_iff.mpr hne
    obtain ⟨e⟩ :=
      nonempty_countableCondensation_orderIso_punit_of_orderEmbedding.{u, 0} (L := σ.ToType) hemb
    exact ⟨e.toEquiv.unique⟩

/-- **Lemma 5.3** (`\label{countable second term}`): if `σ ≠ 0` embeds into
`Papers.«arxiv-2509.14614».OmegaOneRationalLine` and `τ ≠ 0` is countable, then `σ.ccMul τ = 1`.
-/
theorem ccMul_eq_one_of_countable {σ τ : LinearOrderType.{u}}
    (hσ₀ : σ ≠ 0) (hσ : Nonempty (σ.ToType ↪o OmegaOneRationalLine))
    (hτ₀ : τ ≠ 0) (hτ : Countable τ.ToType) :
    σ.ccMul τ = 1 := by
  have : Nonempty σ.ToType := LinearOrderType.nonempty_toType_iff.mpr hσ₀
  have : Nonempty τ.ToType := LinearOrderType.nonempty_toType_iff.mpr hτ₀
  obtain ⟨e⟩ := nonempty_countableCondensation_prodLex_orderIso_punit_of_countable.{u, u, 0}
    (L₁ := σ.ToType) (L₂ := τ.ToType) hσ
  rw [LinearOrderType.ccMul_eq_mk_toType, LinearOrderType.mk_eq_one_iff]
  exact ⟨e.toEquiv.unique⟩

/-! ### 3. Right identities for $\cdot_\omega$ -/

/-- A linear order type `τ` is a right identity for `Papers.«arxiv-2509.14614».ccMul` when
`σ.ccMul τ = σ` for every `σ : Order.LinearOrderType.{u}`. -/
@[expose]
def IsRightIdentityCC (τ : LinearOrderType.{u}) : Prop :=
  ∀ σ : LinearOrderType.{u}, σ.ccMul τ = σ

/-- Definitional expansion of `Papers.«arxiv-2509.14614».IsRightIdentityCC`. -/
theorem isRightIdentityCC_def (τ : LinearOrderType.{u}) :
    IsRightIdentityCC τ ↔ ∀ σ : LinearOrderType.{u}, σ.ccMul τ = σ :=
  Iff.rfl

/-- `LinearOrderType.mk L` is a right identity for `ccMul` if and only if
`(M ×ₗ L) / ∼_ω ≅ M` for every linear order `M : Type u`. -/
theorem isRightIdentityCC_mk_iff {L : Type u} [LinearOrder L] :
    IsRightIdentityCC (LinearOrderType.mk L) ↔
      ∀ (M : Type u) [LinearOrder M], Nonempty (Order.CountableCondensation (M ×ₗ L) ≃o M) := by
  refine ⟨fun h M _ ↦ LinearOrderType.mk_eq.mp (h (LinearOrderType.mk M)), fun h σ ↦ ?_⟩
  induction σ using LinearOrderType.ind with | mk M =>
  exact LinearOrderType.mk_eq.mpr (h M)

/-- A linear order type `τ` is a right identity for `ccMul` if and only if `τ.ToType` embeds into
`Papers.«arxiv-2509.14614».OmegaOneRationalLine` and is uncountable. -/
theorem isRightIdentityCC_iff {τ : LinearOrderType.{u}} :
    IsRightIdentityCC τ ↔
      Nonempty (τ.ToType ↪o OmegaOneRationalLine) ∧ ¬ Countable τ.ToType := by
  conv_lhs => rw [← LinearOrderType.mk_toType τ]
  rw [isRightIdentityCC_mk_iff]
  exact nonempty_countableCondensation_prodLex_orderIso_iff

/-- Every right identity for `ccMul` is nonzero. -/
theorem IsRightIdentityCC.ne_zero {τ : LinearOrderType.{u}} (hτ : IsRightIdentityCC τ) :
    τ ≠ 0 := by
  rintro rfl
  have h1 := hτ 1
  rw [LinearOrderType.ccMul_zero] at h1
  exact zero_ne_one h1

/-- The ordinal $\omega_1$ is a right identity for multiplication modulo the countable
condensation. -/
theorem isRightIdentityCC_omega_one :
    IsRightIdentityCC (Ordinal.toLinearOrderType (ω₁ : Ordinal.{u})) := by
  rw [Ordinal.toLinearOrderType_def, isRightIdentityCC_mk_iff]
  intro M _
  exact nonempty_countableCondensation_prodLex_omega_one_orderIso M

/-- The reverse ordinal $\omega_1^*$ is a right identity for multiplication modulo the countable
condensation. -/
theorem isRightIdentityCC_omega_one_dual :
    IsRightIdentityCC (LinearOrderType.dual (Ordinal.toLinearOrderType (ω₁ : Ordinal.{u}))) := by
  rw [Ordinal.toLinearOrderType_def, LinearOrderType.dual_mk, isRightIdentityCC_mk_iff]
  intro M _
  exact nonempty_countableCondensation_prodLex_omega_one_dual_orderIso M

/-- The $\omega_1$-lengthened rational line $U$ (lifted to `Type u`) is a right identity for
multiplication modulo the countable condensation. -/
theorem isRightIdentityCC_omegaOneRationalLine :
    IsRightIdentityCC (LinearOrderType.lift.{u} (LinearOrderType.mk OmegaOneRationalLine)) := by
  rw [LinearOrderType.lift_mk, isRightIdentityCC_mk_iff,
    nonempty_countableCondensation_prodLex_orderIso_iff]
  refine ⟨⟨ULift.orderIso.toOrderEmbedding⟩, fun hcnt ↦ ?_⟩
  exact OmegaOneRationalLine.not_countable_omegaOneRationalLine
    (Equiv.ulift.symm.injective.countable)

/-! ### 4. The infinite non-commutative left-regular band $\mathcal{S}$ of right identities -/

/-- The carrier $\mathcal{S}$ of all right identities in `Order.LinearOrderType.{u}` for
multiplication modulo the countable condensation. -/
@[expose]
def RightIdentities : Type (u + 1) :=
  {τ : LinearOrderType.{u} // IsRightIdentityCC τ}

namespace RightIdentities

/-- Multiplication on `Papers.«arxiv-2509.14614».RightIdentities` induced by
`Order.LinearOrderType.ccMul`. -/
noncomputable instance instMul : Mul RightIdentities.{u} where
  mul x y := ⟨x.1.ccMul y.1, (y.2 x.1).symm ▸ x.2⟩

/-- Coercion of `x * y` in `Papers.«arxiv-2509.14614».RightIdentities` to `Order.LinearOrderType`
is `x.1.ccMul y.1`. -/
@[simp, grind =]
theorem coe_mul (x y : RightIdentities.{u}) : (x * y).1 = x.1.ccMul y.1 :=
  rfl

/-- For any two right identities `x, y ∈ S`, their product satisfies `x * y = x`. -/
theorem mul_eq_left (x y : RightIdentities.{u}) : x * y = x :=
  Subtype.ext (y.2 x.1)

/-- `Papers.«arxiv-2509.14614».RightIdentities` forms a semigroup under multiplication modulo the
countable condensation. -/
noncomputable instance instSemigroup : Semigroup RightIdentities.{u} where
  mul_assoc x y z := by rw [mul_eq_left, mul_eq_left, mul_eq_left]

/-- `Papers.«arxiv-2509.14614».RightIdentities` is inhabited by $\omega_1$. -/
noncomputable instance instInhabited : Inhabited RightIdentities.{u} :=
  ⟨⟨Ordinal.toLinearOrderType (ω₁ : Ordinal.{u}), isRightIdentityCC_omega_one⟩⟩

end RightIdentities

/-- **Theorem 5.2** (`\label{big left-regular band}`): the set $\mathcal{S}$ of right identities
for $\cdot_\omega$ forms a left-regular band; every element is idempotent (`x * x = x`) and
`x * y * x = x * y` for all `x, y ∈ S`. -/
theorem isLeftRegularBand_rightIdentities :
    Semigroup.IsLeftRegularBand RightIdentities.{u} := by
  rw [Semigroup.isLeftRegularBand_iff, Semigroup.isBand_iff]
  exact ⟨fun x ↦ RightIdentities.mul_eq_left x x,
    fun x y ↦ RightIdentities.mul_eq_left (x * y) x⟩

/-- `Papers.«arxiv-2509.14614».RightIdentities` is non-commutative:
$\omega_1 \cdot_\omega \omega_1^* = \omega_1 \ne \omega_1^* = \omega_1^* \cdot_\omega \omega_1$.
-/
theorem exists_mul_ne_mul_rightIdentities :
    ∃ x y : RightIdentities.{u}, x * y ≠ y * x := by
  let x : RightIdentities.{u} :=
    ⟨Ordinal.toLinearOrderType (ω₁ : Ordinal.{u}), isRightIdentityCC_omega_one⟩
  let y : RightIdentities.{u} :=
    ⟨LinearOrderType.dual (Ordinal.toLinearOrderType (ω₁ : Ordinal.{u})),
      isRightIdentityCC_omega_one_dual⟩
  refine ⟨x, y, ?_⟩
  rw [RightIdentities.mul_eq_left, RightIdentities.mul_eq_left]
  intro hxy
  have hmk :
      LinearOrderType.mk (ω₁ : Ordinal.{u}).ToType =
        LinearOrderType.mk ((ω₁ : Ordinal.{u}).ToType)ᵒᵈ :=
    congrArg Subtype.val hxy
  obtain ⟨e⟩ := LinearOrderType.mk_eq.mp hmk
  exact not_isMin (e ⊥) (e.isMin_apply.mpr isMin_bot)

private abbrev rightIdentityWitnessChain (n : ℕ) : Type :=
  Fin n ⊕ₗ (ℚ ⊕ₗ (ω₁ : Ordinal.{0}).ToType)

private noncomputable def rightIdentityWitnessEmb (n : ℕ) :
    rightIdentityWitnessChain n ↪o OmegaOneRationalLine :=
  OrderEmbedding.ofStrictMono
    (fun x ↦ match ofLex x with
      | Sum.inl k => OmegaOneRationalLine.qNeg OmegaOneRationalLine.zeroIdx (k.1 : ℚ)
      | Sum.inr r => match ofLex r with
        | Sum.inl q => OmegaOneRationalLine.qMid q
        | Sum.inr α => OmegaOneRationalLine.uPos α)
    fun x y hxy ↦ by
      induction x using Lex.rec with | h sx =>
      induction y using Lex.rec with | h sy =>
      rcases sx with k₁ | rx <;> rcases sy with k₂ | ry
      · have hk : k₁ < k₂ := Sum.Lex.inl_lt_inl_iff.mp hxy
        exact (OmegaOneRationalLine.qNeg OmegaOneRationalLine.zeroIdx).strictMono
          (Nat.cast_lt.mpr hk)
      · induction ry using Lex.rec with | h sry =>
        rcases sry with q | α
        · exact OmegaOneRationalLine.qNeg_lt_qMid _ _ _
        · exact (OmegaOneRationalLine.qNeg_lt_qMid _ _ 0).trans
            (OmegaOneRationalLine.qMid_lt_uPos α 0)
      · exact (Sum.Lex.not_inr_lt_inl hxy).elim
      · have hr : rx < ry := Sum.Lex.inr_lt_inr_iff.mp hxy
        induction rx using Lex.rec with | h srx =>
        induction ry using Lex.rec with | h sry =>
        rcases srx with q₁ | α₁ <;> rcases sry with q₂ | α₂
        · exact OmegaOneRationalLine.qMid.strictMono (Sum.Lex.inl_lt_inl_iff.mp hr)
        · exact OmegaOneRationalLine.qMid_lt_uPos α₂ q₁
        · exact (Sum.Lex.not_inr_lt_inl hr).elim
        · exact OmegaOneRationalLine.uPos.strictMono (Sum.Lex.inr_lt_inr_iff.mp hr)

private theorem not_countable_rightIdentityWitnessChain (n : ℕ) :
    ¬ Countable (rightIdentityWitnessChain n) := by
  intro hcnt
  have hinj : Function.Injective (fun α : (ω₁ : Ordinal.{0}).ToType ↦
      (toLex (Sum.inr (toLex (Sum.inr α))) : rightIdentityWitnessChain n)) :=
    toLex.injective.comp (Sum.inr_injective.comp (toLex.injective.comp Sum.inr_injective))
  have : Countable (ω₁ : Ordinal.{0}).ToType := hinj.countable
  have hle : #(ω₁ : Ordinal.{0}).ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_toType, Ordinal.card_omega] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge hle

private def finiteIicSet (A : Type*) [Preorder A] : Set A :=
  {x : A | (Set.Iic x).Finite}

private theorem natCard_finiteIicSet_congr {A B : Type*} [LinearOrder A] [LinearOrder B]
    (e : A ≃o B) :
    Nat.card ↥(finiteIicSet A) = Nat.card ↥(finiteIicSet B) := by
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, ?_⟩
      invFun := fun y ↦ ⟨e.symm y.1, ?_⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  · change (Set.Iic (e x.1)).Finite
    rw [← e.image_Iic]
    exact x.2.image e
  · change (Set.Iic (e.symm y.1)).Finite
    rw [← e.symm.image_Iic]
    exact y.2.image e.symm

private theorem finiteIicSet_rightIdentityWitnessChain (n : ℕ) :
    finiteIicSet (rightIdentityWitnessChain n) =
      Set.range (fun k : Fin n ↦ (toLex (Sum.inl k) : rightIdentityWitnessChain n)) := by
  ext x
  simp only [finiteIicSet, Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun hfin ↦ ?_, ?_⟩
  · induction x using Lex.rec with | h sx =>
    rcases sx with k | r
    · exact ⟨k, rfl⟩
    · exfalso
      induction r using Lex.rec with | h sr =>
      rcases sr with q | α
      · let f : ℕ → ↥(Set.Iic (toLex (Sum.inr (toLex (Sum.inl q))) :
            rightIdentityWitnessChain n)) := fun m ↦
          ⟨toLex (Sum.inr (toLex (Sum.inl (q - (m : ℚ))))),
            Sum.Lex.inr_le_inr_iff.mpr (Sum.Lex.inl_le_inl_iff.mpr (sub_le_self q m.cast_nonneg))⟩
        have hf : Function.Injective f := fun m₁ m₂ h ↦ by
          have h1 := toLex.injective (Sum.inr.inj (toLex.injective (congrArg Subtype.val h)))
          have hq : q - (m₁ : ℚ) = q - (m₂ : ℚ) := Sum.inl.inj h1
          exact Nat.cast_inj.mp (sub_right_inj.mp hq)
        have : Finite ↥(Set.Iic (toLex (Sum.inr (toLex (Sum.inl q))) :
            rightIdentityWitnessChain n)) := hfin.to_subtype
        have : Finite ℕ := Finite.of_injective f hf
        exact not_finite ℕ
      · let f : ℕ → ↥(Set.Iic (toLex (Sum.inr (toLex (Sum.inr α))) :
            rightIdentityWitnessChain n)) := fun m ↦
          ⟨toLex (Sum.inr (toLex (Sum.inl (m : ℚ)))),
            Sum.Lex.inr_le_inr_iff.mpr (Sum.Lex.inl_le_inr _ _)⟩
        have hf : Function.Injective f := fun m₁ m₂ h ↦ by
          have h1 := toLex.injective (Sum.inr.inj (toLex.injective (congrArg Subtype.val h)))
          exact Nat.cast_inj.mp (Sum.inl.inj h1)
        have : Finite ↥(Set.Iic (toLex (Sum.inr (toLex (Sum.inr α))) :
            rightIdentityWitnessChain n)) := hfin.to_subtype
        have : Finite ℕ := Finite.of_injective f hf
        exact not_finite ℕ
  · rintro ⟨k, rfl⟩
    refine (Set.finite_range (fun j : Fin n ↦
      (toLex (Sum.inl j) : rightIdentityWitnessChain n))).subset ?_
    intro y hy
    induction y using Lex.rec with | h sy =>
    rcases sy with j | r
    · exact ⟨j, rfl⟩
    · exact (Sum.Lex.not_inr_le_inl hy).elim

private theorem natCard_finiteIicSet_rightIdentityWitnessChain (n : ℕ) :
    Nat.card ↥(finiteIicSet (rightIdentityWitnessChain n)) = n := by
  rw [finiteIicSet_rightIdentityWitnessChain]
  have hinj : Function.Injective
      (fun k : Fin n ↦ (toLex (Sum.inl k) : rightIdentityWitnessChain n)) :=
    toLex.injective.comp Sum.inl_injective
  simpa only [Nat.card_fin] using (Nat.card_congr (Equiv.ofInjective _ hinj)).symm

/-- The left-regular band $\mathcal{S}$ of right identities for multiplication modulo the
countable condensation is infinite. -/
instance instInfiniteRightIdentities : Infinite RightIdentities.{u} := by
  have hmem : ∀ n : ℕ,
      IsRightIdentityCC
        (LinearOrderType.lift.{u} (LinearOrderType.mk (rightIdentityWitnessChain n))) :=
    fun n ↦ by
      rw [LinearOrderType.lift_mk, isRightIdentityCC_mk_iff,
        nonempty_countableCondensation_prodLex_orderIso_iff]
      exact ⟨⟨ULift.orderIso.toOrderEmbedding.trans (rightIdentityWitnessEmb n)⟩,
        fun hcnt ↦ not_countable_rightIdentityWitnessChain n
          (Equiv.ulift.symm.injective.countable)⟩
  refine Infinite.of_injective
    (fun n : ℕ ↦
      (⟨LinearOrderType.lift.{u} (LinearOrderType.mk (rightIdentityWitnessChain n)),
        hmem n⟩ : RightIdentities.{u}))
    fun m n h ↦ ?_
  have hmk :
      LinearOrderType.mk (rightIdentityWitnessChain m) =
        LinearOrderType.mk (rightIdentityWitnessChain n) :=
    LinearOrderType.lift_inj.mp (congrArg Subtype.val h)
  obtain ⟨e⟩ := LinearOrderType.mk_eq.mp hmk
  simpa only [natCard_finiteIicSet_rightIdentityWitnessChain] using natCard_finiteIicSet_congr e

/-! ### 5. The semigroups $\mathcal{X}$ of suborders of $U$ and their multiplication table -/

/-- Suborders of `Papers.«arxiv-2509.14614».OmegaOneRationalLine` are closed under `ccMul`. -/
theorem suborder_of_U_ccMul {σ τ : LinearOrderType.{u}}
    (hσ : Nonempty (σ.ToType ↪o OmegaOneRationalLine))
    (hτ : Nonempty (τ.ToType ↪o OmegaOneRationalLine)) :
    Nonempty ((σ.ccMul τ).ToType ↪o OmegaOneRationalLine) := by
  obtain ⟨f⟩ := hσ
  obtain ⟨g⟩ := hτ
  let uType : LinearOrderType.{u} :=
    LinearOrderType.lift.{u} (LinearOrderType.mk OmegaOneRationalLine)
  have hτ_le : τ ≤ uType := by
    rw [← LinearOrderType.mk_toType τ]
    dsimp only [uType]
    rw [LinearOrderType.lift_mk, LinearOrderType.mk_le_mk_iff]
    exact ⟨g.trans ULift.orderIso.symm.toOrderEmbedding⟩
  have hprod_le : σ.ccMul τ ≤ σ := by
    calc
      σ.ccMul τ ≤ σ.ccMul uType := LinearOrderType.ccMul_mono le_rfl hτ_le
      _ = σ := isRightIdentityCC_omegaOneRationalLine σ
  obtain ⟨h⟩ := LinearOrderType.le_def.mp hprod_le
  exact ⟨h.trans f⟩

/-- The singleton linear order type `1` embeds into
`Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
theorem singleton_suborder_of_U :
    Nonempty ((1 : LinearOrderType.{u}).ToType ↪o OmegaOneRationalLine) :=
  ⟨OrderEmbedding.ofStrictMono (fun _ ↦ OmegaOneRationalLine.qMid 0)
    fun a b h ↦ (lt_irrefl _ (Subsingleton.elim a b ▸ h)).elim⟩

private theorem countable_toType_one : Countable (1 : LinearOrderType.{u}).ToType :=
  inferInstance

/-- Associativity of `ccMul` across any three suborders of
`Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
theorem ccMul_assoc_of_suborders {σ τ υ : LinearOrderType.{u}}
    (hσ : Nonempty (σ.ToType ↪o OmegaOneRationalLine))
    (hτ : Nonempty (τ.ToType ↪o OmegaOneRationalLine))
    (hυ : Nonempty (υ.ToType ↪o OmegaOneRationalLine)) :
    (σ.ccMul τ).ccMul υ = σ.ccMul (τ.ccMul υ) := by
  by_cases hσ₀ : σ = 0
  · subst hσ₀; simp
  by_cases hτ₀ : τ = 0
  · subst hτ₀; simp
  by_cases hυ₀ : υ = 0
  · subst hυ₀; simp
  by_cases hτ_cnt : Countable τ.ToType <;> by_cases hυ_cnt : Countable υ.ToType
  · rw [ccMul_eq_one_of_countable hσ₀ hσ hτ₀ hτ_cnt,
      ccMul_eq_one_of_countable zero_ne_one.symm singleton_suborder_of_U hυ₀ hυ_cnt,
      ccMul_eq_one_of_countable hτ₀ hτ hυ₀ hυ_cnt,
      ccMul_eq_one_of_countable hσ₀ hσ zero_ne_one.symm countable_toType_one]
  · have hυ_id : IsRightIdentityCC υ := isRightIdentityCC_iff.mpr ⟨hυ, hυ_cnt⟩
    rw [hυ_id (σ.ccMul τ), hυ_id τ]
  · have hτ_id : IsRightIdentityCC τ := isRightIdentityCC_iff.mpr ⟨hτ, hτ_cnt⟩
    rw [hτ_id σ, ccMul_eq_one_of_countable hσ₀ hσ hυ₀ hυ_cnt,
      ccMul_eq_one_of_countable hτ₀ hτ hυ₀ hυ_cnt,
      ccMul_eq_one_of_countable hσ₀ hσ zero_ne_one.symm countable_toType_one]
  · have hτ_id : IsRightIdentityCC τ := isRightIdentityCC_iff.mpr ⟨hτ, hτ_cnt⟩
    have hυ_id : IsRightIdentityCC υ := isRightIdentityCC_iff.mpr ⟨hυ, hυ_cnt⟩
    rw [hτ_id σ, hυ_id σ, hυ_id τ, hτ_id σ]

/-- The carrier $\mathcal{X}$ of nonempty linear order types embedding into
`Papers.«arxiv-2509.14614».OmegaOneRationalLine` (equivalently, linear order types condensing to `1`
modulo the countable condensation). -/
@[expose]
def NonemptySubordersOfU : Type (u + 1) :=
  {τ : LinearOrderType.{u} // τ ≠ 0 ∧ Nonempty (τ.ToType ↪o OmegaOneRationalLine)}

namespace NonemptySubordersOfU

/-- Singleton linear order type `1` as an element of
`Papers.«arxiv-2509.14614».NonemptySubordersOfU`. -/
instance instOne : One NonemptySubordersOfU.{u} :=
  ⟨⟨1, zero_ne_one.symm, singleton_suborder_of_U⟩⟩

/-- Coercion of `1 : NonemptySubordersOfU` to `Order.LinearOrderType` is `1`. -/
@[simp, grind =]
theorem coe_one : (1 : NonemptySubordersOfU.{u}).1 = 1 :=
  rfl

/-- `Papers.«arxiv-2509.14614».NonemptySubordersOfU` is inhabited by `1`. -/
instance instInhabited : Inhabited NonemptySubordersOfU.{u} :=
  ⟨1⟩

/-- Multiplication on `Papers.«arxiv-2509.14614».NonemptySubordersOfU` induced by
`Order.LinearOrderType.ccMul`. -/
noncomputable instance instMul : Mul NonemptySubordersOfU.{u} where
  mul x y :=
    ⟨x.1.ccMul y.1, LinearOrderType.ccMul_ne_zero x.2.1 y.2.1, suborder_of_U_ccMul x.2.2 y.2.2⟩

/-- Coercion of `x * y` in `Papers.«arxiv-2509.14614».NonemptySubordersOfU` to
`Order.LinearOrderType` is `x.1.ccMul y.1`. -/
@[simp, grind =]
theorem coe_mul (x y : NonemptySubordersOfU.{u}) : (x * y).1 = x.1.ccMul y.1 :=
  rfl

/-- **Theorem 5.4** (`\label{suborders of U is a semigroup}`): semigroup structure on nonempty
suborders of $U$ under multiplication modulo the countable condensation. -/
noncomputable instance instSemigroup : Semigroup NonemptySubordersOfU.{u} where
  mul_assoc x y z := Subtype.ext (ccMul_assoc_of_suborders x.2.2 y.2.2 z.2.2)

/-- Left column of the multiplication table for $\mathcal{X}$: when the second factor `y` is
countable, `x * y = 1`. -/
theorem mul_eq_one_of_countable (x y : NonemptySubordersOfU.{u})
    (hy : Countable y.1.ToType) :
    x * y = 1 :=
  Subtype.ext (ccMul_eq_one_of_countable x.2.1 x.2.2 y.2.1 hy)

/-- Right column of the multiplication table for $\mathcal{X}$: when the second factor `y` is
uncountable, `x * y = x`. -/
theorem mul_eq_left_of_not_countable (x y : NonemptySubordersOfU.{u})
    (hy : ¬ Countable y.1.ToType) :
    x * y = x :=
  Subtype.ext (isRightIdentityCC_iff.mpr ⟨y.2.2, hy⟩ x.1)

/-- Non-idempotence for arbitrary countable nonempty suborders `x ≠ 1` of $U$ (Section 5, line
571): `x * x = 1` and `x * x ≠ x`. -/
theorem mul_self_eq_one_and_ne (x : NonemptySubordersOfU.{u}) (hcnt : Countable x.1.ToType)
    (hne : x ≠ 1) :
    x * x = 1 ∧ x * x ≠ x := by
  have hmul : x * x = 1 := mul_eq_one_of_countable x x hcnt
  exact ⟨hmul, fun h ↦ hne (h.symm.trans hmul)⟩

end NonemptySubordersOfU

/-- The carrier of all (possibly empty) linear order types embedding into
`Papers.«arxiv-2509.14614».OmegaOneRationalLine`. -/
@[expose]
def SubordersOfU : Type (u + 1) :=
  {τ : LinearOrderType.{u} // Nonempty (τ.ToType ↪o OmegaOneRationalLine)}

namespace SubordersOfU

/-- Empty linear order type `0` as an element of `Papers.«arxiv-2509.14614».SubordersOfU`. -/
instance instZero : Zero SubordersOfU.{u} :=
  ⟨⟨0, ⟨OrderEmbedding.ofIsEmpty⟩⟩⟩

/-- Singleton linear order type `1` as an element of `Papers.«arxiv-2509.14614».SubordersOfU`. -/
instance instOne : One SubordersOfU.{u} :=
  ⟨⟨1, singleton_suborder_of_U⟩⟩

/-- Coercion of `0 : SubordersOfU` to `Order.LinearOrderType` is `0`. -/
@[simp, grind =]
theorem coe_zero : (0 : SubordersOfU.{u}).1 = 0 :=
  rfl

/-- Coercion of `1 : SubordersOfU` to `Order.LinearOrderType` is `1`. -/
@[simp, grind =]
theorem coe_one : (1 : SubordersOfU.{u}).1 = 1 :=
  rfl

/-- `Papers.«arxiv-2509.14614».SubordersOfU` is inhabited by `0`. -/
instance instInhabited : Inhabited SubordersOfU.{u} :=
  ⟨0⟩

/-- Multiplication on `Papers.«arxiv-2509.14614».SubordersOfU` induced by
`Order.LinearOrderType.ccMul`. -/
noncomputable instance instMul : Mul SubordersOfU.{u} where
  mul x y := ⟨x.1.ccMul y.1, suborder_of_U_ccMul x.2 y.2⟩

/-- Coercion of `x * y` in `Papers.«arxiv-2509.14614».SubordersOfU` to `Order.LinearOrderType`
is `x.1.ccMul y.1`. -/
@[simp, grind =]
theorem coe_mul (x y : SubordersOfU.{u}) : (x * y).1 = x.1.ccMul y.1 :=
  rfl

/-- **Theorem 5.4** (`\label{suborders of U is a semigroup}`): semigroup structure on all suborders
of $U$ under multiplication modulo the countable condensation. -/
noncomputable instance instSemigroup : Semigroup SubordersOfU.{u} where
  mul_assoc x y z := Subtype.ext (ccMul_assoc_of_suborders x.2 y.2 z.2)

/-- Left zero absorption in `Papers.«arxiv-2509.14614».SubordersOfU`: `0 * x = 0`. -/
@[simp]
theorem zero_mul (x : SubordersOfU.{u}) : 0 * x = 0 :=
  Subtype.ext (LinearOrderType.zero_ccMul x.1)

/-- Right zero absorption in `Papers.«arxiv-2509.14614».SubordersOfU`: `x * 0 = 0`. -/
@[simp]
theorem mul_zero (x : SubordersOfU.{u}) : x * 0 = 0 :=
  Subtype.ext (LinearOrderType.ccMul_zero x.1)

/-- Left column of the multiplication table on `Papers.«arxiv-2509.14614».SubordersOfU`: for
nonzero `x, y` with `y` countable, `x * y = 1`. -/
theorem mul_eq_one_of_countable (x y : SubordersOfU.{u}) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcnt : Countable y.1.ToType) :
    x * y = 1 :=
  Subtype.ext
    (ccMul_eq_one_of_countable (fun h ↦ hx (Subtype.ext h)) x.2 (fun h ↦ hy (Subtype.ext h)) hcnt)

/-- Right column of the multiplication table on `Papers.«arxiv-2509.14614».SubordersOfU`: when
`y` is uncountable, `x * y = x` (covering both `x = 0` and `x ≠ 0`). -/
theorem mul_eq_left_of_not_countable (x y : SubordersOfU.{u}) (hunc : ¬ Countable y.1.ToType) :
    x * y = x :=
  Subtype.ext (isRightIdentityCC_iff.mpr ⟨y.2, hunc⟩ x.1)

end SubordersOfU

private noncomputable def twoSuborderEmb :
    (LinearOrderType.mk (ULift.{u} (Fin 2))).ToType ↪o OmegaOneRationalLine :=
  (LinearOrderType.toTypeOrderIso (ULift.{u} (Fin 2))).toOrderEmbedding.trans <|
    ULift.orderIso.toOrderEmbedding.trans <|
      OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ OmegaOneRationalLine.qMid (i.1 : ℚ))
        fun _ _ hij ↦ OmegaOneRationalLine.qMid.strictMono (Nat.cast_lt.mpr hij)

private theorem mk_ulift_fin_two_ne_zero : LinearOrderType.mk (ULift.{u} (Fin 2)) ≠ 0 := by
  rw [ne_eq, LinearOrderType.mk_eq_zero_iff]
  exact not_isEmpty_of_nonempty _

private theorem mk_ulift_fin_two_ne_one : LinearOrderType.mk (ULift.{u} (Fin 2)) ≠ 1 := by
  intro h
  have hc := congrArg LinearOrderType.card h
  rw [LinearOrderType.card_mk, LinearOrderType.card_one, Cardinal.mk_uLift, Cardinal.mk_fin,
    Cardinal.lift_natCast] at hc
  norm_num at hc

/-- Idempotence fails on `Papers.«arxiv-2509.14614».NonemptySubordersOfU`: the two-element chain
satisfies `2 ·_ω 2 = 1 ≠ 2`, so `NonemptySubordersOfU` is not a band (and hence not a left-regular
band). -/
theorem not_isBand_nonemptySubordersOfU :
    ¬ Semigroup.IsBand NonemptySubordersOfU.{u} := by
  rw [Semigroup.isBand_iff]
  intro hband
  let x : NonemptySubordersOfU.{u} :=
    ⟨LinearOrderType.mk (ULift.{u} (Fin 2)), mk_ulift_fin_two_ne_zero, ⟨twoSuborderEmb⟩⟩
  have hcnt : Countable x.1.ToType := by
    have : Countable (ULift.{u} (Fin 2)) := Equiv.ulift.countable_iff.mpr inferInstance
    exact (LinearOrderType.toTypeOrderIso (ULift.{u} (Fin 2))).toEquiv.countable_iff.mpr
      inferInstance
  have hmul : x * x = 1 := NonemptySubordersOfU.mul_eq_one_of_countable x x hcnt
  have hx1 : x.1 = 1 := congrArg Subtype.val ((hband x).symm.trans hmul)
  exact mk_ulift_fin_two_ne_one hx1

/-- Idempotence likewise fails on `Papers.«arxiv-2509.14614».SubordersOfU`: `SubordersOfU` is
not a band. -/
theorem not_isBand_subordersOfU :
    ¬ Semigroup.IsBand SubordersOfU.{u} := by
  rw [Semigroup.isBand_iff]
  intro hband
  let x : SubordersOfU.{u} := ⟨LinearOrderType.mk (ULift.{u} (Fin 2)), ⟨twoSuborderEmb⟩⟩
  have hcnt : Countable x.1.ToType := by
    have : Countable (ULift.{u} (Fin 2)) := Equiv.ulift.countable_iff.mpr inferInstance
    exact (LinearOrderType.toTypeOrderIso (ULift.{u} (Fin 2))).toEquiv.countable_iff.mpr
      inferInstance
  have hmul : (x * x).1 = 1 :=
    ccMul_eq_one_of_countable mk_ulift_fin_two_ne_zero ⟨twoSuborderEmb⟩
      mk_ulift_fin_two_ne_zero hcnt
  have hx1 : x.1 = 1 := (congrArg Subtype.val (hband x)).symm.trans hmul
  exact mk_ulift_fin_two_ne_one hx1

end Papers.arxiv_2509_14614
