module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Ginsburg and Bill Sands,
   "Cutsets in ${\mathcal P}(X)$", arXiv:2508.10221 (v1), https://arxiv.org/abs/2508.10221v1.
   Original paper copyright (c) 2025 John Ginsburg and Bill Sands, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2508_10221.Defs

/-!
# Ordinal Function Trees and Large Families with Large Pairwise Set Differences

This module develops the cardinal-exponent properties of `leastPowGt` and the ordinal function
tree `OrdinalFuncTree` (instantiated via `Order.EndExtensionLex` in `Defs.lean`), establishing the
existence of chains of cardinality $\kappa^+$ and antichains of cardinality $2^\kappa$ in
$\mathcal{P}(\kappa)$ whose comparable/distinct members have pairwise set differences of
cardinality $\kappa$. This formalizes Lemma 3(a) and Lemma 3(b) of John Ginsburg and Bill Sands,
*Cutsets in $\mathcal{P}(X)$* (`arXiv:2508.10221v1`), under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2508_10221`:

- Least exponent $\lambda$ with $\kappa^\lambda > \kappa$:
  - `leastPowGt_le_of_lt_power`, `leastPowGt_le_self`
  - `lt_power_leastPowGt`, `power_le_of_lt_leastPowGt`
  - `lt_power_iff_leastPowGt_le`, `power_le_iff_lt_leastPowGt`
  - `aleph0_le_leastPowGt`
- Ordinal function tree $T$ (`OrdinalFuncTree`) and dense subtree $D$ (`ordinalFuncDenseSubtree`):
  - `mk_ordinalFuncDenseSubtree_eq`
  - `exists_mem_ordinalFuncDenseSubtree_between_ofTop`
  - `dense_ordinalFuncDenseSubtree`
  - `mk_Ioo_inter_ordinalFuncDenseSubtree_eq`
- Singular-cardinal witness on $\kappa = \aleph_\omega$:
  - `leastPowGt_aleph_omega0`
  - `exists_lt_ofTop_aleph_omega0_not_exists_lt_leastPowGt`
- Large chain and antichain families in $\mathcal{P}(\kappa)$:
  - `exists_isChain_card_succ_and_card_sdiff_eq`
  - `exists_isAntichain_card_two_pow_and_card_sdiff_eq`

## Source correspondence

- `cutsetsfinal.tex` (`arXiv:2508.10221v1`):
  - Section 2, Lemma 3(a) proof setup (lines 99–117): least exponent $\lambda$ with
    $\kappa^\lambda > \kappa$ (`leastPowGt`), ordinal function tree
    $T = (\bigcup_{\alpha < \lambda} \kappa^\alpha) \cup \kappa^\lambda$ (`OrdinalFuncTree`),
    dense subtree $D = \bigcup_{\alpha < \lambda} \kappa^\alpha$ of cardinality $\kappa$
    (`ordinalFuncDenseSubtree`, `mk_ordinalFuncDenseSubtree_eq`), extension-lexicographic linear
    order (`Order.EndExtensionLex.instLinearOrder`), order-topological density
    (`dense_ordinalFuncDenseSubtree`), and open-interval trace cardinality
    (`mk_Ioo_inter_ordinalFuncDenseSubtree_eq`).
  - Section 2, Lemma 3(a) (lines 90–94, 119–120):
    `exists_isChain_card_succ_and_card_sdiff_eq`.
  - Section 2, Lemma 3(b) (lines 95–97, 122–123):
    `exists_isAntichain_card_two_pow_and_card_sdiff_eq`.

## Formalization notes

- In the proof of Lemma 3(a)(iii) (`cutsetsfinal.tex`, line 114), $y_1 > f(i_1)$ is written as an
  element of $\lambda$ rather than $\kappa$. Since $f : \lambda \to \kappa$ takes values in
  $\kappa$, when $\lambda < \kappa$ (for example $\kappa = \aleph_\omega$, where
  $\lambda = \aleph_0$ by `leastPowGt_aleph_omega0` and $f(i_1)$ can have order type
  $\omega_1 > \omega$, see `exists_lt_ofTop_aleph_omega0_not_exists_lt_leastPowGt`), no element of
  $\lambda$ exceeds $f(i_1)$. Choosing $y_1 \in \kappa$ with $f(i_1) < y_1$ via the `NoMaxOrder`
  property of $\kappa$ yields the intended interpolating functions in $D$ and proves
  `mk_Ioo_inter_ordinalFuncDenseSubtree_eq` and Lemma 3(a) for all infinite $\kappa$.
-/

public section

namespace Papers.arxiv_2508_10221

universe u

open Cardinal

/-! ### 1. Least Exponent $\lambda$ with $\kappa^\lambda > \kappa$ -/

/-- Whenever `κ < κ ^ μ`, `leastPowGt κ ≤ μ`. -/
theorem leastPowGt_le_of_lt_power {κ μ : Cardinal.{u}} (h : κ < κ ^ μ) :
    leastPowGt κ ≤ μ :=
  csInf_le (OrderBot.bddBelow _) h

/-- For every infinite cardinal `κ`, `leastPowGt κ ≤ κ`. -/
theorem leastPowGt_le_self {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    leastPowGt κ ≤ κ := by
  refine leastPowGt_le_of_lt_power ?_
  calc κ < 2 ^ κ := Cardinal.cantor κ
    _ ≤ κ ^ κ := Cardinal.power_le_power_right ((Cardinal.natCast_le_aleph0 (n := 2)).trans hκ)

/-- For every infinite cardinal `κ`, `κ < κ ^ leastPowGt κ`. -/
theorem lt_power_leastPowGt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    κ < κ ^ leastPowGt κ := by
  have hne : ({μ : Cardinal.{u} | κ < κ ^ μ}).Nonempty :=
    ⟨κ, (Cardinal.cantor κ).trans_le
      (Cardinal.power_le_power_right ((Cardinal.natCast_le_aleph0 (n := 2)).trans hκ))⟩
  exact csInf_mem hne

/-- For every cardinal `κ` and `μ < leastPowGt κ`, `κ ^ μ ≤ κ`. -/
theorem power_le_of_lt_leastPowGt {κ μ : Cardinal.{u}} (hμ : μ < leastPowGt κ) :
    κ ^ μ ≤ κ :=
  not_lt.mp (notMem_of_lt_csInf hμ (OrderBot.bddBelow _))

/-- For every infinite cardinal `κ`, `κ < κ ^ μ` holds if and only if `leastPowGt κ ≤ μ`. -/
theorem lt_power_iff_leastPowGt_le {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    κ < κ ^ μ ↔ leastPowGt κ ≤ μ := by
  refine ⟨leastPowGt_le_of_lt_power, fun hle ↦ (lt_power_leastPowGt hκ).trans_le ?_⟩
  exact Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hκ).ne' hle

/-- For every infinite cardinal `κ`, `κ ^ μ ≤ κ` holds if and only if `μ < leastPowGt κ`. -/
theorem power_le_iff_lt_leastPowGt {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    κ ^ μ ≤ κ ↔ μ < leastPowGt κ := by
  rw [← not_lt, lt_power_iff_leastPowGt_le hκ, not_le]

/-- For every infinite cardinal `κ`, `ℵ₀ ≤ leastPowGt κ`. -/
theorem aleph0_le_leastPowGt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ℵ₀ ≤ leastPowGt κ := by
  by_contra! hlt
  exact (lt_power_leastPowGt hκ).not_ge (Cardinal.pow_le hκ hlt)

/-! ### 2. Ordinal Function Tree $T$ and Dense Subtree $D$ -/

private lemma mk_Iio_ord_toType_lt {κ : Cardinal.{u}} (α : κ.ord.ToType) :
    #(Set.Iio α) < κ := by
  have hlt : Ordinal.typein (α := κ.ord.ToType) LT.lt α < κ.ord := by
    simpa only [Ordinal.type_toType] using Ordinal.typein_lt_type (r := LT.lt) α
  have hcard : #(Set.Iio α) = (Ordinal.typein (α := κ.ord.ToType) LT.lt α).card := by
    rw [Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_Iio),
      ← Ordinal.card_typein (r := LT.lt) α]
  exact hcard.symm ▸ Cardinal.lt_ord.mp hlt

private lemma nonempty_ord_toType_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Nonempty κ.ord.ToType := by
  rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
  exact (Cardinal.aleph0_pos.trans_le hκ).ne'

private lemma exists_gt_ord_toType {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (α : κ.ord.ToType) :
    ∃ β : κ.ord.ToType, α < β := by
  by_contra! hmax
  have hle : κ ≤ #(Set.Iio α) + 1 := by
    calc κ = #(Set.univ : Set κ.ord.ToType) := by rw [Cardinal.mk_univ, Cardinal.mk_ord_toType]
      _ ≤ #(Set.Iio α ∪ {α} : Set κ.ord.ToType) :=
          Cardinal.mk_le_mk_of_subset fun x _ ↦ lt_or_eq_of_le (hmax x)
      _ ≤ #(Set.Iio α) + 1 := (Cardinal.mk_union_le _ _).trans_eq (by rw [Cardinal.mk_singleton])
  exact (Cardinal.add_lt_of_lt hκ (mk_Iio_ord_toType_lt α)
    (Cardinal.one_lt_aleph0.trans_le hκ)).not_ge hle

private lemma noMaxOrder_ord_toType {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    NoMaxOrder κ.ord.ToType :=
  ⟨exists_gt_ord_toType hκ⟩

/-- For every infinite cardinal `κ`, `#(ordinalFuncDenseSubtree κ) = κ`. -/
theorem mk_ordinalFuncDenseSubtree_eq {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    #(ordinalFuncDenseSubtree κ) = κ := by
  have hlam : ℵ₀ ≤ leastPowGt κ := aleph0_le_leastPowGt hκ
  refine le_antisymm ?_ ?_
  · rw [Cardinal.mk_congr
        (Order.EndExtensionLex.boundedSubtreeEquivSigma (leastPowGt κ).ord.ToType κ.ord.ToType),
      Cardinal.mk_sigma]
    calc Cardinal.sum (fun α : (leastPowGt κ).ord.ToType ↦ #(Set.Iio α → κ.ord.ToType))
        ≤ Cardinal.sum (fun _ : (leastPowGt κ).ord.ToType ↦ κ) := by
          refine Cardinal.sum_le_sum _ _ fun α ↦ ?_
          rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
          exact power_le_of_lt_leastPowGt (mk_Iio_ord_toType_lt α)
      _ = #((leastPowGt κ).ord.ToType) * κ := Cardinal.sum_const' _ _
      _ ≤ κ * κ := by
          rw [Cardinal.mk_ord_toType]
          exact mul_le_mul' (leastPowGt_le_self hκ) le_rfl
      _ = κ := Cardinal.mul_eq_self hκ
  · obtain ⟨α₀⟩ := nonempty_ord_toType_of_aleph0_le hlam
    obtain ⟨α₁, hα₀₁⟩ := exists_gt_ord_toType hlam α₀
    let ι : κ.ord.ToType → ordinalFuncDenseSubtree κ := fun x ↦
      ⟨Order.EndExtensionLex.ofIio α₁ (fun _ ↦ x),
        Order.EndExtensionLex.ofIio_mem_boundedSubtree α₁ _⟩
    have hι : Function.Injective ι := by
      intro x y hxy
      have hval : Order.EndExtensionLex.ofIio α₁ (fun _ ↦ x) =
          Order.EndExtensionLex.ofIio α₁ (fun _ ↦ y) :=
        congrArg Subtype.val hxy
      exact congrFun (Order.EndExtensionLex.ofIio_injective α₁ hval) ⟨α₀, hα₀₁⟩
    calc κ = #(κ.ord.ToType) := (Cardinal.mk_ord_toType κ).symm
      _ ≤ #(ordinalFuncDenseSubtree κ) := Cardinal.mk_le_of_injective hι

/-- For every infinite cardinal `κ` and full-length sequences `f, g` with
`Order.EndExtensionLex.ofTop f < Order.EndExtensionLex.ofTop g`, there exists
`d ∈ ordinalFuncDenseSubtree κ` strictly between `ofTop f` and `ofTop g`. -/
theorem exists_mem_ordinalFuncDenseSubtree_between_ofTop {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {f g : (leastPowGt κ).ord.ToType → κ.ord.ToType}
    (hfg : Order.EndExtensionLex.ofTop f < Order.EndExtensionLex.ofTop g) :
    ∃ d ∈ ordinalFuncDenseSubtree κ,
      Order.EndExtensionLex.ofTop f < d ∧ d < Order.EndExtensionLex.ofTop g := by
  have : NoMaxOrder (leastPowGt κ).ord.ToType := noMaxOrder_ord_toType (aleph0_le_leastPowGt hκ)
  exact Order.EndExtensionLex.exists_mem_boundedSubtree_between_ofTop hfg

/-- For every infinite cardinal `κ`, `ordinalFuncDenseSubtree κ` is dense in `OrdinalFuncTree κ`
with respect to its canonical order topology. -/
theorem dense_ordinalFuncDenseSubtree {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Dense (ordinalFuncDenseSubtree κ) := by
  have hlam : ℵ₀ ≤ leastPowGt κ := aleph0_le_leastPowGt hκ
  have : NoMaxOrder (leastPowGt κ).ord.ToType := noMaxOrder_ord_toType hlam
  have : Nonempty (leastPowGt κ).ord.ToType := nonempty_ord_toType_of_aleph0_le hlam
  exact Order.EndExtensionLex.dense_boundedSubtree

/-- For every infinite cardinal `κ` and `f, g : (leastPowGt κ).ord.ToType → κ.ord.ToType` with
`Order.EndExtensionLex.ofTop f < Order.EndExtensionLex.ofTop g`, the open interval between
`ofTop f` and `ofTop g` inside `ordinalFuncDenseSubtree κ` has cardinality `κ`. -/
theorem mk_Ioo_inter_ordinalFuncDenseSubtree_eq {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {f g : (leastPowGt κ).ord.ToType → κ.ord.ToType}
    (hfg : Order.EndExtensionLex.ofTop f < Order.EndExtensionLex.ofTop g) :
    #{d : OrdinalFuncTree κ | d ∈ ordinalFuncDenseSubtree κ ∧
        Order.EndExtensionLex.ofTop f < d ∧ d < Order.EndExtensionLex.ofTop g} = κ := by
  have hlam : ℵ₀ ≤ leastPowGt κ := aleph0_le_leastPowGt hκ
  have : NoMaxOrder (leastPowGt κ).ord.ToType := noMaxOrder_ord_toType hlam
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  refine le_antisymm ?_ ?_
  · calc #{d : OrdinalFuncTree κ | d ∈ ordinalFuncDenseSubtree κ ∧
            Order.EndExtensionLex.ofTop f < d ∧ d < Order.EndExtensionLex.ofTop g}
        ≤ #(ordinalFuncDenseSubtree κ) := Cardinal.mk_subtype_mono fun _ h ↦ h.1
      _ = κ := mk_ordinalFuncDenseSubtree_eq hκ
  · have hle := Order.EndExtensionLex.mk_le_Ioo_inter_boundedSubtree hfg
    simpa only [Cardinal.lift_id, Cardinal.mk_ord_toType] using hle

/-! ### 3. Singular-Cardinal Benchmark on $\kappa = \aleph_\omega$ -/

/-- For the singular cardinal $\aleph_\omega$, the least exponent $\lambda$ satisfying
$\aleph_\omega^\lambda > \aleph_\omega$ is $\aleph_0$. -/
theorem leastPowGt_aleph_omega0 :
    leastPowGt (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})) = ℵ₀ := by
  let κ : Cardinal.{u} := Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})
  have hκ : ℵ₀ ≤ κ := Cardinal.aleph0_le_aleph _
  refine le_antisymm ?_ (aleph0_le_leastPowGt hκ)
  refine leastPowGt_le_of_lt_power ?_
  have hle_sum :
      κ ≤ Cardinal.sum (fun n : ULift.{u} ℕ ↦ Cardinal.aleph (n.down : Ordinal.{u})) := by
    rw [show κ = Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}) from rfl,
      Cardinal.aleph_limit Ordinal.isSuccLimit_omega0]
    refine ciSup_le' fun a ↦ ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp a.2
    rw [hn]
    exact Cardinal.le_sum
      (fun m : ULift.{u} ℕ ↦ Cardinal.aleph (m.down : Ordinal.{u})) (ULift.up n)
  have hsum_lt :
      Cardinal.sum (fun n : ULift.{u} ℕ ↦ Cardinal.aleph (n.down : Ordinal.{u})) <
        Cardinal.prod (fun _ : ULift.{u} ℕ ↦ κ) :=
    Cardinal.sum_lt_prod _ _ fun n ↦
      Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n.down)
  have hprod_eq : Cardinal.prod (fun _ : ULift.{u} ℕ ↦ κ) = κ ^ (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.prod_const', Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  exact (hle_sum.trans_lt hsum_lt).trans_eq hprod_eq

/-- On $\kappa = \aleph_\omega$ (where $\lambda = \mathrm{leastPowGt}(\kappa) = \aleph_0$), there
exist functions $f, g : \lambda.\mathrm{ord.ToType} \to \kappa.\mathrm{ord.ToType}$ with
`Order.EndExtensionLex.ofTop f < Order.EndExtensionLex.ofTop g` such that for every index `i`,
`Set.Iio (f i)` has cardinality $\aleph_1$ and no ordinal below $\lambda.\mathrm{ord} = \omega$
exceeds the ordinal order type of `f i`. -/
theorem exists_lt_ofTop_aleph_omega0_not_exists_lt_leastPowGt :
    ∃ f g :
        (leastPowGt (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}))).ord.ToType →
          (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})).ord.ToType,
      Order.EndExtensionLex.ofTop f < Order.EndExtensionLex.ofTop g ∧
        ∀ i, #(Set.Iio (f i)) = Cardinal.aleph 1 ∧
          ¬ ∃ η < (leastPowGt (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}))).ord,
            Ordinal.typein (α := (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})).ord.ToType)
              LT.lt (f i) < η := by
  let κ : Cardinal.{u} := Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})
  have hκ : ℵ₀ ≤ κ := Cardinal.aleph0_le_aleph _
  have hlam : ℵ₀ ≤ leastPowGt κ := aleph0_le_leastPowGt hκ
  have h1_lt : (Cardinal.aleph (1 : Ordinal.{u})).ord <
      Ordinal.type (α := κ.ord.ToType) LT.lt := by
    rw [Ordinal.type_toType, Cardinal.ord_lt_ord, Cardinal.aleph_lt_aleph]
    exact Ordinal.one_lt_omega0
  have h2_lt : (Cardinal.aleph (2 : Ordinal.{u})).ord <
      Ordinal.type (α := κ.ord.ToType) LT.lt := by
    rw [Ordinal.type_toType, Cardinal.ord_lt_ord, Cardinal.aleph_lt_aleph]
    exact Ordinal.natCast_lt_omega0 2
  let x₁ : κ.ord.ToType :=
    Ordinal.enum (α := κ.ord.ToType) LT.lt ⟨(Cardinal.aleph 1).ord, h1_lt⟩
  let x₂ : κ.ord.ToType :=
    Ordinal.enum (α := κ.ord.ToType) LT.lt ⟨(Cardinal.aleph 2).ord, h2_lt⟩
  have hx₁₂ : x₁ < x₂ := by
    rw [Ordinal.enum_lt_enum (r := LT.lt)]
    change (Cardinal.aleph (1 : Ordinal.{u})).ord < (Cardinal.aleph (2 : Ordinal.{u})).ord
    rw [Cardinal.ord_lt_ord, Cardinal.aleph_lt_aleph]
    exact _root_.one_lt_two
  refine ⟨fun _ ↦ x₁, fun _ ↦ x₂, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · have hne : (Set.univ : Set (leastPowGt κ).ord.ToType).Nonempty :=
      @Set.univ_nonempty _ (nonempty_ord_toType_of_aleph0_le hlam)
    let i₀ : (leastPowGt κ).ord.ToType := wellFounded_lt.min Set.univ hne
    exact Order.EndExtensionLex.ofTop_lt_ofTop_iff.mpr
      ⟨i₀, fun j hj ↦ (wellFounded_lt.not_lt_min Set.univ (Set.mem_univ j) hj).elim, hx₁₂⟩
  · have htypein : Ordinal.typein (α := κ.ord.ToType) LT.lt x₁ = (Cardinal.aleph 1).ord :=
      Ordinal.typein_enum LT.lt h1_lt
    calc #(Set.Iio x₁)
        = #{y : κ.ord.ToType // y < x₁} :=
          Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_Iio)
      _ = (Ordinal.typein (α := κ.ord.ToType) LT.lt x₁).card :=
          (Ordinal.card_typein (r := LT.lt) x₁).symm
      _ = ((Cardinal.aleph (1 : Ordinal.{u})).ord).card := congrArg Ordinal.card htypein
      _ = Cardinal.aleph 1 := Cardinal.card_ord _
  · rintro ⟨η, hη_lt, hfi_lt⟩
    have htypein : Ordinal.typein (α := κ.ord.ToType) LT.lt x₁ = (Cardinal.aleph 1).ord :=
      Ordinal.typein_enum LT.lt h1_lt
    rw [leastPowGt_aleph_omega0, Cardinal.ord_aleph0] at hη_lt
    rw [htypein, Cardinal.ord_aleph] at hfi_lt
    exact (lt_trans hfi_lt hη_lt).not_gt Ordinal.omega0_lt_omega_one

/-! ### 4. Large Chains and Antichains with Cardinal-$\kappa$ Pairwise Differences -/

/-- For every infinite cardinal `κ`, `Set κ.ord.ToType` contains a chain `A` under inclusion of
cardinality `Order.succ κ` such that `#↥(X \ Y) = κ` for all `X, Y ∈ A` with `Y ⊂ X`. -/
theorem exists_isChain_card_succ_and_card_sdiff_eq {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ A : Set (Set κ.ord.ToType),
      IsChain (· ⊆ ·) A ∧ #A = Order.succ κ ∧
        ∀ ⦃X Y : Set κ.ord.ToType⦄, X ∈ A → Y ∈ A → Y ⊂ X → #↥(X \ Y) = κ := by
  have hsucc_le : Order.succ κ ≤ #((leastPowGt κ).ord.ToType → κ.ord.ToType) := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
    exact Order.succ_le_of_lt (lt_power_leastPowGt hκ)
  obtain ⟨E, hE_card⟩ := Cardinal.le_mk_iff_exists_set.mp hsucc_le
  let cut : ((leastPowGt κ).ord.ToType → κ.ord.ToType) → Set (ordinalFuncDenseSubtree κ) :=
    fun f ↦ {d | d.1 < Order.EndExtensionLex.ofTop f}
  have hcut_sdiff : ∀ ⦃f g : (leastPowGt κ).ord.ToType → κ.ord.ToType⦄,
      Order.EndExtensionLex.ofTop f < Order.EndExtensionLex.ofTop g → #↥(cut g \ cut f) = κ := by
    intro f g hfg
    let eqv : ↥(cut g \ cut f) ≃
        {t : OrdinalFuncTree κ // t ∈ ordinalFuncDenseSubtree κ ∧
          Order.EndExtensionLex.ofTop f < t ∧ t < Order.EndExtensionLex.ofTop g} :=
      { toFun := fun ⟨⟨t, htD⟩, htg, hnot⟩ ↦
          ⟨t, htD, lt_of_le_of_ne (not_lt.mp hnot)
            (fun h ↦ Order.EndExtensionLex.ofTop_notMem_boundedSubtree f (h ▸ htD)), htg⟩
        invFun := fun ⟨t, htD, hft, htg⟩ ↦ ⟨⟨t, htD⟩, htg, not_lt_of_gt hft⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Cardinal.mk_congr eqv]
    exact mk_Ioo_inter_ordinalFuncDenseSubtree_eq hκ hfg
  have hcut_ssubset : ∀ ⦃f g : (leastPowGt κ).ord.ToType → κ.ord.ToType⦄,
      Order.EndExtensionLex.ofTop f < Order.EndExtensionLex.ofTop g → cut f ⊂ cut g := by
    intro f g hfg
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun d hd ↦ lt_trans hd hfg, fun heq ↦ ?_⟩
    have hcard := hcut_sdiff hfg
    rw [Cardinal.mk_set_eq_zero_iff.mpr (Set.sdiff_eq_empty.mpr heq.symm.subset)] at hcard
    exact (Cardinal.aleph0_pos.trans_le hκ).ne hcard
  have hcut_inj : Function.Injective cut := by
    intro f g heq
    rcases lt_trichotomy (Order.EndExtensionLex.ofTop f) (Order.EndExtensionLex.ofTop g) with
      hlt | h | hgt
    · exact ((hcut_ssubset hlt).ne heq).elim
    · exact Order.EndExtensionLex.ofTop_injective h
    · exact ((hcut_ssubset hgt).ne heq.symm).elim
  obtain ⟨e⟩ :=
    Cardinal.eq.mp ((mk_ordinalFuncDenseSubtree_eq hκ).trans (Cardinal.mk_ord_toType κ).symm)
  let Φ : Set (ordinalFuncDenseSubtree κ) ≃o Set κ.ord.ToType := e.toOrderIsoSet
  refine ⟨Φ '' (cut '' E), ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨f, hfE, rfl⟩, rfl⟩ _ ⟨_, ⟨g, hgE, rfl⟩, rfl⟩ _
    rcases le_total (Order.EndExtensionLex.ofTop f) (Order.EndExtensionLex.ofTop g) with
      hfg | hgf
    · exact Or.inl (Φ.monotone fun d hd ↦ lt_of_lt_of_le hd hfg)
    · exact Or.inr (Φ.monotone fun d hd ↦ lt_of_lt_of_le hd hgf)
  · rw [Cardinal.mk_image_eq Φ.injective, Cardinal.mk_image_eq hcut_inj, hE_card]
  · rintro _ _ ⟨_, ⟨g, _, rfl⟩, rfl⟩ ⟨_, ⟨f, _, rfl⟩, rfl⟩ hYX
    have hcut_lt : cut f ⊂ cut g := Φ.lt_iff_lt.mp hYX
    have hfg : Order.EndExtensionLex.ofTop f < Order.EndExtensionLex.ofTop g := by
      by_contra hnot
      have hgf : Order.EndExtensionLex.ofTop g ≤ Order.EndExtensionLex.ofTop f := not_lt.mp hnot
      exact hcut_lt.not_ge fun d hd ↦ lt_of_lt_of_le hd hgf
    have hdiff_eq : (Φ (cut g) : Set κ.ord.ToType) \ Φ (cut f) = e '' (cut g \ cut f) :=
      (Set.image_sdiff e.injective (cut g) (cut f)).symm
    rw [hdiff_eq, Cardinal.mk_image_eq e.injective]
    exact hcut_sdiff hfg

/-- For every infinite cardinal `κ`, `Set κ.ord.ToType` contains an antichain `B` under inclusion
of cardinality `2 ^ κ` such that `#↥(X \ Y) = κ` for all distinct `X, Y ∈ B`. -/
theorem exists_isAntichain_card_two_pow_and_card_sdiff_eq {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ B : Set (Set κ.ord.ToType),
      IsAntichain (· ⊆ ·) B ∧ #B = 2 ^ κ ∧
        ∀ ⦃X Y : Set κ.ord.ToType⦄, X ∈ B → Y ∈ B → X ≠ Y → #↥(X \ Y) = κ := by
  have hprod : #(κ.ord.ToType × κ.ord.ToType × κ.ord.ToType) = #(κ.ord.ToType) := by
    simp only [Cardinal.mk_prod, Cardinal.mk_ord_toType, Cardinal.lift_id, Cardinal.mul_eq_self hκ]
  obtain ⟨φ⟩ := Cardinal.eq.mp hprod
  let S : (κ.ord.ToType → κ.ord.ToType) → Set κ.ord.ToType :=
    fun f ↦ {x | ∃ α γ : κ.ord.ToType, φ (α, f α, γ) = x}
  have hS_sdiff : ∀ ⦃f g : κ.ord.ToType → κ.ord.ToType⦄, f ≠ g → #↥(S f \ S g) = κ := by
    intro f g hne
    refine le_antisymm ?_ ?_
    · calc #↥(S f \ S g)
          ≤ #(κ.ord.ToType) := Cardinal.mk_set_le _
        _ = κ := Cardinal.mk_ord_toType κ
    · obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hne
      let ψ : κ.ord.ToType → ↥(S f \ S g) := fun γ ↦
        ⟨φ (α₀, f α₀, γ), ⟨α₀, γ, rfl⟩, by
          rintro ⟨α', γ', hφ⟩
          have hinj := φ.injective hφ
          have hα_eq : α' = α₀ := congrArg Prod.fst hinj
          have hval_eq : g α' = f α₀ := congrArg (fun p ↦ p.2.1) hinj
          exact hα₀ (hα_eq ▸ hval_eq).symm⟩
      have hψ : Function.Injective ψ := by
        intro γ₁ γ₂ hγ
        have hinj := φ.injective (congrArg Subtype.val hγ)
        exact congrArg (fun p ↦ p.2.2) hinj
      calc κ = #(κ.ord.ToType) := (Cardinal.mk_ord_toType κ).symm
        _ ≤ #↥(S f \ S g) := Cardinal.mk_le_of_injective hψ
  have hS_inj : Function.Injective S := by
    intro f g heq
    by_contra hne
    have hcard := hS_sdiff hne
    rw [Cardinal.mk_set_eq_zero_iff.mpr (Set.sdiff_eq_empty.mpr heq.subset)] at hcard
    exact (Cardinal.aleph0_pos.trans_le hκ).ne hcard
  refine ⟨Set.range S, ?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne hsub
    have hfg : f ≠ g := fun h ↦ hne (congrArg S h)
    have hcard := hS_sdiff hfg
    rw [Cardinal.mk_set_eq_zero_iff.mpr (Set.sdiff_eq_empty.mpr hsub)] at hcard
    exact (Cardinal.aleph0_pos.trans_le hκ).ne hcard
  · rw [Cardinal.mk_range_eq S hS_inj, Cardinal.mk_arrow, Cardinal.lift_id,
      Cardinal.mk_ord_toType, Cardinal.power_self_eq hκ]
  · rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ hne
    exact hS_sdiff fun h ↦ hne (congrArg S h)

end Papers.arxiv_2508_10221
