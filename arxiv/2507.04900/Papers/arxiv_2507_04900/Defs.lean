module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emrah Korkmaz and Hayrullah Ayık,
   "Combinatorial results for zero-divisors regarding right zero elements of order-preserving
   transformations", arXiv:2507.04900, https://arxiv.org/abs/2507.04900. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.OrderTransformation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Order.Fin.Basic

/-!
# Foundations for Zero-Divisors of Right Zero Elements in Order-Preserving Transformations

Foundational carriers, semigroup rank and undecomposability invariants, right-zero divisor sets and
subsemigroups, order-reversal dualities, convex-image and restricted-range subsemigroups, and
stars-and-bars enumeration formulas for order-preserving full transformations on a finite chain in
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.04900».Chain`, `Papers.«arxiv-2507.04900».OrderPreservingChain`,
  `Papers.«arxiv-2507.04900».chainOrderIsoFin`, `Papers.«arxiv-2507.04900».mkOrderPreserving`
- `Papers.«arxiv-2507.04900».IsOrderDecreasing`, `Papers.«arxiv-2507.04900».IsOrderIncreasing`,
  `Papers.«arxiv-2507.04900».fixSet`, `Papers.«arxiv-2507.04900».imSet`,
  `Papers.«arxiv-2507.04900».imageCardLayer`
- `Papers.«arxiv-2507.04900».IsGeneratingSet`, `Papers.«arxiv-2507.04900».list_foldl_mul_assoc`,
  `Papers.«arxiv-2507.04900».mem_closure_iff_exists_list`,
  `Papers.«arxiv-2507.04900».semigroupRank`, `Papers.«arxiv-2507.04900».IsMinimalGeneratingSet`,
  `Papers.«arxiv-2507.04900».IsUndecomposable`
- `Papers.«arxiv-2507.04900».constTrans`, `Papers.«arxiv-2507.04900».orderPreservingCompl`,
  `Papers.«arxiv-2507.04900».leftZeroDivisorSet`, `Papers.«arxiv-2507.04900».rightZeroDivisorSet`,
  `Papers.«arxiv-2507.04900».twoSidedZeroDivisorSet`,
  `Papers.«arxiv-2507.04900».leftZeroDivisorSubsemigroup`,
  `Papers.«arxiv-2507.04900».rightZeroDivisorSubsemigroupFirst`,
  `Papers.«arxiv-2507.04900».rightZeroDivisorSubsemigroupLast`,
  `Papers.«arxiv-2507.04900».twoSidedZeroDivisorSubsemigroupFirst`,
  `Papers.«arxiv-2507.04900».twoSidedZeroDivisorSubsemigroupLast`
- `Papers.«arxiv-2507.04900».dualChain`, `Papers.«arxiv-2507.04900».dualOrderPreservingEquiv`,
  `Papers.«arxiv-2507.04900».leftZeroDivisorDualEquiv`,
  `Papers.«arxiv-2507.04900».rightZeroDivisorFirstLastEquiv`,
  `Papers.«arxiv-2507.04900».twoSidedZeroDivisorFirstLastEquiv`
- `Papers.«arxiv-2507.04900».intervalOrderPreservingSubmonoid`,
  `Papers.«arxiv-2507.04900».intervalOrderPreservingSubsemigroup`,
  `Papers.«arxiv-2507.04900».singularIntervalOrderPreserving`,
  `Papers.«arxiv-2507.04900».restrictedRangeSubsemigroup`,
  `Papers.«arxiv-2507.04900».captiveSet`
- `Papers.«arxiv-2507.04900».finOrderHomEquivSym`, `Papers.«arxiv-2507.04900».orderHomEquivSym`,
  `Papers.«arxiv-2507.04900».card_orderHom_fin_eq_choose`,
  `Papers.«arxiv-2507.04900».card_orderHom_eq_choose`,
  `Papers.«arxiv-2507.04900».card_orderHom_eq_choose_pred`,
  `Papers.«arxiv-2507.04900».card_orderPreservingChain`,
  `Papers.«arxiv-2507.04900».ncard_univ_orderPreservingChain`

## Source correspondence

- Section 1 (`\label{sec1}`): `Chain`, `OrderPreservingChain`, `IsOrderDecreasing`,
  `IsOrderIncreasing`, `fixSet`, `imSet`, `IsGeneratingSet`, `semigroupRank`,
  `IsMinimalGeneratingSet`, `IsUndecomposable`, `IsUndecomposable.mem_of_isGeneratingSet`,
  `constTrans`, `orderPreservingCompl`, `leftZeroDivisorSet`, `rightZeroDivisorSet`,
  `twoSidedZeroDivisorSet`, `intervalOrderPreservingSubsemigroup`.
- Section 2 (`\label{sec2}`): `finOrderHomEquivSym`, `orderHomEquivSym`,
  `card_orderHom_fin_eq_choose`, `card_orderHom_eq_choose`, `card_orderPreservingChain`,
  `ncard_univ_orderPreservingChain`, `mem_rightZeroDivisorSet_iff_imSet_and_preimage`,
  `mem_rightZeroDivisorSet_first_iff`, `mem_rightZeroDivisorSet_last_iff`.
- Section 3 (`\label{sec3}`): `leftZeroDivisorSubsemigroup`, `rightZeroDivisorSubsemigroupFirst`,
  `rightZeroDivisorSubsemigroupLast`, `twoSidedZeroDivisorSubsemigroupFirst`,
  `twoSidedZeroDivisorSubsemigroupLast`, `imageCardLayer`, `restrictedRangeSubsemigroup`,
  `captiveSet`, `dualOrderPreservingEquiv`, `rightZeroDivisorFirstLastEquiv`,
  `twoSidedZeroDivisorFirstLastEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2507_04900

/-! ### 1. Finite Chain $X_n = \{1, \ldots, n\}$ and Monoid $\mathcal{O}_n$ -/

/-- The finite chain $X_n = \{1, \ldots, n\}$ under the natural linear order induced from `ℕ`. -/
abbrev Chain (n : ℕ) : Type := Set.Icc 1 n

/-- Constructor for an element of `Chain n` from `x : ℕ` with bounds `1 ≤ x` and `x ≤ n`. -/
def chainElem {n : ℕ} (x : ℕ) (hx1 : 1 ≤ x) (hxn : x ≤ n) : Chain n := ⟨x, hx1, hxn⟩

lemma chainElem_def {n : ℕ} (x : ℕ) (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    chainElem x hx1 hxn = ⟨x, hx1, hxn⟩ := rfl

@[simp, grind =] lemma coe_chainElem {n : ℕ} (x : ℕ) (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    (chainElem x hx1 hxn).1 = x := rfl

@[simp, grind =] lemma chainElem_le_chainElem {n : ℕ} {x y : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    chainElem x hx1 hxn ≤ chainElem y hy1 hyn ↔ x ≤ y := Iff.rfl

@[simp, grind =] lemma chainElem_lt_chainElem {n : ℕ} {x y : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    chainElem x hx1 hxn < chainElem y hy1 hyn ↔ x < y := Iff.rfl

@[simp, grind =] lemma chainElem_eq_iff {n : ℕ} {x y : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    chainElem x hx1 hxn = chainElem y hy1 hyn ↔ x = y := Subtype.ext_iff

/-- The minimum element $1$ of `Chain n` for $1 \le n$. -/
def firstElem {n : ℕ} (hn : 1 ≤ n) : Chain n := ⟨1, le_rfl, hn⟩

lemma firstElem_def {n : ℕ} (hn : 1 ≤ n) : firstElem hn = ⟨1, le_rfl, hn⟩ := rfl

@[simp, grind =] lemma coe_firstElem {n : ℕ} (hn : 1 ≤ n) : (firstElem hn).1 = 1 := rfl

/-- Every element of `Chain n` is at least `firstElem hn`. -/
@[simp] theorem firstElem_le {n : ℕ} (hn : 1 ≤ n) (x : Chain n) : firstElem hn ≤ x := x.2.1

/-- The maximum element $n$ of `Chain n` for $1 \le n$. -/
def lastElem {n : ℕ} (hn : 1 ≤ n) : Chain n := ⟨n, hn, le_rfl⟩

lemma lastElem_def {n : ℕ} (hn : 1 ≤ n) : lastElem hn = ⟨n, hn, le_rfl⟩ := rfl

@[simp, grind =] lemma coe_lastElem {n : ℕ} (hn : 1 ≤ n) : (lastElem hn).1 = n := rfl

/-- Every element of `Chain n` is at most `lastElem hn`. -/
@[simp] theorem le_lastElem {n : ℕ} (hn : 1 ≤ n) (x : Chain n) : x ≤ lastElem hn := x.2.2

/-- For $2 \le n$, `firstElem` is strictly less than `lastElem`. -/
theorem firstElem_lt_lastElem {n : ℕ} (hn : 2 ≤ n) :
    firstElem (by omega : 1 ≤ n) < lastElem (by omega : 1 ≤ n) := by
  change (1 : ℕ) < n; omega

/-- For $2 \le n$, `firstElem` and `lastElem` are distinct. -/
theorem firstElem_ne_lastElem {n : ℕ} (hn : 2 ≤ n) :
    firstElem (by omega : 1 ≤ n) ≠ lastElem (by omega : 1 ≤ n) :=
  (firstElem_lt_lastElem hn).ne

/-- The second element $2$ of `Chain n` for $2 \le n$. -/
def secondElem {n : ℕ} (hn : 2 ≤ n) : Chain n := ⟨2, by omega, hn⟩

lemma secondElem_def {n : ℕ} (hn : 2 ≤ n) : secondElem hn = ⟨2, by omega, hn⟩ := rfl

@[simp, grind =] lemma coe_secondElem {n : ℕ} (hn : 2 ≤ n) : (secondElem hn).1 = 2 := rfl

/-- `firstElem` is strictly less than `secondElem` when $2 \le n$. -/
theorem firstElem_lt_secondElem {n : ℕ} (hn : 2 ≤ n) :
    firstElem (by omega : 1 ≤ n) < secondElem hn := by change (1 : ℕ) < 2; omega

/-- The predecessor $n - 1$ of the maximum element in `Chain n` for $2 \le n$. -/
def predLastElem {n : ℕ} (hn : 2 ≤ n) : Chain n := ⟨n - 1, by omega, by omega⟩

lemma predLastElem_def {n : ℕ} (hn : 2 ≤ n) :
    predLastElem hn = ⟨n - 1, by omega, by omega⟩ := rfl

@[simp, grind =] lemma coe_predLastElem {n : ℕ} (hn : 2 ≤ n) : (predLastElem hn).1 = n - 1 := rfl

/-- `predLastElem` is strictly less than `lastElem` when $2 \le n$. -/
theorem predLastElem_lt_lastElem {n : ℕ} (hn : 2 ≤ n) :
    predLastElem hn < lastElem (by omega : 1 ≤ n) := by change n - 1 < n; omega

/-- Every element of `Chain n` ($2 \le n$) either equals `firstElem` or is at least `secondElem`. -/
theorem eq_firstElem_or_secondElem_le {n : ℕ} (hn : 2 ≤ n) (x : Chain n) :
    x = firstElem (by omega : 1 ≤ n) ∨ secondElem hn ≤ x := by
  rcases eq_or_lt_of_le (firstElem_le (by omega) x) with rfl | hlt
  · exact Or.inl rfl
  · right; change 2 ≤ x.1; change 1 < x.1 at hlt; omega

/-- Every element of `Chain n` ($2 \le n$) is either at most `predLastElem` or equals `lastElem`.
-/
theorem le_predLastElem_or_eq_lastElem {n : ℕ} (hn : 2 ≤ n) (x : Chain n) :
    x ≤ predLastElem hn ∨ x = lastElem (by omega : 1 ≤ n) := by
  rcases eq_or_lt_of_le (le_lastElem (by omega) x) with rfl | hlt
  · exact Or.inr rfl
  · left; change x.1 ≤ n - 1; change x.1 < n at hlt; omega

/-- Canonical order isomorphism between `Chain n` and `Fin n`, shifting by $1$. -/
def chainOrderIsoFin (n : ℕ) : Chain n ≃o Fin n where
  toFun x := ⟨x.1 - 1, by have := x.2.1; have := x.2.2; omega⟩
  invFun i := ⟨i.1 + 1, by omega, by omega⟩
  left_inv x := Subtype.ext (by have := x.2.1; dsimp; omega)
  right_inv _ := Fin.ext rfl
  map_rel_iff' {x y} := by
    change x.1 - 1 ≤ y.1 - 1 ↔ x.1 ≤ y.1; have := x.2.1; have := y.2.1; omega

lemma chainOrderIsoFin_def (n : ℕ) (x : Chain n) :
    chainOrderIsoFin n x = ⟨x.1 - 1, by have := x.2.1; have := x.2.2; omega⟩ := rfl

@[simp, grind =] lemma chainOrderIsoFin_apply {n : ℕ} (x : Chain n) :
    chainOrderIsoFin n x = ⟨x.1 - 1, by have := x.2.1; have := x.2.2; omega⟩ := rfl

@[simp, grind =] lemma chainOrderIsoFin_symm_apply {n : ℕ} (i : Fin n) :
    (chainOrderIsoFin n).symm i = ⟨i.1 + 1, by omega, by omega⟩ := rfl

/-- The finite chain `Chain n` has `Fintype.card` equal to `n`. -/
theorem card_chain (n : ℕ) : Fintype.card (Chain n) = n :=
  (Fintype.card_congr (chainOrderIsoFin n).toEquiv).trans (Fintype.card_fin n)

/-- The finite chain `Chain n` has `Nat.card` equal to `n`. -/
theorem natCard_chain (n : ℕ) : Nat.card (Chain n) = n :=
  Nat.card_eq_fintype_card.trans (card_chain n)

private lemma ncard_univ_chain (n : ℕ) : (Set.univ : Set (Chain n)).ncard = n := by
  rw [Set.ncard_univ, natCard_chain]

/-- The monoid $\mathcal{O}_n$ of order-preserving full transformations on $X_n = \{1, \ldots, n\}$,
with multiplication in diagram order: $(\alpha * \beta)(x) = \beta(\alpha(x))$. -/
abbrev OrderPreservingChain (n : ℕ) : Type := Semigroup.orderPreserving (Chain n)

/-- Bundled constructor for an element of `OrderPreservingChain n` from a monotone self-map. -/
def mkOrderPreserving {n : ℕ} (f : Chain n → Chain n) (hf : Monotone f) : OrderPreservingChain n :=
  ⟨MulOpposite.op f, hf⟩

lemma mkOrderPreserving_def {n : ℕ} (f : Chain n → Chain n) (hf : Monotone f) :
    mkOrderPreserving f hf = ⟨MulOpposite.op f, hf⟩ := rfl

@[simp, grind =] lemma mkOrderPreserving_apply {n : ℕ} (f : Chain n → Chain n) (hf : Monotone f)
    (x : Chain n) : (mkOrderPreserving f hf).1.unop x = f x := rfl

/-- Pointwise extensionality for `OrderPreservingChain n`. -/
@[ext] theorem orderPreservingChain_ext {n : ℕ} {α β : OrderPreservingChain n}
    (h : ∀ x : Chain n, α.1.unop x = β.1.unop x) : α = β := Semigroup.orderPreserving_ext h

@[grind =] lemma one_apply_chain {n : ℕ} (x : Chain n) :
    (1 : OrderPreservingChain n).1.unop x = x := rfl

@[grind =] lemma mul_apply_chain {n : ℕ} (α β : OrderPreservingChain n) (x : Chain n) :
    (α * β).1.unop x = β.1.unop (α.1.unop x) := rfl

/-- Every transformation in `OrderPreservingChain n` acts monotonically on `Chain n`. -/
theorem apply_mono {n : ℕ} (α : OrderPreservingChain n) : Monotone α.1.unop := α.2

/-! ### 2. Order-Decreasing/Increasing Maps, Fixed Points, Images, and Cardinality Layers -/

/-- A transformation $\alpha \in \mathcal{O}_n$ is order-decreasing if $x\alpha \le x$ for all $x$.
-/
def IsOrderDecreasing {n : ℕ} (α : OrderPreservingChain n) : Prop := ∀ x : Chain n, α.1.unop x ≤ x

lemma isOrderDecreasing_def {n : ℕ} (α : OrderPreservingChain n) :
    IsOrderDecreasing α = ∀ x : Chain n, α.1.unop x ≤ x := rfl

@[simp, grind =] lemma isOrderDecreasing_iff {n : ℕ} {α : OrderPreservingChain n} :
    IsOrderDecreasing α ↔ ∀ x : Chain n, α.1.unop x ≤ x := Iff.rfl

/-- The identity transformation in `OrderPreservingChain n` is order-decreasing. -/
theorem isOrderDecreasing_one (n : ℕ) : IsOrderDecreasing (1 : OrderPreservingChain n) :=
  fun _ ↦ le_rfl

/-- Order-decreasing transformations are closed under diagram-order multiplication. -/
theorem IsOrderDecreasing.mul {n : ℕ} {α β : OrderPreservingChain n}
    (hα : IsOrderDecreasing α) (hβ : IsOrderDecreasing β) : IsOrderDecreasing (α * β) :=
  fun x ↦ (hβ (α.1.unop x)).trans (hα x)

/-- The subsemigroup closure of order-decreasing transformations consists of order-decreasing
transformations. -/
theorem isOrderDecreasing_of_mem_closure {n : ℕ} {A : Set (OrderPreservingChain n)}
    (hA : ∀ α ∈ A, IsOrderDecreasing α) {β : OrderPreservingChain n}
    (hβ : β ∈ Subsemigroup.closure A) : IsOrderDecreasing β := by
  let D : Subsemigroup (OrderPreservingChain n) :=
    { carrier := {γ | IsOrderDecreasing γ}, mul_mem' := fun h₁ h₂ ↦ h₁.mul h₂ }
  have hsub : A ⊆ (D : Set (OrderPreservingChain n)) := fun α hα ↦ hA α hα
  exact (Subsemigroup.closure_le.mpr hsub) hβ

/-- A transformation $\alpha \in \mathcal{O}_n$ is order-increasing if $x \le x\alpha$ for all $x$.
-/
def IsOrderIncreasing {n : ℕ} (α : OrderPreservingChain n) : Prop := ∀ x : Chain n, x ≤ α.1.unop x

lemma isOrderIncreasing_def {n : ℕ} (α : OrderPreservingChain n) :
    IsOrderIncreasing α = ∀ x : Chain n, x ≤ α.1.unop x := rfl

@[simp, grind =] lemma isOrderIncreasing_iff {n : ℕ} {α : OrderPreservingChain n} :
    IsOrderIncreasing α ↔ ∀ x : Chain n, x ≤ α.1.unop x := Iff.rfl

/-- The identity transformation in `OrderPreservingChain n` is order-increasing. -/
theorem isOrderIncreasing_one (n : ℕ) : IsOrderIncreasing (1 : OrderPreservingChain n) :=
  fun _ ↦ le_rfl

/-- Order-increasing transformations are closed under diagram-order multiplication. -/
theorem IsOrderIncreasing.mul {n : ℕ} {α β : OrderPreservingChain n}
    (hα : IsOrderIncreasing α) (hβ : IsOrderIncreasing β) : IsOrderIncreasing (α * β) :=
  fun x ↦ (hα x).trans (hβ (α.1.unop x))

/-- The subsemigroup closure of order-increasing transformations consists of order-increasing
transformations. -/
theorem isOrderIncreasing_of_mem_closure {n : ℕ} {A : Set (OrderPreservingChain n)}
    (hA : ∀ α ∈ A, IsOrderIncreasing α) {β : OrderPreservingChain n}
    (hβ : β ∈ Subsemigroup.closure A) : IsOrderIncreasing β := by
  let U : Subsemigroup (OrderPreservingChain n) :=
    { carrier := {γ | IsOrderIncreasing γ}, mul_mem' := fun h₁ h₂ ↦ h₁.mul h₂ }
  have hsub : A ⊆ (U : Set (OrderPreservingChain n)) := fun α hα ↦ hA α hα
  exact (Subsemigroup.closure_le.mpr hsub) hβ

/-- The fixed-point set $\mathrm{Fix}(\alpha) = \{x \in X_n : x\alpha = x\}$. -/
def fixSet {n : ℕ} (α : OrderPreservingChain n) : Set (Chain n) := {x | α.1.unop x = x}

lemma fixSet_def {n : ℕ} (α : OrderPreservingChain n) : fixSet α = {x | α.1.unop x = x} := rfl

@[simp, grind =] lemma mem_fixSet_iff {n : ℕ} {α : OrderPreservingChain n} {x : Chain n} :
    x ∈ fixSet α ↔ α.1.unop x = x := Iff.rfl

/-- The image set $\mathrm{Im}(\alpha) = \{x\alpha : x \in X_n\}$ of $\alpha \in \mathcal{O}_n$. -/
def imSet {n : ℕ} (α : OrderPreservingChain n) : Set (Chain n) := Set.range α.1.unop

lemma imSet_def {n : ℕ} (α : OrderPreservingChain n) : imSet α = Set.range α.1.unop := rfl

/-- Identification of `imSet α` with `Set.range α.1.unop`. -/
theorem imSet_eq_range {n : ℕ} (α : OrderPreservingChain n) : imSet α = Set.range α.1.unop := rfl

@[simp, grind =] lemma mem_imSet_iff {n : ℕ} {α : OrderPreservingChain n} {y : Chain n} :
    y ∈ imSet α ↔ ∃ x : Chain n, α.1.unop x = y := Iff.rfl

/-- Every evaluation value `α.1.unop x` belongs to `imSet α`. -/
theorem apply_mem_imSet {n : ℕ} (α : OrderPreservingChain n) (x : Chain n) :
    α.1.unop x ∈ imSet α := ⟨x, rfl⟩

/-- The image set of `1 : OrderPreservingChain n` is `Set.univ`. -/
@[simp, grind =] theorem imSet_one (n : ℕ) : imSet (1 : OrderPreservingChain n) = Set.univ :=
  Set.range_id

/-- Image of a diagram-order product: $\mathrm{Im}(\alpha\beta) = \beta(\mathrm{Im}(\alpha))$. -/
theorem imSet_mul {n : ℕ} (α β : OrderPreservingChain n) :
    imSet (α * β) = β.1.unop '' imSet α := Set.range_comp β.1.unop α.1.unop

/-- Right containment of images: $\mathrm{Im}(\alpha\beta) \subseteq \mathrm{Im}(\beta)$. -/
theorem imSet_mul_subset_right {n : ℕ} (α β : OrderPreservingChain n) :
    imSet (α * β) ⊆ imSet β := by rw [imSet_mul]; exact Set.image_subset_range β.1.unop (imSet α)

/-- Left submultiplicativity of image cardinality:
$\lvert \mathrm{Im}(\alpha\beta) \rvert \le \lvert \mathrm{Im}(\alpha) \rvert$. -/
theorem ncard_imSet_mul_le_left {n : ℕ} (α β : OrderPreservingChain n) :
    (imSet (α * β)).ncard ≤ (imSet α).ncard := by
  rw [imSet_mul]; exact Set.ncard_image_le (Set.toFinite (imSet α))

/-- Right monotonicity of image cardinality:
$\lvert \mathrm{Im}(\alpha\beta) \rvert \le \lvert \mathrm{Im}(\beta) \rvert$. -/
theorem ncard_imSet_mul_le_right {n : ℕ} (α β : OrderPreservingChain n) :
    (imSet (α * β)).ncard ≤ (imSet β).ncard :=
  Set.ncard_le_ncard (imSet_mul_subset_right α β) (Set.toFinite (imSet β))

/-- Every transformation in `OrderPreservingChain n` has image cardinality at most `n`. -/
theorem ncard_imSet_le {n : ℕ} (α : OrderPreservingChain n) : (imSet α).ncard ≤ n := by
  calc
    (imSet α).ncard ≤ (Set.univ : Set (Chain n)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = n := ncard_univ_chain n

/-- A transformation in `OrderPreservingChain n` has image cardinality `n` iff it equals `1`. -/
@[simp] theorem ncard_imSet_eq_iff_eq_one {n : ℕ} {α : OrderPreservingChain n} :
    (imSet α).ncard = n ↔ α = 1 := by
  refine ⟨fun hcard ↦ ?_, fun h ↦ by rw [h, imSet_one, ncard_univ_chain]⟩
  have huniv : imSet α = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [ncard_univ_chain, hcard]) (Set.toFinite _)
  have hinj : Function.Injective α.1.unop :=
    Finite.injective_iff_surjective.mpr (Set.range_eq_univ.mp huniv)
  refine Semigroup.orderPreserving_eq_of_range_eq_of_ker_eq (huniv.trans Set.range_id.symm) ?_
  ext x y; exact ⟨fun hxy ↦ hinj hxy, fun hxy ↦ congrArg α.1.unop hxy⟩

/-- Product in `OrderPreservingChain n` equals `1` if and only if both factors equal `1`. -/
@[simp, grind =] theorem mul_eq_one_iff {n : ℕ} {α β : OrderPreservingChain n} :
    α * β = 1 ↔ α = 1 ∧ β = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hβ⟩ ↦ by rw [hα, hβ, mul_one]⟩
  have hcard : (imSet (α * β)).ncard = n := by rw [h, imSet_one, ncard_univ_chain]
  have hle1 := ncard_imSet_le α; have hle2 := ncard_imSet_mul_le_left α β
  have hα1 : α = 1 := ncard_imSet_eq_iff_eq_one.mp (by omega)
  rw [hα1, one_mul] at h; exact ⟨hα1, h⟩

/-- The cardinality layer $D_r(S) = \{\alpha \in S : \lvert \mathrm{Im}(\alpha) \rvert = r\}$. -/
def imageCardLayer {n : ℕ} (S : Set (OrderPreservingChain n)) (r : ℕ) :
    Set (OrderPreservingChain n) := {α ∈ S | (imSet α).ncard = r}

lemma imageCardLayer_def {n : ℕ} (S : Set (OrderPreservingChain n)) (r : ℕ) :
    imageCardLayer S r = {α ∈ S | (imSet α).ncard = r} := rfl

@[simp, grind =] lemma mem_imageCardLayer_iff {n : ℕ} {S : Set (OrderPreservingChain n)} {r : ℕ}
    {α : OrderPreservingChain n} :
    α ∈ imageCardLayer S r ↔ α ∈ S ∧ (imSet α).ncard = r := Iff.rfl

/-! ### 3. Semigroup Generating Sets, Rank, Minimal Generating Sets, and Undecomposables -/

/-- A subset $A$ of a semigroup $S$ is a generating set ($\langle A \rangle = S$) if its
subsemigroup closure is `⊤`. -/
def IsGeneratingSet {S : Type*} [Semigroup S] (A : Set S) : Prop := Subsemigroup.closure A = ⊤

lemma isGeneratingSet_def {S : Type*} [Semigroup S] (A : Set S) :
    IsGeneratingSet A = (Subsemigroup.closure A = ⊤) := rfl

@[simp, grind =] lemma isGeneratingSet_iff {S : Type*} [Semigroup S] {A : Set S} :
    IsGeneratingSet A ↔ Subsemigroup.closure A = ⊤ := Iff.rfl

/-- Pointwise membership characterization of `IsGeneratingSet`. -/
theorem isGeneratingSet_iff_forall_mem {S : Type*} [Semigroup S] {A : Set S} :
    IsGeneratingSet A ↔ ∀ x : S, x ∈ Subsemigroup.closure A :=
  Subsemigroup.eq_top_iff' (Subsemigroup.closure A)

/-- `Set.univ` generates any semigroup `S`. -/
theorem isGeneratingSet_univ (S : Type*) [Semigroup S] : IsGeneratingSet (Set.univ : Set S) :=
  isGeneratingSet_iff_forall_mem.mpr fun x ↦ Subsemigroup.subset_closure (Set.mem_univ x)

/-- Left-associative list folding in a semigroup commutes with left multiplication. -/
theorem list_foldl_mul_assoc {S : Type*} [Semigroup S] (l : List S) (x c : S) :
    l.foldl (· * ·) (x * c) = x * l.foldl (· * ·) c := by
  induction l generalizing c with
  | nil => rfl
  | cons b l ih => simp only [List.foldl_cons, mul_assoc]; exact ih (c * b)

/-- An element belongs to `Subsemigroup.closure A` iff it is a nonempty product of elements of `A`.
-/
theorem mem_closure_iff_exists_list {S : Type*} [Semigroup S] {A : Set S} {x : S} :
    x ∈ Subsemigroup.closure A ↔
      ∃ (a : S) (l : List S), a ∈ A ∧ (∀ b ∈ l, b ∈ A) ∧ l.foldl (· * ·) a = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let M : Subsemigroup S :=
      { carrier := {y | ∃ (a : S) (l : List S), a ∈ A ∧ (∀ b ∈ l, b ∈ A) ∧ l.foldl (· * ·) a = y}
        mul_mem' := by
          rintro _ _ ⟨a₁, l₁, ha₁, hl₁, rfl⟩ ⟨a₂, l₂, ha₂, hl₂, rfl⟩
          refine ⟨a₁, l₁ ++ a₂ :: l₂, ha₁, fun b hb ↦ ?_, ?_⟩
          · rcases List.mem_append.mp hb with hb₁ | hb₂
            · exact hl₁ b hb₁
            · rcases List.mem_cons.mp hb₂ with rfl | hb₂'
              · exact ha₂
              · exact hl₂ b hb₂'
          · rw [List.foldl_append, List.foldl_cons, list_foldl_mul_assoc] }
    have hsub : A ⊆ (M : Set S) :=
      fun a ha ↦ ⟨a, [], ha, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
    exact (Subsemigroup.closure_le.mpr hsub) hx
  · rintro ⟨a, l, ha, hl, rfl⟩
    have haux : ∀ (u : S), u ∈ Subsemigroup.closure A → ∀ (l' : List S),
        (∀ b ∈ l', b ∈ A) → l'.foldl (· * ·) u ∈ Subsemigroup.closure A := by
      intro u hu l'; induction l' generalizing u with
      | nil => exact fun _ ↦ hu
      | cons b l' ih =>
        intro hmem
        exact ih (u * b) (mul_mem hu (Subsemigroup.subset_closure (hmem b List.mem_cons_self)))
          (fun c hc ↦ hmem c (List.mem_cons_of_mem b hc))
    exact haux a (Subsemigroup.subset_closure ha) l hl

/-- Any generating set of a nonempty semigroup is nonempty. -/
theorem IsGeneratingSet.nonempty {S : Type*} [Semigroup S] [Nonempty S] {A : Set S}
    (hA : IsGeneratingSet A) : A.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨a, _, ha, _, _⟩ := mem_closure_iff_exists_list.mp (isGeneratingSet_iff_forall_mem.mp hA x)
  exact ⟨a, ha⟩

private lemma exists_finite_isGeneratingSet (S : Type*) [Semigroup S] [Finite S] :
    ∃ k : ℕ, ∃ A : Set S, A.Finite ∧ IsGeneratingSet A ∧ A.ncard = k :=
  ⟨(Set.univ : Set S).ncard, Set.univ, Set.finite_univ, isGeneratingSet_univ S, rfl⟩

/-- The rank $\mathrm{rank}(S) = \min\{\lvert A \rvert : \langle A \rangle = S\}$ of a finite
semigroup $S$. -/
noncomputable def semigroupRank (S : Type*) [Semigroup S] [Finite S] : ℕ :=
  @Nat.find (fun k : ℕ ↦ ∃ A : Set S, A.Finite ∧ IsGeneratingSet A ∧ A.ncard = k)
    (Classical.decPred _) (by exact exists_finite_isGeneratingSet S)

/-- Identification of `semigroupRank S` with `sInf (Set.ncard '' {A : Set S | IsGeneratingSet A})`.
-/
theorem semigroupRank_eq_sInf (S : Type*) [Semigroup S] [Finite S] :
    semigroupRank S = sInf (Set.ncard '' {A : Set S | IsGeneratingSet A}) := by
  let N : Set ℕ := Set.ncard '' {A : Set S | IsGeneratingSet A}
  have hne : N.Nonempty := ⟨(Set.univ : Set S).ncard, Set.univ, isGeneratingSet_univ S, rfl⟩
  have hex : ∃ k : ℕ, ∃ A : Set S, A.Finite ∧ IsGeneratingSet A ∧ A.ncard = k :=
    exists_finite_isGeneratingSet S
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hcard⟩ := Nat.sInf_mem hne
    exact @Nat.find_min' _ (Classical.decPred _) hex _ ⟨A, Set.toFinite A, hA, hcard⟩
  · obtain ⟨A, _, hA, hcard⟩ := @Nat.find_spec _ (Classical.decPred _) hex
    change _ ≤ @Nat.find _ (Classical.decPred _) hex
    rw [← hcard]; exact Nat.sInf_le ⟨A, hA, rfl⟩

lemma semigroupRank_def (S : Type*) [Semigroup S] [Finite S] :
    semigroupRank S = sInf (Set.ncard '' {A : Set S | IsGeneratingSet A}) :=
  semigroupRank_eq_sInf S

/-- Every generating set of a finite semigroup has cardinality at least `semigroupRank S`. -/
theorem semigroupRank_le_of_isGeneratingSet {S : Type*} [Semigroup S] [Finite S] {A : Set S}
    (hA : IsGeneratingSet A) : semigroupRank S ≤ A.ncard := by
  rw [semigroupRank_eq_sInf]; exact Nat.sInf_le ⟨A, hA, rfl⟩

/-- Every finite semigroup admits a generating set attaining `semigroupRank S`. -/
theorem exists_isGeneratingSet_ncard_eq_semigroupRank (S : Type*) [Semigroup S] [Finite S] :
    ∃ A : Set S, IsGeneratingSet A ∧ A.ncard = semigroupRank S := by
  obtain ⟨A, _, hA, hcard⟩ :=
    @Nat.find_spec (fun k : ℕ ↦ ∃ A : Set S, A.Finite ∧ IsGeneratingSet A ∧ A.ncard = k)
      (Classical.decPred _) (exists_finite_isGeneratingSet S)
  exact ⟨A, hA, hcard⟩

/-- Every nonempty finite semigroup has positive rank. -/
theorem semigroupRank_pos (S : Type*) [Semigroup S] [Finite S] [Nonempty S] :
    0 < semigroupRank S := by
  obtain ⟨A, hA, hcard⟩ := exists_isGeneratingSet_ncard_eq_semigroupRank S
  rw [← hcard]; exact (Set.ncard_pos (Set.toFinite A)).mpr hA.nonempty

/-- Lower bound criterion for `semigroupRank S`. -/
theorem le_semigroupRank_of_forall_isGeneratingSet {S : Type*} [Semigroup S] [Finite S] {m : ℕ}
    (hm : ∀ A : Set S, IsGeneratingSet A → m ≤ A.ncard) : m ≤ semigroupRank S := by
  obtain ⟨A, hA, hcard⟩ := exists_isGeneratingSet_ncard_eq_semigroupRank S
  exact hcard ▸ hm A hA

/-- Exact determination of `semigroupRank S` from a generating set `A` of minimum cardinality. -/
theorem semigroupRank_eq_of_isGeneratingSet_of_forall_le {S : Type*} [Semigroup S] [Finite S]
    {A : Set S} (hA : IsGeneratingSet A)
    (hmin : ∀ B : Set S, IsGeneratingSet B → A.ncard ≤ B.ncard) : semigroupRank S = A.ncard :=
  le_antisymm (semigroupRank_le_of_isGeneratingSet hA)
    (le_semigroupRank_of_forall_isGeneratingSet hmin)

/-- A generating set $A$ of a finite semigroup $S$ is minimal if $\lvert A \rvert =
\mathrm{rank}(S)$. -/
def IsMinimalGeneratingSet {S : Type*} [Semigroup S] [Finite S] (A : Set S) : Prop :=
  IsGeneratingSet A ∧ A.ncard = semigroupRank S

lemma isMinimalGeneratingSet_def {S : Type*} [Semigroup S] [Finite S] (A : Set S) :
    IsMinimalGeneratingSet A = (IsGeneratingSet A ∧ A.ncard = semigroupRank S) := rfl

@[simp, grind =] lemma isMinimalGeneratingSet_iff {S : Type*} [Semigroup S] [Finite S]
    {A : Set S} : IsMinimalGeneratingSet A ↔ IsGeneratingSet A ∧ A.ncard = semigroupRank S :=
  Iff.rfl

/-- Every finite semigroup admits at least one minimal generating set. -/
theorem exists_isMinimalGeneratingSet (S : Type*) [Semigroup S] [Finite S] :
    ∃ A : Set S, IsMinimalGeneratingSet A := exists_isGeneratingSet_ncard_eq_semigroupRank S

/-- Criterion for `IsMinimalGeneratingSet` from generation and optimality against all generating
sets. -/
theorem isMinimalGeneratingSet_of_isGeneratingSet_of_forall_le {S : Type*} [Semigroup S] [Finite S]
    {A : Set S} (hA : IsGeneratingSet A)
    (hmin : ∀ B : Set S, IsGeneratingSet B → A.ncard ≤ B.ncard) : IsMinimalGeneratingSet A :=
  ⟨hA, (semigroupRank_eq_of_isGeneratingSet_of_forall_le hA hmin).symm⟩

/-- An element $s \in S$ is undecomposable if there are no $a, b \in S \setminus \{s\}$ with
$s = ab$. -/
def IsUndecomposable {S : Type*} [Semigroup S] (s : S) : Prop :=
  ¬ ∃ a ∈ (Set.univ \ {s} : Set S), ∃ b ∈ (Set.univ \ {s} : Set S), s = a * b

lemma isUndecomposable_def {S : Type*} [Semigroup S] (s : S) :
    IsUndecomposable s =
      (¬ ∃ a ∈ (Set.univ \ {s} : Set S), ∃ b ∈ (Set.univ \ {s} : Set S), s = a * b) := rfl

/-- Positive quantifier characterization of `IsUndecomposable`: $s = ab \implies a = s \lor b = s$.
-/
@[simp, grind =] theorem isUndecomposable_iff {S : Type*} [Semigroup S] {s : S} :
    IsUndecomposable s ↔ ∀ a b : S, s = a * b → a = s ∨ b = s := by
  rw [isUndecomposable_def]
  refine ⟨fun h a b hs ↦ ?_, fun h ⟨a, ha, b, hb, hs⟩ ↦ ?_⟩
  · by_contra! hab; exact h ⟨a, ⟨trivial, hab.1⟩, b, ⟨trivial, hab.2⟩, hs⟩
  · rcases h a b hs with rfl | rfl
    · exact ha.2 rfl
    · exact hb.2 rfl

/-- If an undecomposable element belongs to `Subsemigroup.closure A`, then it belongs to `A`. -/
theorem IsUndecomposable.mem_of_mem_closure {S : Type*} [Semigroup S] {s : S}
    (hs : IsUndecomposable s) {A : Set S} (hmem : s ∈ Subsemigroup.closure A) : s ∈ A := by
  let M : Subsemigroup S :=
    { carrier := {x | x = s → s ∈ A}
      mul_mem' := fun {a b} ha hb hab ↦ by
        rcases isUndecomposable_iff.mp hs a b hab.symm with rfl | rfl
        · exact ha rfl
        · exact hb rfl }
  have hsub : A ⊆ (M : Set S) := fun _ ha h_eq ↦ h_eq ▸ ha
  exact (Subsemigroup.closure_le.mpr hsub) hmem rfl

/-- Every generating set of a semigroup contains all undecomposable elements of the semigroup. -/
theorem IsUndecomposable.mem_of_isGeneratingSet {S : Type*} [Semigroup S] {s : S}
    (hs : IsUndecomposable s) {A : Set S} (hA : IsGeneratingSet A) : s ∈ A :=
  hs.mem_of_mem_closure (isGeneratingSet_iff_forall_mem.mp hA s)

/-- Multiplicative equivalences preserve and reflect semigroup generating sets. -/
theorem MulEquiv.isGeneratingSet_image_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) {A : Set S} : IsGeneratingSet (e '' A) ↔ IsGeneratingSet A := by
  simp only [isGeneratingSet_iff_forall_mem]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨b, l, ⟨a, ha, rfl⟩, hl, hfold⟩ := mem_closure_iff_exists_list.mp (h (e x))
    refine mem_closure_iff_exists_list.mpr ⟨a, l.map e.symm, ha, fun c hc ↦ ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      obtain ⟨a', ha', rfl⟩ := hl t ht
      simpa only [e.symm_apply_apply] using ha'
    · apply e.injective
      have haux : ∀ (u : S) (m : List T),
          e ((m.map e.symm).foldl (· * ·) u) = m.foldl (· * ·) (e u) := by
        intro u m; induction m generalizing u with
        | nil => rfl
        | cons t m ih =>
          simp only [List.map_cons, List.foldl_cons]
          rw [ih (u * e.symm t), map_mul, e.apply_symm_apply]
      rw [haux a l, hfold]
  · obtain ⟨a, l, ha, hl, hfold⟩ := mem_closure_iff_exists_list.mp (h (e.symm y))
    refine mem_closure_iff_exists_list.mpr ⟨e a, l.map e, ⟨a, ha, rfl⟩, fun t ht ↦ ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht; exact ⟨b, hl b hb, rfl⟩
    · have haux : ∀ (u : S) (m : List S),
          (m.map e).foldl (· * ·) (e u) = e (m.foldl (· * ·) u) := by
        intro u m; induction m generalizing u with
        | nil => rfl
        | cons b m ih => simp only [List.map_cons, List.foldl_cons, ← map_mul]; exact ih (u * b)
      rw [haux a l, hfold, e.apply_symm_apply]

/-- Isomorphic finite semigroups have equal `semigroupRank`. -/
theorem MulEquiv.semigroupRank_eq {S T : Type*} [Semigroup S] [Semigroup T] [Finite S] [Finite T]
    (e : S ≃* T) : semigroupRank S = semigroupRank T := by
  refine le_antisymm
    (le_semigroupRank_of_forall_isGeneratingSet fun B hB ↦ ?_)
    (le_semigroupRank_of_forall_isGeneratingSet fun A hA ↦ ?_)
  · calc
      semigroupRank S ≤ (e.symm '' B).ncard :=
        semigroupRank_le_of_isGeneratingSet ((MulEquiv.isGeneratingSet_image_iff e.symm).mpr hB)
      _ = B.ncard := Set.ncard_image_of_injective B e.symm.injective
  · calc
      semigroupRank T ≤ (e '' A).ncard :=
        semigroupRank_le_of_isGeneratingSet ((MulEquiv.isGeneratingSet_image_iff e).mpr hA)
      _ = A.ncard := Set.ncard_image_of_injective A e.injective

/-- Multiplicative equivalences preserve and reflect minimal generating sets. -/
theorem MulEquiv.isMinimalGeneratingSet_image_iff {S T : Type*} [Semigroup S] [Semigroup T]
    [Finite S] [Finite T] (e : S ≃* T) {A : Set S} :
    IsMinimalGeneratingSet (e '' A) ↔ IsMinimalGeneratingSet A := by
  rw [isMinimalGeneratingSet_iff, isMinimalGeneratingSet_iff,
    MulEquiv.isGeneratingSet_image_iff e, Set.ncard_image_of_injective A e.injective,
    MulEquiv.semigroupRank_eq e]

/-- Multiplicative equivalences preserve and reflect undecomposable elements. -/
theorem MulEquiv.isUndecomposable_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) {s : S} : IsUndecomposable (e s) ↔ IsUndecomposable s := by
  simp only [Papers.arxiv_2507_04900.isUndecomposable_iff]
  refine ⟨fun h a b hs ↦ ?_, fun h x y hs ↦ ?_⟩
  · rcases h (e a) (e b) (by rw [hs, map_mul]) with ha | hb
    · exact Or.inl (e.injective ha)
    · exact Or.inr (e.injective hb)
  · have hs' : s = e.symm x * e.symm y := e.injective (by
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, hs])
    rcases h (e.symm x) (e.symm y) hs' with hx | hy
    · left; rw [← hx, e.apply_symm_apply]
    · right; rw [← hy, e.apply_symm_apply]

/-! ### 4. Right Zero Elements, Zero-Divisors, Duality, $\mathcal{IO}_n$, and $\mathcal{O}_n(Y)$ -/

/-- The constant right-zero transformation $\pi_k \in \mathcal{O}_n$ sending every element to `k`.
-/
def constTrans {n : ℕ} (k : Chain n) : OrderPreservingChain n :=
  mkOrderPreserving (fun _ ↦ k) monotone_const

lemma constTrans_def {n : ℕ} (k : Chain n) :
    constTrans k = mkOrderPreserving (fun _ ↦ k) monotone_const := rfl

@[simp, grind =] lemma constTrans_apply {n : ℕ} (k x : Chain n) :
    (constTrans k).1.unop x = k := rfl

/-- Every `constTrans k` is a right zero element: $\alpha \pi_k = \pi_k$. -/
@[simp, grind =] theorem mul_constTrans {n : ℕ} (α : OrderPreservingChain n) (k : Chain n) :
    α * constTrans k = constTrans k := orderPreservingChain_ext fun _ ↦ rfl

/-- Left multiplication by `constTrans k`: $\pi_k \beta = \pi_{k\beta}$. -/
@[simp, grind =] theorem constTrans_mul {n : ℕ} (k : Chain n) (β : OrderPreservingChain n) :
    constTrans k * β = constTrans (β.1.unop k) := orderPreservingChain_ext fun _ ↦ rfl

/-- Pointwise evaluation of `constTrans k * β`. -/
theorem constTrans_mul_apply {n : ℕ} (k : Chain n) (β : OrderPreservingChain n) (x : Chain n) :
    (constTrans k * β).1.unop x = β.1.unop k := rfl

/-- Every `constTrans k` is idempotent. -/
theorem isIdempotentElem_constTrans {n : ℕ} (k : Chain n) : IsIdempotentElem (constTrans k) :=
  mul_constTrans (constTrans k) k

/-- `constTrans` is injective on `Chain n`. -/
theorem constTrans_injective {n : ℕ} : Function.Injective (constTrans (n := n)) := by
  intro k₁ k₂ h
  change (constTrans k₁).1.unop k₁ = (constTrans k₂).1.unop k₁
  rw [h, constTrans_apply]

@[simp, grind =] lemma constTrans_inj {n : ℕ} {k₁ k₂ : Chain n} :
    constTrans k₁ = constTrans k₂ ↔ k₁ = k₂ := constTrans_injective.eq_iff

/-- The image of `constTrans k` is `{k}`. -/
@[simp, grind =] theorem imSet_constTrans {n : ℕ} (k : Chain n) : imSet (constTrans k) = {k} := by
  ext y; exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hy ↦ ⟨k, hy.symm⟩⟩

/-- Pointwise characterization of equality with `constTrans k`. -/
theorem eq_constTrans_iff {n : ℕ} {α : OrderPreservingChain n} {k : Chain n} :
    α = constTrans k ↔ ∀ x : Chain n, α.1.unop x = k :=
  ⟨fun h x ↦ by rw [h, constTrans_apply], fun h ↦ orderPreservingChain_ext h⟩

/-- For $2 \le n$, `1` is distinct from every `constTrans k`. -/
theorem one_ne_constTrans {n : ℕ} (hn : 2 ≤ n) (k : Chain n) :
    (1 : OrderPreservingChain n) ≠ constTrans k := by
  intro h
  have h1 : firstElem (by omega : 1 ≤ n) = k :=
    congrArg (fun α : OrderPreservingChain n ↦ α.1.unop (firstElem (by omega))) h
  have h2 : lastElem (by omega : 1 ≤ n) = k :=
    congrArg (fun α : OrderPreservingChain n ↦ α.1.unop (lastElem (by omega))) h
  exact firstElem_ne_lastElem hn (h1.trans h2.symm)

/-- The punctured transformation set $\mathcal{O}_n^k = \mathcal{O}_n \setminus \{\pi_k\}$. -/
def orderPreservingCompl {n : ℕ} (k : Chain n) : Set (OrderPreservingChain n) :=
  Set.univ \ {constTrans k}

lemma orderPreservingCompl_def {n : ℕ} (k : Chain n) :
    orderPreservingCompl k = Set.univ \ {constTrans k} := rfl

@[simp, grind =] lemma mem_orderPreservingCompl_iff {n : ℕ} {k : Chain n}
    {α : OrderPreservingChain n} : α ∈ orderPreservingCompl k ↔ α ≠ constTrans k := by
  rw [orderPreservingCompl_def, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.mem_univ α, h⟩⟩

/-- The set $\mathsf{L}_k = \{\alpha \in \mathcal{O}_n : \exists \beta \in \mathcal{O}_n^k,\,
\alpha\beta = \pi_k\}$ of left zero-divisors of $\pi_k$. -/
def leftZeroDivisorSet {n : ℕ} (k : Chain n) : Set (OrderPreservingChain n) :=
  {α | ∃ β ∈ orderPreservingCompl k, α * β = constTrans k}

lemma leftZeroDivisorSet_def {n : ℕ} (k : Chain n) :
    leftZeroDivisorSet k = {α | ∃ β ∈ orderPreservingCompl k, α * β = constTrans k} := rfl

@[grind =] lemma mem_leftZeroDivisorSet_iff {n : ℕ} {k : Chain n} {α : OrderPreservingChain n} :
    α ∈ leftZeroDivisorSet k ↔
      ∃ β : OrderPreservingChain n, β ≠ constTrans k ∧ α * β = constTrans k := by
  simp only [leftZeroDivisorSet_def, Set.mem_ofPred_eq, mem_orderPreservingCompl_iff]

/-- The set $\mathsf{R}_k = \{\alpha \in \mathcal{O}_n : \exists \gamma \in \mathcal{O}_n^k,\,
\gamma\alpha = \pi_k\}$ of right zero-divisors of $\pi_k$. -/
def rightZeroDivisorSet {n : ℕ} (k : Chain n) : Set (OrderPreservingChain n) :=
  {α | ∃ γ ∈ orderPreservingCompl k, γ * α = constTrans k}

lemma rightZeroDivisorSet_def {n : ℕ} (k : Chain n) :
    rightZeroDivisorSet k = {α | ∃ γ ∈ orderPreservingCompl k, γ * α = constTrans k} := rfl

@[grind =] lemma mem_rightZeroDivisorSet_iff {n : ℕ} {k : Chain n} {α : OrderPreservingChain n} :
    α ∈ rightZeroDivisorSet k ↔
      ∃ γ : OrderPreservingChain n, γ ≠ constTrans k ∧ γ * α = constTrans k := by
  simp only [rightZeroDivisorSet_def, Set.mem_ofPred_eq, mem_orderPreservingCompl_iff]

/-- The set $\mathsf{Z}_k = \mathsf{L}_k \cap \mathsf{R}_k$ of two-sided zero-divisors of $\pi_k$.
-/
def twoSidedZeroDivisorSet {n : ℕ} (k : Chain n) : Set (OrderPreservingChain n) :=
  leftZeroDivisorSet k ∩ rightZeroDivisorSet k

lemma twoSidedZeroDivisorSet_def {n : ℕ} (k : Chain n) :
    twoSidedZeroDivisorSet k = leftZeroDivisorSet k ∩ rightZeroDivisorSet k := rfl

@[simp, grind =] lemma mem_twoSidedZeroDivisorSet_iff {n : ℕ} {k : Chain n}
    {α : OrderPreservingChain n} :
    α ∈ twoSidedZeroDivisorSet k ↔ α ∈ leftZeroDivisorSet k ∧ α ∈ rightZeroDivisorSet k := Iff.rfl

/-- Explicit set-builder form of `twoSidedZeroDivisorSet k`. -/
theorem twoSidedZeroDivisorSet_eq_setOf {n : ℕ} (k : Chain n) :
    twoSidedZeroDivisorSet k =
      {α | ∃ β ∈ orderPreservingCompl k, ∃ γ ∈ orderPreservingCompl k,
        α * β = constTrans k ∧ γ * α = constTrans k} := by
  ext α
  simp only [mem_twoSidedZeroDivisorSet_iff, leftZeroDivisorSet_def, rightZeroDivisorSet_def,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨β, hβ, h1⟩, ⟨γ, hγ, h2⟩⟩ ↦ ⟨β, hβ, γ, hγ, h1, h2⟩,
    fun ⟨β, hβ, γ, hγ, h1, h2⟩ ↦ ⟨⟨β, hβ, h1⟩, ⟨γ, hγ, h2⟩⟩⟩

/-- Left ideal property of `leftZeroDivisorSet k`. -/
theorem mul_mem_leftZeroDivisorSet_of_right {n : ℕ} {k : Chain n}
    (α : OrderPreservingChain n) {β : OrderPreservingChain n} (hβ : β ∈ leftZeroDivisorSet k) :
    α * β ∈ leftZeroDivisorSet k := by
  obtain ⟨γ, hγ, hβγ⟩ := mem_leftZeroDivisorSet_iff.mp hβ
  exact mem_leftZeroDivisorSet_iff.mpr ⟨γ, hγ, by rw [mul_assoc, hβγ, mul_constTrans]⟩

/-- The subsemigroup $\mathsf{L}_k$ of left zero-divisors with respect to $\pi_k$. -/
def leftZeroDivisorSubsemigroup {n : ℕ} (k : Chain n) : Subsemigroup (OrderPreservingChain n) where
  carrier := leftZeroDivisorSet k
  mul_mem' {α _} _ hβ := by exact mul_mem_leftZeroDivisorSet_of_right α hβ

lemma leftZeroDivisorSubsemigroup_def {n : ℕ} (k : Chain n) :
    (leftZeroDivisorSubsemigroup k : Set (OrderPreservingChain n)) = leftZeroDivisorSet k := rfl

@[simp, grind =] lemma coe_leftZeroDivisorSubsemigroup {n : ℕ} (k : Chain n) :
    (leftZeroDivisorSubsemigroup k : Set (OrderPreservingChain n)) = leftZeroDivisorSet k := rfl

@[simp, grind =] lemma mem_leftZeroDivisorSubsemigroup_iff {n : ℕ} {k : Chain n}
    {α : OrderPreservingChain n} :
    α ∈ leftZeroDivisorSubsemigroup k ↔ α ∈ leftZeroDivisorSet k := Iff.rfl

/-- Point-witness characterization of `rightZeroDivisorSet k`: $\alpha \in \mathsf{R}_k$ iff
$\alpha$ sends some $i \ne k$ to $k$. -/
theorem mem_rightZeroDivisorSet_iff_exists_ne {n : ℕ} (k : Chain n) {α : OrderPreservingChain n} :
    α ∈ rightZeroDivisorSet k ↔ ∃ i : Chain n, i ≠ k ∧ α.1.unop i = k := by
  rw [mem_rightZeroDivisorSet_iff]
  refine ⟨fun ⟨γ, hγ, hmul⟩ ↦ ?_, fun ⟨i, hik, hi⟩ ↦
    ⟨constTrans i, fun h ↦ hik (constTrans_inj.mp h), by rw [constTrans_mul, hi]⟩⟩
  by_contra! hall
  refine hγ (eq_constTrans_iff.mpr fun x ↦ ?_)
  have hx : α.1.unop (γ.1.unop x) = k :=
    congrArg (fun δ : OrderPreservingChain n ↦ δ.1.unop x) hmul
  by_contra hne; exact hall (γ.1.unop x) hne hx

/-- Structural characterization of `rightZeroDivisorSet k`:
$\mathsf{R}_k = \{\alpha \in \mathcal{O}_n : k \in \mathrm{Im}(\alpha) \text{ and }
k\alpha^{-1} \ne \{k\}\}$. -/
theorem mem_rightZeroDivisorSet_iff_imSet_and_preimage {n : ℕ} (k : Chain n)
    {α : OrderPreservingChain n} :
    α ∈ rightZeroDivisorSet k ↔ k ∈ imSet α ∧ α.1.unop ⁻¹' {k} ≠ {k} := by
  rw [mem_rightZeroDivisorSet_iff_exists_ne]
  refine ⟨fun ⟨i, hik, hi⟩ ↦ ⟨⟨i, hi⟩, fun heq ↦ ?_⟩, fun ⟨⟨x₀, hx₀⟩, hpre⟩ ↦ ?_⟩
  · have himem : i ∈ ({k} : Set (Chain n)) := heq ▸ hi
    exact hik (Set.mem_singleton_iff.mp himem)
  · by_cases hx : x₀ = k
    · subst hx; by_contra! hall
      refine hpre (Set.ext fun y ↦ ⟨fun hy ↦ Set.mem_singleton_iff.mpr
        (by_contra fun hyk ↦ hall y hyk hy), fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hx₀⟩)
    · exact ⟨x₀, hx, hx₀⟩

/-- Endpoint characterization of $\mathsf{R}_1$ for $2 \le n$:
$\alpha \in \mathsf{R}_1 \iff 1\alpha = 1 \text{ and } 2\alpha = 1$. -/
theorem mem_rightZeroDivisorSet_first_iff {n : ℕ} (hn : 2 ≤ n) {α : OrderPreservingChain n} :
    α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ↔
      α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
        α.1.unop (secondElem hn) = firstElem (by omega : 1 ≤ n) := by
  rw [mem_rightZeroDivisorSet_iff_exists_ne]
  refine ⟨fun ⟨i, hi_ne, hi_eq⟩ ↦ ?_, fun ⟨_, h2⟩ ↦
    ⟨secondElem hn, (firstElem_lt_secondElem hn).ne', h2⟩⟩
  have h2le : secondElem hn ≤ i := (eq_firstElem_or_secondElem_le hn i).resolve_left hi_ne
  have h2eq : α.1.unop (secondElem hn) = firstElem (by omega) :=
    le_antisymm (hi_eq ▸ α.2 h2le) (firstElem_le (by omega) _)
  have h1le2 : α.1.unop (firstElem (by omega)) ≤ α.1.unop (secondElem hn) :=
    α.2 (firstElem_le (by omega) (secondElem hn))
  rw [h2eq] at h1le2
  exact ⟨le_antisymm h1le2 (firstElem_le (by omega) _), h2eq⟩

/-- Endpoint characterization of $\mathsf{R}_n$ for $2 \le n$:
$\alpha \in \mathsf{R}_n \iff (n-1)\alpha = n \text{ and } n\alpha = n$. -/
theorem mem_rightZeroDivisorSet_last_iff {n : ℕ} (hn : 2 ≤ n) {α : OrderPreservingChain n} :
    α ∈ rightZeroDivisorSet (lastElem (by omega : 1 ≤ n)) ↔
      α.1.unop (predLastElem hn) = lastElem (by omega : 1 ≤ n) ∧
        α.1.unop (lastElem (by omega : 1 ≤ n)) = lastElem (by omega : 1 ≤ n) := by
  rw [mem_rightZeroDivisorSet_iff_exists_ne]
  refine ⟨fun ⟨i, hi_ne, hi_eq⟩ ↦ ?_, fun ⟨hp, _⟩ ↦
    ⟨predLastElem hn, (predLastElem_lt_lastElem hn).ne, hp⟩⟩
  have hlep : i ≤ predLastElem hn := (le_predLastElem_or_eq_lastElem hn i).resolve_right hi_ne
  have hpeq : α.1.unop (predLastElem hn) = lastElem (by omega) :=
    le_antisymm (le_lastElem (by omega) _) (hi_eq ▸ α.2 hlep)
  have hplen : α.1.unop (predLastElem hn) ≤ α.1.unop (lastElem (by omega)) :=
    α.2 (le_lastElem (by omega) (predLastElem hn))
  rw [hpeq] at hplen
  exact ⟨hpeq, le_antisymm (le_lastElem (by omega) _) hplen⟩

/-- For $2 \le n$, `constTrans k` belongs to `twoSidedZeroDivisorSet k`. -/
theorem constTrans_mem_twoSidedZeroDivisorSet {n : ℕ} (hn : 2 ≤ n) (k : Chain n) :
    constTrans k ∈ twoSidedZeroDivisorSet k :=
  ⟨mem_leftZeroDivisorSet_iff.mpr ⟨1, one_ne_constTrans hn k, mul_one (constTrans k)⟩,
    mem_rightZeroDivisorSet_iff.mpr ⟨1, one_ne_constTrans hn k, one_mul (constTrans k)⟩⟩

/-- The subsemigroup $\mathsf{R}_1$ of right zero-divisors with respect to $\pi_1$ for $2 \le n$. -/
def rightZeroDivisorSubsemigroupFirst {n : ℕ} (hn : 2 ≤ n) :
    Subsemigroup (OrderPreservingChain n) where
  carrier := rightZeroDivisorSet (firstElem (by omega : 1 ≤ n))
  mul_mem' {α β} hα hβ := by
    rw [mem_rightZeroDivisorSet_first_iff hn] at hα hβ ⊢
    exact ⟨by change β.1.unop (α.1.unop _) = _; rw [hα.1, hβ.1],
      by change β.1.unop (α.1.unop _) = _; rw [hα.2, hβ.1]⟩

lemma rightZeroDivisorSubsemigroupFirst_def {n : ℕ} (hn : 2 ≤ n) :
    (rightZeroDivisorSubsemigroupFirst hn : Set (OrderPreservingChain n)) =
      rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := rfl

@[simp, grind =] lemma coe_rightZeroDivisorSubsemigroupFirst {n : ℕ} (hn : 2 ≤ n) :
    (rightZeroDivisorSubsemigroupFirst hn : Set (OrderPreservingChain n)) =
      rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := rfl

@[simp, grind =] lemma mem_rightZeroDivisorSubsemigroupFirst_iff {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ rightZeroDivisorSubsemigroupFirst hn ↔
      α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := Iff.rfl

/-- The subsemigroup $\mathsf{R}_n$ of right zero-divisors with respect to $\pi_n$ for $2 \le n$. -/
def rightZeroDivisorSubsemigroupLast {n : ℕ} (hn : 2 ≤ n) :
    Subsemigroup (OrderPreservingChain n) where
  carrier := rightZeroDivisorSet (lastElem (by omega : 1 ≤ n))
  mul_mem' {α β} hα hβ := by
    rw [mem_rightZeroDivisorSet_last_iff hn] at hα hβ ⊢
    exact ⟨by change β.1.unop (α.1.unop _) = _; rw [hα.1, hβ.2],
      by change β.1.unop (α.1.unop _) = _; rw [hα.2, hβ.2]⟩

lemma rightZeroDivisorSubsemigroupLast_def {n : ℕ} (hn : 2 ≤ n) :
    (rightZeroDivisorSubsemigroupLast hn : Set (OrderPreservingChain n)) =
      rightZeroDivisorSet (lastElem (by omega : 1 ≤ n)) := rfl

@[simp, grind =] lemma coe_rightZeroDivisorSubsemigroupLast {n : ℕ} (hn : 2 ≤ n) :
    (rightZeroDivisorSubsemigroupLast hn : Set (OrderPreservingChain n)) =
      rightZeroDivisorSet (lastElem (by omega : 1 ≤ n)) := rfl

@[simp, grind =] lemma mem_rightZeroDivisorSubsemigroupLast_iff {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ rightZeroDivisorSubsemigroupLast hn ↔
      α ∈ rightZeroDivisorSet (lastElem (by omega : 1 ≤ n)) := Iff.rfl

/-- The subsemigroup $\mathsf{Z}_1 = \mathsf{L}_1 \cap \mathsf{R}_1$ for $2 \le n$. -/
def twoSidedZeroDivisorSubsemigroupFirst {n : ℕ} (hn : 2 ≤ n) :
    Subsemigroup (OrderPreservingChain n) where
  carrier := twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n))
  mul_mem' {_ _} hα hβ := by
    exact ⟨(leftZeroDivisorSubsemigroup _).mul_mem hα.1 hβ.1,
      (rightZeroDivisorSubsemigroupFirst hn).mul_mem hα.2 hβ.2⟩

lemma twoSidedZeroDivisorSubsemigroupFirst_def {n : ℕ} (hn : 2 ≤ n) :
    (twoSidedZeroDivisorSubsemigroupFirst hn : Set (OrderPreservingChain n)) =
      twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := rfl

@[simp, grind =] lemma coe_twoSidedZeroDivisorSubsemigroupFirst {n : ℕ} (hn : 2 ≤ n) :
    (twoSidedZeroDivisorSubsemigroupFirst hn : Set (OrderPreservingChain n)) =
      twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := rfl

@[simp, grind =] lemma mem_twoSidedZeroDivisorSubsemigroupFirst_iff {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ twoSidedZeroDivisorSubsemigroupFirst hn ↔
      α ∈ leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ∧
        α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := Iff.rfl

/-- The subsemigroup $\mathsf{Z}_n = \mathsf{L}_n \cap \mathsf{R}_n$ for $2 \le n$. -/
def twoSidedZeroDivisorSubsemigroupLast {n : ℕ} (hn : 2 ≤ n) :
    Subsemigroup (OrderPreservingChain n) where
  carrier := twoSidedZeroDivisorSet (lastElem (by omega : 1 ≤ n))
  mul_mem' {_ _} hα hβ := by
    exact ⟨(leftZeroDivisorSubsemigroup _).mul_mem hα.1 hβ.1,
      (rightZeroDivisorSubsemigroupLast hn).mul_mem hα.2 hβ.2⟩

lemma twoSidedZeroDivisorSubsemigroupLast_def {n : ℕ} (hn : 2 ≤ n) :
    (twoSidedZeroDivisorSubsemigroupLast hn : Set (OrderPreservingChain n)) =
      twoSidedZeroDivisorSet (lastElem (by omega : 1 ≤ n)) := rfl

@[simp, grind =] lemma coe_twoSidedZeroDivisorSubsemigroupLast {n : ℕ} (hn : 2 ≤ n) :
    (twoSidedZeroDivisorSubsemigroupLast hn : Set (OrderPreservingChain n)) =
      twoSidedZeroDivisorSet (lastElem (by omega : 1 ≤ n)) := rfl

@[simp, grind =] lemma mem_twoSidedZeroDivisorSubsemigroupLast_iff {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ twoSidedZeroDivisorSubsemigroupLast hn ↔
      α ∈ leftZeroDivisorSet (lastElem (by omega : 1 ≤ n)) ∧
        α ∈ rightZeroDivisorSet (lastElem (by omega : 1 ≤ n)) := Iff.rfl

/-- Order-reversing involution $x \mapsto n + 1 - x$ on `Chain n`. -/
def dualChain {n : ℕ} (x : Chain n) : Chain n :=
  ⟨n + 1 - x.1, by have := x.2.2; omega, by have := x.2.1; omega⟩

lemma dualChain_def {n : ℕ} (x : Chain n) :
    dualChain x = ⟨n + 1 - x.1, by have := x.2.2; omega, by have := x.2.1; omega⟩ := rfl

@[simp, grind =] lemma coe_dualChain {n : ℕ} (x : Chain n) : (dualChain x).1 = n + 1 - x.1 := rfl

@[simp, grind =] lemma dualChain_dualChain {n : ℕ} (x : Chain n) :
    dualChain (dualChain x) = x :=
  Subtype.ext (by have := x.2.1; have := x.2.2; dsimp [dualChain]; omega)

@[simp, grind =] lemma dualChain_inj {n : ℕ} {x y : Chain n} :
    dualChain x = dualChain y ↔ x = y :=
  (Function.Involutive.bijective dualChain_dualChain).injective.eq_iff

@[simp, grind =] lemma dualChain_le_dualChain {n : ℕ} {x y : Chain n} :
    dualChain x ≤ dualChain y ↔ y ≤ x := by
  change n + 1 - x.1 ≤ n + 1 - y.1 ↔ y.1 ≤ x.1; have := x.2.2; have := y.2.2; omega

@[simp, grind =] lemma dualChain_lt_dualChain {n : ℕ} {x y : Chain n} :
    dualChain x < dualChain y ↔ y < x := by
  change n + 1 - x.1 < n + 1 - y.1 ↔ y.1 < x.1; have := x.2.2; have := y.2.2; omega

@[simp, grind =] lemma dualChain_firstElem {n : ℕ} (hn : 1 ≤ n) :
    dualChain (firstElem hn) = lastElem hn := Subtype.ext rfl

@[simp, grind =] lemma dualChain_lastElem {n : ℕ} (hn : 1 ≤ n) :
    dualChain (lastElem hn) = firstElem hn :=
  Subtype.ext (by dsimp [dualChain, firstElem, lastElem]; omega)

@[simp, grind =] lemma dualChain_secondElem {n : ℕ} (hn : 2 ≤ n) :
    dualChain (secondElem hn) = predLastElem hn := Subtype.ext rfl

@[simp, grind =] lemma dualChain_predLastElem {n : ℕ} (hn : 2 ≤ n) :
    dualChain (predLastElem hn) = secondElem hn :=
  Subtype.ext (by dsimp [dualChain, secondElem, predLastElem]; omega)

/-- Involutive monoid automorphism $\alpha \mapsto \widehat{\alpha}$ of `OrderPreservingChain n`
given by $x\widehat{\alpha} = n + 1 - (n + 1 - x)\alpha$. -/
def dualOrderPreservingEquiv (n : ℕ) : OrderPreservingChain n ≃* OrderPreservingChain n where
  toFun α := mkOrderPreserving (fun x ↦ dualChain (α.1.unop (dualChain x)))
    (by intro _ _ hxy; exact dualChain_le_dualChain.mpr (α.2 (dualChain_le_dualChain.mpr hxy)))
  invFun α := mkOrderPreserving (fun x ↦ dualChain (α.1.unop (dualChain x)))
    (by intro _ _ hxy; exact dualChain_le_dualChain.mpr (α.2 (dualChain_le_dualChain.mpr hxy)))
  left_inv α := by
    refine orderPreservingChain_ext fun x ↦ ?_
    simp only [mkOrderPreserving_apply, dualChain_dualChain]
  right_inv α := by
    refine orderPreservingChain_ext fun x ↦ ?_
    simp only [mkOrderPreserving_apply, dualChain_dualChain]
  map_mul' α β := by
    refine orderPreservingChain_ext fun x ↦ ?_
    change dualChain (β.1.unop (α.1.unop (dualChain x))) =
      dualChain (β.1.unop (dualChain (dualChain (α.1.unop (dualChain x)))))
    rw [dualChain_dualChain]

lemma dualOrderPreservingEquiv_def (n : ℕ) (α : OrderPreservingChain n) (x : Chain n) :
    (dualOrderPreservingEquiv n α).1.unop x = dualChain (α.1.unop (dualChain x)) := rfl

@[simp, grind =] lemma dualOrderPreservingEquiv_apply {n : ℕ} (α : OrderPreservingChain n)
    (x : Chain n) :
    (dualOrderPreservingEquiv n α).1.unop x = dualChain (α.1.unop (dualChain x)) := rfl

@[simp, grind =] lemma dualOrderPreservingEquiv_symm_eq_self (n : ℕ) :
    (dualOrderPreservingEquiv n).symm = dualOrderPreservingEquiv n := rfl

@[simp, grind =] lemma dualOrderPreservingEquiv_apply_self {n : ℕ} (α : OrderPreservingChain n) :
    dualOrderPreservingEquiv n (dualOrderPreservingEquiv n α) = α :=
  (dualOrderPreservingEquiv n).symm_apply_apply α

@[simp, grind =] lemma dualOrderPreservingEquiv_constTrans {n : ℕ} (k : Chain n) :
    dualOrderPreservingEquiv n (constTrans k) = constTrans (dualChain k) :=
  orderPreservingChain_ext fun _ ↦ rfl

/-- Image of `dualOrderPreservingEquiv n α` equals `dualChain '' imSet α`. -/
theorem imSet_dualOrderPreservingEquiv {n : ℕ} (α : OrderPreservingChain n) :
    imSet (dualOrderPreservingEquiv n α) = dualChain '' imSet α := by
  ext y; constructor
  · rintro ⟨x, hx⟩; exact ⟨α.1.unop (dualChain x), apply_mem_imSet α _, hx⟩
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    exact ⟨dualChain x, by simp only [dualOrderPreservingEquiv_apply, dualChain_dualChain]⟩

@[simp, grind =] lemma dualOrderPreservingEquiv_mem_leftZeroDivisorSet_iff {n : ℕ}
    {k : Chain n} {α : OrderPreservingChain n} :
    dualOrderPreservingEquiv n α ∈ leftZeroDivisorSet k ↔
      α ∈ leftZeroDivisorSet (dualChain k) := by
  simp only [mem_leftZeroDivisorSet_iff]
  refine ⟨fun ⟨β, hβ, hmul⟩ ↦ ⟨dualOrderPreservingEquiv n β, fun h ↦ hβ ?_, ?_⟩,
    fun ⟨β, hβ, hmul⟩ ↦ ⟨dualOrderPreservingEquiv n β, fun h ↦ hβ ?_, ?_⟩⟩
  · simpa only [dualOrderPreservingEquiv_apply_self, dualOrderPreservingEquiv_constTrans,
      dualChain_dualChain] using congrArg (dualOrderPreservingEquiv n) h
  · apply (dualOrderPreservingEquiv n).injective
    simpa only [map_mul, dualOrderPreservingEquiv_apply_self,
      dualOrderPreservingEquiv_constTrans, dualChain_dualChain] using hmul
  · simpa only [dualOrderPreservingEquiv_apply_self, dualOrderPreservingEquiv_constTrans] using
      congrArg (dualOrderPreservingEquiv n) h
  · simpa only [map_mul, dualOrderPreservingEquiv_constTrans, dualChain_dualChain] using
      congrArg (dualOrderPreservingEquiv n) hmul

/-- Set image of `leftZeroDivisorSet k` under `dualOrderPreservingEquiv n`. -/
theorem image_dualOrderPreservingEquiv_leftZeroDivisorSet {n : ℕ} (k : Chain n) :
    dualOrderPreservingEquiv n '' leftZeroDivisorSet k = leftZeroDivisorSet (dualChain k) := by
  ext α; constructor
  · rintro ⟨β, hβ, rfl⟩; simpa using hβ
  · intro hα
    exact ⟨dualOrderPreservingEquiv n α, by simpa using hα, dualOrderPreservingEquiv_apply_self α⟩

@[simp, grind =] lemma dualOrderPreservingEquiv_mem_rightZeroDivisorSet_iff {n : ℕ}
    {k : Chain n} {α : OrderPreservingChain n} :
    dualOrderPreservingEquiv n α ∈ rightZeroDivisorSet k ↔
      α ∈ rightZeroDivisorSet (dualChain k) := by
  simp only [mem_rightZeroDivisorSet_iff]
  refine ⟨fun ⟨γ, hγ, hmul⟩ ↦ ⟨dualOrderPreservingEquiv n γ, fun h ↦ hγ ?_, ?_⟩,
    fun ⟨γ, hγ, hmul⟩ ↦ ⟨dualOrderPreservingEquiv n γ, fun h ↦ hγ ?_, ?_⟩⟩
  · simpa only [dualOrderPreservingEquiv_apply_self, dualOrderPreservingEquiv_constTrans,
      dualChain_dualChain] using congrArg (dualOrderPreservingEquiv n) h
  · apply (dualOrderPreservingEquiv n).injective
    simpa only [map_mul, dualOrderPreservingEquiv_apply_self,
      dualOrderPreservingEquiv_constTrans, dualChain_dualChain] using hmul
  · simpa only [dualOrderPreservingEquiv_apply_self, dualOrderPreservingEquiv_constTrans] using
      congrArg (dualOrderPreservingEquiv n) h
  · simpa only [map_mul, dualOrderPreservingEquiv_constTrans, dualChain_dualChain] using
      congrArg (dualOrderPreservingEquiv n) hmul

/-- Set image of `rightZeroDivisorSet k` under `dualOrderPreservingEquiv n`. -/
theorem image_dualOrderPreservingEquiv_rightZeroDivisorSet {n : ℕ} (k : Chain n) :
    dualOrderPreservingEquiv n '' rightZeroDivisorSet k = rightZeroDivisorSet (dualChain k) := by
  ext α; constructor
  · rintro ⟨β, hβ, rfl⟩; simpa using hβ
  · intro hα
    exact ⟨dualOrderPreservingEquiv n α, by simpa using hα, dualOrderPreservingEquiv_apply_self α⟩

@[grind =] lemma dualOrderPreservingEquiv_mem_twoSidedZeroDivisorSet_iff {n : ℕ}
    {k : Chain n} {α : OrderPreservingChain n} :
    dualOrderPreservingEquiv n α ∈ twoSidedZeroDivisorSet k ↔
      α ∈ twoSidedZeroDivisorSet (dualChain k) := by
  simp only [mem_twoSidedZeroDivisorSet_iff, dualOrderPreservingEquiv_mem_leftZeroDivisorSet_iff,
    dualOrderPreservingEquiv_mem_rightZeroDivisorSet_iff]

/-- Set image of `twoSidedZeroDivisorSet k` under `dualOrderPreservingEquiv n`. -/
theorem image_dualOrderPreservingEquiv_twoSidedZeroDivisorSet {n : ℕ} (k : Chain n) :
    dualOrderPreservingEquiv n '' twoSidedZeroDivisorSet k =
      twoSidedZeroDivisorSet (dualChain k) := by
  ext α; constructor
  · rintro ⟨β, hβ, rfl⟩; simpa using hβ
  · intro hα
    exact ⟨dualOrderPreservingEquiv n α, by simpa using hα, dualOrderPreservingEquiv_apply_self α⟩

/-- Duality semigroup isomorphism $\mathsf{L}_k \simeq^* \mathsf{L}_{n + 1 - k}$. -/
def leftZeroDivisorDualEquiv {n : ℕ} (k : Chain n) :
    leftZeroDivisorSubsemigroup k ≃* leftZeroDivisorSubsemigroup (dualChain k) where
  toFun α := ⟨dualOrderPreservingEquiv n α.1, by
    rw [mem_leftZeroDivisorSubsemigroup_iff, dualOrderPreservingEquiv_mem_leftZeroDivisorSet_iff,
      dualChain_dualChain]; exact α.2⟩
  invFun α := ⟨dualOrderPreservingEquiv n α.1, by
    rw [mem_leftZeroDivisorSubsemigroup_iff, dualOrderPreservingEquiv_mem_leftZeroDivisorSet_iff]
    exact α.2⟩
  left_inv α := by exact Subtype.ext (dualOrderPreservingEquiv_apply_self α.1)
  right_inv α := by exact Subtype.ext (dualOrderPreservingEquiv_apply_self α.1)
  map_mul' α β := by exact Subtype.ext (map_mul (dualOrderPreservingEquiv n) α.1 β.1)

lemma leftZeroDivisorDualEquiv_def {n : ℕ} (k : Chain n) (α : leftZeroDivisorSubsemigroup k) :
    (leftZeroDivisorDualEquiv k α).1 = dualOrderPreservingEquiv n α.1 := rfl

@[simp, grind =] lemma coe_leftZeroDivisorDualEquiv_apply {n : ℕ} (k : Chain n)
    (α : leftZeroDivisorSubsemigroup k) :
    (leftZeroDivisorDualEquiv k α).1 = dualOrderPreservingEquiv n α.1 := rfl

@[simp, grind =] lemma coe_leftZeroDivisorDualEquiv_symm_apply {n : ℕ} (k : Chain n)
    (α : leftZeroDivisorSubsemigroup (dualChain k)) :
    ((leftZeroDivisorDualEquiv k).symm α).1 = dualOrderPreservingEquiv n α.1 := rfl

/-- Duality semigroup isomorphism $\mathsf{R}_1 \simeq^* \mathsf{R}_n$ for $2 \le n$ given by
$\alpha \mapsto \widehat{\alpha}$. -/
def rightZeroDivisorFirstLastEquiv {n : ℕ} (hn : 2 ≤ n) :
    rightZeroDivisorSubsemigroupFirst hn ≃* rightZeroDivisorSubsemigroupLast hn where
  toFun α := ⟨dualOrderPreservingEquiv n α.1, by
    rw [mem_rightZeroDivisorSubsemigroupLast_iff,
      dualOrderPreservingEquiv_mem_rightZeroDivisorSet_iff, dualChain_lastElem]; exact α.2⟩
  invFun α := ⟨dualOrderPreservingEquiv n α.1, by
    rw [mem_rightZeroDivisorSubsemigroupFirst_iff,
      dualOrderPreservingEquiv_mem_rightZeroDivisorSet_iff, dualChain_firstElem]; exact α.2⟩
  left_inv α := by exact Subtype.ext (dualOrderPreservingEquiv_apply_self α.1)
  right_inv α := by exact Subtype.ext (dualOrderPreservingEquiv_apply_self α.1)
  map_mul' α β := by exact Subtype.ext (map_mul (dualOrderPreservingEquiv n) α.1 β.1)

lemma rightZeroDivisorFirstLastEquiv_def {n : ℕ} (hn : 2 ≤ n)
    (α : rightZeroDivisorSubsemigroupFirst hn) :
    (rightZeroDivisorFirstLastEquiv hn α).1 = dualOrderPreservingEquiv n α.1 := rfl

@[simp, grind =] lemma coe_rightZeroDivisorFirstLastEquiv_apply {n : ℕ} (hn : 2 ≤ n)
    (α : rightZeroDivisorSubsemigroupFirst hn) :
    (rightZeroDivisorFirstLastEquiv hn α).1 = dualOrderPreservingEquiv n α.1 := rfl

@[simp, grind =] lemma coe_rightZeroDivisorFirstLastEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (α : rightZeroDivisorSubsemigroupLast hn) :
    ((rightZeroDivisorFirstLastEquiv hn).symm α).1 = dualOrderPreservingEquiv n α.1 := rfl

/-- Duality semigroup isomorphism $\mathsf{Z}_1 \simeq^* \mathsf{Z}_n$ for $2 \le n$ obtained by
restricting $\alpha \mapsto \widehat{\alpha}$. -/
def twoSidedZeroDivisorFirstLastEquiv {n : ℕ} (hn : 2 ≤ n) :
    twoSidedZeroDivisorSubsemigroupFirst hn ≃* twoSidedZeroDivisorSubsemigroupLast hn where
  toFun α := ⟨dualOrderPreservingEquiv n α.1, by
    rw [mem_twoSidedZeroDivisorSubsemigroupLast_iff,
      dualOrderPreservingEquiv_mem_leftZeroDivisorSet_iff,
      dualOrderPreservingEquiv_mem_rightZeroDivisorSet_iff, dualChain_lastElem]; exact α.2⟩
  invFun α := ⟨dualOrderPreservingEquiv n α.1, by
    rw [mem_twoSidedZeroDivisorSubsemigroupFirst_iff,
      dualOrderPreservingEquiv_mem_leftZeroDivisorSet_iff,
      dualOrderPreservingEquiv_mem_rightZeroDivisorSet_iff, dualChain_firstElem]; exact α.2⟩
  left_inv α := by exact Subtype.ext (dualOrderPreservingEquiv_apply_self α.1)
  right_inv α := by exact Subtype.ext (dualOrderPreservingEquiv_apply_self α.1)
  map_mul' α β := by exact Subtype.ext (map_mul (dualOrderPreservingEquiv n) α.1 β.1)

lemma twoSidedZeroDivisorFirstLastEquiv_def {n : ℕ} (hn : 2 ≤ n)
    (α : twoSidedZeroDivisorSubsemigroupFirst hn) :
    (twoSidedZeroDivisorFirstLastEquiv hn α).1 = dualOrderPreservingEquiv n α.1 := rfl

@[simp, grind =] lemma coe_twoSidedZeroDivisorFirstLastEquiv_apply {n : ℕ} (hn : 2 ≤ n)
    (α : twoSidedZeroDivisorSubsemigroupFirst hn) :
    (twoSidedZeroDivisorFirstLastEquiv hn α).1 = dualOrderPreservingEquiv n α.1 := rfl

@[simp, grind =] lemma coe_twoSidedZeroDivisorFirstLastEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (α : twoSidedZeroDivisorSubsemigroupLast hn) :
    ((twoSidedZeroDivisorFirstLastEquiv hn).symm α).1 = dualOrderPreservingEquiv n α.1 := rfl

/-- Step-at-most-$1$ characterization of convex-image transformations in `OrderPreservingChain n`:
$\mathrm{Im}(\alpha)$ is order-connected iff $(y\alpha) \le (x\alpha) + 1$ whenever $y \le x + 1$.
-/
theorem ordConnected_imSet_iff_step_le_one {n : ℕ} {α : OrderPreservingChain n} :
    (imSet α).OrdConnected ↔
      ∀ x y : Chain n, y.1 ≤ x.1 + 1 → (α.1.unop y).1 ≤ (α.1.unop x).1 + 1 := by
  refine ⟨fun hconn x y hxy ↦ ?_, fun hstep ↦ ⟨?_⟩⟩
  · rcases le_or_gt y x with hle | hgt
    · have hmono : (α.1.unop y).1 ≤ (α.1.unop x).1 := α.2 hle; omega
    · by_contra! hjump
      let z : Chain n := ⟨(α.1.unop x).1 + 1, by omega, by have := (α.1.unop y).2.2; omega⟩
      have hxz : α.1.unop x ≤ z := by change (α.1.unop x).1 ≤ (α.1.unop x).1 + 1; omega
      have hzy : z ≤ α.1.unop y := by change (α.1.unop x).1 + 1 ≤ (α.1.unop y).1; omega
      obtain ⟨w, hw⟩ := hconn.out (apply_mem_imSet α x) (apply_mem_imSet α y) ⟨hxz, hzy⟩
      rcases le_or_gt w x with hwx | hxw
      · have hle : z ≤ α.1.unop x := hw ▸ α.2 hwx
        change (α.1.unop x).1 + 1 ≤ (α.1.unop x).1 at hle; omega
      · have hyw : y ≤ w := by change y.1 ≤ w.1; change x.1 < w.1 at hxw; omega
        have hle : α.1.unop y ≤ z := hw ▸ α.2 hyw
        change (α.1.unop y).1 ≤ (α.1.unop x).1 + 1 at hle; omega
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ z ⟨huz, hzv⟩
    rcases le_or_gt v u with hvu | huv
    · exact (le_antisymm (hzv.trans (α.2 hvu)) huz) ▸ apply_mem_imSet α u
    · have haux : ∀ (k : ℕ) (p : Chain n), v.1 = p.1 + k → α.1.unop p ≤ z → z ∈ imSet α := by
        intro k; induction k with
        | zero =>
          intro p hp hpz
          have hpv : p = v := Subtype.ext (by omega)
          exact (le_antisymm hzv (hpv ▸ hpz)) ▸ apply_mem_imSet α v
        | succ k ih =>
          intro p hp hpz
          rcases eq_or_lt_of_le hpz with rfl | hlt
          · exact apply_mem_imSet α p
          · let p' : Chain n := ⟨p.1 + 1, by omega, by have := v.2.2; omega⟩
            have hstep' : (α.1.unop p').1 ≤ (α.1.unop p).1 + 1 := hstep p p' (le_refl _)
            have hp'z : α.1.unop p' ≤ z := by
              change (α.1.unop p').1 ≤ z.1; change (α.1.unop p).1 < z.1 at hlt; omega
            exact ih p' (by dsimp [p']; omega) hp'z
      exact haux (v.1 - u.1) u (by change u.1 < v.1 at huv; omega) huz

/-- The submonoid $\mathcal{IO}_n \le \mathcal{O}_n$ of interval-image transformations. -/
def intervalOrderPreservingSubmonoid (n : ℕ) : Submonoid (OrderPreservingChain n) where
  carrier := {α | (imSet α).OrdConnected}
  one_mem' := by
    change (imSet (1 : OrderPreservingChain n)).OrdConnected
    rw [imSet_one]; exact Set.ordConnected_univ
  mul_mem' {α β} hα hβ := by
    rw [Set.mem_ofPred_eq, ordConnected_imSet_iff_step_le_one] at hα hβ ⊢
    exact fun x y hxy ↦ hβ (α.1.unop x) (α.1.unop y) (hα x y hxy)

lemma intervalOrderPreservingSubmonoid_def (n : ℕ) :
    (intervalOrderPreservingSubmonoid n : Set (OrderPreservingChain n)) =
      {α | (imSet α).OrdConnected} := rfl

@[simp, grind =] lemma mem_intervalOrderPreservingSubmonoid_iff {n : ℕ}
    {α : OrderPreservingChain n} :
    α ∈ intervalOrderPreservingSubmonoid n ↔ (imSet α).OrdConnected := Iff.rfl

/-- The subsemigroup $\mathcal{IO}_n$ of interval-image transformations on $X_n$. -/
def intervalOrderPreservingSubsemigroup (n : ℕ) : Subsemigroup (OrderPreservingChain n) :=
  (intervalOrderPreservingSubmonoid n).toSubsemigroup

lemma intervalOrderPreservingSubsemigroup_def (n : ℕ) :
    intervalOrderPreservingSubsemigroup n =
      (intervalOrderPreservingSubmonoid n).toSubsemigroup := rfl

@[simp, grind =] lemma coe_intervalOrderPreservingSubsemigroup (n : ℕ) :
    (intervalOrderPreservingSubsemigroup n : Set (OrderPreservingChain n)) =
      {α | (imSet α).OrdConnected} := rfl

@[simp, grind =] lemma mem_intervalOrderPreservingSubsemigroup_iff {n : ℕ}
    {α : OrderPreservingChain n} :
    α ∈ intervalOrderPreservingSubsemigroup n ↔ (imSet α).OrdConnected := Iff.rfl

/-- The singular subsemigroup $\mathcal{IO}_n \setminus \{1\}$ of non-identity interval-image
transformations on $X_n$. -/
def singularIntervalOrderPreserving (n : ℕ) : Subsemigroup (OrderPreservingChain n) where
  carrier := {α ∈ intervalOrderPreservingSubsemigroup n | α ≠ 1}
  mul_mem' {_ _} hα hβ := by
    exact ⟨(intervalOrderPreservingSubsemigroup n).mul_mem hα.1 hβ.1,
      fun hmul ↦ hα.2 (mul_eq_one_iff.mp hmul).1⟩

lemma singularIntervalOrderPreserving_def (n : ℕ) :
    (singularIntervalOrderPreserving n : Set (OrderPreservingChain n)) =
      {α ∈ intervalOrderPreservingSubsemigroup n | α ≠ 1} := rfl

@[simp, grind =] lemma mem_singularIntervalOrderPreserving_iff {n : ℕ}
    {α : OrderPreservingChain n} :
    α ∈ singularIntervalOrderPreserving n ↔ (imSet α).OrdConnected ∧ α ≠ 1 := Iff.rfl

/-- The restricted-range subsemigroup
$\mathcal{O}_n(Y) = \{\alpha \in \mathcal{O}_n : \mathrm{Im}(\alpha) \subseteq Y\}$. -/
def restrictedRangeSubsemigroup {n : ℕ} (Y : Set (Chain n)) :
    Subsemigroup (OrderPreservingChain n) where
  carrier := {α | imSet α ⊆ Y}
  mul_mem' {α β} _ hβ := by exact (imSet_mul_subset_right α β).trans hβ

lemma restrictedRangeSubsemigroup_def {n : ℕ} (Y : Set (Chain n)) :
    (restrictedRangeSubsemigroup Y : Set (OrderPreservingChain n)) = {α | imSet α ⊆ Y} := rfl

@[simp, grind =] lemma coe_restrictedRangeSubsemigroup {n : ℕ} (Y : Set (Chain n)) :
    (restrictedRangeSubsemigroup Y : Set (OrderPreservingChain n)) = {α | imSet α ⊆ Y} := rfl

@[simp, grind =] lemma mem_restrictedRangeSubsemigroup_iff {n : ℕ} {Y : Set (Chain n)}
    {α : OrderPreservingChain n} : α ∈ restrictedRangeSubsemigroup Y ↔ imSet α ⊆ Y := Iff.rfl

/-- The subset $Y^\sharp$ of captive elements of $Y \subseteq X_n$: elements $y \in Y$ such that
either $y \in \{1, n\}$ or $1 < y < n$ with $y - 1, y + 1 \in Y$. -/
def captiveSet {n : ℕ} (Y : Set (Chain n)) : Set (Chain n) :=
  {y ∈ Y | y.1 = 1 ∨ y.1 = n ∨
    (1 < y.1 ∧ y.1 < n ∧ ∃ ym ∈ Y, ∃ yp ∈ Y, ym.1 + 1 = y.1 ∧ yp.1 = y.1 + 1)}

lemma captiveSet_def {n : ℕ} (Y : Set (Chain n)) :
    captiveSet Y =
      {y ∈ Y | y.1 = 1 ∨ y.1 = n ∨
        (1 < y.1 ∧ y.1 < n ∧ ∃ ym ∈ Y, ∃ yp ∈ Y, ym.1 + 1 = y.1 ∧ yp.1 = y.1 + 1)} := rfl

@[simp, grind =] lemma mem_captiveSet_iff {n : ℕ} {Y : Set (Chain n)} {y : Chain n} :
    y ∈ captiveSet Y ↔
      y ∈ Y ∧ (y.1 = 1 ∨ y.1 = n ∨
        (1 < y.1 ∧ y.1 < n ∧ ∃ ym ∈ Y, ∃ yp ∈ Y, ym.1 + 1 = y.1 ∧ yp.1 = y.1 + 1)) := Iff.rfl

/-! ### 5. Stars-and-Bars Enumeration Engine -/

/-- Canonical bijection between monotone maps `Fin m →o Y` into a linear order `Y` and multisets
`Sym Y m` of cardinality `m`, sending `f` to `List.ofFn f` and sorting in the inverse direction. -/
def finOrderHomEquivSym (m : ℕ) (Y : Type*) [LinearOrder Y] : (Fin m →o Y) ≃ Sym Y m where
  toFun f := ⟨↑(List.ofFn f), by simp only [Multiset.coe_card, List.length_ofFn]⟩
  invFun s :=
    { toFun := fun i ↦
        (s.1.sort (· ≤ ·))[i.1]'(by rw [Multiset.length_sort (· ≤ ·), s.2]; exact i.2)
      monotone' := by
        intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort s.1 (· ≤ ·)) i.1 j.1 _ _ hlt }
  left_inv f := by
    ext i
    change ((↑(List.ofFn f) : Multiset Y).sort (· ≤ ·))[i.1]'_ = f i
    have hperm : ((↑(List.ofFn f) : Multiset Y).sort (· ≤ ·)).Perm (List.ofFn f) :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq (↑(List.ofFn f) : Multiset Y) (· ≤ ·))
    have hpw_ofFn : (List.ofFn f).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦ f.monotone hij.le
    have hlist_eq : (↑(List.ofFn f) : Multiset Y).sort (· ≤ ·) = List.ofFn f :=
      hperm.eq_of_pairwise' (Multiset.pairwise_sort _ (· ≤ ·)) hpw_ofFn
    simp only [hlist_eq, List.getElem_ofFn]
  right_inv s := by
    apply Subtype.ext
    change (↑(List.ofFn fun i : Fin m ↦ (s.1.sort (· ≤ ·))[i.1]'_) : Multiset Y) = s.1
    have hlen : (s.1.sort (· ≤ ·)).length = m := (Multiset.length_sort (· ≤ ·)).trans s.2
    have hlist_eq :
        (List.ofFn fun i : Fin m ↦
          (s.1.sort (· ≤ ·))[i.1]'(by rw [Multiset.length_sort (· ≤ ·), s.2]; exact i.2)) =
          s.1.sort (· ≤ ·) :=
      List.ext_getElem (by rw [List.length_ofFn, hlen]) fun k hk1 hk2 ↦ by
        simp only [List.getElem_ofFn]
    rw [hlist_eq]; exact Multiset.sort_eq s.1 (· ≤ ·)

lemma finOrderHomEquivSym_def (m : ℕ) (Y : Type*) [LinearOrder Y] (f : Fin m →o Y) :
    finOrderHomEquivSym m Y f =
      ⟨↑(List.ofFn f), by simp only [Multiset.coe_card, List.length_ofFn]⟩ := rfl

@[simp, grind =] lemma coe_finOrderHomEquivSym_apply {m : ℕ} {Y : Type*} [LinearOrder Y]
    (f : Fin m →o Y) : (finOrderHomEquivSym m Y f : Multiset Y) = ↑(List.ofFn f) := rfl

@[simp, grind =] lemma finOrderHomEquivSym_symm_apply {m : ℕ} {Y : Type*} [LinearOrder Y]
    (s : Sym Y m) (i : Fin m) :
    (finOrderHomEquivSym m Y).symm s i =
      (s.1.sort (· ≤ ·))[i.1]'(by rw [Multiset.length_sort (· ≤ ·), s.2]; exact i.2) := rfl

/-- Bijection `(X →o Y) ≃ Sym Y (Fintype.card X)` for any finite linear order `X` and linear order
`Y`, obtained via `Fintype.orderIsoFinOfCardEq`. -/
def orderHomEquivSym (X Y : Type*) [LinearOrder X] [Fintype X] [LinearOrder Y] :
    (X →o Y) ≃ Sym Y (Fintype.card X) :=
  let eX : Fin (Fintype.card X) ≃o X := Fintype.orderIsoFinOfCardEq X rfl
  { toFun := fun f ↦ finOrderHomEquivSym (Fintype.card X) Y (f.comp ⟨eX, eX.monotone⟩)
    invFun := fun s ↦
      ((finOrderHomEquivSym (Fintype.card X) Y).symm s).comp ⟨eX.symm, eX.symm.monotone⟩
    left_inv := by
      intro f; ext x
      simp only [Equiv.symm_apply_apply, OrderHom.comp_coe, Function.comp_apply,
        OrderHom.coe_mk, OrderIso.apply_symm_apply]
    right_inv := by
      intro s; apply (finOrderHomEquivSym (Fintype.card X) Y).symm.injective; ext i
      simp only [Equiv.symm_apply_apply, OrderHom.comp_coe, Function.comp_apply,
        OrderHom.coe_mk, OrderIso.symm_apply_apply] }

lemma orderHomEquivSym_def (X Y : Type*) [LinearOrder X] [Fintype X] [LinearOrder Y] (f : X →o Y) :
    orderHomEquivSym X Y f =
      finOrderHomEquivSym (Fintype.card X) Y
        (f.comp ⟨Fintype.orderIsoFinOfCardEq X rfl,
          (Fintype.orderIsoFinOfCardEq X rfl).monotone⟩) := rfl

@[simp, grind =] lemma orderHomEquivSym_apply {X Y : Type*} [LinearOrder X] [Fintype X]
    [LinearOrder Y] (f : X →o Y) :
    orderHomEquivSym X Y f =
      finOrderHomEquivSym (Fintype.card X) Y
        (f.comp ⟨Fintype.orderIsoFinOfCardEq X rfl,
          (Fintype.orderIsoFinOfCardEq X rfl).monotone⟩) := rfl

/-- Computable `Fintype` instance on `X →o Y` between finite linear orders via
`orderHomEquivSym`. -/
scoped instance instFintypeOrderHom {X Y : Type*} [LinearOrder X] [Fintype X] [LinearOrder Y]
    [Fintype Y] : Fintype (X →o Y) :=
  Fintype.ofEquiv (Sym Y (Fintype.card X)) (orderHomEquivSym X Y).symm

/-- Stars-and-bars cardinality of `Fin m →o Y`:
$\lvert \mathrm{Hom}_{\le}(\mathrm{Fin}\, m, Y) \rvert = \binom{\lvert Y \rvert + m - 1}{m}$. -/
theorem card_orderHom_fin_eq_choose (m : ℕ) (Y : Type*) [LinearOrder Y] [Fintype Y] :
    Fintype.card (Fin m →o Y) = (Fintype.card Y + m - 1).choose m :=
  (Fintype.card_congr (finOrderHomEquivSym m Y)).trans (Sym.card_sym_eq_choose m)

/-- Stars-and-bars cardinality of `X →o Y` between finite linear orders:
$\lvert X \to_o Y \rvert = \binom{\lvert Y \rvert + \lvert X \rvert - 1}{\lvert X \rvert}$. -/
theorem card_orderHom_eq_choose (X Y : Type*) [LinearOrder X] [Fintype X] [LinearOrder Y]
    [Fintype Y] :
    Fintype.card (X →o Y) = (Fintype.card Y + Fintype.card X - 1).choose (Fintype.card X) :=
  (Fintype.card_congr (orderHomEquivSym X Y)).trans (Sym.card_sym_eq_choose (Fintype.card X))

/-- Symmetric stars-and-bars cardinality of `X →o Y` when `1 ≤ Fintype.card Y`:
$\lvert X \to_o Y \rvert = \binom{\lvert X \rvert + \lvert Y \rvert - 1}{\lvert Y \rvert - 1}$. -/
theorem card_orderHom_eq_choose_pred (X Y : Type*) [LinearOrder X] [Fintype X] [LinearOrder Y]
    [Fintype Y] (hY : 1 ≤ Fintype.card Y) :
    Fintype.card (X →o Y) = (Fintype.card X + Fintype.card Y - 1).choose (Fintype.card Y - 1) := by
  rw [card_orderHom_eq_choose]
  have hsum1 : Fintype.card Y + Fintype.card X - 1 = (Fintype.card Y - 1) + Fintype.card X := by
    omega
  have hsum2 : Fintype.card X + Fintype.card Y - 1 = (Fintype.card Y - 1) + Fintype.card X := by
    omega
  rw [hsum1, hsum2, Nat.choose_symm_add]

/-- Howie's formula for the cardinality of $\mathcal{O}_n$:
$\lvert \mathcal{O}_n \rvert = \binom{2n - 1}{n - 1}$ for $1 \le n$. -/
theorem card_orderPreservingChain {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (OrderPreservingChain n) = (2 * n - 1).choose (n - 1) := by
  rw [Fintype.card_congr (Semigroup.orderPreservingEquivOrderHom (Chain n)),
    card_orderHom_eq_choose_pred (Chain n) (Chain n) (by rw [card_chain]; exact hn),
    card_chain, two_mul]

/-- `Set.ncard` form of Howie's formula:
$\lvert \mathcal{O}_n \rvert = \binom{2n - 1}{n - 1}$ for $1 \le n$. -/
theorem ncard_univ_orderPreservingChain {n : ℕ} (hn : 1 ≤ n) :
    (Set.univ : Set (OrderPreservingChain n)).ncard = (2 * n - 1).choose (n - 1) := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_orderPreservingChain hn]

/-- Equivalence identifying `restrictedRangeSubsemigroup Y` ($\mathcal{O}_n(Y)$) with monotone maps
`Chain n →o Y`. -/
def restrictedRangeEquivOrderHom {n : ℕ} (Y : Set (Chain n)) :
    restrictedRangeSubsemigroup Y ≃ (Chain n →o Y) where
  toFun α :=
    { toFun := fun x ↦ ⟨α.1.1.unop x, α.2 (apply_mem_imSet α.1 x)⟩
      monotone' := by intro _ _ hxy; exact α.1.2 hxy }
  invFun f :=
    ⟨mkOrderPreserving (fun x ↦ (f x).1) fun _ _ hxy ↦ f.monotone hxy,
      by rintro _ ⟨x, rfl⟩; exact (f x).2⟩
  left_inv α := by exact Subtype.ext (orderPreservingChain_ext fun _ ↦ rfl)
  right_inv f := by exact OrderHom.ext _ _ (funext fun _ ↦ Subtype.ext rfl)

lemma restrictedRangeEquivOrderHom_def {n : ℕ} (Y : Set (Chain n))
    (α : restrictedRangeSubsemigroup Y) (x : Chain n) :
    (restrictedRangeEquivOrderHom Y α x).1 = α.1.1.unop x := rfl

@[simp, grind =] lemma coe_restrictedRangeEquivOrderHom_apply {n : ℕ} (Y : Set (Chain n))
    (α : restrictedRangeSubsemigroup Y) (x : Chain n) :
    (restrictedRangeEquivOrderHom Y α x).1 = α.1.1.unop x := rfl

@[simp, grind =] lemma restrictedRangeEquivOrderHom_symm_apply {n : ℕ} (Y : Set (Chain n))
    (f : Chain n →o Y) (x : Chain n) :
    ((restrictedRangeEquivOrderHom Y).symm f).1.1.unop x = (f x).1 := rfl

/-- Stars-and-bars enumeration of transformations with image contained in $Y \subseteq X_n$:
$\lvert \{\alpha \in \mathcal{O}_n : \mathrm{Im}(\alpha) \subseteq Y\} \rvert =
\binom{\lvert Y \rvert + n - 1}{n}$. -/
theorem ncard_setOf_imSet_subset {n : ℕ} (Y : Set (Chain n)) :
    {α : OrderPreservingChain n | imSet α ⊆ Y}.ncard = (Y.ncard + n - 1).choose n := by
  classical
  rw [← Nat.card_coe_set_eq]
  have hcard : Nat.card {α : OrderPreservingChain n | imSet α ⊆ Y} = Nat.card (Chain n →o Y) :=
    Nat.card_congr (restrictedRangeEquivOrderHom Y)
  rw [hcard, Nat.card_eq_fintype_card, card_orderHom_eq_choose, card_chain,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Symmetric stars-and-bars enumeration of transformations with image in a nonempty subset
$Y \subseteq X_n$:
$\lvert \{\alpha \in \mathcal{O}_n : \mathrm{Im}(\alpha) \subseteq Y\} \rvert =
\binom{n + \lvert Y \rvert - 1}{\lvert Y \rvert - 1}$. -/
theorem ncard_setOf_imSet_subset_eq_choose_pred {n : ℕ} {Y : Set (Chain n)} (hY : Y.Nonempty) :
    {α : OrderPreservingChain n | imSet α ⊆ Y}.ncard = (n + Y.ncard - 1).choose (Y.ncard - 1) := by
  rw [ncard_setOf_imSet_subset Y]
  have hpos : 1 ≤ Y.ncard := (Set.ncard_pos (Set.toFinite Y)).mpr hY
  have h1 : Y.ncard + n - 1 = (Y.ncard - 1) + n := by omega
  have h2 : n + Y.ncard - 1 = (Y.ncard - 1) + n := by omega
  rw [h1, h2, Nat.choose_symm_add]

end Papers.arxiv_2507_04900
