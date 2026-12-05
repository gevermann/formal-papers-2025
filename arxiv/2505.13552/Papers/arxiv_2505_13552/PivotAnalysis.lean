module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Xu Wei, "New Sorting Algorithm Wave
   Sort (W-Sort)", arXiv:2505.13552, https://arxiv.org/abs/2505.13552. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pivot Position Probability Analysis (Section 2, Equations 1–2)

This module formalizes the combinatorial probability analysis of the Wave Sort pivot selection
strategy from Section 2 (`main.tex:306-316`) of Jia Xu Wei's
*New Sorting Algorithm Wave Sort (W-Sort)* (`arXiv:2505.13552`).

## Main definitions

* `Papers.arxiv_2505_13552.oddMedianProb`: Equation (1) (`main.tex:310`), giving the probability
  `C(i - 1, m) * C(n - i, m) / C(n, 2m + 1)` that the median of a sorted sample of odd length
  `2m + 1` has global 1-based rank `i`.
* `Papers.arxiv_2505_13552.evenMedianProb`: Equation (2) (`main.tex:314`), giving the probability
  `C(i - 1, m - 1) * C(n - i, m) / C(n, 2m)` that the lower median (matching `downwave`'s pivot
  index `sortedStart + (end - sortedStart) / 2`) of a sorted sample of even length `2m` has
  global 1-based rank `i`.
* `Papers.arxiv_2505_13552.IsOrderStat`: Predicate characterizing when `x : Fin n` is the
  `a`-th smallest element (0-based) of a subset `S : Finset (Fin n)`.

## Main results

* `Papers.arxiv_2505_13552.card_subsets_with_orderStat`: Exact count of `(a + b + 1)`-subsets
  of `Fin n` whose `a`-th order statistic is `i`: `C(i, a) * C(n - 1 - i, b)`.
* `Papers.arxiv_2505_13552.perm_odd_median_prob` and
  `Papers.arxiv_2505_13552.perm_even_median_prob`: Over uniformly random permutations
  `σ : Equiv.Perm (Fin n)` of `n` distinct elements, the fraction of permutations whose sorted
  suffix of size `2m + 1` (resp. `2m`) has median at 1-based rank `i` equals `oddMedianProb`
  (Equation 1) (resp. `evenMedianProb`, Equation 2).
* `Papers.arxiv_2505_13552.sum_oddMedianProb_eq_one` and
  `Papers.arxiv_2505_13552.sum_evenMedianProb_eq_one`: Both probability distributions sum to `1`.
* `Papers.arxiv_2505_13552.oddMedianProb_mid_gt_inv` and
  `Papers.arxiv_2505_13552.evenMedianProb_mid_gt_inv`: The probability of evenly dividing the
  sequence at the midpoint is strictly greater than `1 / n` (the uniform Quicksort pivot
  probability, `main.tex:316`).
-/

public section

namespace Papers.arxiv_2505_13552

open scoped BigOperators

/-! ### Equations (1) and (2) (`main.tex:308-315`) -/

/-- Equation (1) (`main.tex:310`): probability that the median of a sorted portion of odd length
`2m + 1` in a sequence of length `n` sits at 1-based rank `i`. -/
noncomputable def oddMedianProb (n m i : ℕ) : ℝ :=
  ((Nat.choose (i - 1) m * Nat.choose (n - i) m : ℕ) : ℝ) / (Nat.choose n (2 * m + 1) : ℝ)

/-- Equation (2) (`main.tex:314`): probability that the lower median of a sorted portion of even
length `2m` in a sequence of length `n` sits at 1-based rank `i`. -/
noncomputable def evenMedianProb (n m i : ℕ) : ℝ :=
  ((Nat.choose (i - 1) (m - 1) * Nat.choose (n - i) m : ℕ) : ℝ) / (Nat.choose n (2 * m) : ℝ)

/-! ### Order statistics on subsets of `Fin n` -/

/-- `IsOrderStat S a x` holds iff `x ∈ S` and exactly `a` elements of `S` are strictly less
than `x`. For a sorted slice of length `ls`, `downwave`'s pivot `sortedStart + (ls - 1) / 2`
is the unique `x ∈ S` satisfying `IsOrderStat S ((ls - 1) / 2) x`. -/
@[expose] def IsOrderStat {n : ℕ} (S : Finset (Fin n)) (a : ℕ) (x : Fin n) : Prop :=
  x ∈ S ∧ (S.filter (· < x)).card = a

instance instDecidableIsOrderStat {n : ℕ} (S : Finset (Fin n)) (a : ℕ) (x : Fin n) :
    Decidable (IsOrderStat S a x) :=
  inferInstanceAs (Decidable (x ∈ S ∧ (S.filter (· < x)).card = a))

/-- Uniqueness of the `a`-th order statistic of a finite subset of `Fin n`. -/
theorem isOrderStat_unique {n : ℕ} {S : Finset (Fin n)} {a : ℕ} {x y : Fin n}
    (hx : IsOrderStat S a x) (hy : IsOrderStat S a y) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exfalso
    have hsub : S.filter (· < x) ⊂ S.filter (· < y) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, by simp [hx.1, hlt], by simp⟩
      · intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hlt⟩
    have hlt_card := Finset.card_lt_card hsub
    rw [hx.2, hy.2] at hlt_card
    omega
  · rfl
  · exfalso
    have hsub : S.filter (· < y) ⊂ S.filter (· < x) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨y, by simp [hy.1, hgt], by simp⟩
      · intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hgt⟩
    have hlt_card := Finset.card_lt_card hsub
    rw [hx.2, hy.2] at hlt_card
    omega

/-- Existence of the `a`-th order statistic in any subset `S : Finset (Fin n)` with `a < S.card`. -/
theorem exists_isOrderStat {n : ℕ} (S : Finset (Fin n)) {a : ℕ} (ha : a < S.card) :
    ∃ x : Fin n, IsOrderStat S a x := by
  let x : Fin n := S.orderEmbOfFin rfl ⟨a, ha⟩
  refine ⟨x, S.orderEmbOfFin_mem rfl ⟨a, ha⟩, ?_⟩
  have heq : S.filter (· < x) =
      (Finset.univ.filter (fun k : Fin S.card => k.val < a)).image (S.orderEmbOfFin rfl) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzS, hzx⟩
      obtain ⟨k, rfl⟩ := (S.range_orderEmbOfFin rfl).symm.subset (by simpa using hzS)
      refine ⟨k, ?_, rfl⟩
      exact (S.orderEmbOfFin rfl).lt_iff_lt.mp hzx
    · rintro ⟨k, hka, rfl⟩
      refine ⟨S.orderEmbOfFin_mem rfl k, ?_⟩
      exact (S.orderEmbOfFin rfl).lt_iff_lt.mpr hka
  rw [heq, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective]
  have hcard : (Finset.univ.filter (fun k : Fin S.card => k.val < a)).card = a := by
    let emb : Fin a ↪ Fin S.card :=
      ⟨fun k => ⟨k.val, lt_trans k.isLt ha⟩,
        fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hImg : Finset.univ.filter (fun k : Fin S.card => k.val < a) = Finset.univ.image emb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      constructor
      · intro hk
        exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [hImg, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
  exact hcard

/-- Exact count of `(a + b + 1)`-element subsets of `Fin n` whose `a`-th order statistic is `x`:
`Nat.choose x.val a * Nat.choose (n - 1 - x.val) b`. -/
theorem card_subsets_with_orderStat (n a b : ℕ) (x : Fin n) :
    ((Finset.univ : Finset (Fin n)).powersetCard (a + b + 1) |>.filter
      (fun S => IsOrderStat S a x)).card =
      Nat.choose x.val a * Nat.choose (n - 1 - x.val) b := by
  let below : Finset (Fin n) := Finset.univ.filter (· < x)
  let above : Finset (Fin n) := Finset.univ.filter (x < ·)
  have hbelow_card : below.card = x.val := by
    let emb : Fin x.val ↪ Fin n :=
      ⟨fun k => ⟨k.val, lt_trans k.isLt x.isLt⟩,
        fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heq : below = Finset.univ.image emb := by
      ext y
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      constructor
      · intro hy
        exact ⟨⟨y.val, hy⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩
        exact k.isLt
    rw [heq, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
  have habove_card : above.card = n - 1 - x.val := by
    let emb : Fin (n - 1 - x.val) ↪ Fin n :=
      ⟨fun k => ⟨x.val + 1 + k.val, by omega⟩, fun _ _ h => Fin.ext (by
        have h' := congrArg Fin.val h
        dsimp at h'
        omega)⟩
    have heq : above = Finset.univ.image emb := by
      ext y
      simp only [above, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      constructor
      · intro hy
        have hlt : x.val < y.val := hy
        refine ⟨⟨y.val - x.val - 1, by omega⟩, Fin.ext ?_⟩
        change x.val + 1 + (y.val - x.val - 1) = y.val
        omega
      · rintro ⟨k, rfl⟩
        change x.val < x.val + 1 + k.val
        omega
    rw [heq, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
  let combine : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) :=
    fun p => insert x (p.1 ∪ p.2)
  have hbij : ((Finset.univ : Finset (Fin n)).powersetCard (a + b + 1) |>.filter
      (fun S => IsOrderStat S a x)).card =
      (below.powersetCard a ×ˢ above.powersetCard b).card := by
    symm
    refine Finset.card_bij (fun p _ => combine p) ?_ ?_ ?_
    · intro ⟨A, B⟩ hp
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩⟩
      have hxA : x ∉ A := fun h => lt_irrefl x ((Finset.mem_filter.mp (hAsub h)).2)
      have hxB : x ∉ B := fun h => lt_irrefl x ((Finset.mem_filter.mp (hBsub h)).2)
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro y hyA hyB
        have h1 : y < x := (Finset.mem_filter.mp (hAsub hyA)).2
        have h2 : x < y := (Finset.mem_filter.mp (hBsub hyB)).2
        exact lt_asymm h1 h2
      have hxAB : x ∉ A ∪ B := by simp [hxA, hxB]
      simp only [Finset.mem_filter, Finset.mem_powersetCard, combine]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self x _, ?_⟩
      · rw [Finset.card_insert_of_notMem hxAB, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
      · have hfilt : (insert x (A ∪ B)).filter (· < x) = A := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | hyA | hyB, hyx⟩
            · exact absurd hyx (lt_irrefl _)
            · exact hyA
            · exact absurd hyx (lt_asymm (Finset.mem_filter.mp (hBsub hyB)).2)
          · intro hyA
            exact ⟨Or.inr (Or.inl hyA), (Finset.mem_filter.mp (hAsub hyA)).2⟩
        rw [hfilt, hAcard]
    · intro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hp₁ hp₂
      have hfiltL : ∀ A B, A ⊆ below → B ⊆ above → (insert x (A ∪ B)).filter (· < x) = A := by
        intro A B hAs hBs
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hyA | hyB, hyx⟩
          · exact absurd hyx (lt_irrefl _)
          · exact hyA
          · exact absurd hyx (lt_asymm (Finset.mem_filter.mp (hBs hyB)).2)
        · intro hyA
          exact ⟨Or.inr (Or.inl hyA), (Finset.mem_filter.mp (hAs hyA)).2⟩
      have hfiltR : ∀ A B, A ⊆ below → B ⊆ above → (insert x (A ∪ B)).filter (x < ·) = B := by
        intro A B hAs hBs
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hyA | hyB, hxy⟩
          · exact absurd hxy (lt_irrefl _)
          · exact absurd hxy (lt_asymm (Finset.mem_filter.mp (hAs hyA)).2)
          · exact hyB
        · intro hyB
          exact ⟨Or.inr (Or.inr hyB), (Finset.mem_filter.mp (hBs hyB)).2⟩
      have hAeq : A₁ = A₂ := by
        rw [← hfiltL A₁ B₁ hp₁.1.1 hp₁.2.1, ← hfiltL A₂ B₂ hp₂.1.1 hp₂.2.1]
        exact congrArg (Finset.filter (· < x)) heq
      have hBeq : B₁ = B₂ := by
        rw [← hfiltR A₁ B₁ hp₁.1.1 hp₁.2.1, ← hfiltR A₂ B₂ hp₂.1.1 hp₂.2.1]
        exact congrArg (Finset.filter (x < ·)) heq
      exact Prod.ext hAeq hBeq
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rcases hS with ⟨⟨_, hScard⟩, hxS, hAcard⟩
      refine ⟨(S.filter (· < x), S.filter (x < ·)), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_powersetCard]
        refine ⟨⟨fun y hy => ?_, hAcard⟩, ⟨fun y hy => ?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        · have hpart : S = insert x (S.filter (· < x) ∪ S.filter (x < ·)) := by
            ext y
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hyS
              rcases lt_trichotomy y x with hlt | rfl | hgt
              · exact Or.inr (Or.inl ⟨hyS, hlt⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨hyS, hgt⟩)
            · rintro (rfl | ⟨hyS, _⟩ | ⟨hyS, _⟩) <;> assumption
          have hxnot : x ∉ S.filter (· < x) ∪ S.filter (x < ·) := by simp
          have hdisj : Disjoint (S.filter (· < x)) (S.filter (x < ·)) := by
            rw [Finset.disjoint_left]
            intro y hy₁ hy₂
            exact lt_asymm (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
          have hcard := congrArg Finset.card hpart
          rw [Finset.card_insert_of_notMem hxnot, Finset.card_union_of_disjoint hdisj,
            hScard, hAcard] at hcard
          omega
      · ext y
        simp only [combine, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hyS, _⟩ | ⟨hyS, _⟩) <;> assumption
        · intro hyS
          rcases lt_trichotomy y x with hlt | rfl | hgt
          · exact Or.inr (Or.inl ⟨hyS, hlt⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hyS, hgt⟩)
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    hbelow_card, habove_card]

/-- Combinatorial Chu–Vandermonde / order-statistic summation identity:
`∑ i ∈ Icc 1 n, C(i - 1, a) * C(n - i, b) = C(n, a + b + 1)`. -/
theorem sum_choose_mul_choose (n a b : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, Nat.choose (i - 1) a * Nat.choose (n - i) b =
      Nat.choose n (a + b + 1) := by
  have hfin : ∑ x : Fin n, Nat.choose x.val a * Nat.choose (n - 1 - x.val) b =
      Nat.choose n (a + b + 1) := by
    have hcard_all : ((Finset.univ : Finset (Fin n)).powersetCard (a + b + 1)).card =
        Nat.choose n (a + b + 1) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_all]
    have hbi : ((Finset.univ : Finset (Fin n)).powersetCard (a + b + 1)) =
        Finset.univ.biUnion (fun x : Fin n =>
          ((Finset.univ : Finset (Fin n)).powersetCard (a + b + 1)).filter
            (fun S => IsOrderStat S a x)) := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hcard⟩
        obtain ⟨x, hx⟩ := exists_isOrderStat S (a := a) (by rw [hcard]; omega)
        exact ⟨x, ⟨hsub, hcard⟩, hx⟩
      · rintro ⟨_, hS, _⟩
        exact hS
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
        (fun x : Fin n =>
          ((Finset.univ : Finset (Fin n)).powersetCard (a + b + 1)).filter
            (fun S => IsOrderStat S a x)) := by
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S hSx hSy
      simp only [Finset.mem_filter] at hSx hSy
      exact hxy (isOrderStat_unique hSx.2 hSy.2)
    conv_rhs => rw [hbi]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (card_subsets_with_orderStat n a b x).symm
  rw [← hfin]
  refine Finset.sum_bij (fun i hi => (⟨i - 1, by
    simp only [Finset.mem_Icc] at hi; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_Icc] at hi₁ hi₂
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  · intro x _
    exact ⟨x.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    dsimp only
    congr 2; omega

/-- Normalization of Equation (1) (`main.tex:310`): `∑_{i=1}^n p(i) = 1`. -/
theorem sum_oddMedianProb_eq_one {n m : ℕ} (h : 2 * m + 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, oddMedianProb n m i = 1 := by
  unfold oddMedianProb
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, ← Nat.cast_sum, sum_choose_mul_choose n m m,
    show m + m + 1 = 2 * m + 1 by omega]
  have hpos : (0 : ℝ) < (Nat.choose n (2 * m + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos h)
  exact div_self (ne_of_gt hpos)

/-- Normalization of Equation (2) (`main.tex:314`): `∑_{i=1}^n p(i) = 1`. -/
theorem sum_evenMedianProb_eq_one {n m : ℕ} (hm : 1 ≤ m) (h : 2 * m ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, evenMedianProb n m i = 1 := by
  unfold evenMedianProb
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, ← Nat.cast_sum, sum_choose_mul_choose n (m - 1) m,
    show m - 1 + m + 1 = 2 * m by omega]
  have hpos : (0 : ℝ) < (Nat.choose n (2 * m) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos h)
  exact div_self (ne_of_gt hpos)

/-! ### Exact derivation of Equations (1) and (2) over uniform random permutations -/

/-- The `ls`-element suffix image of a permutation `σ : Equiv.Perm (Fin n)`, modelling the
sorted portion of length `ls` at the right end of an array of `n` distinct elements. -/
def suffixSet {n : ℕ} (ls : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter (fun j : Fin n => n - ls ≤ j.val)).image σ

/-- Every permutation `σ : Equiv.Perm (Fin n)` has `|suffixSet ls σ| = ls` when `ls ≤ n`. -/
theorem card_suffixSet {n ls : ℕ} (hls : ls ≤ n) (σ : Equiv.Perm (Fin n)) :
    (suffixSet ls σ).card = ls := by
  unfold suffixSet
  rw [Finset.card_image_of_injective _ σ.injective]
  let emb : Fin ls ↪ Fin n :=
    ⟨fun k => ⟨n - ls + k.val, by omega⟩, fun _ _ h => Fin.ext (by
      have h' := congrArg Fin.val h
      dsimp at h'
      omega)⟩
  have heq : Finset.univ.filter (fun j : Fin n => n - ls ≤ j.val) = Finset.univ.image emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    constructor
    · intro hj
      refine ⟨⟨j.val - (n - ls), by omega⟩, Fin.ext ?_⟩
      change n - ls + (j.val - (n - ls)) = j.val
      omega
    · rintro ⟨k, rfl⟩
      change n - ls ≤ n - ls + k.val
      omega
  rw [heq, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]

/-- For every `ls`-element subset `S ⊆ Fin n`, the number of permutations `σ : Equiv.Perm (Fin n)`
with `suffixSet ls σ = S` equals `ls! * (n - ls)!` (independent of `S`). -/
private theorem card_perm_with_suffixSet {n ls : ℕ} (hls : ls ≤ n)
    (S : Finset (Fin n)) (hS : S.card = ls) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => suffixSet ls σ = S)).card =
      Nat.factorial ls * Nat.factorial (n - ls) := by
  classical
  let idxSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => n - ls ≤ j.val)
  let idxComp : Finset (Fin n) := idxSetᶜ
  let SComp : Finset (Fin n) := Sᶜ
  have hidx_card : idxSet.card = ls := by
    simpa [suffixSet, idxSet] using card_suffixSet hls (Equiv.refl (Fin n))
  have hcomp_idx : idxComp.card = n - ls := by
    rw [Finset.card_compl, Fintype.card_fin, hidx_card]
  have hcomp_S : SComp.card = n - ls := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  have hbij : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => suffixSet ls σ = S)).card =
      Fintype.card ((idxSet ≃ S) × (idxComp ≃ SComp)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun σ hσ =>
        have hEq : idxSet.image σ = S := (Finset.mem_filter.mp hσ).2
        ( { toFun := fun j => ⟨σ j.1, by rw [← hEq]; exact Finset.mem_image_of_mem σ j.2⟩
            invFun := fun y => ⟨σ.symm y.1, by
              have hy : y.1 ∈ idxSet.image σ := by rw [hEq]; exact y.2
              obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp hy
              have : σ.symm y.1 = j := by rw [← hjy, Equiv.symm_apply_apply]
              rwa [this]⟩
            left_inv := fun j => Subtype.ext (Equiv.symm_apply_apply σ j.1)
            right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) },
          { toFun := fun j => ⟨σ j.1, by
              change σ j.1 ∈ Sᶜ
              rw [Finset.mem_compl, ← hEq]
              intro hmem
              obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hmem
              have : k = j.1 := σ.injective hkj
              exact (Finset.mem_compl.mp j.2) (this ▸ hk)⟩
            invFun := fun y => ⟨σ.symm y.1, by
              change σ.symm y.1 ∈ idxSetᶜ
              rw [Finset.mem_compl]
              intro hmem
              have : y.1 ∈ S := by
                rw [← hEq]
                simpa using Finset.mem_image_of_mem σ hmem
              exact (Finset.mem_compl.mp y.2) this⟩
            left_inv := fun j => Subtype.ext (Equiv.symm_apply_apply σ j.1)
            right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) } ))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro σ₁ _ σ₂ _ hpair
      have h1 := congrArg Prod.fst hpair
      have h2 := congrArg Prod.snd hpair
      apply Equiv.ext
      intro j
      by_cases hj : j ∈ idxSet
      · exact congrArg (fun e : idxSet ≃ S => (e ⟨j, hj⟩).1) h1
      · have hjc : j ∈ idxComp := Finset.mem_compl.mpr hj
        exact congrArg (fun e : idxComp ≃ SComp => (e ⟨j, hjc⟩).1) h2
    · intro ⟨e₁, e₂⟩ _
      let f : Fin n → Fin n := fun j =>
        if hj : j ∈ idxSet then (e₁ ⟨j, hj⟩).1 else (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).1
      let g : Fin n → Fin n := fun y =>
        if hy : y ∈ S then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      let σ : Equiv.Perm (Fin n) :=
        { toFun := f
          invFun := g
          left_inv := fun j => by
            dsimp only [f, g]
            by_cases hj : j ∈ idxSet
            · simp only [hj, ↓reduceDIte, (e₁ ⟨j, hj⟩).2]
              exact congrArg Subtype.val (e₁.symm_apply_apply ⟨j, hj⟩)
            · have hnot : (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ S :=
                Finset.mem_compl.mp (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).2
              simp only [hj, ↓reduceDIte, hnot]
              exact congrArg Subtype.val (e₂.symm_apply_apply ⟨j, Finset.mem_compl.mpr hj⟩)
          right_inv := fun y => by
            dsimp only [f, g]
            by_cases hy : y ∈ S
            · simp only [hy, ↓reduceDIte, (e₁.symm ⟨y, hy⟩).2]
              exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
            · have hnot : (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ idxSet :=
                Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
              simp only [hy, ↓reduceDIte, hnot]
              exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, Finset.mem_compl.mpr hy⟩) }
      have hσ_suf : suffixSet ls σ = S := by
        ext y
        simp only [suffixSet, Finset.mem_image]
        constructor
        · rintro ⟨j, hj, rfl⟩
          change f j ∈ S
          simp only [f, show j ∈ idxSet from hj, ↓reduceDIte]
          exact (e₁ ⟨j, hj⟩).2
        · intro hy
          refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
          change f (e₁.symm ⟨y, hy⟩).1 = y
          simp only [f, (e₁.symm ⟨y, hy⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_suf⟩, ?_⟩
      apply Prod.ext
      · apply Equiv.ext
        intro j
        apply Subtype.ext
        change f j.1 = (e₁ j).1
        simp [f, j.2]
      · apply Equiv.ext
        intro j
        apply Subtype.ext
        change f j.1 = (e₂ j).1
        have hnot : j.1 ∉ idxSet := Finset.mem_compl.mp j.2
        simp [f, hnot]
  rw [hbij, Fintype.card_prod]
  have hc1 : Fintype.card (idxSet ≃ S) = Nat.factorial ls := by
    have e1 : idxSet ≃ Fin ls := Fintype.equivFinOfCardEq (by simp [hidx_card])
    have e2 : S ≃ Fin ls := Fintype.equivFinOfCardEq (by simp [hS])
    have eAll : (idxSet ≃ S) ≃ Equiv.Perm (Fin ls) := Equiv.equivCongr e1 e2
    rw [Fintype.card_congr eAll, Fintype.card_perm, Fintype.card_fin]
  have hc2 : Fintype.card (idxComp ≃ SComp) = Nat.factorial (n - ls) := by
    have e1 : idxComp ≃ Fin (n - ls) := Fintype.equivFinOfCardEq (by simp [hcomp_idx])
    have e2 : SComp ≃ Fin (n - ls) := Fintype.equivFinOfCardEq (by simp [hcomp_S])
    have eAll : (idxComp ≃ SComp) ≃ Equiv.Perm (Fin (n - ls)) := Equiv.equivCongr e1 e2
    rw [Fintype.card_congr eAll, Fintype.card_perm, Fintype.card_fin]
  rw [hc1, hc2]

/-- General order-statistic probability over uniform random permutations of `Fin n`:
the fraction of permutations `σ : Equiv.Perm (Fin n)` whose `(a + b + 1)`-element suffix has
`a`-th order statistic equal to `x : Fin n` is `C(x, a) * C(n - 1 - x, b) / C(n, a + b + 1)`. -/
theorem perm_orderStat_prob {n a b : ℕ} (h : a + b + 1 ≤ n) (x : Fin n) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        IsOrderStat (suffixSet (a + b + 1) σ) a x)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ((Nat.choose x.val a * Nat.choose (n - 1 - x.val) b : ℕ) : ℝ) /
        (Nat.choose n (a + b + 1) : ℝ) := by
  set ls := a + b + 1
  have hfib : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      IsOrderStat (suffixSet ls σ) a x)).card =
      Nat.choose x.val a * Nat.choose (n - 1 - x.val) b *
        (Nat.factorial ls * Nat.factorial (n - ls)) := by
    let targetSets := ((Finset.univ : Finset (Fin n)).powersetCard ls).filter
      (fun S => IsOrderStat S a x)
    have hsplit : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        IsOrderStat (suffixSet ls σ) a x) =
        targetSets.biUnion (fun S =>
          Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => suffixSet ls σ = S)) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, targetSets,
        Finset.mem_powersetCard]
      constructor
      · intro hord
        exact ⟨suffixSet ls σ, ⟨⟨Finset.subset_univ _, card_suffixSet h σ⟩, hord⟩, rfl⟩
      · rintro ⟨S, ⟨_, hord⟩, rfl⟩
        exact hord
    have hdisj : Set.PairwiseDisjoint (↑targetSets)
        (fun S => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => suffixSet ls σ = S)) := by
      intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [hsplit, Finset.card_biUnion hdisj]
    have hsum : ∑ S ∈ targetSets,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => suffixSet ls σ = S)).card =
        ∑ _S ∈ targetSets, (Nat.factorial ls * Nat.factorial (n - ls)) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hScard : S.card = ls := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      exact card_perm_with_suffixSet h S hScard
    rw [hsum, Finset.sum_const, smul_eq_mul, card_subsets_with_orderStat n a b x]
  rw [hfib, Fintype.card_perm, Fintype.card_fin]
  have hfact_eq : Nat.choose n ls * (Nat.factorial ls * Nat.factorial (n - ls)) =
      Nat.factorial n := by
    rw [← Nat.mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial h
  have hpos1 : (0 : ℝ) < (Nat.choose n ls : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have hposN : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_eq_div_iff (ne_of_gt hposN) (ne_of_gt hpos1)]
  push_cast
  have hfact_real : (Nat.choose n ls : ℝ) *
      ((Nat.factorial ls : ℝ) * (Nat.factorial (n - ls) : ℝ)) = (Nat.factorial n : ℝ) := by
    exact_mod_cast hfact_eq
  calc ((Nat.choose x.val a : ℝ) * (Nat.choose (n - 1 - x.val) b : ℝ)) *
        ((Nat.factorial ls : ℝ) * (Nat.factorial (n - ls) : ℝ)) * (Nat.choose n ls : ℝ)
      = ((Nat.choose x.val a : ℝ) * (Nat.choose (n - 1 - x.val) b : ℝ)) *
        ((Nat.choose n ls : ℝ) * ((Nat.factorial ls : ℝ) * (Nat.factorial (n - ls) : ℝ))) := by
          ring
    _ = ((Nat.choose x.val a : ℝ) * (Nat.choose (n - 1 - x.val) b : ℝ)) *
          (Nat.factorial n : ℝ) := by
          rw [hfact_real]

/-- Section 2, Equation (1) (`main.tex:308-311`): over uniformly random permutations of `n`
distinct elements, the probability that the median of a sorted portion of odd length `2m + 1`
occupies 1-based position `i` (`1 ≤ i ≤ n`) equals `oddMedianProb n m i`. -/
theorem perm_odd_median_prob {n m i : ℕ} (hm : 2 * m + 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        IsOrderStat (suffixSet (2 * m + 1) σ) m ⟨i - 1, by omega⟩)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      oddMedianProb n m i := by
  have h := perm_orderStat_prob (n := n) (a := m) (b := m) (by omega) ⟨i - 1, by omega⟩
  have hsub : n - 1 - (i - 1) = n - i := by omega
  have hls : m + m + 1 = 2 * m + 1 := by omega
  simpa [oddMedianProb, hsub, hls] using h

/-- Section 2, Equation (2) (`main.tex:312-315`): over uniformly random permutations of `n`
distinct elements, the probability that the lower median of a sorted portion of even length
`2m` (`m ≥ 1`) occupies 1-based position `i` (`1 ≤ i ≤ n`) equals `evenMedianProb n m i`. -/
theorem perm_even_median_prob {n m i : ℕ} (hm1 : 1 ≤ m) (hm : 2 * m ≤ n)
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        IsOrderStat (suffixSet (2 * m) σ) (m - 1) ⟨i - 1, by omega⟩)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      evenMedianProb n m i := by
  have h := perm_orderStat_prob (n := n) (a := m - 1) (b := m) (by omega) ⟨i - 1, by omega⟩
  have hsub : n - 1 - (i - 1) = n - i := by omega
  have hls : m - 1 + m + 1 = 2 * m := by omega
  simpa [evenMedianProb, hsub, hls] using h

/-! ### Even-split pivot probability dominates Quicksort's uniform `1 / n` (`main.tex:316`) -/

/-- Unimodality step for the symmetric hypergeometric numerator `f(i) = C(i - 1, m) * C(n - i, m)`:
`f(i) ≤ f(i + 1)` whenever `1 ≤ i` and `2 * i ≤ n`. -/
private theorem choose_symm_step_le {n m i : ℕ} (hi1 : 1 ≤ i) (h2i : 2 * i ≤ n) :
    Nat.choose (i - 1) m * Nat.choose (n - i) m ≤
      Nat.choose i m * Nat.choose (n - (i + 1)) m := by
  by_cases him : i < m + 1
  · have h0 : Nat.choose (i - 1) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  · have hid1 : (i - m) * Nat.choose i m = i * Nat.choose (i - 1) m := by
      have hi_eq : i - 1 + 1 = i := by omega
      have h1 : Nat.choose i (i - m) = Nat.choose i m := Nat.choose_symm (by omega)
      have h2 : Nat.choose (i - 1) (i - 1 - m) = Nat.choose (i - 1) m := Nat.choose_symm (by omega)
      have h3 := Nat.add_one_mul_choose_eq (i - 1) (i - 1 - m)
      have hsub : i - 1 - m + 1 = i - m := by omega
      rw [hi_eq, hsub, h1, h2] at h3
      linarith
    have hid2 : (n - i - m) * Nat.choose (n - i) m = (n - i) * Nat.choose (n - (i + 1)) m := by
      have hni_eq : n - (i + 1) + 1 = n - i := by omega
      have h1 : Nat.choose (n - i) (n - i - m) = Nat.choose (n - i) m := Nat.choose_symm (by omega)
      have h2 : Nat.choose (n - (i + 1)) (n - (i + 1) - m) = Nat.choose (n - (i + 1)) m :=
        Nat.choose_symm (by omega)
      have h3 := Nat.add_one_mul_choose_eq (n - (i + 1)) (n - (i + 1) - m)
      have hsub : n - (i + 1) - m + 1 = n - i - m := by omega
      rw [hni_eq, hsub, h1, h2] at h3
      linarith
    have hpos : 0 < (i - m) * (n - i) := Nat.mul_pos (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hstep1 : i * (n - i - m) * (Nat.choose (i - 1) m * Nat.choose (n - i) m) =
        (i - m) * (n - i) * (Nat.choose i m * Nat.choose (n - (i + 1)) m) := by
      calc i * (n - i - m) * (Nat.choose (i - 1) m * Nat.choose (n - i) m)
          = (i * Nat.choose (i - 1) m) * ((n - i - m) * Nat.choose (n - i) m) := by ring
        _ = ((i - m) * Nat.choose i m) * ((n - i) * Nat.choose (n - (i + 1)) m) := by
            rw [← hid1, hid2]
        _ = (i - m) * (n - i) * (Nat.choose i m * Nat.choose (n - (i + 1)) m) := by ring
    rw [← hstep1]
    apply Nat.mul_le_mul_right
    have hineq : (i - m) * (n - i) ≤ i * (n - i - m) := by
      zify [show m ≤ i by omega, show m ≤ n - i by omega, show i ≤ n by omega]
      nlinarith
    exact hineq

/-- Symmetry of `C(i - 1, m) * C(n - i, m)` under `i ↦ n + 1 - i`. -/
private theorem choose_symm_reflect {n m i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    Nat.choose (n + 1 - i - 1) m * Nat.choose (n - (n + 1 - i)) m =
      Nat.choose (i - 1) m * Nat.choose (n - i) m := by
  rw [show n + 1 - i - 1 = n - i by omega, show n - (n + 1 - i) = i - 1 by omega, Nat.mul_comm]

/-- For every `i ∈ [1, n]`, `C(i - 1, m) * C(n - i, m)` attains its maximum at `i = (n + 1) / 2`. -/
private theorem choose_symm_le_mid {n m i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    Nat.choose (i - 1) m * Nat.choose (n - i) m ≤
      Nat.choose ((n + 1) / 2 - 1) m * Nat.choose (n - (n + 1) / 2) m := by
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ (n + 1) / 2 →
      Nat.choose (a - 1) m * Nat.choose (n - a) m ≤
        Nat.choose (b - 1) m * Nat.choose (n - b) m := by
    intro a b ha hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := choose_symm_step_le (n := n) (m := m) (i := a + d) (by omega) (by omega)
      exact le_trans h1 h2
  by_cases hle : i ≤ (n + 1) / 2
  · exact hmono i ((n + 1) / 2) hi1 hle (le_refl _)
  · have hrefl := choose_symm_reflect (n := n) (m := m) (i := i) hi1 hin
    rw [← hrefl]
    exact hmono (n + 1 - i) ((n + 1) / 2) (by omega) (by omega) (le_refl _)

/-- Natural-number form of odd-median midpoint dominance (`main.tex:316`):
for `m ≥ 1` and `2m + 1 ≤ n`, `C(n, 2m + 1) < n * C((n + 1)/2 - 1, m) * C(n - (n + 1)/2, m)`. -/
theorem choose_lt_mul_mid_odd {n m : ℕ} (hm1 : 1 ≤ m) (h : 2 * m + 1 ≤ n) :
    Nat.choose n (2 * m + 1) <
      n * (Nat.choose ((n + 1) / 2 - 1) m * Nat.choose (n - (n + 1) / 2) m) := by
  set mid := (n + 1) / 2
  set M := Nat.choose (mid - 1) m * Nat.choose (n - mid) m
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hsum := sum_choose_mul_choose n m m
  rw [show m + m + 1 = 2 * m + 1 by omega] at hsum
  rw [← hsum]
  have hlt : ∑ i ∈ Finset.Icc 1 n, Nat.choose (i - 1) m * Nat.choose (n - i) m <
      ∑ _i ∈ Finset.Icc 1 n, M := by
    refine Finset.sum_lt_sum (fun i hi => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩, ?_⟩
    · simp only [Finset.mem_Icc] at hi
      exact choose_symm_le_mid hi.1 hi.2
    · have h0 : Nat.choose 0 m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simpa [h0] using hM_pos
  simpa [Nat.card_Icc] using hlt

/-- Weak form of odd-median midpoint dominance holding for *all* `m ≥ 0` with `2m + 1 ≤ n`
(including `m = 0`, where equality holds). -/
theorem choose_le_mul_mid_odd {n m : ℕ} (h : 2 * m + 1 ≤ n) :
    Nat.choose n (2 * m + 1) ≤
      n * (Nat.choose ((n + 1) / 2 - 1) m * Nat.choose (n - (n + 1) / 2) m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  · exact le_of_lt (choose_lt_mul_mid_odd hpos h)

/-- Section 2 (`main.tex:316`), odd sample size: for every `m ≥ 1` and `2m + 1 ≤ n`, the
probability that the Wave Sort median pivot splits at the midpoint `i = (n + 1) / 2` is
strictly greater than Quicksort's uniform probability `1 / n`. -/
theorem oddMedianProb_mid_gt_inv {n m : ℕ} (hm1 : 1 ≤ m) (h : 2 * m + 1 ≤ n) :
    (1 : ℝ) / (n : ℝ) < oddMedianProb n m ((n + 1) / 2) := by
  unfold oddMedianProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < (Nat.choose n (2 * m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  rw [div_lt_div_iff₀ hn_pos hc_pos, one_mul]
  have hnat := choose_lt_mul_mid_odd hm1 h
  have hreal : (Nat.choose n (2 * m + 1) : ℝ) <
      (n : ℝ) * ((Nat.choose ((n + 1) / 2 - 1) m * Nat.choose (n - (n + 1) / 2) m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Natural-number form of even-median midpoint dominance (`main.tex:316`):
for `m ≥ 1` and `2m ≤ n`, `C(n, 2m) < n * C(n/2 - 1, m - 1) * C(n - n/2, m)`. -/
theorem choose_lt_mul_mid_even {n m : ℕ} (hm1 : 1 ≤ m) (h : 2 * m ≤ n) :
    Nat.choose n (2 * m) <
      n * (Nat.choose (n / 2 - 1) (m - 1) * Nat.choose (n - n / 2) m) := by
  set k := n / 2
  set r := n - n / 2
  have hn1 : 2 * (m - 1) + 1 ≤ n - 1 := by omega
  have hodd := choose_le_mul_mid_odd (n := n - 1) (m := m - 1) hn1
  have hmid_eq : (n - 1 + 1) / 2 = k := by omega
  have hsub_eq : n - 1 - k = r - 1 := by omega
  rw [hmid_eq, hsub_eq, show 2 * (m - 1) + 1 = 2 * m - 1 by omega] at hodd
  have hprod_pos : 0 < Nat.choose (k - 1) (m - 1) * Nat.choose (r - 1) (m - 1) :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have h2r_gt : n - 1 < 2 * r := by omega
  have hstrict : Nat.choose (n - 1) (2 * m - 1) <
      2 * r * (Nat.choose (k - 1) (m - 1) * Nat.choose (r - 1) (m - 1)) :=
    lt_of_le_of_lt hodd (Nat.mul_lt_mul_of_pos_right h2r_gt hprod_pos)
  have hidN : 2 * m * Nat.choose n (2 * m) = n * Nat.choose (n - 1) (2 * m - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (n - 1) (2 * m - 1)
    rw [show n - 1 + 1 = n by omega, show 2 * m - 1 + 1 = 2 * m by omega] at h1
    linarith
  have hidR : m * Nat.choose r m = r * Nat.choose (r - 1) (m - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (r - 1) (m - 1)
    rw [show r - 1 + 1 = r by omega, show m - 1 + 1 = m by omega] at h1
    linarith
  apply Nat.lt_of_mul_lt_mul_left (a := 2 * m)
  have hLHS : 2 * m * Nat.choose n (2 * m) = n * Nat.choose (n - 1) (2 * m - 1) := hidN
  have hRHS : 2 * m * (n * (Nat.choose (k - 1) (m - 1) * Nat.choose r m)) =
      n * (2 * r * (Nat.choose (k - 1) (m - 1) * Nat.choose (r - 1) (m - 1))) := by
    calc 2 * m * (n * (Nat.choose (k - 1) (m - 1) * Nat.choose r m))
        = n * (2 * Nat.choose (k - 1) (m - 1) * (m * Nat.choose r m)) := by ring
      _ = n * (2 * Nat.choose (k - 1) (m - 1) * (r * Nat.choose (r - 1) (m - 1))) := by rw [hidR]
      _ = n * (2 * r * (Nat.choose (k - 1) (m - 1) * Nat.choose (r - 1) (m - 1))) := by ring
  rw [hLHS, hRHS]
  exact Nat.mul_lt_mul_of_pos_left hstrict (by omega)

/-- Section 2 (`main.tex:316`), even sample size: for every `m ≥ 1` and `2m ≤ n`, the
probability that the Wave Sort lower-median pivot splits at `i = n / 2` is strictly greater
than Quicksort's uniform probability `1 / n`. -/
theorem evenMedianProb_mid_gt_inv {n m : ℕ} (hm1 : 1 ≤ m) (h : 2 * m ≤ n) :
    (1 : ℝ) / (n : ℝ) < evenMedianProb n m (n / 2) := by
  unfold evenMedianProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < (Nat.choose n (2 * m) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  rw [div_lt_div_iff₀ hn_pos hc_pos, one_mul]
  have hnat := choose_lt_mul_mid_even hm1 h
  have hreal : (Nat.choose n (2 * m) : ℝ) <
      (n : ℝ) * ((Nat.choose (n / 2 - 1) (m - 1) * Nat.choose (n - n / 2) m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

end Papers.arxiv_2505_13552
