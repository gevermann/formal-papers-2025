module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, "Arithmetic sensitivity of cumulant growth
in lacunary sums: transcendental versus algebraic ratio limits", arXiv:2512.15501 (v1),
https://arxiv.org/abs/2512.15501v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_15501/README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős–Fortet Sequence: Definitions, Binary Carry Engine, and Low-Order Counts

This module defines the Erdős–Fortet sequence $a_k = 2^k + 1$, the signed zero-sum tuple counting
functions (`zeroSumCount`, `signZeroSumCount`, `splitZeroSumCount`), the multiset permutation and
binary power-of-two carry classification engine up to cardinality $4$, and the exact zero-sum
counts for odd orders $m$ and for $m = 2$.

## Main declarations

- `Papers.arxiv_2512_15501.erdosFortetSeq`: the sequence $a_k = 2^k + 1$.
- `Papers.arxiv_2512_15501.signInt`: Boolean-to-sign encoding
  $\{-1, 1\} \subset \mathbb{Z}$.
- `Papers.arxiv_2512_15501.zeroSumCount`,
  `Papers.arxiv_2512_15501.signZeroSumCount`,
  `Papers.arxiv_2512_15501.splitZeroSumCount`, and
  `Papers.arxiv_2512_15501.zeroSumCount_eq_sum_choose_mul_split`.
- `Papers.arxiv_2512_15501.zeroSumCount_erdosFortet_odd`: vanishing for odd $m$.
- `Papers.arxiv_2512_15501.zeroSumCount_erdosFortet_two`: exact count $2n$ for $m = 2$.

## Source correspondence

Formalizes the definitions and low-order Diophantine zero-sum counts in Section 4 (`kappa_2`) of
arXiv:2512.15501v1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open scoped BigOperators

/-! ### Core definitions and sign-pattern decomposition -/

/-- The Erdős–Fortet integer sequence $a_k = 2^k + 1$. -/
def erdosFortetSeq (k : ℕ) : ℕ :=
  2 ^ k + 1

/-- Definitional unfolding of `erdosFortetSeq`. -/
lemma erdosFortetSeq_def (k : ℕ) : erdosFortetSeq k = 2 ^ k + 1 :=
  rfl

/-- Every term of the Erdős–Fortet sequence is strictly positive. -/
lemma erdosFortetSeq_pos (k : ℕ) : 0 < erdosFortetSeq k := by
  rw [erdosFortetSeq_def]
  positivity

/-- For $k \ge 1$, the term $a_k = 2^k + 1$ is odd. -/
lemma odd_erdosFortetSeq {k : ℕ} (hk : 1 ≤ k) : Odd (erdosFortetSeq k) := by
  rw [erdosFortetSeq_def]
  refine ⟨2 ^ (k - 1), ?_⟩
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  omega

/-- Encodes a Boolean sign as $+1$ (`true`) or $-1$ (`false`) in `ℤ`. -/
def signInt (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Definitional unfolding of `signInt`. -/
lemma signInt_def (b : Bool) : signInt b = if b then 1 else -1 :=
  rfl

/-- `signInt true = 1`. -/
@[simp]
lemma signInt_true : signInt true = 1 :=
  rfl

/-- `signInt false = -1`. -/
@[simp]
lemma signInt_false : signInt false = -1 :=
  rfl

/-- Negating a Boolean sign negates `signInt`. -/
@[simp]
lemma signInt_not (b : Bool) : signInt (!b) = -signInt b := by
  cases b <;> rfl

/-- The number of signed zero-sum tuples $(k_1, \dots, k_m; \varepsilon_1, \dots, \varepsilon_m)$
with $k_r \in \{1, \dots, n\}$ and $\varepsilon_r \in \{\pm 1\}$ satisfying
$\sum_{r=1}^m \varepsilon_r a_{k_r} = 0$. -/
def zeroSumCount (a : ℕ → ℕ) (m n : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
    (Finset.univ : Finset (Fin m → Bool))).filter
    (fun p ↦ ∑ r : Fin m, signInt (p.2 r) * (a (p.1 r) : ℤ) = 0)).card

/-- Definitional unfolding of `zeroSumCount`. -/
lemma zeroSumCount_def (a : ℕ → ℕ) (m n : ℕ) :
    zeroSumCount a m n =
      ((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
        (Finset.univ : Finset (Fin m → Bool))).filter
        (fun p ↦ ∑ r : Fin m, signInt (p.2 r) * (a (p.1 r) : ℤ) = 0)).card :=
  rfl

/-- `zeroSumCount` coincides with the count taken directly over sign tuples in `{-1, 1}^m`. -/
theorem zeroSumCount_eq_card_intSigns (a : ℕ → ℕ) (m n : ℕ) :
    zeroSumCount a m n =
      ((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
        Fintype.piFinset (fun _ : Fin m ↦ ({-1, 1} : Finset ℤ))).filter
        (fun p ↦ ∑ r : Fin m, p.2 r * (a (p.1 r) : ℤ) = 0)).card := by
  rw [zeroSumCount_def]
  refine Finset.card_bij
    (fun p _ ↦ (p.1, fun r ↦ signInt (p.2 r)))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
      and_true, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    refine ⟨⟨hp.1, fun r ↦ ?_⟩, hp.2⟩
    cases p.2 r <;> simp
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 (funext fun r ↦ ?_)
    have hr := congrFun h2 r
    cases h₁ : p₁.2 r <;> cases h₂ : p₂.2 r <;> simp [h₁, h₂] at hr ⊢
  · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_insert,
      Finset.mem_singleton] at hq
    refine ⟨(q.1, fun r ↦ decide (q.2 r = 1)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
        and_true]
      refine ⟨hq.1.1, ?_⟩
      convert hq.2 using 2 with r
      rcases hq.1.2 r with hr | hr <;> simp [hr]
    · refine Prod.ext rfl (funext fun r ↦ ?_)
      rcases hq.1.2 r with hr | hr <;> simp [hr]

/-- The number of index tuples $k \in \{1, \dots, n\}^m$ satisfying
$\sum_{r=1}^m \varepsilon_r a_{k_r} = 0$ for a fixed sign pattern $\varepsilon$. -/
def signZeroSumCount (a : ℕ → ℕ) (m n : ℕ) (ε : Fin m → Bool) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n)).filter
    (fun k ↦ ∑ r : Fin m, signInt (ε r) * (a (k r) : ℤ) = 0)).card

/-- Definitional unfolding of `signZeroSumCount`. -/
lemma signZeroSumCount_def (a : ℕ → ℕ) (m n : ℕ) (ε : Fin m → Bool) :
    signZeroSumCount a m n ε =
      ((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n)).filter
        (fun k ↦ ∑ r : Fin m, signInt (ε r) * (a (k r) : ℤ) = 0)).card :=
  rfl

/-- `zeroSumCount` is the sum of `signZeroSumCount` over all $2^m$ sign patterns. -/
theorem zeroSumCount_eq_sum_signZeroSumCount (a : ℕ → ℕ) (m n : ℕ) :
    zeroSumCount a m n = ∑ ε : Fin m → Bool, signZeroSumCount a m n ε := by
  rw [zeroSumCount_def]
  have h1 :
      ((Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
        (Finset.univ : Finset (Fin m → Bool))).filter
        (fun p ↦ ∑ r : Fin m, signInt (p.2 r) * (a (p.1 r) : ℤ) = 0)).card =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
        (Finset.univ : Finset (Fin m → Bool)),
        if ∑ r : Fin m, signInt (p.2 r) * (a (p.1 r) : ℤ) = 0 then 1 else 0 := by
    rw [Finset.card_filter]
  rw [h1, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [signZeroSumCount_def, Finset.card_filter]

/-- The number of pairs $(x, y) \in \{1, \dots, n\}^p \times \{1, \dots, n\}^q$ satisfying
$\sum_{i=1}^p a_{x_i} = \sum_{j=1}^q a_{y_j}$. -/
def splitZeroSumCount (a : ℕ → ℕ) (p q n : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin p ↦ Finset.Icc 1 n) ×ˢ
    Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 1 n)).filter
    (fun xy ↦ ∑ i : Fin p, a (xy.1 i) = ∑ j : Fin q, a (xy.2 j))).card

/-- Definitional unfolding of `splitZeroSumCount`. -/
lemma splitZeroSumCount_def (a : ℕ → ℕ) (p q n : ℕ) :
    splitZeroSumCount a p q n =
      ((Fintype.piFinset (fun _ : Fin p ↦ Finset.Icc 1 n) ×ˢ
        Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 1 n)).filter
        (fun xy ↦ ∑ i : Fin p, a (xy.1 i) = ∑ j : Fin q, a (xy.2 j))).card :=
  rfl

/-- Symmetry of the $(p, q)$-split zero-sum count under swapping $p$ and $q$. -/
theorem splitZeroSumCount_comm (a : ℕ → ℕ) (p q n : ℕ) :
    splitZeroSumCount a p q n = splitZeroSumCount a q p n := by
  rw [splitZeroSumCount_def, splitZeroSumCount_def]
  refine Finset.card_bij (fun xy _ ↦ (xy.2, xy.1))
    (fun xy hxy ↦ ?_) (fun xy₁ _ xy₂ _ h ↦ ?_) (fun yx hyx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product] at hxy ⊢
    exact ⟨⟨hxy.1.2, hxy.1.1⟩, hxy.2.symm⟩
  · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · simp only [Finset.mem_filter, Finset.mem_product] at hyx
    exact ⟨(yx.2, yx.1), by simp [hyx.1.1, hyx.1.2, hyx.2.symm], rfl⟩

/-- When all $a_k > 0$ ($k \ge 1$) and $p > 0$, the $(p, 0)$-split count vanishes. -/
lemma splitZeroSumCount_zero_right {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ k → 0 < a k)
    {p : ℕ} (hp : 0 < p) (n : ℕ) :
    splitZeroSumCount a p 0 n = 0 := by
  rw [splitZeroSumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro xy hxy
  simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hxy
  have hpos : 0 < ∑ i : Fin p, a (xy.1 i) :=
    Finset.sum_pos (fun i _ ↦ ha (xy.1 i) (hxy.1 i).1)
      ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  omega

/-- When all $a_k > 0$ ($k \ge 1$) and $q > 0$, the $(0, q)$-split count vanishes. -/
lemma splitZeroSumCount_zero_left {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ k → 0 < a k)
    {q : ℕ} (hq : 0 < q) (n : ℕ) :
    splitZeroSumCount a 0 q n = 0 := by
  rw [splitZeroSumCount_comm]
  exact splitZeroSumCount_zero_right ha hq n

private lemma signZeroSumCount_eq_splitZeroSumCount (a : ℕ → ℕ) {m n p : ℕ}
    {ε : Fin m → Bool} (hcard : (Finset.univ.filter (fun r : Fin m ↦ ε r = true)).card = p) :
    signZeroSumCount a m n ε = splitZeroSumCount a p (m - p) n := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ ε r = true)
  have hs : s.card = p := hcard
  have hsc : sᶜ.card = m - p := by
    rw [Finset.card_compl, Fintype.card_fin, hs]
  let e₁ : Fin p ≃ {r : Fin m // r ∈ s} := (s.equivFinOfCardEq hs).symm
  let e₂ : Fin (m - p) ≃ {r : Fin m // r ∉ s} :=
    (sᶜ.equivFinOfCardEq hsc).symm.trans (Equiv.subtypeEquivRight fun r ↦ Finset.mem_compl)
  let e : Fin p ⊕ Fin (m - p) ≃ Fin m :=
    (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s))
  have he_inl : ∀ i : Fin p, ε (e (Sum.inl i)) = true := fun i ↦ by
    have hmem : e (Sum.inl i) ∈ s := (e₁ i).2
    simpa [s] using hmem
  have he_inr : ∀ j : Fin (m - p), ε (e (Sum.inr j)) = false := fun j ↦ by
    have hmem : e (Sum.inr j) ∉ s := (e₂ j).2
    have hne : ε (e (Sum.inr j)) ≠ true := by simpa [s] using hmem
    cases hval : ε (e (Sum.inr j))
    · rfl
    · exact absurd hval hne
  have hsum_iff : ∀ k : Fin m → ℕ,
      (∑ r : Fin m, signInt (ε r) * (a (k r) : ℤ) = 0) ↔
        (∑ i : Fin p, a (k (e (Sum.inl i))) = ∑ j : Fin (m - p), a (k (e (Sum.inr j)))) := by
    intro k
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [he_inl, he_inr, signInt_true, signInt_false, one_mul, neg_one_mul,
      Finset.sum_neg_distrib, ← Nat.cast_sum]
    constructor <;> intro h <;> omega
  rw [signZeroSumCount_def, splitZeroSumCount_def]
  refine Finset.card_bij
    (fun k _ ↦ (fun i ↦ k (e (Sum.inl i)), fun j ↦ k (e (Sum.inr j))))
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_) (fun xy hxy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hk ⊢
    exact ⟨⟨fun i ↦ hk.1 _, fun j ↦ hk.1 _⟩, (hsum_iff k).mp hk.2⟩
  · funext r
    have h1 := congrFun (congrArg Prod.fst h)
    have h2 := congrFun (congrArg Prod.snd h)
    have hr := e.apply_symm_apply r
    rw [← hr]
    cases e.symm r with
    | inl i => exact h1 i
    | inr j => exact h2 j
  · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hxy
    refine ⟨fun r ↦ Sum.elim xy.1 xy.2 (e.symm r), ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun r ↦ ?_, (hsum_iff _).mpr ?_⟩
      · cases e.symm r with
        | inl i => exact hxy.1.1 i
        | inr j => exact hxy.1.2 j
      · simpa using hxy.2
    · ext <;> simp

/-- Decomposes `zeroSumCount a m n` by the number $p$ of $+1$ signs into binomial-weighted
$(p, m - p)$-split counts. -/
theorem zeroSumCount_eq_sum_choose_mul_split (a : ℕ → ℕ) (m n : ℕ) :
    zeroSumCount a m n =
      ∑ p ∈ Finset.range (m + 1), m.choose p * splitZeroSumCount a p (m - p) n := by
  rw [zeroSumCount_eq_sum_signZeroSumCount]
  let f : (Fin m → Bool) → ℕ := fun ε ↦ (Finset.univ.filter (fun r : Fin m ↦ ε r = true)).card
  have hmaps : ∀ ε ∈ (Finset.univ : Finset (Fin m → Bool)), f ε ∈ Finset.range (m + 1) := by
    intro ε _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_filter_le _ _).trans (by simp)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hconst :
      ∑ ε ∈ Finset.univ.filter (fun ε : Fin m → Bool ↦ f ε = p), signZeroSumCount a m n ε =
      ∑ _ε ∈ Finset.univ.filter (fun ε : Fin m → Bool ↦ f ε = p),
        splitZeroSumCount a p (m - p) n := by
    refine Finset.sum_congr rfl fun ε hε ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
    exact signZeroSumCount_eq_splitZeroSumCount a hε
  rw [hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  have hbij :
      (Finset.univ.filter (fun ε : Fin m → Bool ↦ f ε = p)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard p).card := by
    refine Finset.card_bij
      (fun ε _ ↦ Finset.univ.filter (fun r : Fin m ↦ ε r = true))
      (fun ε hε ↦ ?_) (fun ε₁ _ ε₂ _ h ↦ ?_) (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hε ⊢
      exact ⟨Finset.subset_univ _, hε⟩
    · funext r
      have hr : r ∈ Finset.univ.filter (fun r : Fin m ↦ ε₁ r = true) ↔
          r ∈ Finset.univ.filter (fun r : Fin m ↦ ε₂ r = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      cases h₁ : ε₁ r <;> cases h₂ : ε₂ r <;> simp_all
    · simp only [Finset.mem_powersetCard] at hs
      refine ⟨fun r ↦ decide (r ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfilt : Finset.univ.filter (fun r : Fin m ↦ decide (r ∈ s) = true) = s := by
          ext r; simp
        change (Finset.univ.filter (fun r : Fin m ↦ decide (r ∈ s) = true)).card = p
        rw [hfilt, hs.2]
      · ext r; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Increment decomposition for `splitZeroSumCount` -/

/-- Predicate asserting that at least one entry of the pair of tuples `(xy.1, xy.2)` equals `m`. -/
def hasMaxPair {p q : ℕ} (m : ℕ) (xy : (Fin p → ℕ) × (Fin q → ℕ)) : Prop :=
  (∃ i : Fin p, xy.1 i = m) ∨ (∃ j : Fin q, xy.2 j = m)

lemma hasMaxPair_def {p q : ℕ} (m : ℕ) (xy : (Fin p → ℕ) × (Fin q → ℕ)) :
    hasMaxPair m xy ↔ (∃ i : Fin p, xy.1 i = m) ∨ (∃ j : Fin q, xy.2 j = m) :=
  Iff.rfl

instance instDecidablePredHasMaxPair {p q : ℕ} (m : ℕ) : DecidablePred (@hasMaxPair p q m) := by
  unfold hasMaxPair
  infer_instance

/-- Increment of `splitZeroSumCount a p q` from `n` to `n + 1` via pairs attaining `n + 1`. -/
lemma splitZeroSumCount_succ_sub {a : ℕ → ℕ} (p q n : ℕ) :
    (splitZeroSumCount a p q (n + 1) : ℤ) - splitZeroSumCount a p q n =
      (((Fintype.piFinset (fun _ : Fin p ↦ Finset.Icc 1 (n + 1)) ×ˢ
        Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 1 (n + 1))).filter
        (fun xy ↦ (∑ i : Fin p, a (xy.1 i) = ∑ j : Fin q, a (xy.2 j)) ∧
          hasMaxPair (n + 1) xy)).card : ℤ) := by
  rw [splitZeroSumCount_def, splitZeroSumCount_def]
  let U₁ := Fintype.piFinset (fun _ : Fin p ↦ Finset.Icc 1 (n + 1)) ×ˢ
    Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 1 (n + 1))
  let U₀ := Fintype.piFinset (fun _ : Fin p ↦ Finset.Icc 1 n) ×ˢ
    Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 1 n)
  let P : (Fin p → ℕ) × (Fin q → ℕ) → Prop := fun xy ↦
    ∑ i : Fin p, a (xy.1 i) = ∑ j : Fin q, a (xy.2 j)
  have hdisj : Disjoint (U₀.filter P) (U₁.filter (fun xy ↦ P xy ∧ hasMaxPair (n + 1) xy)) := by
    rw [Finset.disjoint_left]
    intro xy h₀ h₁
    simp only [U₀, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_Icc] at h₀
    simp only [U₁, Finset.mem_filter] at h₁
    have hmax : (∃ i, xy.1 i = n + 1) ∨ (∃ j, xy.2 j = n + 1) := h₁.2.2
    rcases hmax with ⟨i, hi⟩ | ⟨j, hj⟩
    · have := (h₀.1.1 i).2; omega
    · have := (h₀.1.2 j).2; omega
  have hunion : U₁.filter P =
      U₀.filter P ∪ U₁.filter (fun xy ↦ P xy ∧ hasMaxPair (n + 1) xy) := by
    ext xy
    simp only [Finset.mem_union, Finset.mem_filter]
    simp only [U₁, U₀, P, hasMaxPair_def, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hx, hy⟩, hP⟩
      by_cases hmax : (∃ i, xy.1 i = n + 1) ∨ (∃ j, xy.2 j = n + 1)
      · exact Or.inr ⟨⟨hx, hy⟩, hP, hmax⟩
      · push Not at hmax
        refine Or.inl ⟨⟨fun i ↦ ⟨(hx i).1, ?_⟩, fun j ↦ ⟨(hy j).1, ?_⟩⟩, hP⟩
        · have := (hx i).2; have := hmax.1 i; omega
        · have := (hy j).2; have := hmax.2 j; omega
    · intro h
      rcases h with ⟨⟨hx, hy⟩, hP⟩ | ⟨⟨hx, hy⟩, hP, _⟩
      · exact ⟨⟨fun i ↦ ⟨(hx i).1, by have := (hx i).2; omega⟩,
          fun j ↦ ⟨(hy j).1, by have := (hy j).2; omega⟩⟩, hP⟩
      · exact ⟨⟨hx, hy⟩, hP⟩
  change ((U₁.filter P).card : ℤ) - (U₀.filter P).card = _
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  push_cast
  ring

/-! ### Vanishing for odd orders and exact count for `m = 2` -/

/-- Every signed sum of an odd number of Erdős–Fortet terms $a_{k_r} = 2^{k_r} + 1$ ($k_r \ge 1$)
is odd and therefore cannot vanish; hence `zeroSumCount erdosFortetSeq m n = 0` for odd $m$. -/
theorem zeroSumCount_erdosFortet_odd {m : ℕ} (hm : Odd m) (n : ℕ) :
    zeroSumCount erdosFortetSeq m n = 0 := by
  rw [zeroSumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hsum
  simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ,
    and_true] at hp
  have hdvd : (2 : ℤ) ∣ ∑ r : Fin m, (signInt (p.2 r) * (erdosFortetSeq (p.1 r) : ℤ) - 1) := by
    refine Finset.dvd_sum fun r _ ↦ ?_
    have hk : 1 ≤ p.1 r := (hp r).1
    have hpow : (2 : ℤ) ∣ (2 : ℤ) ^ (p.1 r) := by
      refine ⟨(2 : ℤ) ^ (p.1 r - 1), ?_⟩
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [erdosFortetSeq_def]
    push_cast
    cases p.2 r
    · rw [signInt_false]
      have : (-1 : ℤ) * (2 ^ p.1 r + 1) - 1 = -(2 ^ p.1 r + 2) := by ring
      rw [this]
      exact (dvd_add hpow dvd_rfl).neg_right
    · rw [signInt_true]
      have : (1 : ℤ) * (2 ^ p.1 r + 1) - 1 = 2 ^ p.1 r := by ring
      rw [this]
      exact hpow
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, zero_sub, dvd_neg] at hdvd
  have hm_even : 2 ∣ m := Int.ofNat_dvd.mp hdvd
  rcases hm with ⟨k, hk⟩
  rcases hm_even with ⟨t, ht⟩
  omega

/-- For every $n \in \mathbb{N}$, there are exactly $2n$ signed zero-sum pairs for
$a_k = 2^k + 1$ with indices in $\{1, \dots, n\}$. -/
theorem zeroSumCount_erdosFortet_two (n : ℕ) :
    zeroSumCount erdosFortetSeq 2 n = 2 * n := by
  rw [zeroSumCount_eq_sum_choose_mul_split]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h02 : splitZeroSumCount erdosFortetSeq 0 2 n = 0 :=
    splitZeroSumCount_zero_left (fun k _ ↦ erdosFortetSeq_pos k) (by omega) n
  have h20 : splitZeroSumCount erdosFortetSeq 2 0 n = 0 :=
    splitZeroSumCount_zero_right (fun k _ ↦ erdosFortetSeq_pos k) (by omega) n
  have h11 : splitZeroSumCount erdosFortetSeq 1 1 n = n := by
    rw [splitZeroSumCount_def]
    have hbij :
        ((Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Icc 1 n) ×ˢ
          Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Icc 1 n)).filter
          (fun xy ↦ ∑ i : Fin 1, erdosFortetSeq (xy.1 i) =
            ∑ j : Fin 1, erdosFortetSeq (xy.2 j))).card = (Finset.Icc 1 n).card := by
      refine Finset.card_bij (fun xy _ ↦ xy.1 0)
        (fun xy hxy ↦ ?_) (fun xy₁ h₁ xy₂ h₂ h ↦ ?_) (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hxy
        exact hxy.1.1 0
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, erdosFortetSeq_def] at h₁ h₂
        have hy₁ : xy₁.1 0 = xy₁.2 0 :=
          Nat.pow_right_injective (by omega : 2 ≤ 2) (by omega : 2 ^ xy₁.1 0 = 2 ^ xy₁.2 0)
        have hy₂ : xy₂.1 0 = xy₂.2 0 :=
          Nat.pow_right_injective (by omega : 2 ≤ 2) (by omega : 2 ^ xy₂.1 0 = 2 ^ xy₂.2 0)
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · rw [Fin.eq_zero i]; exact h
        · rw [Fin.eq_zero j]; omega
      · refine ⟨(fun _ ↦ k, fun _ ↦ k), ?_, rfl⟩
        simp [Fintype.mem_piFinset, hk]
    rw [hbij, Nat.card_Icc]
    omega
  norm_num [h02, h11, h20]

/-! ### Multiset tuple counting engine -/

/-- Multiset of entries of a `k`-tuple `f : Fin k → ℕ`. -/
def tupleMultiset {k : ℕ} (f : Fin k → ℕ) : Multiset ℕ :=
  Finset.univ.val.map f

lemma tupleMultiset_def {k : ℕ} (f : Fin k → ℕ) : tupleMultiset f = Finset.univ.val.map f :=
  rfl

lemma tupleMultiset_card {k : ℕ} (f : Fin k → ℕ) : (tupleMultiset f).card = k := by
  simp [tupleMultiset_def]

lemma mem_tupleMultiset_iff {k : ℕ} (f : Fin k → ℕ) (x : ℕ) :
    x ∈ tupleMultiset f ↔ ∃ i : Fin k, f i = x := by
  simp [tupleMultiset_def]

lemma sum_eq_tupleMultiset_sum {k : ℕ} (f : Fin k → ℕ) (g : ℕ → ℕ) :
    ∑ i : Fin k, g (f i) = ((tupleMultiset f).map g).sum := by
  rw [Finset.sum_eq_multiset_sum, tupleMultiset_def, Multiset.map_map]
  rfl

lemma tupleMultiset_cons {k : ℕ} (f : Fin (k + 1) → ℕ) :
    tupleMultiset f = f 0 ::ₘ tupleMultiset (fun i : Fin k ↦ f i.succ) := by
  rw [tupleMultiset_def, tupleMultiset_def, Fin.univ_succ, Finset.cons_val, Multiset.map_cons]
  congr 1
  simp [Finset.map_val, Function.comp_def]

lemma tupleMultiset_fin1 (f : Fin 1 → ℕ) : tupleMultiset f = {f 0} := by
  simp [tupleMultiset_def, Finset.univ_unique, Fin.default_eq_zero]

/-- Number of ordered tuples `f : Fin k → S` realizing a given multiset `m`. -/
def orderedCount (S : Finset ℕ) (k : ℕ) (m : Multiset ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k ↦ S)).filter (fun f ↦ tupleMultiset f = m)).card

lemma orderedCount_def (S : Finset ℕ) (k : ℕ) (m : Multiset ℕ) :
    orderedCount S k m =
      ((Fintype.piFinset (fun _ : Fin k ↦ S)).filter (fun f ↦ tupleMultiset f = m)).card :=
  rfl

private lemma orderedCount_zero (S : Finset ℕ) : orderedCount S 0 0 = 1 := by
  rw [orderedCount_def]
  have h : (Fintype.piFinset (fun _ : Fin 0 ↦ S)).filter (fun f ↦ tupleMultiset f = 0) =
      {Fin.elim0} := by
    ext f
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton, tupleMultiset_def,
      Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, and_true]
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _ i; exact Fin.elim0 i
  rw [h, Finset.card_singleton]

private lemma orderedCount_succ (S : Finset ℕ) (k : ℕ) (m : Multiset ℕ)
    (hS : ∀ x ∈ m, x ∈ S) :
    orderedCount S (k + 1) m = ∑ x ∈ m.toFinset, orderedCount S k (m.erase x) := by
  rw [orderedCount_def]
  have hmaps : ∀ f ∈ (Fintype.piFinset (fun _ : Fin (k + 1) ↦ S)).filter
      (fun f ↦ tupleMultiset f = m), f 0 ∈ m.toFinset := by
    intro f hf
    simp only [Finset.mem_filter] at hf
    rw [Multiset.mem_toFinset, ← hf.2, mem_tupleMultiset_iff]
    exact ⟨0, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [orderedCount_def]
  have hxm : x ∈ m := Multiset.mem_toFinset.mp hx
  have hxS : x ∈ S := hS x hxm
  refine Finset.card_bij (fun f _ ↦ fun i : Fin k ↦ f i.succ)
    (fun f hf ↦ ?_) (fun f₁ h₁ f₂ h₂ h ↦ ?_) (fun g hg ↦ ?_)
  · simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
    refine ⟨fun i ↦ hf.1.1 i.succ, ?_⟩
    have hcons := tupleMultiset_cons f
    rw [hf.1.2, hf.2] at hcons
    rw [hcons, Multiset.erase_cons_head]
  · simp only [Finset.mem_filter] at h₁ h₂
    funext i
    refine Fin.cases ?_ (fun j ↦ congrFun h j) i
    rw [h₁.2, h₂.2]
  · simp only [Finset.mem_filter, Fintype.mem_piFinset] at hg
    refine ⟨Fin.cons x g, ?_, by funext i; simp⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Fin.cons_zero, and_true]
    refine ⟨fun i ↦ Fin.cases hxS (fun j ↦ hg.1 j) i, ?_⟩
    rw [tupleMultiset_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, hg.2, Multiset.cons_erase hxm]

private lemma prod_factorial_erase (m : Multiset ℕ) {x : ℕ} (hx : x ∈ m) :
    ∏ y ∈ m.toFinset, (m.count y).factorial =
      m.count x * ∏ y ∈ (m.erase x).toFinset, ((m.erase x).count y).factorial := by
  have hcount_pos : 1 ≤ m.count x := Multiset.count_pos.mpr hx
  have hx_mem : x ∈ m.toFinset := Multiset.mem_toFinset.mpr hx
  rw [← Finset.mul_prod_erase m.toFinset _ hx_mem]
  have hfac : (m.count x).factorial = m.count x * (m.count x - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hcount_pos, Nat.factorial_succ]
    rw [Nat.sub_add_cancel hcount_pos]
  rw [hfac, mul_assoc]
  congr 1
  by_cases hmem : x ∈ m.erase x
  · have hx_er : x ∈ (m.erase x).toFinset := Multiset.mem_toFinset.mpr hmem
    rw [← Finset.mul_prod_erase (m.erase x).toFinset _ hx_er]
    rw [Multiset.count_erase_self]
    congr 1
    have hset : m.toFinset.erase x = (m.erase x).toFinset.erase x := by
      ext y
      simp only [Finset.mem_erase, Multiset.mem_toFinset]
      constructor
      · rintro ⟨hne, hy⟩; exact ⟨hne, (Multiset.mem_erase_of_ne hne).mpr hy⟩
      · rintro ⟨hne, hy⟩; exact ⟨hne, Multiset.mem_of_mem_erase hy⟩
    rw [hset]
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hy)]
  · have hcnt1 : m.count x = 1 := by
      have h0 : (m.erase x).count x = 0 := Multiset.count_eq_zero.mpr hmem
      rw [Multiset.count_erase_self] at h0
      omega
    rw [hcnt1, Nat.sub_self, Nat.factorial_zero, one_mul]
    have hset : m.toFinset.erase x = (m.erase x).toFinset := by
      ext y
      simp only [Finset.mem_erase, Multiset.mem_toFinset]
      constructor
      · rintro ⟨hne, hy⟩; exact (Multiset.mem_erase_of_ne hne).mpr hy
      · intro hy
        refine ⟨?_, Multiset.mem_of_mem_erase hy⟩
        rintro rfl
        exact hmem hy
    rw [hset]
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    have hne : y ≠ x := by
      rintro rfl
      exact hmem (Multiset.mem_toFinset.mp hy)
    rw [Multiset.count_erase_of_ne hne]

private lemma orderedCount_mul_prod_factorial (S : Finset ℕ) :
    ∀ (k : ℕ) (m : Multiset ℕ), (∀ x ∈ m, x ∈ S) → m.card = k →
      orderedCount S k m * (∏ x ∈ m.toFinset, (m.count x).factorial) = k.factorial
  | 0, m, _, hm => by
    rw [Multiset.card_eq_zero.mp hm, orderedCount_zero]
    simp
  | k + 1, m, hS, hm => by
    rw [orderedCount_succ S k m hS, Finset.sum_mul]
    have hterm :
        ∑ x ∈ m.toFinset,
          orderedCount S k (m.erase x) * (∏ y ∈ m.toFinset, (m.count y).factorial) =
        ∑ x ∈ m.toFinset, m.count x * k.factorial := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxm : x ∈ m := Multiset.mem_toFinset.mp hx
      rw [prod_factorial_erase m hxm]
      have hih := orderedCount_mul_prod_factorial S k (m.erase x)
        (fun y hy ↦ hS y (Multiset.mem_of_mem_erase hy))
        (by simp [Multiset.card_erase_of_mem hxm, hm])
      calc orderedCount S k (m.erase x) *
            (m.count x * ∏ y ∈ (m.erase x).toFinset, ((m.erase x).count y).factorial)
          = m.count x * (orderedCount S k (m.erase x) *
              ∏ y ∈ (m.erase x).toFinset, ((m.erase x).count y).factorial) := by ring
        _ = m.count x * k.factorial := by rw [hih]
    rw [hterm, ← Finset.sum_mul, Multiset.toFinset_sum_count_eq, hm, Nat.factorial_succ]

/-- Fiberwise reduction of tuple-pair counts to sums of products of `orderedCount`. -/
lemma card_filter_eq_sum_orderedCount {S : Finset ℕ} {p q : ℕ}
    {P : (Fin p → ℕ) × (Fin q → ℕ) → Prop} [DecidablePred P]
    (M : Finset (Multiset ℕ × Multiset ℕ))
    (hM : ∀ xy ∈ Fintype.piFinset (fun _ : Fin p ↦ S) ×ˢ Fintype.piFinset (fun _ : Fin q ↦ S),
      P xy ↔ (tupleMultiset xy.1, tupleMultiset xy.2) ∈ M) :
    ((Fintype.piFinset (fun _ : Fin p ↦ S) ×ˢ Fintype.piFinset (fun _ : Fin q ↦ S)).filter P).card =
      ∑ m ∈ M, orderedCount S p m.1 * orderedCount S q m.2 := by
  have hmaps : ∀ xy ∈ (Fintype.piFinset (fun _ : Fin p ↦ S) ×ˢ
      Fintype.piFinset (fun _ : Fin q ↦ S)).filter P,
      (tupleMultiset xy.1, tupleMultiset xy.2) ∈ M := by
    intro xy hxy
    simp only [Finset.mem_filter] at hxy
    exact (hM xy hxy.1).mp hxy.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [orderedCount_def, orderedCount_def, ← Finset.card_product]
  congr 1
  ext xy
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, _⟩, heq⟩
    obtain ⟨hm1, hm2⟩ := Prod.mk.inj heq
    exact ⟨⟨h1, hm1⟩, ⟨h2, hm2⟩⟩
  · rintro ⟨⟨h1, hm1⟩, ⟨h2, hm2⟩⟩
    exact ⟨⟨⟨h1, h2⟩, (hM xy (Finset.mem_product.mpr ⟨h1, h2⟩)).mpr
      (by simpa [hm1, hm2] using hm)⟩, Prod.ext hm1 hm2⟩

/-- General multinomial-quotient formula for `orderedCount`. -/
lemma orderedCount_eq_of_prod {S : Finset ℕ} {k r : ℕ} (d : ℕ) {m : Multiset ℕ}
    (hS : ∀ x ∈ m, x ∈ S) (hc : m.card = k)
    (hd : ∏ x ∈ m.toFinset, (m.count x).factorial = d)
    (hr : r * d = k.factorial) (hdpos : 0 < d) :
    orderedCount S k m = r := by
  have h := orderedCount_mul_prod_factorial S k m hS hc
  rw [hd] at h
  exact Nat.eq_of_mul_eq_mul_right hdpos (h.trans hr.symm)

lemma orderedCount_singleton {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) :
    orderedCount S 1 {a} = 1 :=
  orderedCount_eq_of_prod 1 (by simpa using ha) (by simp) (by simp) (by decide) (by decide)

lemma orderedCount_pair_eq {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) :
    orderedCount S 2 {a, a} = 1 :=
  orderedCount_eq_of_prod 2
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact ha)
    (by simp) (by simp [Multiset.toFinset_cons]) (by decide) (by decide)

lemma orderedCount_pair_ne {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    orderedCount S 2 {a, b} = 2 := by
  refine orderedCount_eq_of_prod 1
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, b} : Multiset ℕ).toFinset = {a, b} := by ext x; simp
  rw [htf, Finset.prod_pair hne]
  have hca : ({a, b} : Multiset ℕ).count a = 1 := by simp [Multiset.insert_eq_cons, hne]
  have hcb : ({a, b} : Multiset ℕ).count b = 1 := by simp [Multiset.insert_eq_cons, hne.symm]
  rw [hca, hcb]; decide

lemma orderedCount_triple_all_eq {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) :
    orderedCount S 3 {a, a, a} = 1 := by
  refine orderedCount_eq_of_prod 6
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact ha)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, a, a} : Multiset ℕ).toFinset = {a} := by ext x; simp
  rw [htf, Finset.prod_singleton]
  have hca : ({a, a, a} : Multiset ℕ).count a = 3 := by simp [Multiset.insert_eq_cons]
  rw [hca]; decide

lemma orderedCount_triple_two_eq {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    orderedCount S 3 {a, a, b} = 3 := by
  refine orderedCount_eq_of_prod 2
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, a, b} : Multiset ℕ).toFinset = {a, b} := by ext x; simp
  rw [htf, Finset.prod_pair hne]
  have hca : ({a, a, b} : Multiset ℕ).count a = 2 := by simp [Multiset.insert_eq_cons, hne]
  have hcb : ({a, a, b} : Multiset ℕ).count b = 1 := by simp [Multiset.insert_eq_cons, hne.symm]
  rw [hca, hcb]; decide

lemma orderedCount_triple_distinct {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orderedCount S 3 {a, b, c} = 6 := by
  refine orderedCount_eq_of_prod 1
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, b, c} : Multiset ℕ).toFinset = {a, b, c} := by ext x; simp
  rw [htf, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
  have hca : ({a, b, c} : Multiset ℕ).count a = 1 := by simp [Multiset.insert_eq_cons, hab, hac]
  have hcb : ({a, b, c} : Multiset ℕ).count b = 1 := by
    simp [Multiset.insert_eq_cons, hab.symm, hbc]
  have hcc : ({a, b, c} : Multiset ℕ).count c = 1 := by
    simp [Multiset.insert_eq_cons, hac.symm, hbc.symm]
  rw [hca, hcb, hcc]; decide

lemma orderedCount_quad_all_eq {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) :
    orderedCount S 4 {a, a, a, a} = 1 := by
  refine orderedCount_eq_of_prod 24
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact ha)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, a, a, a} : Multiset ℕ).toFinset = {a} := by ext x; simp
  rw [htf, Finset.prod_singleton]
  have hca : ({a, a, a, a} : Multiset ℕ).count a = 4 := by simp [Multiset.insert_eq_cons]
  rw [hca]; decide

lemma orderedCount_quad_three_one {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    orderedCount S 4 {a, a, a, b} = 4 := by
  refine orderedCount_eq_of_prod 6
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, a, a, b} : Multiset ℕ).toFinset = {a, b} := by ext x; simp
  rw [htf, Finset.prod_pair hne]
  have hca : ({a, a, a, b} : Multiset ℕ).count a = 3 := by simp [Multiset.insert_eq_cons, hne]
  have hcb : ({a, a, a, b} : Multiset ℕ).count b = 1 := by
    simp [Multiset.insert_eq_cons, hne.symm]
  rw [hca, hcb]; decide

lemma orderedCount_quad_two_one_one {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orderedCount S 4 {a, a, b, c} = 12 := by
  refine orderedCount_eq_of_prod 2
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, a, b, c} : Multiset ℕ).toFinset = {a, b, c} := by ext x; simp
  rw [htf, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
  have hca : ({a, a, b, c} : Multiset ℕ).count a = 2 := by
    simp [Multiset.insert_eq_cons, hab, hac]
  have hcb : ({a, a, b, c} : Multiset ℕ).count b = 1 := by
    simp [Multiset.insert_eq_cons, hab.symm, hbc]
  have hcc : ({a, a, b, c} : Multiset ℕ).count c = 1 := by
    simp [Multiset.insert_eq_cons, hac.symm, hbc.symm]
  rw [hca, hcb, hcc]; decide

lemma orderedCount_quad_distinct {S : Finset ℕ} {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    orderedCount S 4 {a, b, c, d} = 24 := by
  refine orderedCount_eq_of_prod 1
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, b, c, d} : Multiset ℕ).toFinset = {a, b, c, d} := by ext x; simp
  rw [htf, Finset.prod_insert (by simp [hab, hac, had]),
    Finset.prod_insert (by simp [hbc, hbd]), Finset.prod_pair hcd]
  have hca : ({a, b, c, d} : Multiset ℕ).count a = 1 := by
    simp [Multiset.insert_eq_cons, hab, hac, had]
  have hcb : ({a, b, c, d} : Multiset ℕ).count b = 1 := by
    simp [Multiset.insert_eq_cons, hab.symm, hbc, hbd]
  have hcc : ({a, b, c, d} : Multiset ℕ).count c = 1 := by
    simp [Multiset.insert_eq_cons, hac.symm, hbc.symm, hcd]
  have hcd' : ({a, b, c, d} : Multiset ℕ).count d = 1 := by
    simp [Multiset.insert_eq_cons, had.symm, hbd.symm, hcd.symm]
  rw [hca, hcb, hcc, hcd']; decide

/-! ### Power-of-2 multiset classification engine -/

lemma exists_lt_of_not_dvd_pow2_sum {u : Multiset ℕ} {d : ℕ}
    (hd : ¬ 2 ^ d ∣ (u.map (2 ^ ·)).sum) :
    ∃ x ∈ u, x < d := by
  by_contra h
  push Not at h
  apply hd
  refine Multiset.dvd_sum fun y hy ↦ ?_
  rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact Nat.pow_dvd_pow 2 (h x hx)

lemma not_pow2_between {a b c : ℕ} (h1 : 2 ^ a < b) (h2 : b < 2 ^ (a + 1)) :
    b ≠ 2 ^ c := by
  rintro rfl
  have hlt1 : a < c := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h1
  have hlt2 : c < a + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
  omega

lemma pow2_pair_eq_iff {a b c d : ℕ} :
    2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    wlog hab : a ≤ b generalizing a b c d
    · have := this (by omega : 2 ^ b + 2 ^ a = 2 ^ c + 2 ^ d) (by omega)
      tauto
    wlog hcd : c ≤ d generalizing a b c d
    · have := this (by omega : 2 ^ a + 2 ^ b = 2 ^ d + 2 ^ c) hab (by omega)
      tauto
    have hbd : b = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
        have h2 : 2 ^ (b + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hlt
        have h3 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
        have hpos : 0 < 2 ^ c := by positivity
        omega
      · have h1 : 2 ^ c ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hcd
        have h2 : 2 ^ (d + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hgt
        have h3 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        have hpos : 0 < 2 ^ a := by positivity
        omega
    subst hbd
    have hac : a = c := Nat.pow_right_injective (by omega : 2 ≤ 2) (by omega : 2 ^ a = 2 ^ c)
    exact Or.inl ⟨hac, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

lemma multiset_pow2_sum_eq_pow2_step {s : Multiset ℕ} {M : ℕ}
    (hs : 2 ≤ s.card) (hsum : (s.map (2 ^ ·)).sum = 2 ^ M) :
    ∃ a u, (∀ x ∈ u, a ≤ x) ∧ s = a ::ₘ a ::ₘ u ∧
      (((a + 1) ::ₘ u).map (2 ^ ·)).sum = 2 ^ M := by
  have hne : s.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    rw [h0] at hs
    simp at hs
  let a := s.toFinset.min' hne
  have ha_mem : a ∈ s := Multiset.mem_toFinset.mp (Finset.min'_mem s.toFinset hne)
  have ha_le : ∀ x ∈ s, a ≤ x := fun x hx ↦
    Finset.min'_le s.toFinset x (Multiset.mem_toFinset.mpr hx)
  let t := s.erase a
  have hst : a ::ₘ t = s := Multiset.cons_erase ha_mem
  have ht_card : 1 ≤ t.card := by
    have := congrArg Multiset.card hst
    simp at this
    omega
  have ht_pos : 0 < (t.map (2 ^ ·)).sum := by
    obtain ⟨b, hb⟩ : ∃ b, b ∈ t := Multiset.card_pos_iff_exists_mem.mp (by omega)
    have hle : 2 ^ b ≤ (t.map (2 ^ ·)).sum :=
      Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hb)
    have : 0 < 2 ^ b := by positivity
    omega
  have hsum_t : 2 ^ a + (t.map (2 ^ ·)).sum = 2 ^ M := by
    rw [← hsum, ← hst, Multiset.map_cons, Multiset.sum_cons]
  have ha_lt_M : a < M :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega : 2 ^ a < 2 ^ M)
  have hdvd_M : 2 ^ (a + 1) ∣ 2 ^ M := Nat.pow_dvd_pow 2 ha_lt_M
  have hnot_dvd_t : ¬ 2 ^ (a + 1) ∣ (t.map (2 ^ ·)).sum := by
    intro hdvd_t
    have hdvd_a : 2 ^ (a + 1) ∣ 2 ^ a := (Nat.dvd_add_left hdvd_t).mp (hsum_t ▸ hdvd_M)
    have hle := Nat.le_of_dvd (by positivity) hdvd_a
    have hlt : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self a)
    omega
  obtain ⟨x, hxt, hxlt⟩ := exists_lt_of_not_dvd_pow2_sum hnot_dvd_t
  have hxa : x = a := by
    have hle := ha_le x (Multiset.mem_of_mem_erase hxt)
    omega
  subst hxa
  refine ⟨a, t.erase a,
    fun y hy ↦ ha_le y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy)), ?_, ?_⟩
  · rw [Multiset.cons_erase hxt, hst]
  · have hte : a ::ₘ t.erase a = t := Multiset.cons_erase hxt
    rw [Multiset.map_cons, Multiset.sum_cons]
    have hsum_u : 2 ^ a + ((t.erase a).map (2 ^ ·)).sum = (t.map (2 ^ ·)).sum := by
      conv_rhs => rw [← hte]
      rw [Multiset.map_cons, Multiset.sum_cons]
    have hpow : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [pow_succ]; ring
    omega

lemma multiset_of_merge {x : ℕ} {s u t w : Multiset ℕ}
    (hs : s = x ::ₘ x ::ₘ u) (ht : (x + 1) ::ₘ u = t)
    (heq : w + {x + 1} = t + {x, x}) : s = w := by
  apply add_right_cancel (b := ({x + 1} : Multiset ℕ))
  rw [heq, ← ht, hs]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  ac_rfl

lemma le_of_mem_cons_ge {a b : ℕ} {u : Multiset ℕ}
    (hle : ∀ x ∈ u, a ≤ x) (hb : b ∈ (a + 1) ::ₘ u) : a ≤ b := by
  rcases Multiset.mem_cons.mp hb with rfl | h
  · omega
  · exact hle b h

lemma card_cons_of_double_cons {a k : ℕ} {s u : Multiset ℕ}
    (hc : s.card = k + 2) (hs : s = a ::ₘ a ::ₘ u) : ((a + 1) ::ₘ u).card = k + 1 := by
  have := congrArg Multiset.card hs
  simp only [Multiset.card_cons] at this ⊢
  omega

lemma multiset_pow2_sum_card1 {s : Multiset ℕ} {M : ℕ}
    (hc : s.card = 1) (hsum : (s.map (2 ^ ·)).sum = 2 ^ M) :
    s = {M} := by
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc
  simp only [Multiset.map_singleton, Multiset.sum_singleton] at hsum
  have ha : a = M := Nat.pow_right_injective (by omega : 2 ≤ 2) hsum
  rw [ha]

lemma multiset_pow2_sum_card2 {s : Multiset ℕ} {M : ℕ}
    (hc : s.card = 2) (hsum : (s.map (2 ^ ·)).sum = 2 ^ M) :
    ∃ a, s = {a, a} ∧ M = a + 1 := by
  obtain ⟨a, u, _, hs, hsum'⟩ := multiset_pow2_sum_eq_pow2_step (by omega) hsum
  have h1 := multiset_pow2_sum_card1 (card_cons_of_double_cons hc hs) hsum'
  have hM : a + 1 = M := by
    have := h1 ▸ Multiset.mem_cons_self (a + 1) u
    simpa using this
  refine ⟨a, multiset_of_merge hs h1 ?_, hM.symm⟩
  rw [hM]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

lemma multiset_pow2_sum_card3 {s : Multiset ℕ} {M : ℕ}
    (hc : s.card = 3) (hsum : (s.map (2 ^ ·)).sum = 2 ^ M) :
    ∃ a, s = {a + 1, a, a} ∧ M = a + 2 := by
  obtain ⟨a, u, _, hs, hsum'⟩ := multiset_pow2_sum_eq_pow2_step (by omega) hsum
  obtain ⟨b, hb, hM⟩ := multiset_pow2_sum_card2 (card_cons_of_double_cons hc hs) hsum'
  have hmem : a + 1 ∈ ({b, b} : Multiset ℕ) := hb ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  have hba : b = a + 1 := by omega
  subst hba
  refine ⟨a, multiset_of_merge hs hb ?_, by omega⟩
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

lemma multiset_pow2_sum_card4 {s : Multiset ℕ} {M : ℕ}
    (hc : s.card = 4) (hsum : (s.map (2 ^ ·)).sum = 2 ^ M) :
    ∃ a, (s = {a, a, a, a} ∧ M = a + 2) ∨ (s = {a + 2, a + 1, a, a} ∧ M = a + 3) := by
  obtain ⟨a, u, _, hs, hsum'⟩ := multiset_pow2_sum_eq_pow2_step (by omega) hsum
  obtain ⟨b, hb, hM⟩ := multiset_pow2_sum_card3 (card_cons_of_double_cons hc hs) hsum'
  have hmem : a + 1 ∈ ({b + 1, b, b} : Multiset ℕ) := hb ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  have hcases : b = a ∨ b = a + 1 := by omega
  rcases hcases with hba | rfl
  · rw [hba] at hb hM
    refine ⟨a, Or.inl ⟨multiset_of_merge hs hb ?_, by omega⟩⟩
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · refine ⟨a, Or.inr ⟨multiset_of_merge hs hb ?_, by omega⟩⟩
    simp only [add_assoc, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

end Papers.arxiv_2512_15501
