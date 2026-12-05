module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications", arXiv:2502.01875
   (v1), https://arxiv.org/abs/2502.01875. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01875.OverpartitionPairs

/-!
# The Restricted Overpartition-Pair Subclass $A(n)$ (Definition 3)

Combinatorial formalization of the restricted overpartition-pair subclass $A(n)$,
the parity-refined counts $A_0(n), A_1(n), A'(n)$ and $A_2(n), A_3(n), A''(n)$, the weighted
bijective decomposition at `n + 1`, and the concrete $n = 5$ enumerations (including the
refutation of the misprinted 14th entry at `main.tex:237`) from George E. Andrews and
Mohamed El Bachraoui, *On a formula of the $q$-series ${}_{2k+4}\phi_{2k+3}$ and its applications*
(`main.tex`, arXiv:2502.01875v1, lines 198--252).

## Main declarations

* Definition 3: `Papers.arxiv_2502_01875.IsPairA`,
  `Papers.arxiv_2502_01875.pairsA`, `Papers.arxiv_2502_01875.countA`,
  `Papers.arxiv_2502_01875.nonOverlinedCard`, `Papers.arxiv_2502_01875.totalPartsCard`,
  `Papers.arxiv_2502_01875.pairsA0`, `Papers.arxiv_2502_01875.pairsA1`,
  `Papers.arxiv_2502_01875.countA0`, `Papers.arxiv_2502_01875.countA1`,
  `Papers.arxiv_2502_01875.countA'`, `Papers.arxiv_2502_01875.pairsA2`,
  `Papers.arxiv_2502_01875.pairsA3`, `Papers.arxiv_2502_01875.countA2`,
  `Papers.arxiv_2502_01875.countA3`, `Papers.arxiv_2502_01875.countA''`,
  `Papers.arxiv_2502_01875.countA0_add_countA1`, `Papers.arxiv_2502_01875.countA2_add_countA3`.
* Structural decomposition: `Papers.arxiv_2502_01875.mulThreeBoundedFinset`,
  `Papers.arxiv_2502_01875.countA'_eq_sum`, `Papers.arxiv_2502_01875.countA''_eq_sum`,
  `Papers.arxiv_2502_01875.mul_neg_one_pairA`, and
  `Papers.arxiv_2502_01875.sum_pairsA_succ_weight`.
* Concrete $n = 5$ enumerations (`main.tex:228--252`):
  `Papers.arxiv_2502_01875.countA_five`, `Papers.arxiv_2502_01875.countA0_five`,
  `Papers.arxiv_2502_01875.countA1_five`, `Papers.arxiv_2502_01875.countA'_five`,
  `Papers.arxiv_2502_01875.countA2_five`, `Papers.arxiv_2502_01875.countA3_five`,
  `Papers.arxiv_2502_01875.countA''_five`, `Papers.arxiv_2502_01875.pairA_witness_five`,
  `Papers.arxiv_2502_01875.isPairA_witness_five`,
  `Papers.arxiv_2502_01875.def3_line_237_misprint_witness`,
  `Papers.arxiv_2502_01875.not_isPairA_def3_line_237_misprint_witness`, and
  `Papers.arxiv_2502_01875.exists_isPairA_and_not_five`.

## Source correspondence

* `main.tex`, Section 1:
  - Definition 3 (`\label{def A}`, lines 198--205 and 216--220).
  - Concrete example $n = 5$ (lines 228--252).

## Formalization Notes

* `main.tex:237`: lists `((\bar{2}, \bar{1}), (2))` as the 14th entry of $A(5)$ (refuted in
  `Papers.arxiv_2502_01875.not_isPairA_def3_line_237_misprint_witness`); the intended 14th
  entry is `((2, \bar{1}), (\bar{2}))` (`Papers.arxiv_2502_01875.pairA_witness_five`), while
  `((\bar{2}, \bar{1}), (\bar{2}))` already appears as the 13th entry on line 236 and in $A_0(5)$
  on line 243.
-/

public section

namespace Papers.arxiv_2502_01875

open Nat.Partition (IsOverpartition)

/-! ### Definition 3: Predicate, Sets, and Parity-Refined Counts -/

section DefinitionThreeDefs

/-- Predicate characterizing overpartition pairs counted by $A(n)$. -/
@[expose] def IsPairA {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) : Prop :=
  IsDistinctOverpartitionPair x ∧ ∃ hne : x.2.1.1.parts.toFinset.Nonempty,
    let s := x.2.1.1.parts.toFinset.min' hne
    s ∈ x.2.1.2 ∧ (∀ a ∈ x.2.2.2, s < a) ∧ ∀ a ∈ x.2.2.1.parts - x.2.2.2.val, 3 ∣ a ∧ a < 3 * s

/-- Defining characterization of `IsPairA`. -/
theorem IsPairA_def {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :
    IsPairA x ↔ IsDistinctOverpartitionPair x ∧ ∃ hne : x.2.1.1.parts.toFinset.Nonempty,
      let s := x.2.1.1.parts.toFinset.min' hne; s ∈ x.2.1.2 ∧ (∀ a ∈ x.2.2.2, s < a) ∧
        ∀ a ∈ x.2.2.1.parts - x.2.2.2.val, 3 ∣ a ∧ a < 3 * s := Iff.rfl

/-- Simp characterization of `IsPairA`. -/
@[simp, grind =] theorem isPairA_iff {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} :
    IsPairA x ↔ IsDistinctOverpartitionPair x ∧ ∃ hne : x.2.1.1.parts.toFinset.Nonempty,
      let s := x.2.1.1.parts.toFinset.min' hne; s ∈ x.2.1.2 ∧ (∀ a ∈ x.2.2.2, s < a) ∧
        ∀ a ∈ x.2.2.1.parts - x.2.2.2.val, 3 ∣ a ∧ a < 3 * s := Iff.rfl

/-- Decidability of `IsPairA`. -/
instance instDecidableIsPairA {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :
    Decidable (IsPairA x) :=
  decidable_of_iff (IsDistinctOverpartitionPair x ∧
    if hne : x.2.1.1.parts.toFinset.Nonempty then let s := x.2.1.1.parts.toFinset.min' hne
      s ∈ x.2.1.2 ∧ (∀ a ∈ x.2.2.2, s < a) ∧ ∀ a ∈ x.2.2.1.parts - x.2.2.2.val, 3 ∣ a ∧ a < 3 * s
    else False)
    (and_congr_right fun _ ↦ by by_cases hne : x.2.1.1.parts.toFinset.Nonempty <;> simp [hne])

/-- Finite set of overpartition pairs of `n` satisfying `IsPairA`. -/
@[expose] def pairsA (n : ℕ) : Finset ((k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :=
  (distinctOverpartitionPairs n).filter IsPairA

/-- Defining formula for `pairsA`. -/
theorem pairsA_def (n : ℕ) : pairsA n = (distinctOverpartitionPairs n).filter IsPairA := rfl

/-- Membership characterization for `pairsA`. -/
@[simp, grind =] theorem mem_pairsA {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} :
    x ∈ pairsA n ↔ IsPairA x := by simp [pairsA_def]

/-- Counting function $A(n)$ (`\label{def A}`, `main.tex:199`). -/
@[expose] def countA (n : ℕ) : ℕ := (pairsA n).card

/-- Defining formula for `countA`. -/
theorem countA_def (n : ℕ) : countA n = (pairsA n).card := rfl

/-- Total number of non-overlined parts in an overpartition pair. -/
@[expose] def nonOverlinedCard {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) : ℕ :=
  (x.2.1.1.parts - x.2.1.2.val).card + (x.2.2.1.parts - x.2.2.2.val).card

/-- Defining formula for `nonOverlinedCard`. -/
theorem nonOverlinedCard_def {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :
    nonOverlinedCard x =
      (x.2.1.1.parts - x.2.1.2.val).card + (x.2.2.1.parts - x.2.2.2.val).card := rfl

/-- Total number of parts in an overpartition pair. -/
@[expose] def totalPartsCard {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) : ℕ :=
  x.2.1.1.parts.card + x.2.2.1.parts.card

/-- Defining formula for `totalPartsCard`. -/
theorem totalPartsCard_def {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :
    totalPartsCard x = x.2.1.1.parts.card + x.2.2.1.parts.card := rfl

/-- Pairs in `pairsA n` with evenly many non-overlined parts ($A_0(n)$). -/
@[expose] def pairsA0 (n : ℕ) : Finset ((k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :=
  (pairsA n).filter fun x ↦ Even (nonOverlinedCard x)

/-- Defining formula for `pairsA0`. -/
theorem pairsA0_def (n : ℕ) :
    pairsA0 n = (pairsA n).filter fun x ↦ Even (nonOverlinedCard x) := rfl

/-- Membership characterization for `pairsA0`. -/
@[simp, grind =] theorem mem_pairsA0 {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} :
    x ∈ pairsA0 n ↔ IsPairA x ∧ Even (nonOverlinedCard x) := by simp [pairsA0_def]

/-- Pairs in `pairsA n` with oddly many non-overlined parts ($A_1(n)$). -/
@[expose] def pairsA1 (n : ℕ) : Finset ((k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :=
  (pairsA n).filter fun x ↦ Odd (nonOverlinedCard x)

/-- Defining formula for `pairsA1`. -/
theorem pairsA1_def (n : ℕ) :
    pairsA1 n = (pairsA n).filter fun x ↦ Odd (nonOverlinedCard x) := rfl

/-- Membership characterization for `pairsA1`. -/
@[simp, grind =] theorem mem_pairsA1 {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} :
    x ∈ pairsA1 n ↔ IsPairA x ∧ Odd (nonOverlinedCard x) := by simp [pairsA1_def]

/-- Counting function $A_0(n)$ (`main.tex:202`). -/
@[expose] def countA0 (n : ℕ) : ℕ := (pairsA0 n).card

/-- Defining formula for `countA0`. -/
theorem countA0_def (n : ℕ) : countA0 n = (pairsA0 n).card := rfl

/-- Counting function $A_1(n)$ (`main.tex:202`). -/
@[expose] def countA1 (n : ℕ) : ℕ := (pairsA1 n).card

/-- Defining formula for `countA1`. -/
theorem countA1_def (n : ℕ) : countA1 n = (pairsA1 n).card := rfl

/-- Signed difference $A'(n) = A_0(n) - A_1(n)$ (`main.tex:205`). -/
@[expose] def countA' (n : ℕ) : ℤ := (countA0 n : ℤ) - (countA1 n : ℤ)

/-- Defining formula for `countA'`. -/
theorem countA'_def (n : ℕ) : countA' n = (countA0 n : ℤ) - (countA1 n : ℤ) := rfl

/-- Pairs in `pairsA n` with evenly many parts in total ($A_2(n)$). -/
@[expose] def pairsA2 (n : ℕ) : Finset ((k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :=
  (pairsA n).filter fun x ↦ Even (totalPartsCard x)

/-- Defining formula for `pairsA2`. -/
theorem pairsA2_def (n : ℕ) :
    pairsA2 n = (pairsA n).filter fun x ↦ Even (totalPartsCard x) := rfl

/-- Membership characterization for `pairsA2`. -/
@[simp, grind =] theorem mem_pairsA2 {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} :
    x ∈ pairsA2 n ↔ IsPairA x ∧ Even (totalPartsCard x) := by simp [pairsA2_def]

/-- Pairs in `pairsA n` with oddly many parts in total ($A_3(n)$). -/
@[expose] def pairsA3 (n : ℕ) : Finset ((k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :=
  (pairsA n).filter fun x ↦ Odd (totalPartsCard x)

/-- Defining formula for `pairsA3`. -/
theorem pairsA3_def (n : ℕ) :
    pairsA3 n = (pairsA n).filter fun x ↦ Odd (totalPartsCard x) := rfl

/-- Membership characterization for `pairsA3`. -/
@[simp, grind =] theorem mem_pairsA3 {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} :
    x ∈ pairsA3 n ↔ IsPairA x ∧ Odd (totalPartsCard x) := by simp [pairsA3_def]

/-- Counting function $A_2(n)$ (`main.tex:216`). -/
@[expose] def countA2 (n : ℕ) : ℕ := (pairsA2 n).card

/-- Defining formula for `countA2`. -/
theorem countA2_def (n : ℕ) : countA2 n = (pairsA2 n).card := rfl

/-- Counting function $A_3(n)$ (`main.tex:216`). -/
@[expose] def countA3 (n : ℕ) : ℕ := (pairsA3 n).card

/-- Defining formula for `countA3`. -/
theorem countA3_def (n : ℕ) : countA3 n = (pairsA3 n).card := rfl

/-- Signed difference $A''(n) = A_3(n) - A_2(n)$ (`main.tex:219`). -/
@[expose] def countA'' (n : ℕ) : ℤ := (countA3 n : ℤ) - (countA2 n : ℤ)

/-- Defining formula for `countA''`. -/
theorem countA''_def (n : ℕ) : countA'' n = (countA3 n : ℤ) - (countA2 n : ℤ) := rfl

/-- Partition of $A(n)$ into $A_0(n) + A_1(n)$. -/
theorem countA0_add_countA1 (n : ℕ) : countA0 n + countA1 n = countA n := by
  rw [countA0_def, countA1_def, countA_def, pairsA0_def, pairsA1_def,
    Finset.filter_congr (s := pairsA n) fun _ _ ↦ Nat.not_even_iff_odd.symm,
    Finset.card_filter_add_card_filter_not]

/-- Partition of $A(n)$ into $A_2(n) + A_3(n)$. -/
theorem countA2_add_countA3 (n : ℕ) : countA2 n + countA3 n = countA n := by
  rw [countA2_def, countA3_def, countA_def, pairsA2_def, pairsA3_def,
    Finset.filter_congr (s := pairsA n) fun _ _ ↦ Nat.not_even_iff_odd.symm,
    Finset.card_filter_add_card_filter_not]

/-- Vanishing at `0`: `countA 0 = 0`. -/
@[simp] theorem countA_zero : countA 0 = 0 := by decide

/-- Vanishing at `0`: `countA' 0 = 0`. -/
@[simp] theorem countA'_zero : countA' 0 = 0 := by decide

/-- Vanishing at `0`: `countA'' 0 = 0`. -/
@[simp] theorem countA''_zero : countA'' 0 = 0 := by decide

end DefinitionThreeDefs

/-! ### Weighted Bijective Decomposition and $n = 5$ Enumerations -/

section DecompositionAndWitnesses

private lemma card_filter_sub_eq_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    ((s.filter (Even <| f ·)).card : ℤ) - (s.filter (Odd <| f ·)).card =
      ∑ x ∈ s, (-1 : ℤ) ^ f x := by
  have hs := (Finset.sum_filter_add_sum_filter_not s
    (Even <| f ·) (fun x ↦ (-1 : ℤ) ^ f x)).symm
  have h0 : (∑ x ∈ s.filter (Even <| f ·), (-1 : ℤ) ^ f x) = (s.filter (Even <| f ·)).card :=
    (Finset.sum_congr rfl fun _ hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow).trans (by simp)
  have h1 : (∑ x ∈ s.filter (Odd <| f ·), (-1 : ℤ) ^ f x) = -(s.filter (Odd <| f ·)).card :=
    (Finset.sum_congr rfl fun _ hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow).trans (by simp)
  rw [Finset.filter_congr (s := s) fun _ _ ↦ Nat.not_even_iff_odd, h0, h1] at hs
  linarith

/-- Signed-sum expression `countA' n = ∑ x ∈ pairsA n, (-1) ^ nonOverlinedCard x`. -/
theorem countA'_eq_sum (n : ℕ) :
    countA' n = ∑ x ∈ pairsA n, (-1 : ℤ) ^ nonOverlinedCard x := by
  rw [countA'_def, countA0_def, countA1_def, pairsA0_def, pairsA1_def]
  exact card_filter_sub_eq_sum (pairsA n) nonOverlinedCard

/-- Signed-sum expression `countA'' n = ∑ x ∈ pairsA n, -((-1) ^ totalPartsCard x)`. -/
theorem countA''_eq_sum (n : ℕ) :
    countA'' n = ∑ x ∈ pairsA n, -((-1 : ℤ) ^ totalPartsCard x) := by
  rw [countA''_def, countA3_def, countA2_def, pairsA3_def, pairsA2_def, Finset.sum_neg_distrib,
    ← card_filter_sub_eq_sum (pairsA n) totalPartsCard]
  ring

private lemma overpartition_val_le {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (h : IsOverpartition p S) : S.val ≤ p.parts :=
  (Multiset.le_iff_subset S.nodup).mpr fun _ ha ↦ Multiset.mem_toFinset.mp (h ha)

/-- Part-count decomposition for pairs satisfying `IsPairA`:
`(x.2.1.2.card - 1) + (x.2.1.1.parts - x.2.1.2.val).card + x.2.2.2.card +
  (x.2.2.1.parts - x.2.2.2.val).card + 1 = totalPartsCard x`. -/
theorem mul_neg_one_pairA {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} (hx : IsPairA x) :
    (x.2.1.2.card - 1) + (x.2.1.1.parts - x.2.1.2.val).card + x.2.2.2.card +
      (x.2.2.1.parts - x.2.2.2.val).card + 1 = totalPartsCard x := by
  obtain ⟨_, hs_mem, _⟩ := hx.2
  have := Finset.card_pos.mpr ⟨_, hs_mem⟩
  have h1 := congrArg Multiset.card (Multiset.sub_add_cancel (overpartition_val_le hx.1.1.1))
  have h2 := congrArg Multiset.card (Multiset.sub_add_cancel (overpartition_val_le hx.1.2.1))
  simp only [Multiset.card_add, Finset.card_val] at h1 h2
  rw [totalPartsCard_def]
  omega

/-- Finite subsets of `Finset.Icc 1 m` whose `3`-multiples sum to `k`. -/
@[expose] def mulThreeBoundedFinset (m k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).powerset.filter fun V ↦ 3 * ∑ j ∈ V, j = k

/-- Defining formula for `Papers.arxiv_2502_01875.mulThreeBoundedFinset`. -/
theorem mulThreeBoundedFinset_def (m k : ℕ) :
    mulThreeBoundedFinset m k = (Finset.Icc 1 m).powerset.filter fun V ↦ 3 * ∑ j ∈ V, j = k := rfl

/-- Membership characterization for `Papers.arxiv_2502_01875.mulThreeBoundedFinset`. -/
@[simp, grind =] theorem mem_mulThreeBoundedFinset {m k : ℕ} {V : Finset ℕ} :
    V ∈ mulThreeBoundedFinset m k ↔ (∀ j ∈ V, 1 ≤ j ∧ j ≤ m) ∧ 3 * ∑ j ∈ V, j = k := by
  simp [mulThreeBoundedFinset_def, Finset.subset_iff]

private lemma sum_antidiagonal_fib {α β R : Type*} [CommSemiring R] (s : Finset α) (t : Finset β)
    (f : α → ℕ) (g : β → ℕ) (u : α → R) (v : β → R) (n : ℕ) :
    (∑ kl ∈ Finset.antidiagonal n, (∑ x ∈ s.filter (f · = kl.1), u x) *
      (∑ y ∈ t.filter (g · = kl.2), v y)) =
    ∑ p ∈ (s ×ˢ t).filter (fun p ↦ f p.1 + g p.2 = n), u p.1 * v p.2 := by
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (s := (s ×ˢ t).filter (fun p ↦ f p.1 + g p.2 = n))
    (t := Finset.antidiagonal n) (g := fun p ↦ (f p.1, g p.2))
    (fun _ hp ↦ Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hkl' := Finset.mem_antidiagonal.mp hkl
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr (by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
    exact ⟨fun ⟨⟨⟨ha, hb⟩, _⟩, h⟩ ↦ ⟨⟨ha, h.1⟩, ⟨hb, h.2⟩⟩,
      fun ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩ ↦ ⟨⟨⟨ha, hb⟩, by omega⟩, h1, h2⟩⟩) fun _ _ ↦ rfl

private lemma sum_finset_eq_val_sum (T : Finset ℕ) : ∑ a ∈ T, a = T.val.sum := by
  rw [Finset.sum, Multiset.map_id']

private lemma overpartition_sum_eq {k : ℕ} {p : Nat.Partition k} {S : Finset ℕ}
    (h : IsDistinctOverpartition p S) :
    (∑ a ∈ S, a) + ∑ a ∈ (p.parts - S.val).toFinset, a = k := by
  rw [sum_finset_eq_val_sum, sum_finset_eq_val_sum, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr h.2, ← Multiset.sum_add, add_comm S.val _,
    Multiset.sub_add_cancel (overpartition_val_le h.1), p.parts_sum]

private abbrev OPair (n : ℕ) :=
  (k : Fin (n + 1)) × (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)

private lemma pairsA_mem_ext {n : ℕ} {x y : OPair n} (hk : x.1.1 = y.1.1)
    (hp1 : x.2.1.1.parts = y.2.1.1.parts) (hS1 : x.2.1.2 = y.2.1.2)
    (hp2 : x.2.2.1.parts = y.2.2.1.parts) (hS2 : x.2.2.2 = y.2.2.2) : x = y := by
  rcases x with ⟨k, ⟨p1, S1⟩, ⟨p2, S2⟩⟩; rcases y with ⟨k', ⟨p1', S1'⟩, ⟨p2', S2'⟩⟩
  dsimp at hk hp1 hS1 hp2 hS2; obtain rfl := Fin.ext hk; subst hS1 hS2
  obtain rfl := Nat.Partition.ext hp1; obtain rfl := Nat.Partition.ext hp2; rfl

private abbrev TupleA := ℕ × (Finset ℕ × Finset ℕ) × (Finset ℕ × Finset ℕ)

private def tupleSetA (N : ℕ) : Finset TupleA :=
  let P := (Finset.Icc 1 (N + 1)).powerset
  (Finset.range (N + 1) ×ˢ (P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun y ↦
    (∀ a ∈ y.2.1.1, y.1 + 2 ≤ a) ∧ (∀ a ∈ y.2.1.2, y.1 + 1 ≤ a) ∧
    (∀ a ∈ y.2.2.1, y.1 + 2 ≤ a) ∧ (∀ j ∈ y.2.2.2, 1 ≤ j ∧ j ≤ y.1) ∧
    y.1 + (∑ a ∈ y.2.1.1, a) + (∑ a ∈ y.2.1.2, a) + (∑ a ∈ y.2.2.1, a) +
      3 * (∑ j ∈ y.2.2.2, j) = N

private noncomputable def tupleOfPairA {N : ℕ} (x : OPair (N + 1)) (hx : x ∈ pairsA (N + 1)) :
    TupleA :=
  let s := x.2.1.1.parts.toFinset.min' (mem_pairsA.mp hx).2.choose
  (s - 1, (x.2.1.2.erase s, (x.2.1.1.parts - x.2.1.2.val).toFinset),
    (x.2.2.2, (x.2.2.1.parts - x.2.2.2.val).toFinset.image (· / 3)))

private def pairOfTupleA {N : ℕ} (y : TupleA) (hy : y ∈ tupleSetA N) : OPair (N + 1) :=
  have hyf := (Finset.mem_filter.mp hy).2
  let k : Fin (N + 2) := ⟨y.1 + 1 + ∑ a ∈ y.2.1.1, a + ∑ a ∈ y.2.1.2, a, by omega⟩
  ⟨k, (⟨(insert (y.1 + 1) y.2.1.1).val + y.2.1.2.val, fun {a} ha ↦ (Multiset.mem_add.mp ha).elim
    (fun h ↦ (Finset.mem_insert.mp h).elim (· ▸ Nat.succ_pos y.1) fun h' ↦ by
      have := hyf.1 a h'; omega) (fun h ↦ by have := hyf.2.1 a h; omega), by
    rw [Multiset.sum_add, ← sum_finset_eq_val_sum, Finset.sum_insert fun h ↦ by
      have := hyf.1 (y.1 + 1) h; omega, ← sum_finset_eq_val_sum]⟩, insert (y.1 + 1) y.2.1.1),
   (⟨y.2.2.1.val + (y.2.2.2.image (3 * ·)).val, fun {a} ha ↦ (Multiset.mem_add.mp ha).elim
    (fun h ↦ by have := hyf.2.2.1 a h; omega) (fun h ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp h)
      have := (hyf.2.2.2.1 j hj).1; omega), by
    rw [Multiset.sum_add, ← sum_finset_eq_val_sum, ← sum_finset_eq_val_sum, Finset.sum_image
      (fun _ _ _ _ h ↦ by omega), ← Finset.mul_sum]; dsimp [k]; omega⟩, y.2.2.1)⟩

private lemma pairOfTupleA_min' {N : ℕ} (y : TupleA) (hy : y ∈ tupleSetA N)
    (hne : (pairOfTupleA y hy).2.1.1.parts.toFinset.Nonempty) :
    (pairOfTupleA y hy).2.1.1.parts.toFinset.min' hne = y.1 + 1 := by
  have hyf := (Finset.mem_filter.mp hy).2
  refine (Finset.min'_eq_iff _ hne (y.1 + 1)).mpr ⟨Multiset.mem_toFinset.mpr
    (Multiset.mem_add.mpr (Or.inl (Finset.mem_insert_self _ _))), fun a ha ↦ ?_⟩
  rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with h | h
  · rcases Finset.mem_insert.mp h with rfl | h' <;> [exact le_rfl; (have := hyf.1 a h'; omega)]
  · exact hyf.2.1 a h

private lemma pairOfTupleA_mem {N : ℕ} (y : TupleA) (hy : y ∈ tupleSetA N) :
    pairOfTupleA y hy ∈ pairsA (N + 1) := by
  have hyf := (Finset.mem_filter.mp hy).2
  have hne : (pairOfTupleA y hy).2.1.1.parts.toFinset.Nonempty := ⟨y.1 + 1,
    Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl (Finset.mem_insert_self _ _)))⟩
  refine mem_pairsA.mpr ⟨⟨⟨fun _ ha ↦ Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr
    (Or.inl ha)), by dsimp [pairOfTupleA]; rw [add_tsub_cancel_left]; exact y.2.1.2.nodup⟩,
    ⟨fun _ ha ↦ Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha)),
    by dsimp [pairOfTupleA]; rw [add_tsub_cancel_left]; exact (y.2.2.2.image _).nodup⟩⟩,
    hne, ?_⟩
  rw [pairOfTupleA_min' y hy hne]; dsimp only [pairOfTupleA]
  refine ⟨Finset.mem_insert_self _ _, fun a ha ↦ by have := hyf.2.2.1 a ha; omega, fun a ha ↦ ?_⟩
  rw [add_tsub_cancel_left] at ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨⟨j, rfl⟩, by have := (hyf.2.2.2.1 j hj).2; omega⟩

private lemma tupleOfPairA_mem {N : ℕ} (x : OPair (N + 1)) (hx : x ∈ pairsA (N + 1)) :
    tupleOfPairA x hx ∈ tupleSetA N := by
  have hxA := mem_pairsA.mp hx; have hs := hxA.2.choose_spec
  set s := x.2.1.1.parts.toFinset.min' hxA.2.choose
  set U := (x.2.2.1.parts - x.2.2.2.val).toFinset
  have hs_pos : 0 < s := x.2.1.1.parts_pos (Multiset.mem_toFinset.mp (Finset.min'_mem _ _))
  have hk_le : x.1.1 ≤ N + 1 := Nat.le_of_lt_succ x.1.2
  have hpart_le : ∀ {k : ℕ} {p : Nat.Partition k}, k ≤ N + 1 → ∀ a ∈ p.parts,
      a ∈ Finset.Icc 1 (N + 1) := fun {k p} hk a ha ↦ Finset.mem_Icc.mpr
    ⟨p.parts_pos ha, ((Multiset.le_sum_of_mem ha).trans_eq p.parts_sum).trans hk⟩
  have hU : ∀ a ∈ U, 0 < a ∧ 3 ∣ a ∧ a < 3 * s := fun a ha ↦
    ⟨x.2.2.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _)
      (Multiset.mem_toFinset.mp ha)), hs.2.2 a (Multiset.mem_toFinset.mp ha)⟩
  have hsum1 : s + (∑ a ∈ x.2.1.2.erase s, a) +
      (∑ a ∈ (x.2.1.1.parts - x.2.1.2.val).toFinset, a) = x.1.1 := by
    have := Finset.sum_erase_add x.2.1.2 (fun a : ℕ ↦ a) hs.1
    have := overpartition_sum_eq hxA.1.1; omega
  have hU_sum : 3 * ∑ j ∈ U.image (· / 3), j =
      ∑ a ∈ (x.2.2.1.parts - x.2.2.2.val).toFinset, a := by
    rw [Finset.mul_sum, Finset.sum_image fun a₁ ha₁ a₂ ha₂ h ↦ by
      obtain ⟨_, ⟨_, rfl⟩, _⟩ := hU a₁ ha₁; obtain ⟨_, ⟨_, rfl⟩, _⟩ := hU a₂ ha₂; omega]
    exact Finset.sum_congr rfl fun a ha ↦ by obtain ⟨_, ⟨_, rfl⟩, _⟩ := hU a ha; omega
  have hsum2 := overpartition_sum_eq hxA.1.2
  have hN : s - 1 + (∑ a ∈ x.2.1.2.erase s, a) + (∑ a ∈ (x.2.1.1.parts - x.2.1.2.val).toFinset,
      a) + (∑ a ∈ x.2.2.2, a) + 3 * (∑ j ∈ U.image (· / 3), j) = N := by omega
  dsimp only [tupleOfPairA]; simp only [tupleSetA, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_powerset, Finset.subset_iff]
  refine ⟨⟨by omega, ⟨⟨fun a ha ↦ hpart_le hk_le a (Multiset.mem_toFinset.mp (hxA.1.1.1
    (Finset.mem_erase.mp ha).2)), fun a ha ↦ hpart_le hk_le a (Multiset.mem_of_le
    (Multiset.sub_le_self _ _) (Multiset.mem_toFinset.mp ha))⟩, ⟨fun a ha ↦ hpart_le (by omega)
    a (Multiset.mem_toFinset.mp (hxA.1.2.1 ha)), fun j hj ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨_, _, hlt⟩ := hU a ha; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩⟩,
    fun a ha ↦ by
      have := (Finset.mem_erase.mp ha).1
      have := Finset.min'_le _ a (hxA.1.1.1 (Finset.mem_erase.mp ha).2); omega,
    fun a ha ↦ by
      have := Finset.min'_le _ a (Multiset.mem_toFinset.mpr
        (Multiset.mem_of_le (Multiset.sub_le_self _ _) (Multiset.mem_toFinset.mp ha))); omega,
    fun a ha ↦ by have := hs.2.1 a ha; omega, fun j hj ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj; obtain ⟨_, _, hlt⟩ := hU a ha; omega, hN⟩

private lemma parts_add_sdiff {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (h : IsDistinctOverpartition p S) : S.val + (p.parts - S.val).toFinset.val = p.parts := by
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h.2, add_comm,
    Multiset.sub_add_cancel (overpartition_val_le h.1)]

/-- Weighted finite decomposition of `pairsA (N + 1)` by minimum part `s = m + 1` and four
component cardinality weights `(w₁, w₂, w₃, w₄)`. -/
theorem sum_pairsA_succ_weight {R : Type*} [CommSemiring R] (w₁ w₂ w₃ w₄ : ℕ → R) (N : ℕ) :
    (∑ x ∈ pairsA (N + 1), w₁ (x.2.1.2.card - 1) * w₂ (x.2.1.1.parts - x.2.1.2.val).card *
        w₃ x.2.2.2.card * w₄ (x.2.2.1.parts - x.2.2.2.val).card) =
    ∑ m ∈ Finset.range (N + 1), ∑ ab ∈ Finset.antidiagonal (N - m),
      (∑ cd ∈ Finset.antidiagonal ab.1, (∑ T₁ ∈ distinctsGeFinset (m + 2) cd.1, w₁ T₁.card) *
        (∑ T₂ ∈ distinctsGeFinset (m + 1) cd.2, w₂ T₂.card)) *
      (∑ ef ∈ Finset.antidiagonal ab.2, (∑ T₃ ∈ distinctsGeFinset (m + 2) ef.1, w₃ T₃.card) *
        (∑ V ∈ mulThreeBoundedFinset m ef.2, w₄ V.card)) := by
  trans ∑ y ∈ tupleSetA N, w₁ y.2.1.1.card * w₂ y.2.1.2.card * w₃ y.2.2.1.card * w₄ y.2.2.2.card
  · refine Finset.sum_bij' tupleOfPairA pairOfTupleA tupleOfPairA_mem pairOfTupleA_mem
      (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
    · have hxA := mem_pairsA.mp hx; have hs := hxA.2.choose_spec
      set s := x.2.1.1.parts.toFinset.min' hxA.2.choose
      have hs_pos : 0 < s := x.2.1.1.parts_pos (Multiset.mem_toFinset.mp (Finset.min'_mem _ _))
      have hS1 : insert (s - 1 + 1) (x.2.1.2.erase s) = x.2.1.2 := by
        rw [show s - 1 + 1 = s by omega, Finset.insert_erase hs.1]
      have hk : s - 1 + 1 + (∑ a ∈ x.2.1.2.erase s, a) +
          (∑ a ∈ (x.2.1.1.parts - x.2.1.2.val).toFinset, a) = x.1.1 := by
        have := Finset.sum_erase_add x.2.1.2 (fun a : ℕ ↦ a) hs.1
        have := overpartition_sum_eq hxA.1.1; omega
      have hV : ((x.2.2.1.parts - x.2.2.2.val).toFinset.image (· / 3)).image (3 * ·) =
          (x.2.2.1.parts - x.2.2.2.val).toFinset := by
        ext a; simp only [Finset.mem_image, Multiset.mem_toFinset]
        exact ⟨fun ⟨_, ⟨b, hb, hjb⟩, hj⟩ ↦ by
            obtain ⟨_, _⟩ := (hs.2.2 b hb).1
            rw [← hjb, show 3 * (b / 3) = b by omega] at hj; exact hj ▸ hb,
          fun ha ↦ by obtain ⟨_, _⟩ := (hs.2.2 a ha).1; exact ⟨a / 3, ⟨a, ha, rfl⟩, by omega⟩⟩
      refine pairsA_mem_ext hk (by
          change (insert (s - 1 + 1) (x.2.1.2.erase s)).val + _ = _
          rw [hS1]; exact parts_add_sdiff hxA.1.1) hS1 (by
          change x.2.2.2.val + (((x.2.2.1.parts - x.2.2.2.val).toFinset.image
            (· / 3)).image (3 * ·)).val = _
          rw [hV]; exact parts_add_sdiff hxA.1.2) rfl
    · have hyf := (Finset.mem_filter.mp hy).2; dsimp only [tupleOfPairA]
      rw [pairOfTupleA_min' y hy (mem_pairsA.mp (pairOfTupleA_mem y hy)).2.choose]
      refine Prod.ext (by omega) (Prod.ext (Prod.ext (Finset.erase_insert fun h ↦ by
        have := hyf.1 (y.1 + 1) h; omega) (by
          change ((insert (y.1 + 1) y.2.1.1).val + y.2.1.2.val -
            (insert (y.1 + 1) y.2.1.1).val).toFinset = _
          rw [add_tsub_cancel_left, Finset.val_toFinset]))
        (Prod.ext rfl <| by
          change (y.2.2.1.val + (y.2.2.2.image (3 * ·)).val - y.2.2.1.val).toFinset.image
            (· / 3) = _
          rw [add_tsub_cancel_left, Finset.val_toFinset, Finset.image_image,
            show (· / 3) ∘ (3 * ·) = id from funext fun a ↦ by dsimp; omega, Finset.image_id]))
    · have hxA := mem_pairsA.mp hx; have hs := hxA.2.choose_spec
      dsimp only [tupleOfPairA]; rw [Finset.card_erase_of_mem hs.1,
        Multiset.toFinset_card_of_nodup hxA.1.1.2,
        Finset.card_image_of_injOn (fun a₁ ha₁ a₂ ha₂ _ ↦ by
          obtain ⟨_, _⟩ := (hs.2.2 a₁ (Multiset.mem_toFinset.mp ha₁)).1
          obtain ⟨_, _⟩ := (hs.2.2 a₂ (Multiset.mem_toFinset.mp ha₂)).1; omega),
        Multiset.toFinset_card_of_nodup hxA.1.2.2]
  · symm; let P := (Finset.Icc 1 (N + 1)).powerset
    rw [← Finset.sum_fiberwise_of_maps_to (s := tupleSetA N) (t := Finset.range (N + 1))
      (g := fun y ↦ y.1) (fun y hy ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hd_eq : ∀ r ≥ 1, ∀ k ≤ N, distinctsGeFinset r k =
        (P.filter (fun T ↦ ∀ a ∈ T, r ≤ a)).filter (fun T ↦ ∑ a ∈ T, a = k) := fun r hr k hk ↦ by
      ext T; simp only [mem_distinctsGeFinset, Finset.mem_filter, Finset.mem_powerset, P,
        Finset.subset_iff, Finset.mem_Icc]
      exact ⟨fun ⟨hT, hs⟩ ↦ ⟨⟨fun a ha ↦ ⟨hr.trans (hT a ha).1, (hT a ha).2.trans (by omega)⟩,
        fun a ha ↦ (hT a ha).1⟩, hs⟩, fun ⟨⟨_, hT⟩, hs⟩ ↦ ⟨fun a ha ↦ ⟨hT a ha, hs ▸
        Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) ha⟩, hs⟩⟩
    have hm3_eq : ∀ k ≤ N, mulThreeBoundedFinset m k =
        (P.filter (fun V ↦ ∀ j ∈ V, 1 ≤ j ∧ j ≤ m)).filter (fun V ↦ 3 * ∑ j ∈ V, j = k) := by
      intro k hk; ext V; simp only [mem_mulThreeBoundedFinset, Finset.mem_filter,
        Finset.mem_powerset, P, Finset.subset_iff, Finset.mem_Icc]
      exact ⟨fun ⟨hV, hs⟩ ↦ ⟨⟨fun j hj ↦ ⟨(hV j hj).1, (hV j hj).2.trans (by omega)⟩, hV⟩, hs⟩,
        fun ⟨⟨_, hV⟩, hs⟩ ↦ ⟨hV, hs⟩⟩
    trans ∑ ab ∈ Finset.antidiagonal (N - m),
      (∑ p ∈ ((P.filter fun T ↦ ∀ a ∈ T, m + 2 ≤ a) ×ˢ (P.filter fun T ↦ ∀ a ∈ T, m + 1 ≤ a)
        ).filter (fun p ↦ ∑ a ∈ p.1, a + ∑ a ∈ p.2, a = ab.1), w₁ p.1.card * w₂ p.2.card) *
      (∑ p ∈ ((P.filter fun T ↦ ∀ a ∈ T, m + 2 ≤ a) ×ˢ (P.filter fun V ↦ ∀ j ∈ V,
        1 ≤ j ∧ j ≤ m)).filter (fun p ↦ ∑ a ∈ p.1, a + 3 * ∑ j ∈ p.2, j = ab.2),
        w₃ p.1.card * w₄ p.2.card)
    · refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have := Finset.mem_antidiagonal.mp hab; congr 1
      · rw [Finset.sum_congr rfl fun cd hcd ↦ by
          have := Finset.mem_antidiagonal.mp hcd
          rw [hd_eq _ (by omega) cd.1 (by omega), hd_eq _ (by omega) cd.2 (by omega)]]
        exact sum_antidiagonal_fib _ _ _ _ _ _ _
      · rw [Finset.sum_congr rfl fun ef hef ↦ by
          have := Finset.mem_antidiagonal.mp hef
          rw [hd_eq _ (by omega) ef.1 (by omega), hm3_eq ef.2 (by omega)]]
        exact sum_antidiagonal_fib _ _ _ _ _ _ _
    rw [sum_antidiagonal_fib]
    refine Finset.sum_bij' (fun q _ ↦ (m, q)) (fun y _ ↦ y.2) (fun q hq ↦ ?_) (fun y hy ↦ ?_)
      (fun _ _ ↦ rfl) (fun y hy ↦ by obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hy; rfl)
      (fun _ _ ↦ by ring)
    · simp only [Finset.mem_filter, Finset.mem_product, tupleSetA] at hq ⊢; exact ⟨⟨⟨hm,
        ⟨⟨hq.1.1.1.1, hq.1.1.2.1⟩, ⟨hq.1.2.1.1, hq.1.2.2.1⟩⟩⟩,
        hq.1.1.1.2, hq.1.1.2.2, hq.1.2.1.2, hq.1.2.2.2, by omega⟩, trivial⟩
    · obtain ⟨hy1, rfl⟩ := Finset.mem_filter.mp hy
      simp only [Finset.mem_filter, Finset.mem_product, tupleSetA] at hy1 ⊢
      exact ⟨⟨⟨⟨hy1.1.2.1.1, hy1.2.1⟩, ⟨hy1.1.2.1.2, hy1.2.2.1⟩⟩,
        ⟨⟨hy1.1.2.2.1, hy1.2.2.2.1⟩, ⟨hy1.1.2.2.2, hy1.2.2.2.2.1⟩⟩⟩, by omega⟩

/-- Concrete $n = 5$ count $A(5) = 14$ (`main.tex:228`). -/
theorem countA_five : countA 5 = 14 := by
  have h := sum_pairsA_succ_weight (R := ℕ) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 4
  simp only [mul_one, Finset.sum_const, smul_eq_mul, countA_def] at h ⊢; rw [h]; decide

/-- Concrete $n = 5$ count $A'(5) = 0$ (`main.tex:245`). -/
theorem countA'_five : countA' 5 = 0 := by
  have h := sum_pairsA_succ_weight (R := ℤ) (fun _ ↦ 1) ((-1 : ℤ) ^ ·)
    (fun _ ↦ 1) ((-1 : ℤ) ^ ·) 4
  rw [show (∑ x ∈ pairsA 5, (1 : ℤ) * (-1) ^ (x.2.1.1.parts - x.2.1.2.val).card * 1 *
      (-1) ^ (x.2.2.1.parts - x.2.2.2.val).card) = countA' 5 from countA'_eq_sum 5 ▸
    Finset.sum_congr rfl fun _ _ ↦ by rw [nonOverlinedCard_def, pow_add]; ring] at h
  rw [h]; decide

/-- Concrete $n = 5$ count $A''(5) = 0$ (`main.tex:247`). -/
theorem countA''_five : countA'' 5 = 0 := by
  let w : ℕ → ℤ := ((-1 : ℤ) ^ ·)
  have h := sum_pairsA_succ_weight (R := ℤ) w w w w 4
  rw [show (∑ x ∈ pairsA 5, w (x.2.1.2.card - 1) * w (x.2.1.1.parts - x.2.1.2.val).card *
      w x.2.2.2.card * w (x.2.2.1.parts - x.2.2.2.val).card) = countA'' 5 from countA''_eq_sum 5 ▸
    Finset.sum_congr rfl fun _ hx ↦ by
      dsimp [w]; rw [← pow_add, ← pow_add, ← pow_add, ← mul_neg_one_pairA (mem_pairsA.mp hx),
        pow_succ]; ring] at h
  rw [h]; decide

/-- Concrete $n = 5$ count $A_0(5) = 7$ (`main.tex:239`). -/
theorem countA0_five : countA0 5 = 7 := by
  have h := countA'_five; rw [countA'_def] at h; linarith [countA0_add_countA1 5, countA_five]

/-- Concrete $n = 5$ count $A_1(5) = 7$ (`main.tex:245`). -/
theorem countA1_five : countA1 5 = 7 := by
  have h := countA'_five; rw [countA'_def] at h; linarith [countA0_add_countA1 5, countA_five]

/-- Concrete $n = 5$ count $A_2(5) = 7$ (`main.tex:247`). -/
theorem countA2_five : countA2 5 = 7 := by
  have h := countA''_five; rw [countA''_def] at h; linarith [countA2_add_countA3 5, countA_five]

/-- Concrete $n = 5$ count $A_3(5) = 7$ (`main.tex:247`). -/
theorem countA3_five : countA3 5 = 7 := by
  have h := countA''_five; rw [countA''_def] at h; linarith [countA2_add_countA3 5, countA_five]

/-- Intended 14th overpartition pair $((2, \bar{1}), (\bar{2}))$ of `5` in `A(5)` (replacing the
misprinted 14th entry $((\bar{2}, \bar{1}), (2))$ at `main.tex:237`). -/
@[expose] def pairA_witness_five :
    (k : Fin 6) × (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (5 - k.1) × Finset ℕ) :=
  ⟨⟨3, by norm_num⟩, (⟨{2, 1}, fun {_} ha ↦ by simp at ha; omega, rfl⟩, {1}),
    (⟨{2}, fun {_} ha ↦ by simp at ha; omega, rfl⟩, {2})⟩

/-- Proof that `Papers.arxiv_2502_01875.pairA_witness_five` satisfies `IsPairA`. -/
theorem isPairA_witness_five : IsPairA pairA_witness_five := by decide

/-- The misprinted 14th pair $((\bar{2}, \bar{1}), (2))$ at `main.tex:237`. -/
@[expose] def def3_line_237_misprint_witness :
    (k : Fin 6) × (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (5 - k.1) × Finset ℕ) :=
  ⟨⟨3, by norm_num⟩, (⟨{2, 1}, fun {_} ha ↦ by simp at ha; omega, rfl⟩, {2, 1}),
    (⟨{2}, fun {_} ha ↦ by simp at ha; omega, rfl⟩, ∅)⟩

/-- `def3_line_237_misprint_witness` is an overpartition pair of `5` into distinct parts. -/
theorem isDistinctOverpartitionPair_def3_line_237_misprint_witness :
    IsDistinctOverpartitionPair def3_line_237_misprint_witness := by decide

/-- Refutation showing `def3_line_237_misprint_witness` does not satisfy `IsPairA`, because its
second component has non-overlined part `2` which is not divisible by `3`. -/
theorem not_isPairA_def3_line_237_misprint_witness :
    ¬ IsPairA def3_line_237_misprint_witness := by decide

/-- Non-vacuity and non-tautology witness for `Papers.arxiv_2502_01875.IsPairA` at `n = 5`. -/
theorem exists_isPairA_and_not_five :
    (∃ x : (k : Fin 6) × (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (5 - k.1) × Finset ℕ),
      IsPairA x) ∧ ∃ y : (k : Fin 6) × (Nat.Partition k.1 × Finset ℕ) ×
      (Nat.Partition (5 - k.1) × Finset ℕ), ¬ IsPairA y :=
  ⟨⟨pairA_witness_five, isPairA_witness_five⟩,
    ⟨def3_line_237_misprint_witness, not_isPairA_def3_line_237_misprint_witness⟩⟩

end DecompositionAndWitnesses

end Papers.arxiv_2502_01875
