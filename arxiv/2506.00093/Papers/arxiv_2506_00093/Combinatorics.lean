module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On a Family of Nested
   Recurrences and Their Arithmetical Solutions", arXiv:2506.00093 (2025-05-30),
   https://arxiv.org/abs/2506.00093. Original paper copyright (c) 2025 Benoit Cloitre, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2506_00093.MainTheorem

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Increment Characterization and Polygonal Specializations

This module formalizes Section 1 and Section 6.1 of Benoit Cloitre,
*On a Family of Nested Recurrences and Their Arithmetical Solutions* (`arXiv:2506.00093`):

- General slowly growing sequences defined by conditional increments relative to a set $S$
  (`IsSlowIncrementSeq`), monotonicity (`isSlowIncrementSeq_mono`), and counting formulas
  $a(n) = 1 + |\{x \in [1, n - 1] \mid x \notin S\}| = n - |S \cap [1, n - 1]|$.
- The set $S'_m = \{T_j^{\mathrm{orig}} \mid j \ge 1\}$ of nonzero generalized $m$-polygonal
  numbers (`polygonalSet`), the counting identity $h(n) = |S'_m \cap [1, n - 1]|$
  (`hSeq_eq_ncard_polygonalSet`), and the equivalence between the conditional increment rule on
  $S'_m$ and the nested recurrence (`aSol_isSlowIncrementSeq`,
  `satisfiesNestedRecurrence_of_isSlowIncrementSeq`).
- Closed-form evaluations of $T_j^{\mathrm{orig}}$ for $m \in \{1, 2, 3, 4\}$ (triangular, square,
  pentagonal, and hexagonal numbers) and small-index evaluations for $m = 1$.

## Main declarations

- `Arxiv250600093.IsSlowIncrementSeq`, `Arxiv250600093.isSlowIncrementSeq_def`,
  `Arxiv250600093.isSlowIncrementSeq_iff`, `Arxiv250600093.isSlowIncrementSeq_mono`,
  `Arxiv250600093.eq_of_isSlowIncrementSeq`, `Arxiv250600093.isSlowIncrementSeq_eq_ncard_sdiff`,
  `Arxiv250600093.isSlowIncrementSeq_eq_sub_ncard`
- `Arxiv250600093.polygonalSet`, `Arxiv250600093.polygonalSet_def`,
  `Arxiv250600093.mem_polygonalSet_iff`, `Arxiv250600093.hSeq_eq_ncard_polygonalSet`,
  `Arxiv250600093.aSol_eq_one_add_ncard_sdiff`, `Arxiv250600093.aSol_isSlowIncrementSeq`,
  `Arxiv250600093.satisfiesNestedRecurrence_of_isSlowIncrementSeq`
- `Arxiv250600093.tOrig_one_left`, `Arxiv250600093.tOrig_two_left`,
  `Arxiv250600093.tOrig_three_left`, `Arxiv250600093.tOrig_four_left`,
  `Arxiv250600093.hSeq_one_values`, `Arxiv250600093.aSol_one_values`

## Source correspondence

- `nested_V4.tex`:
  - Section 1 (`\label{sec:intro}`, lines 62–70, 80–86): `IsSlowIncrementSeq`,
    `isSlowIncrementSeq_mono`, `isSlowIncrementSeq_eq_ncard_sdiff`,
    `isSlowIncrementSeq_eq_sub_ncard`, `satisfiesNestedRecurrence_of_isSlowIncrementSeq`.
  - Section 6.1: `polygonalSet`, `hSeq_eq_ncard_polygonalSet`,
    `aSol_eq_one_add_ncard_sdiff`, `aSol_isSlowIncrementSeq`, `tOrig_one_left`,
    `tOrig_two_left`, `tOrig_three_left`, `tOrig_four_left`, `hSeq_one_values`,
    `aSol_one_values`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Arxiv250600093

section ConditionalIncrement

/-- Predicate for a slowly growing sequence $(a(n))_{n \ge 1}$ with $a(1) = C_0$,
$a(n + 1) = a(n)$ when $n \in S$, and $a(n + 1) = a(n) + 1$ when $n \notin S$. -/
def IsSlowIncrementSeq (S : Set ℕ) (C₀ : ℕ) (a : ℕ → ℕ) : Prop :=
  a 1 = C₀ ∧
    (∀ n : ℕ, 1 ≤ n → n ∈ S → a (n + 1) = a n) ∧
    (∀ n : ℕ, 1 ≤ n → n ∉ S → a (n + 1) = a n + 1)

/-- Defining formula for `IsSlowIncrementSeq`. -/
theorem isSlowIncrementSeq_def (S : Set ℕ) (C₀ : ℕ) (a : ℕ → ℕ) :
    IsSlowIncrementSeq S C₀ a =
      (a 1 = C₀ ∧
        (∀ n : ℕ, 1 ≤ n → n ∈ S → a (n + 1) = a n) ∧
        (∀ n : ℕ, 1 ≤ n → n ∉ S → a (n + 1) = a n + 1)) := rfl

/-- Unfolding characterization of `IsSlowIncrementSeq`. -/
@[simp, grind =]
theorem isSlowIncrementSeq_iff (S : Set ℕ) (C₀ : ℕ) (a : ℕ → ℕ) :
    IsSlowIncrementSeq S C₀ a ↔
      a 1 = C₀ ∧
        (∀ n : ℕ, 1 ≤ n → n ∈ S → a (n + 1) = a n) ∧
        (∀ n : ℕ, 1 ≤ n → n ∉ S → a (n + 1) = a n + 1) := Iff.rfl

/-- Any sequence satisfying `IsSlowIncrementSeq` is non-decreasing on $n \ge 1$. -/
theorem isSlowIncrementSeq_mono {S : Set ℕ} {C₀ : ℕ} {a : ℕ → ℕ}
    (ha : IsSlowIncrementSeq S C₀ a) : MonotoneOn a {n : ℕ | 1 ≤ n} := by
  classical
  rcases ha with ⟨_, hin, hout⟩
  intro n₁ hn₁ n₂ _ hle
  have hn₁' : 1 ≤ n₁ := hn₁
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 1 ≤ n₁ + d := by omega
    refine le_trans (ih h1 (Nat.le_add_right n₁ d)) ?_
    rw [← add_assoc]
    by_cases hmem : n₁ + d ∈ S
    · rw [hin (n₁ + d) h1 hmem]
    · rw [hout (n₁ + d) h1 hmem]
      omega

/-- Uniqueness of a sequence satisfying `IsSlowIncrementSeq S C₀` on $n \ge 1$. -/
theorem eq_of_isSlowIncrementSeq {S : Set ℕ} {C₀ : ℕ} {a₁ a₂ : ℕ → ℕ}
    (h₁ : IsSlowIncrementSeq S C₀ a₁) (h₂ : IsSlowIncrementSeq S C₀ a₂) :
    ∀ n : ℕ, 1 ≤ n → a₁ n = a₂ n := by
  classical
  rcases h₁ with ⟨h1_init, h1_in, h1_out⟩
  rcases h₂ with ⟨h2_init, h2_in, h2_out⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction d with
  | zero => simpa using h1_init.trans h2_init.symm
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := by omega
    have hprev := ih hd1
    by_cases hmem : d + 1 ∈ S
    · rw [h1_in (d + 1) hd1 hmem, h2_in (d + 1) hd1 hmem, hprev]
    · rw [h1_out (d + 1) hd1 hmem, h2_out (d + 1) hd1 hmem, hprev]

private lemma Icc_one_succ_eq_insert (n : ℕ) (hn : 1 ≤ n) :
    Set.Icc 1 n = insert n (Set.Icc 1 (n - 1)) := by
  ext x
  simp only [Set.mem_Icc, Set.mem_insert_iff]
  omega

/-- Counting characterization: if `IsSlowIncrementSeq S 1 a`, then for $n \ge 1$,
$a(n) = 1 + |\{x \in [1, n - 1] \mid x \notin S\}|$. -/
theorem isSlowIncrementSeq_eq_ncard_sdiff {S : Set ℕ} {a : ℕ → ℕ}
    (ha : IsSlowIncrementSeq S 1 a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 + (Set.Icc 1 (n - 1) \ S).ncard := by
  classical
  rcases ha with ⟨h1, hin, hout⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction d with
  | zero => simp [h1]
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := by omega
    have hprev := ih hd1
    have hsub_eq : d + 1 + 1 - 1 = d + 1 := by omega
    have hprev_eq : d + 1 - 1 = d := by omega
    rw [hsub_eq, Icc_one_succ_eq_insert (d + 1) hd1]
    have hnotmem : d + 1 ∉ Set.Icc 1 d \ S := by simp
    have hfin : (Set.Icc 1 d \ S).Finite := (Set.finite_Icc 1 d).sdiff
    by_cases hmem : d + 1 ∈ S
    · rw [hin (d + 1) hd1 hmem, hprev, hprev_eq]
      have hsdiff : insert (d + 1) (Set.Icc 1 d) \ S = Set.Icc 1 d \ S := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hx, hxs⟩
          · exact absurd hmem hxs
          · exact ⟨hx, hxs⟩
        · rintro ⟨hx, hxs⟩
          exact ⟨Or.inr hx, hxs⟩
      rw [hsdiff]
    · rw [hout (d + 1) hd1 hmem, hprev, hprev_eq]
      have hsdiff : insert (d + 1) (Set.Icc 1 d) \ S = insert (d + 1) (Set.Icc 1 d \ S) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hx, hxs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxs⟩
        · rintro (rfl | ⟨hx, hxs⟩)
          · exact ⟨Or.inl rfl, hmem⟩
          · exact ⟨Or.inr hx, hxs⟩
      rw [hsdiff, Set.ncard_insert_of_notMem hnotmem hfin]
      omega

/-- Complementary counting characterization: if `IsSlowIncrementSeq S 1 a`, then for $n \ge 1$,
$a(n) = n - |S \cap [1, n - 1]|$. -/
theorem isSlowIncrementSeq_eq_sub_ncard {S : Set ℕ} {a : ℕ → ℕ}
    (ha : IsSlowIncrementSeq S 1 a) {n : ℕ} (hn : 1 ≤ n) :
    a n = n - (S ∩ Set.Icc 1 (n - 1)).ncard := by
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Icc 1 (n - 1)) S
    (Set.finite_Icc 1 (n - 1))
  have hcard : (Set.Icc 1 (n - 1)).ncard = n - 1 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  rw [Set.inter_comm] at hpart
  rw [isSlowIncrementSeq_eq_ncard_sdiff ha hn]
  omega

end ConditionalIncrement

section PolygonalInterpretation

/-- The set $S'_m = \{T_j^{\mathrm{orig}} \mid j \ge 1\}$ of nonzero generalized $m$-polygonal
numbers. -/
def polygonalSet (m : ℕ) : Set ℕ :=
  {x : ℕ | ∃ j : ℕ, 1 ≤ j ∧ x = tOrig m j}

/-- Defining formula for `polygonalSet`. -/
theorem polygonalSet_def (m : ℕ) :
    polygonalSet m = {x : ℕ | ∃ j : ℕ, 1 ≤ j ∧ x = tOrig m j} := rfl

/-- Membership characterization for `polygonalSet`. -/
@[simp, grind =]
theorem mem_polygonalSet_iff (m x : ℕ) :
    x ∈ polygonalSet m ↔ ∃ j : ℕ, 1 ≤ j ∧ x = tOrig m j := Iff.rfl

/-- Every `tOrig m j` with $j \ge 1$ lies in `polygonalSet m`. -/
theorem tOrig_mem_polygonalSet {m j : ℕ} (hj : 1 ≤ j) : tOrig m j ∈ polygonalSet m :=
  ⟨j, hj, rfl⟩

private lemma tOrig_le_sub_one_iff_le_hSeq {m n j : ℕ} (hn : 1 ≤ n) :
    tOrig m j ≤ n - 1 ↔ j ≤ hSeq m n := by
  have hstar : tOrig m j ≤ n - 1 ↔ tStar m j ≤ n := by
    rw [tStar_def]
    omega
  rw [hstar]
  constructor
  · intro hle
    by_contra hlt
    have hlt_j : hSeq m n + 1 ≤ j := by omega
    have hmono := (tStar_strictMono m).monotone hlt_j
    have hup := lt_tStar_hSeq_succ (m := m) hn
    omega
  · intro hle
    exact le_trans ((tStar_strictMono m).monotone hle) (tStar_hSeq_le hn)

/-- Counting interpretation of $h(n)$: for $n \ge 1$, $h(n) = |S'_m \cap [1, n - 1]|$. -/
theorem hSeq_eq_ncard_polygonalSet (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    hSeq m n = (polygonalSet m ∩ Set.Icc 1 (n - 1)).ncard := by
  have himg : polygonalSet m ∩ Set.Icc 1 (n - 1) = tOrig m '' Set.Icc 1 (hSeq m n) := by
    ext x
    simp only [Set.mem_inter_iff, mem_polygonalSet_iff, Set.mem_Icc, Set.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, _, hxn⟩
      exact ⟨j, ⟨hj, (tOrig_le_sub_one_iff_le_hSeq hn).1 hxn⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
      have h1 : 1 ≤ tOrig m j := le_trans hj1 (le_tOrig m j)
      exact ⟨⟨j, hj1, rfl⟩, h1, (tOrig_le_sub_one_iff_le_hSeq hn).2 hjn⟩
  rw [himg, Set.ncard_image_of_injective _ (tOrig_strictMono m).injective,
    ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- Counting interpretation of $a_{\mathrm{sol}}(n)$: for $n \ge 1$,
$a_{\mathrm{sol}}(n) = 1 + |\{x \in [1, n - 1] \mid x \notin S'_m\}|$. -/
theorem aSol_eq_one_add_ncard_sdiff (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    aSol m n = 1 + (Set.Icc 1 (n - 1) \ polygonalSet m).ncard := by
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Icc 1 (n - 1)) (polygonalSet m)
    (Set.finite_Icc 1 (n - 1))
  have hcard : (Set.Icc 1 (n - 1)).ncard = n - 1 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  rw [Set.inter_comm, ← hSeq_eq_ncard_polygonalSet m hn] at hpart
  have hlt := hSeq_lt (m := m) hn
  rw [aSol_def]
  omega

private lemma mem_polygonalSet_iff_succ_eq_tStar {m n : ℕ} (hn : 1 ≤ n) :
    n ∈ polygonalSet m ↔ n + 1 = tStar m (hSeq m n + 1) := by
  constructor
  · rintro ⟨j, hj, hnj⟩
    subst hnj
    have hj_gt : hSeq m (tOrig m j) < j := by
      have hlt := tStar_hSeq_le (m := m) hn
      rw [tStar_def] at hlt
      have hsub : tStar m (hSeq m (tOrig m j)) < tStar m j := by
        rw [tStar_def, tStar_def]
        omega
      exact (tStar_strictMono m).lt_iff_lt.mp hsub
    have hj_le : j ≤ hSeq m (tOrig m j) + 1 := by
      obtain ⟨j', hj'_eq⟩ := Nat.exists_eq_add_of_le' hj
      by_contra hlt
      have hge : hSeq m (tOrig m j) + 1 ≤ j' := by omega
      have hlt_star := lt_tStar_hSeq_succ (m := m) hn
      have hmono := (tStar_strictMono m).monotone hge
      have hle_j : tStar m j' ≤ tOrig m j := by
        rw [hj'_eq, tStar_def, tOrig_succ]
        omega
      omega
    have hj_eq : j = hSeq m (tOrig m j) + 1 := by omega
    nth_rw 1 [hj_eq]
    rw [tStar_def]
  · intro heq
    refine ⟨hSeq m n + 1, by omega, ?_⟩
    rw [tStar_def] at heq
    omega

/-- Conditional increment theorem: $a_{\mathrm{sol}}$ satisfies `IsSlowIncrementSeq` with respect
to $S'_m$ and initial value $1$. -/
theorem aSol_isSlowIncrementSeq (m : ℕ) : IsSlowIncrementSeq (polygonalSet m) 1 (aSol m) := by
  refine ⟨aSol_one m, fun n hn hmem ↦ ?_, fun n hn hnotmem ↦ ?_⟩
  · have hsucc_star := (mem_polygonalSet_iff_succ_eq_tStar (m := m) hn).1 hmem
    have hstep : hSeq m (n + 1) = hSeq m n + 1 := by
      rw [hsucc_star, hSeq_tStar]
    rw [aSol_def, aSol_def, hstep]
    have hlt := hSeq_lt (m := m) hn
    omega
  · have hsucc_ne : n + 1 ≠ tStar m (hSeq m n + 1) := by
      intro heq
      exact hnotmem ((mem_polygonalSet_iff_succ_eq_tStar (m := m) hn).2 heq)
    have hstep := hSeq_succ_eq_ite (m := m) hn
    simp only [hsucc_ne, ↓reduceIte] at hstep
    rw [aSol_def, aSol_def, hstep]
    have hlt := hSeq_lt (m := m) hn
    omega

/-- Equivalence with the nested recurrence: for $m \ge 1$, any sequence generated by the
conditional increment rule on $S'_m$ with $a(1) = 1$ satisfies the nested recurrence
$a(n + 1) = n - a^{(m)}(n) + a^{(m+1)}(n)$ for all $n \ge 1$. -/
theorem satisfiesNestedRecurrence_of_isSlowIncrementSeq {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    (ha : IsSlowIncrementSeq (polygonalSet m) 1 a) : SatisfiesNestedRecurrence m a :=
  (satisfiesNestedRecurrence_iff_eq_aSol hm).2
    (eq_of_isSlowIncrementSeq ha (aSol_isSlowIncrementSeq m))

end PolygonalInterpretation

section Specializations

/-- For $m = 1$, $T_j^{\mathrm{orig}} = j(j + 1)/2$ (ordinary triangular numbers). -/
theorem tOrig_one_left (j : ℕ) : tOrig 1 j = j * (j + 1) / 2 := by
  rw [tOrig_def]
  exact PaperLib.Nat.polygonalNumber_three_left j

/-- For $m = 2$, $T_j^{\mathrm{orig}} = j^2$ (square numbers). -/
theorem tOrig_two_left (j : ℕ) : tOrig 2 j = j ^ 2 := by
  rw [tOrig_def]
  exact PaperLib.Nat.polygonalNumber_four_left j

/-- For $m = 3$, $T_j^{\mathrm{orig}} = j(3 j - 1)/2$ (pentagonal numbers). -/
theorem tOrig_three_left (j : ℕ) : tOrig 3 j = j * (3 * j - 1) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [tOrig_succ, ih]
    have hmul : (j + 1) * (3 * (j + 1) - 1) = j * (3 * j - 1) + 2 * (3 * j + 1) := by
      cases j with
      | zero => simp
      | succ j' =>
        have h1 : 3 * (j' + 1) - 1 = 3 * j' + 2 := by omega
        have h2 : 3 * (j' + 1 + 1) - 1 = 3 * j' + 5 := by omega
        rw [h1, h2]
        ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega

/-- For $m = 4$, $T_j^{\mathrm{orig}} = j(2 j - 1)$ (hexagonal numbers). -/
theorem tOrig_four_left (j : ℕ) : tOrig 4 j = j * (2 * j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [tOrig_succ, ih]
    cases j with
    | zero => simp
    | succ j' =>
      have h1 : 2 * (j' + 1) - 1 = 2 * j' + 1 := by omega
      have h2 : 2 * (j' + 1 + 1) - 1 = 2 * j' + 3 := by omega
      rw [h1, h2]
      ring

/-- Initial values of $h(n)$ for $m = 1$ at $n = 1, \dots, 6$: $0, 1, 1, 2, 2, 2$. -/
theorem hSeq_one_values :
    hSeq 1 1 = 0 ∧ hSeq 1 2 = 1 ∧ hSeq 1 3 = 1 ∧
      hSeq 1 4 = 2 ∧ hSeq 1 5 = 2 ∧ hSeq 1 6 = 2 := by
  have h2 : tStar 1 1 = 2 := by simp
  have h3 : tStar 1 2 = 4 := by
    rw [tStar_def, tOrig_one_left]
  have h4 : tStar 1 3 = 7 := by
    rw [tStar_def, tOrig_one_left]
  refine ⟨hSeq_one 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hSeq_eq_iff (by decide)).2 (by simp only [h2, h3]; omega)
  · exact (hSeq_eq_iff (by decide)).2 (by simp only [h2, h3]; omega)
  · exact (hSeq_eq_iff (by decide)).2 (by simp only [h3, h4]; omega)
  · exact (hSeq_eq_iff (by decide)).2 (by simp only [h3, h4]; omega)
  · exact (hSeq_eq_iff (by decide)).2 (by simp only [h3, h4]; omega)

/-- Initial values of $a_{\mathrm{sol}}(n)$ for $m = 1$ at $n = 1, \dots, 6$: $1, 1, 2, 2, 3, 4$. -/
theorem aSol_one_values :
    aSol 1 1 = 1 ∧ aSol 1 2 = 1 ∧ aSol 1 3 = 2 ∧
      aSol 1 4 = 2 ∧ aSol 1 5 = 3 ∧ aSol 1 6 = 4 := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hSeq_one_values
  simp [aSol_def, v1, v2, v3, v4, v5, v6]

end Specializations

end Arxiv250600093
