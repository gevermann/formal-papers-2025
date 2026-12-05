module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13885.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Lemmas for Quantum Pattern Matching with Wildcards

This module formalizes all combinatorial results of *Quantum Pattern Matching with Wildcards*
(Masoud Seddighin, Saeed Seddighin, `arXiv:2507.13885`):

- **Lemma 1** (`lemma_one`, `main.tex:225-237`): under Case 1 (`shiftSum B d ≥ 3k` for all
  `1 ≤ d < k`), any two offsets `0 ≤ α < β ≤ n - m` with `β - α < k` have at least one of
  `A[α, α+m-1]` or `A[β, β+m-1]` incurring at least `k / 2` mismatches against `B`.
- **Lemma 2** (`lemma_two`, `main.tex:246-257`): under Case 2 (`shiftSum B d ≤ 6k`), any match
  `A[i, i+m-1]` against `B` satisfies `∑_{j=i}^{i+m-d-1} S(A, d)_j ≤ 8k`.
- **Lemma 3** (`lemma_three`, `main.tex:259-269`): exact characterization of `A[i, i+m-1]` matching
  `B` in terms of the first `d` positions and the indices where `S(A, d)_{i+j} = 1` or
  `S(B, d)_j = 1`.
- **Case 2 interval reduction** (`caseTwoAlpha`, `caseTwoBeta`, `caseTwo_match_bounds`,
  `caseTwo_shift_card_le`, repairing the prose boundary in `main.tex:272`), together with
  compiling counterexamples under all standing hypotheses (`counterexample_paper_caseTwoAlpha`,
  `counterexample_paper_caseTwo_upper_bound`).
- **Section 3.3 block reduction** (`blockStart`, `blockSubword`,
  `hasWildcardMatch_iff_exists_block`, repairing the prose upper block index in `main.tex:280`),
  together with a compiling counterexample (`counterexample_paper_block_out_of_bounds`).
- **Introduction Footnote 1** (`padWithDelimiter`, `hasWildcardMatch_padWithDelimiter_iff`,
  `main.tex:190`): padding each character with a fresh delimiter `$` preserves matches while
  allowing arbitrary wildcards to be inserted in delimiter positions of the pattern.
-/

public section

namespace Papers.arxiv_2507_13885

open Finset

section CombinatorialLemmas

universe u

variable {Alph : Type u} [DecidableEq Alph]

/-! ### Lemma 1 (Case 1) -/

/-- **Lemma 1** (`arXiv:2507.13885`, `main.tex:225-237`, integer form):
Assume the total number of wildcards in `A` and `B` is at most `k`, and for shift `d = β - α`
the shifted matching sum of `B` is at least `3 * k`. Then for any `0 ≤ α < β ≤ n - m`, the sum
of mismatches at `α` and `β` is at least `k`, so at least one of the two positions has at least
`k / 2` mismatches (expressed exactly in `ℕ` as `k ≤ 2 * mismatchCount ...`). -/
theorem lemma_one {n m k α β : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hwc : totalWildcards A B ≤ k)
    (hαβ : α < β) (hβ : β + m ≤ n)
    (hshift : 3 * k ≤ shiftSum B (β - α)) :
    k ≤ 2 * mismatchCount (subword A α (by omega)) B ∨
      k ≤ 2 * mismatchCount (subword A β hβ) B := by
  set d := β - α with hd_def
  have hd_pos : 0 < d := by omega
  have hβα : α + d = β := by omega
  set S := univ.filter fun i : Fin (m - d) => shiftBit B d i = true
  set S1 := univ.filter fun i : Fin (m - d) =>
    B ⟨i.1, by omega⟩ = none ∨ B ⟨i.1 + d, by omega⟩ = none
  set S2 := univ.filter fun i : Fin (m - d) => A ⟨β + i.1, by omega⟩ = none
  set S3 := univ.filter fun i : Fin (m - d) =>
    ¬ charMatch (A ⟨β + i.1, by omega⟩) (B ⟨i.1, by omega⟩)
  set S4 := univ.filter fun i : Fin (m - d) =>
    ¬ charMatch (A ⟨β + i.1, by omega⟩) (B ⟨i.1 + d, by omega⟩)
  -- Step 1: every `i ∈ S` falls into one of the four cases.
  have hcover : S ⊆ ((S1 ∪ S2) ∪ S3) ∪ S4 := by
    intro i hi
    simp only [S, mem_filter, mem_univ, true_and, shiftBit_eq_true_iff] at hi
    simp only [mem_union, S1, S2, S3, S4, mem_filter, mem_univ, true_and]
    by_cases h1 : B ⟨i.1, by omega⟩ = none ∨ B ⟨i.1 + d, by omega⟩ = none
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : A ⟨β + i.1, by omega⟩ = none
      · exact Or.inl (Or.inl (Or.inr h2))
      · push Not at h1
        have hne : B ⟨i.1, by omega⟩ ≠ B ⟨i.1 + d, by omega⟩ := by
          rcases hi with h | h | h
          · exact (h1.1 h).elim
          · exact (h1.2 h).elim
          · exact h
        by_cases h3 : charMatch (A ⟨β + i.1, by omega⟩) (B ⟨i.1, by omega⟩)
        · right
          intro h4
          have hAeq1 : A ⟨β + i.1, by omega⟩ = B ⟨i.1, by omega⟩ := by
            rcases h3 with h | h | h
            · exact (h2 h).elim
            · exact (h1.1 h).elim
            · exact h
          have hAeq2 : A ⟨β + i.1, by omega⟩ = B ⟨i.1 + d, by omega⟩ := by
            rcases h4 with h | h | h
            · exact (h2 h).elim
            · exact (h1.2 h).elim
            · exact h
          exact hne (hAeq1.symm.trans hAeq2)
        · exact Or.inl (Or.inr h3)
  -- Step 2: bound each of `S1`, `S2`, `S3`, `S4`.
  have hS1 : S1.card ≤ 2 * wildcardCount B := card_shift_wildcard_le B d
  have hS2 : S2.card ≤ wildcardCount A := by
    refine card_le_card_of_injOn (fun i : Fin (m - d) => (⟨β + i.1, by omega⟩ : Fin n)) ?_ ?_
    · intro i hi
      simp only [S2, mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
      exact hi
    · intro a _ b _ hab
      have hval : β + a.1 = β + b.1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
  have hS3 : S3.card ≤ mismatchCount (subword A β hβ) B := by
    rw [mismatchCount_eq_card]
    refine card_le_card_of_injOn (fun i : Fin (m - d) => (⟨i.1, by omega⟩ : Fin m)) ?_ ?_
    · intro i hi
      simp only [S3, mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
      simpa only [subword_apply] using hi
    · intro a _ b _ hab
      exact Fin.ext (Fin.mk.inj hab)
  have hS4 : S4.card ≤ mismatchCount (subword A α (by omega)) B := by
    rw [mismatchCount_eq_card]
    refine card_le_card_of_injOn (fun i : Fin (m - d) => (⟨i.1 + d, by omega⟩ : Fin m)) ?_ ?_
    · intro i hi
      simp only [S4, mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
      rw [subword_apply]
      have hidx : (⟨α + (i.1 + d), by omega⟩ : Fin n) = ⟨β + i.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx]
    · intro a _ b _ hab
      have hval : a.1 + d = b.1 + d := congrArg Fin.val hab
      exact Fin.ext (by omega)
  -- Step 3: combine bounds.
  have hcard : S.card ≤ S1.card + S2.card + S3.card + S4.card := by
    calc S.card ≤ (((S1 ∪ S2) ∪ S3) ∪ S4).card := card_le_card hcover
      _ ≤ ((S1 ∪ S2) ∪ S3).card + S4.card := card_union_le _ _
      _ ≤ ((S1 ∪ S2).card + S3.card) + S4.card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ ((S1.card + S2.card) + S3.card) + S4.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
  have hS_eq : S.card = shiftSum B d := rfl
  have hwc_sum : 2 * wildcardCount B + wildcardCount A ≤ 2 * k := by
    have : wildcardCount A + wildcardCount B ≤ k := hwc
    omega
  have hmismatch_sum : k ≤ mismatchCount (subword A α (by omega)) B +
      mismatchCount (subword A β hβ) B := by omega
  omega

/-- **Lemma 1** (`arXiv:2507.13885`, `main.tex:225-237`, Case 1 standing form with real `k / 2`):
Under the Case 1 hypothesis `∀ d, 1 ≤ d → d < k → 3 * k ≤ shiftSum B d`, for every
`0 ≤ α < β ≤ n - m` with `β - α < k`, either `A[α, α+m-1]` or `A[β, β+m-1]` has at least
`(k : ℝ) / 2` mismatches with `B`. -/
theorem lemma_one_case1 {n m k α β : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hwc : totalWildcards A B ≤ k)
    (hcase1 : ∀ d : ℕ, 1 ≤ d → d < k → 3 * k ≤ shiftSum B d)
    (hαβ : α < β) (hβ : β + m ≤ n) (hdist : β - α < k) :
    (k : ℝ) / 2 ≤ mismatchCount (subword A α (by omega)) B ∨
      (k : ℝ) / 2 ≤ mismatchCount (subword A β hβ) B := by
  rcases lemma_one A B hwc hαβ hβ (hcase1 (β - α) (by omega) hdist) with h | h
  · left
    have h' : (k : ℝ) ≤ 2 * (mismatchCount (subword A α (by omega)) B : ℝ) := by exact_mod_cast h
    linarith
  · right
    have h' : (k : ℝ) ≤ 2 * (mismatchCount (subword A β hβ) B : ℝ) := by exact_mod_cast h
    linarith

/-- Corollary of Lemma 1 (`main.tex:239`): in any interval `[α, β]` of starting offsets with
`β - α < k`, at most one offset `i ∈ [α, β]` has strictly fewer than `k / 2` mismatches against
`B` (in particular, at most one match lies in `[α, β]`). -/
theorem at_most_one_low_mismatch {n m k α β : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hwc : totalWildcards A B ≤ k)
    (hcase1 : ∀ d : ℕ, 1 ≤ d → d < k → 3 * k ≤ shiftSum B d)
    (hdist : β - α < k)
    {i j : ℕ} (hi : i + m ≤ n) (hj : j + m ≤ n)
    (hi_mem : α ≤ i ∧ i ≤ β) (hj_mem : α ≤ j ∧ j ≤ β)
    (hmi : 2 * mismatchCount (subword A i hi) B < k)
    (hmj : 2 * mismatchCount (subword A j hj) B < k) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases lemma_one A B hwc hlt hj (hcase1 (j - i) (by omega) (by omega)) with h | h <;> omega
  · rcases lemma_one A B hwc hgt hi (hcase1 (i - j) (by omega) (by omega)) with h | h <;> omega

/-! ### Lemma 2 (Case 2) -/

/-- **Lemma 2** (`arXiv:2507.13885`, `main.tex:246-257`):
Assume the total number of wildcards in `A` and `B` is at most `k` and `shiftSum B d ≤ 6 * k`.
If `A[i, i + m - 1]` matches `B` for some `0 ≤ i ≤ n - m`, then
`∑_{j=i}^{i+m-d-1} S(A, d)_j ≤ 8 * k`. -/
theorem lemma_two {n m k d i : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hwc : totalWildcards A B ≤ k)
    (hshiftB : shiftSum B d ≤ 6 * k)
    (hi : i + m ≤ n)
    (hmatch : matchesAt A B i hi) :
    windowShiftSum A d i hi ≤ 8 * k := by
  set W := univ.filter fun j : Fin (m - d) => shiftBit A d ⟨i + j.1, by omega⟩ = true
  set W1 := univ.filter fun j : Fin (m - d) =>
    A ⟨i + j.1, by omega⟩ = none ∨ A ⟨i + j.1 + d, by omega⟩ = none
  set W2 := univ.filter fun j : Fin (m - d) => shiftBit B d j = true
  have hcover : W ⊆ W1 ∪ W2 := by
    intro j hj
    simp only [W, mem_filter, mem_univ, true_and, shiftBit_eq_true_iff] at hj
    simp only [mem_union, W1, W2, mem_filter, mem_univ, true_and, shiftBit_eq_true_iff]
    by_cases h1 : A ⟨i + j.1, by omega⟩ = none ∨ A ⟨i + j.1 + d, by omega⟩ = none
    · exact Or.inl h1
    · right
      push Not at h1
      have hAne : A ⟨i + j.1, by omega⟩ ≠ A ⟨i + j.1 + d, by omega⟩ := by
        rcases hj with h | h | h
        · exact (h1.1 h).elim
        · exact (h1.2 h).elim
        · exact h
      by_cases hB1 : B ⟨j.1, by omega⟩ = none
      · exact Or.inl hB1
      · by_cases hB2 : B ⟨j.1 + d, by omega⟩ = none
        · exact Or.inr (Or.inl hB2)
        · right
          right
          intro hBeq
          have hm1 : charMatch (A ⟨i + j.1, by omega⟩) (B ⟨j.1, by omega⟩) :=
            hmatch ⟨j.1, by omega⟩
          have hm2 : charMatch (A ⟨i + j.1 + d, by omega⟩) (B ⟨j.1 + d, by omega⟩) := by
            have := hmatch ⟨j.1 + d, by omega⟩
            simpa only [subword_apply, Nat.add_assoc] using this
          have hEq1 : A ⟨i + j.1, by omega⟩ = B ⟨j.1, by omega⟩ := by
            rcases hm1 with h | h | h
            · exact (h1.1 h).elim
            · exact (hB1 h).elim
            · exact h
          have hEq2 : A ⟨i + j.1 + d, by omega⟩ = B ⟨j.1 + d, by omega⟩ := by
            rcases hm2 with h | h | h
            · exact (h1.2 h).elim
            · exact (hB2 h).elim
            · exact h
          exact hAne (hEq1.trans (hBeq.trans hEq2.symm))
  have hW1 : W1.card ≤ 2 * wildcardCount A := card_window_shift_wildcard_le A d i hi
  have hW2 : W2.card = shiftSum B d := rfl
  have hA_le : wildcardCount A ≤ k := by
    have : wildcardCount A + wildcardCount B ≤ k := hwc
    omega
  calc windowShiftSum A d i hi = W.card := rfl
    _ ≤ (W1 ∪ W2).card := card_le_card hcover
    _ ≤ W1.card + W2.card := card_union_le _ _
    _ ≤ 2 * wildcardCount A + shiftSum B d := Nat.add_le_add hW1 (le_of_eq hW2)
    _ ≤ 8 * k := by omega

/-! ### Lemma 3 (Case 2) -/

/-- **Lemma 3** (`arXiv:2507.13885`, `main.tex:259-269`):
For `1 ≤ d` (with `d ≤ m`) and `0 ≤ i ≤ n - m`, `A[i, i + m - 1]` matches `B` if and only if:
1. For each `0 ≤ j < d`, `A_{i+j}` matches `B_j`;
2. For each `0 ≤ j < m - d` with `S(A, d)_{i+j} = 1`, `A_{i+j}` matches `B_j` and
   `A_{i+j+d}` matches `B_{j+d}`;
3. For each `0 ≤ j < m - d` with `S(B, d)_j = 1`, `A_{i+j}` matches `B_j` and
   `A_{i+j+d}` matches `B_{j+d}`. -/
theorem lemma_three {n m d i : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hd : 1 ≤ d) (hdm : d ≤ m) (hi : i + m ≤ n) :
    matchesAt A B i hi ↔
      (∀ (j : ℕ) (hj : j < d),
          charMatch (A ⟨i + j, by omega⟩) (B ⟨j, by omega⟩)) ∧
      (∀ (j : Fin (m - d)), shiftBit A d ⟨i + j.1, by omega⟩ = true →
          charMatch (A ⟨i + j.1, by omega⟩) (B ⟨j.1, by omega⟩) ∧
          charMatch (A ⟨i + j.1 + d, by omega⟩) (B ⟨j.1 + d, by omega⟩)) ∧
      (∀ (j : Fin (m - d)), shiftBit B d j = true →
          charMatch (A ⟨i + j.1, by omega⟩) (B ⟨j.1, by omega⟩) ∧
          charMatch (A ⟨i + j.1 + d, by omega⟩) (B ⟨j.1 + d, by omega⟩)) := by
  constructor
  · intro hmatch
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exact hmatch ⟨j, by omega⟩
    · intro j _
      refine ⟨hmatch ⟨j.1, by omega⟩, ?_⟩
      simpa only [subword_apply, Nat.add_assoc] using hmatch ⟨j.1 + d, by omega⟩
    · intro j _
      refine ⟨hmatch ⟨j.1, by omega⟩, ?_⟩
      simpa only [subword_apply, Nat.add_assoc] using hmatch ⟨j.1 + d, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    -- Prove `charMatch (A (i + r)) (B r)` for all `r < m` by strong induction on `r`.
    have hstrong : ∀ r : ℕ, (hr : r < m) →
        charMatch (A ⟨i + r, by omega⟩) (B ⟨r, hr⟩) := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro hr
        by_cases hrd : r < d
        · exact h1 r hrd
        · set j : Fin (m - d) := ⟨r - d, by omega⟩
          have hj_val : j.1 = r - d := rfl
          have hj_add : j.1 + d = r := by omega
          have hprev : charMatch (A ⟨i + j.1, by omega⟩) (B ⟨j.1, by omega⟩) :=
            ih j.1 (by omega) (by omega)
          by_cases hA : shiftBit A d ⟨i + j.1, by omega⟩ = true
          · have hpair := (h2 j hA).2
            have hAidx : (⟨i + j.1 + d, by omega⟩ : Fin n) = ⟨i + r, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hBidx : (⟨j.1 + d, by omega⟩ : Fin m) = ⟨r, hr⟩ := Fin.ext hj_add
            rwa [hAidx, hBidx] at hpair
          · by_cases hB : shiftBit B d j = true
            · have hpair := (h3 j hB).2
              have hAidx : (⟨i + j.1 + d, by omega⟩ : Fin n) = ⟨i + r, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hBidx : (⟨j.1 + d, by omega⟩ : Fin m) = ⟨r, hr⟩ := Fin.ext hj_add
              rwa [hAidx, hBidx] at hpair
            · have hAfalse : shiftBit A d ⟨i + j.1, by omega⟩ = false :=
                Bool.eq_false_iff.mpr hA
              have hBfalse : shiftBit B d j = false := Bool.eq_false_iff.mpr hB
              rw [shiftBit_eq_false_iff] at hAfalse hBfalse
              have hAeq : A ⟨i + j.1, by omega⟩ = A ⟨i + r, by omega⟩ := by
                convert hAfalse.2 using 2
                exact Fin.ext (by dsimp; omega)
              have hBeq : B ⟨j.1, by omega⟩ = B ⟨r, hr⟩ := by
                convert hBfalse.2 using 2
                exact Fin.ext (by dsimp; omega)
              have hAB : A ⟨i + j.1, by omega⟩ = B ⟨j.1, by omega⟩ := by
                rcases hprev with h | h | h
                · exact (hAfalse.1 h).elim
                · exact (hBfalse.1 h).elim
                · exact h
              rw [← hAeq, ← hBeq, hAB]
              exact charMatch_refl _
    intro ⟨r, hr⟩
    exact hstrong r hr

/-- Operational reformulation of Lemma 3 for Case 2: given finite index sets `L_A ⊆ Fin (n - d)`
and `L_B ⊆ Fin (m - d)` that contain all shifted-matching `1`-indices of `A` inside
`[i, i + m - d - 1]` and all shifted-matching `1`-indices of `B`, respectively, `A[i, i+m-1]`
matches `B` iff `A_{i+r}` matches `B_r` for every `r` in the explicit check set of size at most
`d + 2 * L_A.card + 2 * L_B.card`. -/
theorem matchesAt_iff_of_supersets {n m d i : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hd : 1 ≤ d) (hdm : d ≤ m) (hi : i + m ≤ n)
    (LA : Finset (Fin (n - d))) (LB : Finset (Fin (m - d)))
    (hLA : ∀ j : Fin (m - d), shiftBit A d ⟨i + j.1, by omega⟩ = true →
        (⟨i + j.1, by omega⟩ : Fin (n - d)) ∈ LA)
    (hLB : ∀ j : Fin (m - d), shiftBit B d j = true → j ∈ LB) :
    matchesAt A B i hi ↔
      (∀ j : Fin d, charMatch (A ⟨i + j.1, by omega⟩) (B ⟨j.1, by omega⟩)) ∧
      (∀ t ∈ LA, ∀ (ht1 : i ≤ t.1) (ht2 : t.1 - i < m - d),
          charMatch (A ⟨t.1, by omega⟩) (B ⟨t.1 - i, by omega⟩) ∧
          charMatch (A ⟨t.1 + d, by omega⟩) (B ⟨t.1 - i + d, by omega⟩)) ∧
      (∀ j ∈ LB,
          charMatch (A ⟨i + j.1, by omega⟩) (B ⟨j.1, by omega⟩) ∧
          charMatch (A ⟨i + j.1 + d, by omega⟩) (B ⟨j.1 + d, by omega⟩)) := by
  rw [lemma_three A B hd hdm hi]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hmatch : matchesAt A B i hi := (lemma_three A B hd hdm hi).mpr ⟨h1, h2, h3⟩
    refine ⟨fun j => h1 j.1 j.2, ?_, ?_⟩
    · intro t _ ht1 ht2
      have hm1 := hmatch ⟨t.1 - i, by omega⟩
      have hm2 := hmatch ⟨t.1 - i + d, by omega⟩
      have hidx1 : (⟨i + (t.1 - i), by omega⟩ : Fin n) = ⟨t.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨i + (t.1 - i + d), by omega⟩ : Fin n) = ⟨t.1 + d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [subword_apply, hidx1] at hm1
      rw [subword_apply, hidx2] at hm2
      exact ⟨hm1, hm2⟩
    · intro j _
      refine ⟨hmatch ⟨j.1, by omega⟩, ?_⟩
      simpa only [subword_apply, Nat.add_assoc] using hmatch ⟨j.1 + d, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j hj => h1 ⟨j, hj⟩, ?_, fun j hj => h3 j (hLB j hj)⟩
    intro j hj
    have ht_mem := hLA j hj
    have hpair := h2 ⟨i + j.1, by omega⟩ ht_mem (by dsimp; omega) (by dsimp; omega)
    have hsub : i + j.1 - i = j.1 := by omega
    simpa only [hsub] using hpair

/-! ### Case 2 Interval Reduction (`main.tex:272`, repaired) and Counterexamples -/

/-- Set of shifted-matching `1`-indices of `A` at or below `m - d - 1` (the repaired left pivot
for `α`, replacing the prose pivot `m - 1` in `main.tex:272`). -/
@[expose] def leftShiftSet {n : ℕ} (A : Fin n → Option Alph) (m d : ℕ) : Finset (Fin (n - d)) :=
  univ.filter fun t : Fin (n - d) => t.1 + d < m ∧ shiftBit A d t = true

/-- Membership characterization for `leftShiftSet`. -/
theorem mem_leftShiftSet {n : ℕ} (A : Fin n → Option Alph) (m d : ℕ) (t : Fin (n - d)) :
    t ∈ leftShiftSet A m d ↔ t.1 + d < m ∧ shiftBit A d t = true := by
  simp [leftShiftSet]

/-- Set of shifted-matching `1`-indices of `A` at or above `m - 1` (the right pivot for `β`
in `main.tex:272`). -/
@[expose] def rightShiftSet {n : ℕ} (A : Fin n → Option Alph) (m d : ℕ) : Finset (Fin (n - d)) :=
  univ.filter fun t : Fin (n - d) => m - 1 ≤ t.1 ∧ shiftBit A d t = true

/-- Membership characterization for `rightShiftSet`. -/
theorem mem_rightShiftSet {n : ℕ} (A : Fin n → Option Alph) (m d : ℕ) (t : Fin (n - d)) :
    t ∈ rightShiftSet A m d ↔ m - 1 ≤ t.1 ∧ shiftBit A d t = true := by
  simp [rightShiftSet]

/-- Repaired lower bound `α` for Case 2 (`main.tex:272`): if `leftShiftSet A m d` has fewer than
`8 * k + 1` elements, set `α = 0`; otherwise take the `(8 * k + 1)`-th largest element `ℓ` of
`leftShiftSet A m d` and set `α = ℓ + 1`. -/
@[expose] def caseTwoAlpha {n : ℕ} (A : Fin n → Option Alph) (m d k : ℕ) : ℕ :=
  let L := (leftShiftSet A m d).sort (· ≤ ·)
  if h : 8 * k + 1 ≤ L.length then
    (L[L.length - (8 * k + 1)]'(by omega)).1 + 1
  else 0

theorem caseTwoAlpha_eq_of_ge {n : ℕ} (A : Fin n → Option Alph) (m d k : ℕ)
    (h : 8 * k + 1 ≤ ((leftShiftSet A m d).sort (· ≤ ·)).length) :
    caseTwoAlpha A m d k =
      (((leftShiftSet A m d).sort (· ≤ ·))[((leftShiftSet A m d).sort (· ≤ ·)).length -
        (8 * k + 1)]'(by omega)).1 + 1 := by
  unfold caseTwoAlpha; exact dite_eq_left h

theorem caseTwoAlpha_eq_zero_of_lt {n : ℕ} (A : Fin n → Option Alph) (m d k : ℕ)
    (h : ¬ 8 * k + 1 ≤ ((leftShiftSet A m d).sort (· ≤ ·)).length) :
    caseTwoAlpha A m d k = 0 := by
  unfold caseTwoAlpha; exact dite_eq_right h

/-- Upper bound `β` for Case 2 (`main.tex:272`): if `rightShiftSet A m d` has fewer than
`8 * k + 1` elements, set `β = n - 1`; otherwise take the `(8 * k + 1)`-th smallest element `r`
of `rightShiftSet A m d` and set `β = r - 1 + d`. -/
@[expose] def caseTwoBeta {n : ℕ} (A : Fin n → Option Alph) (m d k : ℕ) : ℕ :=
  let R := (rightShiftSet A m d).sort (· ≤ ·)
  if h : 8 * k + 1 ≤ R.length then
    (R[8 * k]'(by omega)).1 - 1 + d
  else n - 1

theorem caseTwoBeta_eq_of_ge {n : ℕ} (A : Fin n → Option Alph) (m d k : ℕ)
    (h : 8 * k + 1 ≤ ((rightShiftSet A m d).sort (· ≤ ·)).length) :
    caseTwoBeta A m d k =
      (((rightShiftSet A m d).sort (· ≤ ·))[8 * k]'(by omega)).1 - 1 + d := by
  unfold caseTwoBeta; exact dite_eq_left h

theorem caseTwoBeta_eq_sub_one_of_lt {n : ℕ} (A : Fin n → Option Alph) (m d k : ℕ)
    (h : ¬ 8 * k + 1 ≤ ((rightShiftSet A m d).sort (· ≤ ·)).length) :
    caseTwoBeta A m d k = n - 1 := by
  unfold caseTwoBeta; exact dite_eq_right h

/-- Helper: in a strictly increasing list `L : List (Fin N)` (the sorted list of a `Finset`),
for any index `p < L.length`, at least `L.length - p` elements of `L` are `≥ L[p]`, and
at least `p + 1` elements of `L` are `≤ L[p]`. -/
private theorem card_ge_sorted_getElem {N : ℕ} (S : Finset (Fin N)) (p : ℕ)
    (hp : p < (S.sort (· ≤ ·)).length) :
    S.card - p ≤ #{x ∈ S | ((S.sort (· ≤ ·))[p]'hp).1 ≤ x.1} := by
  set L := S.sort (· ≤ ·) with hL
  have hlen : L.length = S.card := S.length_sort _
  have hsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort _
  have hnodup : L.Nodup := S.sort_nodup _
  have hsub :
      (univ.filter fun q : Fin L.length => p ≤ q.1).image
          (fun q : Fin L.length => L[q.1]'q.2) ⊆
        S.filter (fun x => (L[p]'hp).1 ≤ x.1) := by
    intro x hx
    rcases mem_image.mp hx with ⟨q, hq, rfl⟩
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨(S.mem_sort _).mp (List.getElem_mem q.2), ?_⟩
    rcases eq_or_lt_of_le hq with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted p q.1 hp q.2 hlt
  have hinj : Set.InjOn (fun q : Fin L.length => L[q.1]'q.2)
      (univ.filter fun q : Fin L.length => p ≤ q.1) := by
    intro a _ b _ hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  have hcard_filter : (univ.filter fun q : Fin L.length => p ≤ q.1).card = L.length - p := by
    have hcompl : (univ.filter fun q : Fin L.length => q.1 < p).card = p := by
      have heq : (univ.filter fun q : Fin L.length => q.1 < p) =
          (univ : Finset (Fin p)).map
            ⟨fun r => ⟨r.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
        ext ⟨q, hq⟩
        simp only [mem_filter, mem_univ, true_and, mem_map]
        exact ⟨fun h => ⟨⟨q, h⟩, rfl⟩, fun ⟨⟨r, hr⟩, h⟩ => by cases h; exact hr⟩
      rw [heq, card_map, card_univ, Fintype.card_fin]
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin L.length)))
      (fun q => p ≤ q.1)
    simp only [not_le, card_univ, Fintype.card_fin, hcompl] at hsum
    omega
  calc S.card - p = L.length - p := by rw [hlen]
    _ = (univ.filter fun q : Fin L.length => p ≤ q.1).card := hcard_filter.symm
    _ = ((univ.filter fun q : Fin L.length => p ≤ q.1).image
          (fun q : Fin L.length => L[q.1]'q.2)).card := (card_image_of_injOn hinj).symm
    _ ≤ #{x ∈ S | (L[p]'hp).1 ≤ x.1} := card_le_card hsub

/-- Dual helper: in a sorted `Finset (Fin N)`, at least `p + 1` elements are `≤ L[p]`,
and strictly fewer than `p + 1` elements (i.e. at most `p`) are `< L[p]`. -/
private theorem card_le_sorted_getElem {N : ℕ} (S : Finset (Fin N)) (p : ℕ)
    (hp : p < (S.sort (· ≤ ·)).length) :
    p + 1 ≤ #{x ∈ S | x.1 ≤ ((S.sort (· ≤ ·))[p]'hp).1} := by
  set L := S.sort (· ≤ ·) with hL
  have hsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort _
  have hnodup : L.Nodup := S.sort_nodup _
  have hsub :
      (univ.filter fun q : Fin L.length => q.1 ≤ p).image
          (fun q : Fin L.length => L[q.1]'q.2) ⊆
        S.filter (fun x => x.1 ≤ (L[p]'hp).1) := by
    intro x hx
    rcases mem_image.mp hx with ⟨q, hq, rfl⟩
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨(S.mem_sort _).mp (List.getElem_mem q.2), ?_⟩
    rcases eq_or_lt_of_le hq with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted q.1 p q.2 hp hlt
  have hinj : Set.InjOn (fun q : Fin L.length => L[q.1]'q.2)
      (univ.filter fun q : Fin L.length => q.1 ≤ p) := by
    intro a _ b _ hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  have hcard_filter : (univ.filter fun q : Fin L.length => q.1 ≤ p).card = p + 1 := by
    have heq : (univ.filter fun q : Fin L.length => q.1 ≤ p) =
        (univ : Finset (Fin (p + 1))).map
          ⟨fun r => ⟨r.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
      ext ⟨q, hq⟩
      simp only [mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun h => ⟨⟨q, by omega⟩, rfl⟩, fun ⟨⟨r, hr⟩, h⟩ => by cases h; omega⟩
    rw [heq, card_map, card_univ, Fintype.card_fin]
  calc p + 1 = (univ.filter fun q : Fin L.length => q.1 ≤ p).card := hcard_filter.symm
    _ = ((univ.filter fun q : Fin L.length => q.1 ≤ p).image
          (fun q : Fin L.length => L[q.1]'q.2)).card := (card_image_of_injOn hinj).symm
    _ ≤ #{x ∈ S | x.1 ≤ (L[p]'hp).1} := card_le_card hsub

/-- Upper count helper: strictly more than `L[p]` has at most `S.card - p - 1` elements. -/
private theorem card_gt_sorted_getElem_le {N : ℕ} (S : Finset (Fin N)) (p : ℕ)
    (hp : p < (S.sort (· ≤ ·)).length) :
    #{x ∈ S | ((S.sort (· ≤ ·))[p]'hp).1 < x.1} ≤ S.card - (p + 1) := by
  have hle := card_le_sorted_getElem S p hp
  have hpart := card_filter_add_card_filter_not (s := S)
    (fun x => x.1 ≤ ((S.sort (· ≤ ·))[p]'hp).1)
  simp only [not_le] at hpart
  omega

/-- Upper count helper: strictly less than `L[p]` has at most `p` elements. -/
private theorem card_lt_sorted_getElem_le {N : ℕ} (S : Finset (Fin N)) (p : ℕ)
    (hp : p < (S.sort (· ≤ ·)).length) :
    #{x ∈ S | x.1 < ((S.sort (· ≤ ·))[p]'hp).1} ≤ p := by
  have hge := card_ge_sorted_getElem S p hp
  have hpart := card_filter_add_card_filter_not (s := S)
    (fun x => ((S.sort (· ≤ ·))[p]'hp).1 ≤ x.1)
  simp only [not_le] at hpart
  omega

/-- **Case 2 Interval Containment Theorem** (repaired `main.tex:272`):
Under the Case 2 hypotheses (`n < 2 * m`, `1 ≤ d < m`, `totalWildcards A B ≤ k`,
`shiftSum B d ≤ 6 * k`), every matching offset `0 ≤ i ≤ n - m` satisfies
`caseTwoAlpha A m d k ≤ i` and `i + m - 1 ≤ caseTwoBeta A m d k` (equivalently
`i + m ≤ caseTwoBeta A m d k + 1`), and `caseTwoBeta A m d k ≤ n - 1`. -/
theorem caseTwo_match_bounds {n m d k i : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hnm : n < 2 * m) (hd1 : 1 ≤ d) (hdm : d < m)
    (hwc : totalWildcards A B ≤ k) (hshiftB : shiftSum B d ≤ 6 * k)
    (hi : i + m ≤ n) (hmatch : matchesAt A B i hi) :
    caseTwoAlpha A m d k ≤ i ∧ i + m - 1 ≤ caseTwoBeta A m d k ∧
      caseTwoBeta A m d k ≤ n - 1 := by
  have hwin : windowShiftSum A d i hi ≤ 8 * k := lemma_two A B hwc hshiftB hi hmatch
  refine ⟨?_, ?_, ?_⟩
  · -- Lower bound: `caseTwoAlpha A m d k ≤ i`.
    unfold caseTwoAlpha
    dsimp only
    split_ifs with hlen
    · by_contra hlt
      push Not at hlt
      set L := (leftShiftSet A m d).sort (· ≤ ·)
      set p := L.length - (8 * k + 1)
      have hp : p < L.length := by omega
      have hge : (leftShiftSet A m d).card - p ≤
          #{x ∈ leftShiftSet A m d | (L[p]'hp).1 ≤ x.1} :=
        card_ge_sorted_getElem (leftShiftSet A m d) p hp
      have hLlen : L.length = (leftShiftSet A m d).card := (leftShiftSet A m d).length_sort _
      have h8k1 : 8 * k + 1 ≤ #{t ∈ leftShiftSet A m d | (L[p]'hp).1 ≤ t.1} := by omega
      -- Every `t ∈ leftShiftSet A m d` with `L[p] ≤ t` lies in `[i, i + m - d - 1]`.
      have hlt_le : i ≤ (L[p]'hp).1 := by
        change i < (L[p]'hp).1 + 1 at hlt
        omega
      have hinj : #{t ∈ leftShiftSet A m d | (L[p]'hp).1 ≤ t.1} ≤ windowShiftSum A d i hi := by
        rw [windowShiftSum_eq_card]
        refine card_le_card_of_injOn
          (fun t : Fin (n - d) =>
            if h : t.1 - i < m - d then (⟨t.1 - i, h⟩ : Fin (m - d)) else ⟨0, by omega⟩) ?_ ?_
        · intro t ht
          simp only [mem_coe, mem_filter, leftShiftSet, mem_univ, true_and] at ht ⊢
          have hsub : t.1 - i < m - d := by omega
          rw [dite_eq_left hsub]
          have hidx : (⟨i + (t.1 - i), by omega⟩ : Fin (n - d)) = t := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact ht.1.2
        · intro a ha b hb hab
          simp only [mem_coe, mem_filter, leftShiftSet, mem_univ, true_and] at ha hb
          dsimp only at hab
          have ha_sub : a.1 - i < m - d := by omega
          have hb_sub : b.1 - i < m - d := by omega
          rw [dite_eq_left ha_sub, dite_eq_left hb_sub] at hab
          have hval : a.1 - i = b.1 - i := Fin.mk.inj hab
          exact Fin.ext (by omega)
      omega
    · omega
  · -- Upper bound: `i + m - 1 ≤ caseTwoBeta A m d k`.
    unfold caseTwoBeta
    dsimp only
    split_ifs with hlen
    · by_contra hlt
      push Not at hlt
      set R := (rightShiftSet A m d).sort (· ≤ ·)
      have hp : 8 * k < R.length := by omega
      have hle : 8 * k + 1 ≤ #{x ∈ rightShiftSet A m d | x.1 ≤ (R[8 * k]'hp).1} :=
        card_le_sorted_getElem (rightShiftSet A m d) (8 * k) hp
      change (R[8 * k]'hp).1 - 1 + d < i + m - 1 at hlt
      have hr_mem : R[8 * k]'hp ∈ rightShiftSet A m d :=
        ((rightShiftSet A m d).mem_sort _).mp (List.getElem_mem hp)
      have hr_ge : m - 1 ≤ (R[8 * k]'hp).1 := (mem_filter.mp hr_mem).2.1
      have hi_le : i ≤ m - 1 := by omega
      have hwin_ge : (R[8 * k]'hp).1 < i + (m - d) := by omega
      have hinj : #{t ∈ rightShiftSet A m d | t.1 ≤ (R[8 * k]'hp).1} ≤
          windowShiftSum A d i hi := by
        rw [windowShiftSum_eq_card]
        refine card_le_card_of_injOn
          (fun t : Fin (n - d) =>
            if h : t.1 - i < m - d then (⟨t.1 - i, h⟩ : Fin (m - d)) else ⟨0, by omega⟩) ?_ ?_
        · intro t ht
          simp only [mem_coe, mem_filter, rightShiftSet, mem_univ, true_and] at ht ⊢
          have hsub : t.1 - i < m - d := by omega
          rw [dite_eq_left hsub]
          have hidx : (⟨i + (t.1 - i), by omega⟩ : Fin (n - d)) = t := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact ht.1.2
        · intro a ha b hb hab
          simp only [mem_coe, mem_filter, rightShiftSet, mem_univ, true_and] at ha hb
          dsimp only at hab
          have ha_sub : a.1 - i < m - d := by omega
          have hb_sub : b.1 - i < m - d := by omega
          rw [dite_eq_left ha_sub, dite_eq_left hb_sub] at hab
          have hval : a.1 - i = b.1 - i := Fin.mk.inj hab
          exact Fin.ext (by omega)
      omega
    · omega
  · -- `caseTwoBeta A m d k ≤ n - 1`.
    unfold caseTwoBeta
    dsimp only
    split_ifs with hlen
    · set R := (rightShiftSet A m d).sort (· ≤ ·)
      have hp : 8 * k < R.length := by omega
      have hlt : (R[8 * k]'hp).1 < n - d := (R[8 * k]'hp).2
      omega
    · exact le_rfl

/-- **Case 2 Sparsity Bound** (repaired `main.tex:272`):
Between `caseTwoAlpha A m d k` and `caseTwoBeta A m d k - d`, the number of indices `t` with
`S(A, d)_t = 1` is at most `16 * k + d - 1` (at most `8 * k` in `[α, m - d - 1]`, at most
`d - 1` in `[m - d, m - 2]`, and at most `8 * k` in `[m - 1, β - d]`). -/
theorem caseTwo_shift_card_le {n m d k : ℕ} (A : Fin n → Option Alph)
    (hd1 : 1 ≤ d) (hdm : d < m) (hmn : m ≤ n) :
    #{t : Fin (n - d) | caseTwoAlpha A m d k ≤ t.1 ∧ t.1 + d ≤ caseTwoBeta A m d k ∧
        shiftBit A d t = true} ≤ 16 * k + d - 1 := by
  set α := caseTwoAlpha A m d k
  set β := caseTwoBeta A m d k
  set T := univ.filter fun t : Fin (n - d) => α ≤ t.1 ∧ t.1 + d ≤ β ∧ shiftBit A d t = true
  set T1 := univ.filter fun t : Fin (n - d) => α ≤ t.1 ∧ t.1 + d < m ∧ shiftBit A d t = true
  set T2 := univ.filter fun t : Fin (n - d) => m - d ≤ t.1 ∧ t.1 < m - 1
  set T3 := univ.filter fun t : Fin (n - d) => m - 1 ≤ t.1 ∧ t.1 + d ≤ β ∧ shiftBit A d t = true
  have hcover : T ⊆ (T1 ∪ T2) ∪ T3 := by
    intro t ht
    simp only [T, mem_filter, mem_univ, true_and] at ht
    simp only [mem_union, T1, T2, T3, mem_filter, mem_univ, true_and]
    by_cases h1 : t.1 + d < m
    · exact Or.inl (Or.inl ⟨ht.1, h1, ht.2.2⟩)
    · by_cases h2 : t.1 < m - 1
      · exact Or.inl (Or.inr ⟨by omega, h2⟩)
      · exact Or.inr ⟨by omega, ht.2.1, ht.2.2⟩
  have hT1 : T1.card ≤ 8 * k := by
    by_cases hlen : 8 * k + 1 ≤ ((leftShiftSet A m d).sort (· ≤ ·)).length
    · have hlen_card : 8 * k + 1 ≤ (leftShiftSet A m d).card := by
        rwa [← (leftShiftSet A m d).length_sort (· ≤ ·)]
      have hα_eq : caseTwoAlpha A m d k =
          (((leftShiftSet A m d).sort (· ≤ ·))[
            ((leftShiftSet A m d).sort (· ≤ ·)).length - (8 * k + 1)]'(by omega)).1 + 1 := by
        unfold caseTwoAlpha
        exact dite_eq_left hlen
      have hsub : T1 ⊆ (leftShiftSet A m d).filter (fun t =>
          (((leftShiftSet A m d).sort (· ≤ ·))[
            ((leftShiftSet A m d).sort (· ≤ ·)).length - (8 * k + 1)]'(by omega)).1 < t.1) := by
        intro t ht
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨?_, ?_⟩
        · simp only [leftShiftSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ht.2.2.1, ht.2.2.2⟩
        · have hα_le : caseTwoAlpha A m d k ≤ t.1 := ht.2.1
          rw [hα_eq] at hα_le
          omega
      have hgt := card_gt_sorted_getElem_le (leftShiftSet A m d)
        (((leftShiftSet A m d).sort (· ≤ ·)).length - (8 * k + 1)) (by omega)
      have hlen_eq : ((leftShiftSet A m d).sort (· ≤ ·)).length = (leftShiftSet A m d).card :=
        (leftShiftSet A m d).length_sort _
      exact (card_le_card hsub).trans (by omega)
    · have hsub : T1 ⊆ leftShiftSet A m d := by
        intro t ht
        simp only [T1, leftShiftSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht.2
      have hlen_eq : ((leftShiftSet A m d).sort (· ≤ ·)).length = (leftShiftSet A m d).card :=
        (leftShiftSet A m d).length_sort _
      exact (card_le_card hsub).trans (by omega)
  have hT2 : T2.card ≤ d - 1 := by
    by_cases hd2 : d = 1
    · have hemp : T2 = ∅ := by
        ext t
        simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.card_empty]
      omega
    · have hinj : T2.card ≤ (univ : Finset (Fin (d - 1))).card := by
        refine card_le_card_of_injOn (fun t : Fin (n - d) =>
          if h : t.1 - (m - d) < d - 1 then (⟨t.1 - (m - d), h⟩ : Fin (d - 1))
          else ⟨0, by omega⟩) ?_ ?_
        · intro t _
          simp only [mem_coe, mem_univ]
        · intro a ha b hb hab
          simp only [T2, mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          dsimp only at hab
          have ha' : a.1 - (m - d) < d - 1 := by omega
          have hb' : b.1 - (m - d) < d - 1 := by omega
          rw [dite_eq_left ha', dite_eq_left hb'] at hab
          have hval : a.1 - (m - d) = b.1 - (m - d) := Fin.mk.inj hab
          exact Fin.ext (by omega)
      simpa only [card_univ, Fintype.card_fin] using hinj
  have hT3 : T3.card ≤ 8 * k := by
    by_cases hlen : 8 * k + 1 ≤ ((rightShiftSet A m d).sort (· ≤ ·)).length
    · have hβ_eq : caseTwoBeta A m d k =
          (((rightShiftSet A m d).sort (· ≤ ·))[8 * k]'(by omega)).1 - 1 + d := by
        unfold caseTwoBeta
        exact dite_eq_left hlen
      have hr_mem : ((rightShiftSet A m d).sort (· ≤ ·))[8 * k]'(by omega) ∈ rightShiftSet A m d :=
        ((rightShiftSet A m d).mem_sort _).mp (List.getElem_mem _)
      have hr_pos : 1 ≤ (((rightShiftSet A m d).sort (· ≤ ·))[8 * k]'(by omega)).1 := by
        have := (Finset.mem_filter.mp hr_mem).2.1
        omega
      have hsub : T3 ⊆ (rightShiftSet A m d).filter (fun t =>
          t.1 < (((rightShiftSet A m d).sort (· ≤ ·))[8 * k]'(by omega)).1) := by
        intro t ht
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨?_, ?_⟩
        · simp only [rightShiftSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ht.2.1, ht.2.2.2⟩
        · have hβ_le : t.1 + d ≤ caseTwoBeta A m d k := ht.2.2.1
          rw [hβ_eq] at hβ_le
          omega
      exact (card_le_card hsub).trans (card_lt_sorted_getElem_le (rightShiftSet A m d) (8 * k) _)
    · have hsub : T3 ⊆ rightShiftSet A m d := by
        intro t ht
        simp only [T3, rightShiftSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨ht.1, ht.2.2⟩
      have hlen_eq : ((rightShiftSet A m d).sort (· ≤ ·)).length = (rightShiftSet A m d).card :=
        (rightShiftSet A m d).length_sort _
      exact (card_le_card hsub).trans (by omega)
  calc T.card ≤ ((T1 ∪ T2) ∪ T3).card := card_le_card hcover
    _ ≤ (T1 ∪ T2).card + T3.card := card_union_le _ _
    _ ≤ T1.card + T2.card + T3.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ 8 * k + (d - 1) + 8 * k := by omega
    _ = 16 * k + d - 1 := by omega

/-- **Formalization Note 1 (a) — Counterexample to the literal `i ≤ m - 1` pivot for `α`
(`main.tex:272`)**:
Under all standing hypotheses of Section 3 and Case 2 (`n = 100`, `m = 90`, `n / 2 < m ≤ n`,
`k = 10 ≥ √n`, `d = 1`, `1 ≤ d < k`, `totalWildcards A B = k`, `shiftSum B d = 6 * k`),
`A[0, 89]` matches `B`, yet the prose definition of `α` using `i ≤ m - 1` finds `81 = 8k + 1`
indices `t ≤ 89` with `S(A, 1)_t = 1` whose minimum is `0`, yielding `α_paper = 1 > 0` and
excluding the valid match at `i = 0`. -/
theorem counterexample_paper_caseTwoAlpha :
    ∃ (A : Fin 100 → Option Bool) (B : Fin 90 → Option Bool),
      totalWildcards A B = 10 ∧
      Real.sqrt 100 ≤ 10 ∧
      shiftSum B 1 = 60 ∧
      matchesAt A B 0 (by omega) ∧
      let S_paper := univ.filter fun t : Fin 99 => t.1 ≤ 89 ∧ shiftBit A 1 t = true
      S_paper.card = 81 ∧
      ∀ t ∈ S_paper, 0 ≤ t.1 ∧ (∀ m_min ∈ S_paper, m_min.1 = 0 → m_min.1 + 1 > 0) ∧
        (⟨0, by omega⟩ : Fin 99) ∈ S_paper := by
  let B : Fin 90 → Option Bool := fun j =>
    if j.1 ≤ 60 then some (j.1 % 2 == 0) else some true
  let A : Fin 100 → Option Bool := fun j =>
    if h : j.1 < 90 then
      if j.1 = 62 ∨ j.1 = 64 ∨ j.1 = 66 ∨ j.1 = 68 ∨ j.1 = 70 ∨
         j.1 = 72 ∨ j.1 = 74 ∨ j.1 = 76 ∨ j.1 = 78 ∨ j.1 = 80 then none
      else B ⟨j.1, h⟩
    else some false
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · have h10 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · decide
  · decide
  · decide
  · refine fun t _ => ⟨Nat.zero_le _, fun _ _ => by omega, ?_⟩
    decide

/-- **Formalization Note 1 (b) — Counterexample to the literal search range `α ≤ i ≤ β - m`
(`main.tex:272`)**:
Under all standing hypotheses (`n = 16`, `m = 16`, `n / 2 < m ≤ n`, `k = 4 = √n`, `d = 1 < k`,
`totalWildcards A B = 4`, `shiftSum B 1 ≤ 24`), `β = n - 1 = 15` and `i = 0 = n - m` is the
unique match, yet `0 < 15 - 16 + 1` fails (`β - m = 15 - 16 = 0` in `ℕ`, and in `ℤ`
`β - m = -1 < 0 = i` and `i < β - m + 1` is `0 < 0`, which is false). -/
theorem counterexample_paper_caseTwo_upper_bound :
    ∃ (A : Fin 16 → Option Bool) (B : Fin 16 → Option Bool),
      totalWildcards A B = 4 ∧
      Real.sqrt 16 ≤ 4 ∧
      shiftSum B 1 ≤ 24 ∧
      matchesAt A B 0 (by omega) ∧
      caseTwoBeta A 16 1 4 = 15 ∧
      ¬ ((0 : ℤ) ≤ (caseTwoBeta A 16 1 4 : ℤ) - 16) ∧
      ¬ ((0 : ℤ) < (caseTwoBeta A 16 1 4 : ℤ) - 16 + 1) := by
  let B : Fin 16 → Option Bool := fun j => if j.1 < 4 then none else some true
  let A : Fin 16 → Option Bool := fun _ => some true
  have hbeta : caseTwoBeta A 16 1 4 = 15 := by
    have hemp : rightShiftSet A 16 1 = ∅ := by
      ext t
      simp [rightShiftSet, shiftBit_eq_true_iff, A]
    unfold caseTwoBeta
    simp [hemp]
  refine ⟨A, B, ?_, ?_, ?_, ?_, hbeta, ?_, ?_⟩
  · decide
  · have h4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · decide
  · decide
  · omega
  · omega

end CombinatorialLemmas

section StructuralReductions

universe u

variable {Alph : Type u}

/-! ### Section 3.3 Block Reduction (`main.tex:277-283`, repaired) and Counterexample -/

/-- Number of length-`(2 * m - 1)` blocks covering `A : Fin n → Option Alph` when `2 * m ≤ n`
(repaired from `⌈n / m⌉` to `n / m` in `main.tex:280`). -/
@[expose] def blockCount (n m : ℕ) : ℕ := n / m

/-- Explicit quotient formula for `blockCount`. -/
theorem blockCount_eq_div (n m : ℕ) : blockCount n m = n / m := rfl

/-- Starting index in `A` of the `r`-th block (`0 ≤ r < n / m`, length `2 * m - 1`):
`r * m` for `r + 1 < n / m`, and `n - (2 * m - 1)` for the final block `r + 1 = n / m`. -/
@[expose] def blockStart (n m r : ℕ) : ℕ :=
  if r + 1 < n / m then r * m else n - (2 * m - 1)

/-- Every block starting index stays within bounds for a length-`(2 * m - 1)` slice of `A`. -/
theorem blockStart_add_le {n m r : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    blockStart n m r + (2 * m - 1) ≤ n := by
  unfold blockStart
  split_ifs with hlt
  · have hmul : (r + 2) * m ≤ (n / m) * m := Nat.mul_le_mul_right m (by omega)
    have hdiv : (n / m) * m ≤ n := Nat.div_mul_le_self n m
    have h1 : (r + 2) * m = r * m + 2 * m := by ring
    omega
  · omega

/-- The `r`-th length-`(2 * m - 1)` block subword `A^r` (`main.tex:277-282`, repaired). -/
@[expose] def blockSubword {n m : ℕ} (A : Fin n → Option Alph) (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    (r : Fin (blockCount n m)) : Fin (2 * m - 1) → Option Alph :=
  subword A (blockStart n m r.1) (blockStart_add_le hm h2m)

/-- Every block `A^r` satisfies the Section 3 assumption `|A^r| / 2 < |B| ≤ |A^r|`. -/
theorem block_length_bounds {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m - 1 : ℕ) : ℝ) / 2 < m ∧ m ≤ 2 * m - 1 := by
  constructor
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    linarith
  · omega

/-- Every block `A^r` has at most as many wildcards as `A`. -/
theorem totalWildcards_blockSubword_le {n m : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (r : Fin (blockCount n m)) :
    totalWildcards (blockSubword A hm h2m r) B ≤ totalWildcards A B := by
  suffices h : wildcardCount (blockSubword A hm h2m r) ≤ wildcardCount A by
    rw [totalWildcards_eq_add, totalWildcards_eq_add]
    omega
  rw [wildcardCount_eq_card, wildcardCount_eq_card]
  refine card_le_card_of_injOn
    (fun j : Fin (2 * m - 1) =>
      (⟨blockStart n m r.1 + j.1,
        lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) (blockStart_add_le hm h2m)⟩ : Fin n))
    ?_ ?_
  · intro j hj
    simp only [mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa only [blockSubword, subword_apply] using hj
  · intro a _ b _ hab
    have hval : blockStart n m r.1 + a.1 = blockStart n m r.1 + b.1 := congrArg Fin.val hab
    exact Fin.ext (by omega)

/-- **Block Reduction Equivalence** (`arXiv:2507.13885`, `main.tex:277-283`, repaired):
When `1 ≤ m` and `2 * m ≤ n`, `A` contains a wildcard match for `B` iff at least one of the
`n / m` blocks `A^r` of length `2 * m - 1` contains a wildcard match for `B`. -/
theorem hasWildcardMatch_iff_exists_block {n m : ℕ} (A : Fin n → Option Alph)
    (B : Fin m → Option Alph) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    HasWildcardMatch A B ↔
      ∃ r : Fin (blockCount n m), HasWildcardMatch (blockSubword A hm h2m r) B := by
  have hbc : 2 ≤ blockCount n m := by
    unfold blockCount
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  constructor
  · rintro ⟨i, hi, hmatch⟩
    by_cases htail : n - (2 * m - 1) ≤ i
    · refine ⟨⟨blockCount n m - 1, by omega⟩, i - (n - (2 * m - 1)), ?_, ?_⟩
      · omega
      · intro j
        have hstart : blockStart n m (blockCount n m - 1) = n - (2 * m - 1) := by
          unfold blockStart blockCount
          exact ite_eq_right (by omega)
        have hidx : (⟨blockStart n m (blockCount n m - 1) + (i - (n - (2 * m - 1)) + j.1),
            by omega⟩ : Fin n) = ⟨i + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa only [blockSubword, subword_apply, hidx] using hmatch j
    · push Not at htail
      set r := i / m
      have hr_lt : r + 1 < n / m := by
        have h1 : (r + 2) * m ≤ n := by
          have hrm : r * m ≤ i := Nat.div_mul_le_self i m
          have h2 : (r + 2) * m = r * m + 2 * m := by ring
          omega
        have h2 : r + 2 ≤ n / m := (Nat.le_div_iff_mul_le (by omega)).mpr h1
        omega
      have hstart : blockStart n m r = r * m := by
        unfold blockStart
        simp [hr_lt]
      have hmod : i - r * m < m := by
        have hlt : i < r * m + m := by
          simpa [r] using Nat.lt_div_mul_add (a := i) (b := m) (by omega)
        have hrm : r * m ≤ i := Nat.div_mul_le_self i m
        omega
      refine ⟨⟨r, by unfold blockCount; omega⟩, i - r * m, by omega, ?_⟩
      intro j
      have hrm : r * m ≤ i := Nat.div_mul_le_self i m
      have hidx : (⟨blockStart n m r + (i - r * m + j.1), by omega⟩ : Fin n) =
          ⟨i + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
      simpa only [blockSubword, subword_apply, hidx] using hmatch j
  · rintro ⟨r, j, hj, hmatch⟩
    have hbound := blockStart_add_le (r := r.1) hm h2m
    refine ⟨blockStart n m r.1 + j, by omega, ?_⟩
    intro t
    have hidx : (⟨blockStart n m r.1 + j + t.1, by omega⟩ : Fin n) =
        ⟨blockStart n m r.1 + (j + t.1), by omega⟩ := Fin.ext (by dsimp; omega)
    simpa only [blockSubword, subword_apply, hidx] using hmatch t

/-- **Formalization Note 2 — Counterexample to the literal block formula (`main.tex:280`)**:
For `n = 9`, `m = 4` (`m ≤ n / 2`), `⌈n / m⌉ = 3`, the literal formula
`A^i = A[(i - 1) m, (i - 1) m + 2m - 2]` for `i = 2 < ⌈n / m⌉` gives right endpoint
`(2 - 1) * 4 + 2 * 4 - 2 = 10 > 8 = n - 1`, exceeding the bounds of `A[0, n - 1]`. -/
theorem counterexample_paper_block_out_of_bounds :
    let n := 9
    let m := 4
    let ceilDiv := (n + m - 1) / m
    let i := 2
    2 * m ≤ n ∧ 1 ≤ i ∧ i < ceilDiv ∧ n - 1 < (i - 1) * m + 2 * m - 2 := by
  decide

/-! ### Introduction Footnote 1: Delimiter Padding (`main.tex:190`) -/

/-- Pad a string `X : Fin n → Option Alph` to length `2 * n` over `Option (Option Alph)` by
replacing each symbol `X_j` with `[some none, X_j.map some]`, where `some none` represents the fresh
delimiter `$` not occurring in the original alphabet (`main.tex:190`, Footnote 1). -/
@[expose] def padWithDelimiter {n : ℕ} (X : Fin n → Option Alph) :
    Fin (2 * n) → Option (Option Alph) :=
  fun i => if i.1 % 2 = 0 then some none else (X ⟨i.1 / 2, by omega⟩).map some

/-- Variant of `padWithDelimiter` on the pattern `B` allowing an arbitrary subset `W ⊆ Fin m`
(with at least one intact delimiter position `j₀ ∉ W`) of delimiter `$` positions to be turned
into wildcards `none` (`main.tex:190`, Footnote 1). -/
@[expose] def padPatternWithWildcards {m : ℕ} (B : Fin m → Option Alph) (W : Finset (Fin m)) :
    Fin (2 * m) → Option (Option Alph) :=
  fun i =>
    if i.1 % 2 = 0 then
      if (⟨i.1 / 2, by omega⟩ : Fin m) ∈ W then none else some none
    else (B ⟨i.1 / 2, by omega⟩).map some

/-- **Footnote 1 Equivalence** (`arXiv:2507.13885`, `main.tex:190`):
Replacing every character `x` in `A` and `B` by `$x` (with a fresh delimiter `$`) and turning
any proper subset `W` of the pattern's `$` characters into wildcards (leaving at least one `$`
intact) preserves `HasWildcardMatch` identically. -/
theorem hasWildcardMatch_padWithDelimiter_iff {n m : ℕ} (A : Fin n → Option Alph)
    (B : Fin m → Option Alph) (W : Finset (Fin m)) :
    HasWildcardMatch (padWithDelimiter A) (padPatternWithWildcards B W) ↔
      HasWildcardMatch A B := by
  constructor
  · rintro ⟨i, hi, hmatch⟩
    by_cases heven : i % 2 = 0
    · refine ⟨i / 2, by omega, ?_⟩
      intro j
      have hm := hmatch ⟨2 * j.1 + 1, by omega⟩
      simp only [subword_apply, padWithDelimiter, padPatternWithWildcards] at hm
      have hBodd : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hAodd : (i + (2 * j.1 + 1)) % 2 ≠ 0 := by omega
      simp only [hBodd, hAodd, ↓reduceIte] at hm
      have hAidx : (⟨(i + (2 * j.1 + 1)) / 2, by omega⟩ : Fin n) = ⟨i / 2 + j.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hBidx : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [hAidx, hBidx] at hm
      rcases hm with h | h | h
      · exact Or.inl (Option.map_eq_none_iff.mp h)
      · exact Or.inr (Or.inl (Option.map_eq_none_iff.mp h))
      · exact Or.inr (Or.inr (Option.map_injective (Option.some_injective Alph) h))
    · -- When `i` is odd, every odd position `2j + 1` of `B'` aligns with a delimiter `$` in `A'`,
      -- forcing every entry of `B` to be a wildcard, so `A[0, m - 1]` trivially matches `B`.
      refine ⟨0, by omega, ?_⟩
      intro j
      have hm := hmatch ⟨2 * j.1 + 1, by omega⟩
      simp only [subword_apply, padWithDelimiter, padPatternWithWildcards] at hm
      have hBodd : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hAeven : (i + (2 * j.1 + 1)) % 2 = 0 := by omega
      simp only [hBodd, hAeven, ↓reduceIte] at hm
      have hBidx : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [hBidx] at hm
      have hBj : B j = none := by
        rcases hm with h | h | h
        · simp at h
        · exact Option.map_eq_none_iff.mp h
        · cases hBval : B j with
          | none => rfl
          | some c => simp [hBval] at h
      rw [hBj]
      exact charMatch_none_right _
  · rintro ⟨i, hi, hmatch⟩
    refine ⟨2 * i, by omega, ?_⟩
    intro j
    simp only [subword_apply, padWithDelimiter, padPatternWithWildcards]
    by_cases hje : j.1 % 2 = 0
    · have hAe : (2 * i + j.1) % 2 = 0 := by omega
      simp only [hAe, hje, ↓reduceIte]
      split_ifs
      · exact charMatch_none_right _
      · exact charMatch_refl _
    · have hAo : (2 * i + j.1) % 2 ≠ 0 := by omega
      simp only [hAo, hje, ↓reduceIte]
      have hm := hmatch ⟨j.1 / 2, by omega⟩
      have hdiv : (2 * i + j.1) / 2 = i + j.1 / 2 := by omega
      have hidx : (⟨(2 * i + j.1) / 2, by omega⟩ : Fin n) = ⟨i + j.1 / 2, by omega⟩ :=
        Fin.ext hdiv
      rw [hidx]
      rcases hm with h | h | h
      · rw [subword_apply] at h; rw [h]; simp
      · rw [h]; simp
      · rw [subword_apply] at h; rw [h]; exact charMatch_refl _

end StructuralReductions

end Papers.arxiv_2507_13885
