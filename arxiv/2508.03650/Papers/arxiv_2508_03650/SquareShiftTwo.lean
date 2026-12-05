module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03650.Defs

import Mathlib.Tactic.Ring

/-!
# Extremal Lower Bounds for Forbidden Differences $S + 2$

This module formalizes the lower bounds on the finitary extremal function `D(S + 2, N)` for
positive squares shifted by `2`, modeled by `forbidDiffMax (shiftSet posSquareSet 2) N`.

## Main declarations

- `forbidDiffMax_posSquareSet_add_two_one`,
  `not_ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two_one`,
  `sp2_piecewise_fails_at_one`: exact value `D(S + 2, 1) = 1` and explicit disproofs at `N = 1`
  of both the strict bound `⌈N / 4⌉ < D(S + 2, N)` and the piecewise lower bound.
- `sp2LowerBound`, `sp2LowerBound_def`, `sp2LowerBound_mod_two`,
  `sp2LowerBound_mod_zero_or_three`, `sp2LowerBound_mod_one`, `sp2LowerBound_one`,
  `sp2LowerBound_149`: the piecewise lower-bound expression in terms of `j = (N + 3) / 4`.
- `ceil_div_four_eq`: identity `⌈(N : ℝ) / 4⌉₊ = (N + 3) / 4` for every `N : ℕ`.
- `sp2LowerBound_le_forbidDiffMax`: repaired piecewise lower bound
  `sp2LowerBound N ≤ forbidDiffMax (shiftSet posSquareSet 2) N` for all `2 ≤ N`.
- `ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two`: repaired strict inequality
  `⌈(N : ℝ) / 4⌉₊ < forbidDiffMax (shiftSet posSquareSet 2) N` for all `2 ≤ N` satisfying
  `N ≠ 4 * k ^ 2 + 5` for every `0 < k`.
- `thirtyEight_le_forbidDiffMax_posSquareSet_add_two_149`: explicit lower bound
  `38 ≤ forbidDiffMax (shiftSet posSquareSet 2) 149` at the exceptional value `N = 149`.

## Source correspondence

Corresponds to `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`), Section 3 (`Sp2`):
- Lower-bound theorem for `D(S + 2, N)` via the `(S + 2)`-sets `{1} ∪ {4r + 2 : r < j - 1}` and
  its extensions `{1, 2, 6, ..., 4j - 6} ∪ {4j - 2}` and `{1, 2, 6, ..., 4j - 6} ∪ {4j - 5}`,
  restricted to `2 ≤ N`.
- Concluding computational remark of Section 3 (`38 ≤ D(S + 2, 149)`).

## Formalization Notes

In `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`), Section 3 (`Sp2`) states both
`D(S + 2, N) > ⌈N / 4⌉` (for `N` not of the form `4k^2 + 5` with `k ∈ ℕ`) and the piecewise lower
bound `sp2LowerBound N ≤ D(S + 2, N)` for all positive integers `N ∈ ℕ` (`1 ≤ N`). At `N = 1`,
`1` is not of the form `4k^2 + 5`, `⌈1 / 4⌉ = 1`, and `4 * 1 - 6 = -2 ∉ S + 2`, so the piecewise
formula gives `2`, whereas `D(S + 2, 1) = 1`. Restricting both statements to `2 ≤ N` repairs the
discrepancy.
-/

@[expose] public section

namespace Papers.arxiv_2508_03650

section ArithmeticHelpers

private lemma three_le_of_mem_posSquareSet_add_two {z : ℤ}
    (hz : z ∈ shiftSet posSquareSet 2) : 3 ≤ z := by
  obtain ⟨n, hn, hsub⟩ := (mem_posSquareSet_iff (z - 2)).mp
    ((mem_shiftSet_sub_iff posSquareSet 2 z).mp hz)
  have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  have hsqZ : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast hsq
  omega

private lemma mod_four_of_mem_posSquareSet_add_two {z : ℤ}
    (hz : z ∈ shiftSet posSquareSet 2) : z % 4 = 2 ∨ z % 4 = 3 := by
  obtain ⟨n, -, hsub⟩ := (mem_posSquareSet_iff (z - 2)).mp
    ((mem_shiftSet_sub_iff posSquareSet 2 z).mp hz)
  have hzn : z = (n : ℤ) ^ 2 + 2 := by omega
  let q : ℤ := (n : ℤ) / 2
  have hpar : (n : ℤ) % 2 = 0 ∨ (n : ℤ) % 2 = 1 := by omega
  rcases hpar with h0 | h1
  · left
    have hnq : (n : ℤ) = 2 * q := by omega
    have h4 : z = 4 * q ^ 2 + 2 := by rw [hzn, hnq]; ring
    omega
  · right
    have hnq : (n : ℤ) = 2 * q + 1 := by omega
    have h4 : z = 4 * (q ^ 2 + q) + 3 := by rw [hzn, hnq]; ring
    omega

private lemma notMem_posSquareSet_add_two_of_le_two {z : ℤ} (hz : z ≤ 2) :
    z ∉ shiftSet posSquareSet 2 :=
  fun h ↦ absurd (three_le_of_mem_posSquareSet_add_two h) (by omega)

private lemma notMem_posSquareSet_add_two_of_mod_four {z : ℤ} (hz : z % 4 = 0 ∨ z % 4 = 1) :
    z ∉ shiftSet posSquareSet 2 := by
  intro h
  rcases mod_four_of_mem_posSquareSet_add_two h with h2 | h3 <;> omega

private lemma eq_four_mul_sq_add_five_of_mem {N : ℕ} (hmod : N % 4 = 1)
    (hmem : (4 * (((N + 3) / 4 : ℕ) : ℤ) - 6) ∈ shiftSet posSquareSet 2) :
    ∃ k : ℕ, 0 < k ∧ N = 4 * k ^ 2 + 5 := by
  let j : ℕ := (N + 3) / 4
  have hjN : (N : ℤ) = 4 * (j : ℤ) - 3 := by omega
  obtain ⟨n, hn, hsub⟩ := (mem_posSquareSet_iff ((4 * (j : ℤ) - 6) - 2)).mp
    ((mem_shiftSet_sub_iff posSquareSet 2 (4 * (j : ℤ) - 6)).mp hmem)
  have hneven : (n : ℤ) % 2 = 0 := by
    by_contra hodd
    have h1 : (n : ℤ) % 2 = 1 := by omega
    let m : ℤ := (n : ℤ) / 2
    have hnm : (n : ℤ) = 2 * m + 1 := by omega
    have h4 : 4 * (j : ℤ) - 8 = 4 * (m ^ 2 + m) + 1 := by
      have : (n : ℤ) ^ 2 = 4 * (m ^ 2 + m) + 1 := by rw [hnm]; ring
      omega
    omega
  let k : ℕ := n / 2
  have hk : 0 < k := by omega
  have hnk : (n : ℤ) = 2 * (k : ℤ) := by omega
  have h4 : 4 * (j : ℤ) - 8 = 4 * (k : ℤ) ^ 2 := by
    have : (n : ℤ) ^ 2 = 4 * (k : ℤ) ^ 2 := by rw [hnk]; ring
    omega
  have hN_int : (N : ℤ) = 4 * (k : ℤ) ^ 2 + 5 := by omega
  exact ⟨k, hk, by exact_mod_cast hN_int⟩

end ArithmeticHelpers

section LowerBoundDefinition

/-- At $N = 1$, the extremal forbidden-difference count $D(S + 2, 1)$ equals $1$. -/
theorem forbidDiffMax_posSquareSet_add_two_one :
    forbidDiffMax (shiftSet posSquareSet 2) 1 = 1 :=
  forbidDiffMax_one (shiftSet posSquareSet 2)

/-- Disproof at $N = 1$ of the strict inequality $\lceil N / 4 \rceil < D(S + 2, N)$: since
$(1 + 3) / 4 = 1$ and $D(S + 2, 1) = 1$, strict inequality fails at $N = 1$. -/
theorem not_ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two_one :
    ¬ ((1 + 3) / 4 < forbidDiffMax (shiftSet posSquareSet 2) 1) := by
  rw [forbidDiffMax_posSquareSet_add_two_one]
  decide

/-- Piecewise lower bound expression for $D(S + 2, N)$ in terms of $j = (N + 3) / 4$:
- `j + 1` when `N ≡ 2 (mod 4)`;
- `j + 1` if `4j - 2 ∈ S + 2`, else `j + 2`, when `N ≡ 0` or `3 (mod 4)`;
- `j` if `4j - 6 ∈ S + 2`, else `j + 1`, when `N ≡ 1 (mod 4)`. -/
noncomputable def sp2LowerBound (N : ℕ) : ℕ :=
  let j := (N + 3) / 4
  if N % 4 = 2 then j + 1
  else if N % 4 = 0 ∨ N % 4 = 3 then
    @ite ℕ ((4 * (j : ℤ) - 2) ∈ shiftSet posSquareSet 2) (Classical.propDecidable _)
      (j + 1) (j + 2)
  else
    @ite ℕ ((4 * (j : ℤ) - 6) ∈ shiftSet posSquareSet 2) (Classical.propDecidable _)
      j (j + 1)

/-- Definitional unfolding of `sp2LowerBound`. -/
theorem sp2LowerBound_def (N : ℕ) :
    sp2LowerBound N =
      let j := (N + 3) / 4
      if N % 4 = 2 then j + 1
      else if N % 4 = 0 ∨ N % 4 = 3 then
        @ite ℕ ((4 * (j : ℤ) - 2) ∈ shiftSet posSquareSet 2) (Classical.propDecidable _)
          (j + 1) (j + 2)
      else
        @ite ℕ ((4 * (j : ℤ) - 6) ∈ shiftSet posSquareSet 2) (Classical.propDecidable _)
          j (j + 1) :=
  rfl

/-- Evaluation of `sp2LowerBound N` when $N \equiv 2 \pmod{4}$. -/
theorem sp2LowerBound_mod_two {N : ℕ} (h : N % 4 = 2) :
    sp2LowerBound N = (N + 3) / 4 + 1 := by
  rw [sp2LowerBound_def]
  simp only [h, ↓reduceIte]

/-- Evaluation of `sp2LowerBound N` when $N \equiv 0$ or $3 \pmod{4}$. -/
theorem sp2LowerBound_mod_zero_or_three {N : ℕ} (h : N % 4 = 0 ∨ N % 4 = 3) :
    sp2LowerBound N =
      @ite ℕ ((4 * (((N + 3) / 4 : ℕ) : ℤ) - 2) ∈ shiftSet posSquareSet 2)
        (Classical.propDecidable _) ((N + 3) / 4 + 1) ((N + 3) / 4 + 2) := by
  have hne2 : N % 4 ≠ 2 := by omega
  rw [sp2LowerBound_def]
  simp only [hne2, ↓reduceIte, h]

/-- Evaluation of `sp2LowerBound N` when $N \equiv 1 \pmod{4}$. -/
theorem sp2LowerBound_mod_one {N : ℕ} (h : N % 4 = 1) :
    sp2LowerBound N =
      @ite ℕ ((4 * (((N + 3) / 4 : ℕ) : ℤ) - 6) ∈ shiftSet posSquareSet 2)
        (Classical.propDecidable _) ((N + 3) / 4) ((N + 3) / 4 + 1) := by
  have hne2 : N % 4 ≠ 2 := by omega
  have hne03 : ¬ (N % 4 = 0 ∨ N % 4 = 3) := by omega
  rw [sp2LowerBound_def]
  simp only [hne2, ↓reduceIte, hne03]

/-- At $N = 1$, `sp2LowerBound 1` evaluates to $2$ because $4 \cdot 1 - 6 = -2 \notin S + 2$. -/
theorem sp2LowerBound_one : sp2LowerBound 1 = 2 := by
  rw [sp2LowerBound_mod_one (by decide : (1 : ℕ) % 4 = 1)]
  split_ifs with hmem
  · exact absurd hmem (notMem_posSquareSet_add_two_of_le_two (by decide))
  · decide

/-- Disproof at $N = 1$ of the piecewise lower bound `sp2LowerBound N ≤ D(S + 2, N)`:
`sp2LowerBound 1 = 2`, whereas `forbidDiffMax (shiftSet posSquareSet 2) 1 = 1`. -/
theorem sp2_piecewise_fails_at_one :
    ¬ (sp2LowerBound 1 ≤ forbidDiffMax (shiftSet posSquareSet 2) 1) := by
  rw [sp2LowerBound_one, forbidDiffMax_posSquareSet_add_two_one]
  decide

/-- For every natural number $N$, the real ceiling $\lceil N / 4 \rceil$ equals $(N + 3) / 4$. -/
theorem ceil_div_four_eq (N : ℕ) : ⌈(N : ℝ) / 4⌉₊ = (N + 3) / 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hk : (N + 3) / 4 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hk]
    have h4 : (0 : ℝ) < 4 := by norm_num
    have hlo : (((N + 3) / 4 - 1 : ℕ) : ℝ) * 4 < (N : ℝ) := by
      exact_mod_cast (by omega : ((N + 3) / 4 - 1) * 4 < N)
    have hhi : (N : ℝ) ≤ (((N + 3) / 4 : ℕ) : ℝ) * 4 := by
      exact_mod_cast (by omega : N ≤ ((N + 3) / 4) * 4)
    exact ⟨(lt_div_iff₀ h4).mpr hlo, (div_le_iff₀ h4).mpr hhi⟩

end LowerBoundDefinition

section Construction

private def sp2BaseSet (j : ℕ) : Finset ℕ :=
  insert 1 ((Finset.range (j - 1)).image (fun r ↦ 4 * r + 2))

private lemma mem_sp2BaseSet_iff (j x : ℕ) :
    x ∈ sp2BaseSet j ↔ x = 1 ∨ ∃ r < j - 1, x = 4 * r + 2 := by
  simp [sp2BaseSet, eq_comm]

private lemma sp2BaseSet_card {j : ℕ} (hj : 1 ≤ j) : (sp2BaseSet j).card = j := by
  have h1 : 1 ∉ (Finset.range (j - 1)).image (fun r ↦ 4 * r + 2) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro r _
    omega
  have hinj : Function.Injective (fun r : ℕ ↦ 4 * r + 2) := by
    intro a b hab
    dsimp only at hab
    omega
  rw [sp2BaseSet, Finset.card_insert_of_notMem h1, Finset.card_image_of_injective _ hinj,
    Finset.card_range]
  omega

private lemma sp2BaseSet_subset_Icc {j M : ℕ} (h1 : 1 ≤ M)
    (h4 : ∀ r < j - 1, 4 * r + 2 ≤ M) :
    sp2BaseSet j ⊆ Finset.Icc 1 M := by
  intro x hx
  rw [mem_sp2BaseSet_iff] at hx
  rcases hx with rfl | ⟨r, hr, rfl⟩
  · exact Finset.mem_Icc.mpr ⟨le_rfl, h1⟩
  · exact Finset.mem_Icc.mpr ⟨by omega, h4 r hr⟩

private lemma sp2BaseSet_diffFree (j : ℕ) :
    IsDiffFreeFinset (shiftSet posSquareSet 2) (sp2BaseSet j) := by
  intro a ha b hb hab
  rcases le_or_gt a b with hle | hlt
  · exact notMem_posSquareSet_add_two_of_le_two (by omega)
  · rw [mem_sp2BaseSet_iff] at ha hb
    rcases ha with rfl | ⟨r₁, -, rfl⟩
    · rcases hb with rfl | ⟨r₂, -, rfl⟩ <;> omega
    · rcases hb with rfl | ⟨r₂, -, rfl⟩
      · exact notMem_posSquareSet_add_two_of_mod_four (Or.inr (by omega))
      · exact notMem_posSquareSet_add_two_of_mod_four (Or.inl (by omega))

private lemma sp2ExtSet_subset_Icc {j M : ℕ} (hj : 2 ≤ j) (h1 : 1 ≤ M) (hc : 4 * j - 5 ≤ M)
    (h4 : ∀ r < j - 1, 4 * r + 2 ≤ M) :
    insert (4 * j - 5) (sp2BaseSet j) ⊆ Finset.Icc 1 M := by
  intro x hx
  rw [Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · exact Finset.mem_Icc.mpr ⟨by omega, hc⟩
  · exact sp2BaseSet_subset_Icc h1 h4 hx

private lemma sp2ExtSet_card {j : ℕ} (hj : 2 ≤ j) :
    (insert (4 * j - 5) (sp2BaseSet j)).card = j + 1 := by
  have hnot : 4 * j - 5 ∉ sp2BaseSet j := by
    rw [mem_sp2BaseSet_iff]
    rintro (h | ⟨r, _, h⟩) <;> omega
  rw [Finset.card_insert_of_notMem hnot, sp2BaseSet_card (by omega)]

private lemma sp2ExtSet_diffFree {j : ℕ} (hj : 2 ≤ j)
    (hnot : (4 * (j : ℤ) - 6) ∉ shiftSet posSquareSet 2) :
    IsDiffFreeFinset (shiftSet posSquareSet 2) (insert (4 * j - 5) (sp2BaseSet j)) := by
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · rw [mem_sp2BaseSet_iff] at hb
    rcases hb with rfl | ⟨r, _, rfl⟩
    · have hsub : ((4 * j - 5 : ℕ) : ℤ) - (1 : ℕ) = 4 * (j : ℤ) - 6 := by omega
      rw [hsub]
      exact hnot
    · exact notMem_posSquareSet_add_two_of_mod_four (Or.inr (by omega))
  · rw [mem_sp2BaseSet_iff] at ha
    rcases ha with rfl | ⟨r, hr, rfl⟩
    · exact notMem_posSquareSet_add_two_of_le_two (by omega)
    · exact notMem_posSquareSet_add_two_of_le_two (by omega)
  · exact sp2BaseSet_diffFree j a ha b hb hab

private lemma exists_finset_sp2_mod_one {M : ℕ} (hM : 5 ≤ M) (hmod : M % 4 = 1) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (M - 2) ∧
      IsDiffFreeFinset (shiftSet posSquareSet 2) A ∧ A.card = sp2LowerBound M := by
  let j : ℕ := (M + 3) / 4
  have hj : 2 ≤ j := by omega
  have hM2 : M - 2 = 4 * j - 5 := by omega
  have h4 : ∀ r < j - 1, 4 * r + 2 ≤ M - 2 := fun r hr ↦ by omega
  rw [sp2LowerBound_mod_one hmod]
  split_ifs with hmem
  · refine ⟨sp2BaseSet j, sp2BaseSet_subset_Icc (by omega) h4, sp2BaseSet_diffFree j, ?_⟩
    exact sp2BaseSet_card (by omega)
  · refine ⟨insert (4 * j - 5) (sp2BaseSet j), ?_, sp2ExtSet_diffFree hj hmem, ?_⟩
    · exact sp2ExtSet_subset_Icc hj (by omega) (by omega) h4
    · exact sp2ExtSet_card hj

private lemma sp2LowerBound_eq_of_mod_zero_or_three {N M : ℕ} (hN : N % 4 = 0 ∨ N % 4 = 3)
    (hM : M % 4 = 1) (hj : (M + 3) / 4 = (N + 3) / 4 + 1) :
    sp2LowerBound N = sp2LowerBound M := by
  rw [sp2LowerBound_mod_zero_or_three hN, sp2LowerBound_mod_one hM, hj]
  have hz : 4 * (((((N + 3) / 4 + 1 : ℕ) : ℤ))) - 6 = 4 * (((N + 3) / 4 : ℕ) : ℤ) - 2 := by
    push_cast
    ring
  rw [hz]

end Construction

section MainTheorems

/-- Repaired piecewise lower bound on $D(S + 2, N)$ for all $N \ge 2$:
`sp2LowerBound N ≤ forbidDiffMax (shiftSet posSquareSet 2) N`. -/
theorem sp2LowerBound_le_forbidDiffMax {N : ℕ} (hN : 2 ≤ N) :
    sp2LowerBound N ≤ forbidDiffMax (shiftSet posSquareSet 2) N := by
  have hmod : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨A, hsub, hfree, hcard⟩ :=
      exists_finset_sp2_mod_one (by omega : 5 ≤ N + 1) (by omega : (N + 1) % 4 = 1)
    have hsubN : A ⊆ Finset.Icc 1 N := hsub.trans (Finset.Icc_subset_Icc_right (by omega))
    have heq := sp2LowerBound_eq_of_mod_zero_or_three (Or.inl h0)
      (by omega : (N + 1) % 4 = 1) (by omega : (N + 1 + 3) / 4 = (N + 3) / 4 + 1)
    rw [heq, ← hcard]
    exact card_le_forbidDiffMax hsubN hfree
  · obtain ⟨A, hsub, hfree, hcard⟩ := exists_finset_sp2_mod_one (by omega : 5 ≤ N) h1
    have hsubN : A ⊆ Finset.Icc 1 N := hsub.trans (Finset.Icc_subset_Icc_right (by omega))
    rw [← hcard]
    exact card_le_forbidDiffMax hsubN hfree
  · let j : ℕ := (N + 3) / 4
    have h4 : ∀ r < j + 1 - 1, 4 * r + 2 ≤ N := fun r hr ↦ by omega
    have hsub : sp2BaseSet (j + 1) ⊆ Finset.Icc 1 N :=
      sp2BaseSet_subset_Icc (by omega) h4
    have hcard : (sp2BaseSet (j + 1)).card = j + 1 := sp2BaseSet_card (by omega)
    rw [sp2LowerBound_mod_two h2, ← hcard]
    exact card_le_forbidDiffMax hsub (sp2BaseSet_diffFree (j + 1))
  · obtain ⟨A, hsub, hfree, hcard⟩ :=
      exists_finset_sp2_mod_one (by omega : 5 ≤ N + 2) (by omega : (N + 2) % 4 = 1)
    have hsubN : A ⊆ Finset.Icc 1 N := hsub.trans (Finset.Icc_subset_Icc_right (by omega))
    have heq := sp2LowerBound_eq_of_mod_zero_or_three (Or.inr h3)
      (by omega : (N + 2) % 4 = 1) (by omega : (N + 2 + 3) / 4 = (N + 3) / 4 + 1)
    rw [heq, ← hcard]
    exact card_le_forbidDiffMax hsubN hfree

/-- Repaired strict inequality for $D(S + 2, N)$: for all $N \ge 2$ not of the form
$4k^2 + 5$ with $k \ge 1$, $\lceil N / 4 \rceil < D(S + 2, N)$. -/
theorem ceil_div_four_lt_forbidDiffMax_posSquareSet_add_two {N : ℕ} (hN : 2 ≤ N)
    (hne : ∀ k : ℕ, 0 < k → N ≠ 4 * k ^ 2 + 5) :
    ⌈(N : ℝ) / 4⌉₊ < forbidDiffMax (shiftSet posSquareSet 2) N := by
  rw [ceil_div_four_eq]
  refine lt_of_lt_of_le ?_ (sp2LowerBound_le_forbidDiffMax hN)
  have hmod : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [sp2LowerBound_mod_zero_or_three (Or.inl h0)]
    split_ifs <;> omega
  · rw [sp2LowerBound_mod_one h1]
    split_ifs with hmem
    · exfalso
      obtain ⟨k, hk, hNk⟩ := eq_four_mul_sq_add_five_of_mem h1 hmem
      exact hne k hk hNk
    · omega
  · rw [sp2LowerBound_mod_two h2]
    omega
  · rw [sp2LowerBound_mod_zero_or_three (Or.inr h3)]
    split_ifs <;> omega

/-- At $N = 149 = 4 \cdot 6^2 + 5$, the piecewise lower bound evaluates to $38$. -/
theorem sp2LowerBound_149 : sp2LowerBound 149 = 38 := by
  rw [sp2LowerBound_mod_one (by decide : (149 : ℕ) % 4 = 1)]
  split_ifs with hmem
  · decide
  · exfalso
    apply hmem
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
    exact ⟨12, by decide, by decide⟩

/-- Explicit lower bound $38 \le D(S + 2, 149)$ deduced from `sp2LowerBound_le_forbidDiffMax` at
$N = 149$. -/
theorem thirtyEight_le_forbidDiffMax_posSquareSet_add_two_149 :
    38 ≤ forbidDiffMax (shiftSet posSquareSet 2) 149 := by
  rw [← sp2LowerBound_149]
  exact sp2LowerBound_le_forbidDiffMax (by omega)

end MainTheorems

end Papers.arxiv_2508_03650
