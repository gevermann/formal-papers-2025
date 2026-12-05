module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aurora Hiveley, "Experimenting with Permutation Wordle", arXiv:2506.23452,
https://arxiv.org/abs/2506.23452 (published in Journal of Integer Sequences, Vol. 29 (2026),
Article 26.1.7). Original paper copyright (c) 2025 Aurora Hiveley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Combinatorics.Derangements.Excedance
public import Papers.arxiv_2506_23452.Defs

import Mathlib.Algebra.Polynomial.Coeff

/-!
# Permutation Wordle: Dynamics, Derangement Average, Low-Order Coefficients, and `ρ = 3`

Formalization of Section 2 (cyclic termination and double-swap infinite loop), Section 3.1,
Section 4.1, and the `n = 3` and `ρ = 3` results of Section 4.2 from Aurora Hiveley,
*Experimenting with Permutation Wordle* (`main.tex`,
`arXiv:2506.23452`).

## Main declarations

- `Strategy.IsCyclic.exists_winsIn`, `isDeranged_ofTop_doubleSwap`,
  `not_exists_winsIn_doubleSwap`: Section 2 termination of all cyclic strategies and infinite-loop
  counterexample for `Strategy.ofTop (Equiv.swap 0 1 * Equiv.swap 2 3)`.
- `numDerangements_pos_of_two_le`, `card_derangements_apply_eq`,
  `sum_card_correctSet_two_eq_mul_numDerangements_of_top`, `sum_card_correctSet_two_rat_eq_of_top`,
  `avg_card_correctSet_two_eq_of_top`, `sum_card_correctSet_two_eq_mul_numDerangements`,
  `avg_card_correctSet_two_eq`, `avg_card_correctSet_two_ne_sub_one_div`,
  `sum_card_correctSet_two_range`: Proposition 3.1, Equation (1), disproof of the `(n - 1) / n`
  prose typo, and OEIS A284843 concrete sums for `1 ≤ n ≤ 8`.
- `eulerianNumber_one_eq_sum_choose`, `coeff_one_genPoly`, `coeff_two_genPoly`,
  `winsIn_two_iff_cyclicShift_of_not_mem_derangements`, `winsIn_two_inv_top`: Theorem 4.1 on
  `[x¹] f_S(x) = 1` and `[x²] f_S(x) = A(n, 1)` and Section 4.1 round-2 inductive remarks.
- `isCyclic_fin_three_iff`, `coeff_three_genPoly_fin_three`, `firstHitWinCount_three_eq_one`:
  classification of cyclic strategies of length `3` and Theorem 4.6 (`ρ = 3`).
- `exists_inductive_ne_cyclicShift_and_cyclicShiftLeft`, `doubleSwap_not_isCycle`,
  `table1_cyclicShift_fin4`, `table1_doubleSwap_fin4`: non-vacuity and Table 1 (`n = 4`) checks.

## Source correspondence (`main.tex`)

- `\label{sec:not}` (`main.tex:125`): `Strategy.IsCyclic.exists_winsIn`,
  `isDeranged_ofTop_doubleSwap`, `not_exists_winsIn_doubleSwap`.
- `\label{prop:derange}`, `\label{eq:derange}`, `\label{tab:example}` (`main.tex:144-199`):
  `numDerangements_pos_of_two_le`, `card_derangements_apply_eq`,
  `sum_card_correctSet_two_eq_mul_numDerangements_of_top`, `sum_card_correctSet_two_rat_eq_of_top`,
  `avg_card_correctSet_two_eq_of_top`, `sum_card_correctSet_two_eq_mul_numDerangements`,
  `avg_card_correctSet_two_eq`, `avg_card_correctSet_two_ne_sub_one_div`,
  `sum_card_correctSet_two_range`, `doubleSwap_not_isCycle`, `table1_cyclicShift_fin4`,
  `table1_doubleSwap_fin4`.
- `\label{thm:linquad}` (`main.tex:211-224`): `eulerianNumber_one_eq_sum_choose`,
  `coeff_one_genPoly`, `coeff_two_genPoly`, `winsIn_two_iff_cyclicShift_of_not_mem_derangements`,
  `winsIn_two_inv_top`.
- `\label{sub:cubic}`, `\label{thm:rho3}`: `isCyclic_fin_three_iff`,
  `coeff_three_genPoly_fin_three`, `firstHitWinCount_three_eq_one` (sharp at `3 ≤ n`).
-/

@[expose] public section

namespace Papers.arxiv_2506_23452

/-! ### Section 3.1: Average round-2 matches across derangements -/

section DerangementAverage

/-- For every `n ≥ 2`, there is at least one derangement of `Fin n`. -/
theorem numDerangements_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < numDerangements n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← Equiv.Perm.card_toFinset_derangements_fin]
  exact Finset.card_pos.mpr
    ⟨finRotate (m + 2), Set.mem_toFinset.mpr
      (Equiv.Perm.mem_derangements_iff_support_eq_univ.mpr support_finRotate)⟩

/-- For `n ≥ 2` and distinct indices `i ≠ j` in `Fin n`, the number of derangements `d` of
`Fin n` sending `i` to `j` is `numDerangements (n - 1) + numDerangements (n - 2)`. -/
theorem card_derangements_apply_eq {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ((derangements (Fin n)).toFinset.filter fun d ↦ d i = j).card =
      numDerangements (n - 1) + numDerangements (n - 2) := by
  let fiber (k : Fin n) : ℕ := ((derangements (Fin n)).toFinset.filter fun d ↦ d i = k).card
  have hconst : ∀ k ∈ Finset.univ.erase i, fiber k = fiber j := fun k hk ↦ by
    let τ : Equiv.Perm (Fin n) := Equiv.swap k j
    have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hk).1.symm hij
    refine Finset.card_bij (fun d _ ↦ τ * d * τ⁻¹) ?_ ?_ ?_
    · intro d hd; obtain ⟨hd_der, hdi⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr
        ((Equiv.Perm.conj_mem_derangements_iff τ d).mpr (Set.mem_toFinset.mp hd_der)), ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
        hτi, hdi, Equiv.swap_apply_left]
    · intro _ _ _ _ h; exact mul_left_cancel (mul_right_cancel h)
    · intro d' hd'; obtain ⟨hd'_der, hd'i⟩ := Finset.mem_filter.mp hd'
      have hconj := (Equiv.Perm.conj_mem_derangements_iff τ⁻¹ d').mpr
        (Set.mem_toFinset.mp hd'_der)
      rw [inv_inv] at hconj
      refine ⟨τ⁻¹ * d' * τ, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hconj, ?_⟩,
        by simp [mul_assoc]⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
        hτi, hd'i, Equiv.swap_apply_right]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun d : Equiv.Perm (Fin n) ↦ d i)
    (s := (derangements (Fin n)).toFinset) (t := Finset.univ.erase i) fun d hd ↦
      Finset.mem_erase.mpr
        ⟨(Equiv.Perm.mem_derangements.mp (Set.mem_toFinset.mp hd)) i, Finset.mem_univ _⟩
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Equiv.Perm.card_toFinset_derangements_fin] at hsum
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [numDerangements_add_two, show m + 2 - 1 = m + 1 by omega] at hsum
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    add_comm (numDerangements (m + 1))]
  exact Nat.mul_left_cancel (Nat.succ_pos m) hsum.symm

/-- For `n ≥ 2` and any strategy `S` whose top component `S[n]` is a derangement, summing `|𝒥_2|`
over all derangements of `Fin n` satisfies `(n - 1) * ∑ d ∈ D_n, |𝒥_2(d)| = n * |D_n|`. -/
theorem sum_card_correctSet_two_eq_mul_numDerangements_of_top {n : ℕ} (hn : 2 ≤ n)
    (S : Strategy n) (hS : S.component n (by omega) le_rfl ∈ derangements (Fin n)) :
    (n - 1) * ∑ d ∈ (derangements (Fin n)).toFinset, (S.correctSet d 2).card =
      n * numDerangements n := by
  let δ : Equiv.Perm (Fin n) := (S.component n (by omega) le_rfl)⁻¹
  have hδ : δ ∈ derangements (Fin n) := (Equiv.Perm.inv_mem_derangements_iff _).mpr hS
  have hsum_d :
      ∑ d ∈ (derangements (Fin n)).toFinset, (S.correctSet d 2).card =
        ∑ d ∈ (derangements (Fin n)).toFinset, ∑ i : Fin n, if d i = δ i then 1 else 0 := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [S.correctSet_def, S.guess_two_of_mem_derangements (by omega) (Set.mem_toFinset.mp hd),
      correctPositions_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [δ, eq_comm]
  have hterm : ∀ i : Fin n, (∑ d ∈ (derangements (Fin n)).toFinset,
      if d i = δ i then 1 else 0) = numDerangements (n - 1) + numDerangements (n - 2) := fun i ↦ by
    rw [← Finset.card_filter]; exact card_derangements_apply_eq hn i (δ i) (Ne.symm (hδ i))
  rw [hsum_d, Finset.sum_comm]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_left_comm]
  congr 1; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    add_comm (numDerangements (m + 1)), ← numDerangements_add_two]

/-- Equation (1) (`\label{eq:derange}`) for any strategy `S` whose top component `S[n]` is a
derangement: `∑ d ∈ D_n, |𝒥_2(d)| = (n / (n - 1)) * |D_n|` in `ℚ`. -/
theorem sum_card_correctSet_two_rat_eq_of_top {n : ℕ} (hn : 2 ≤ n) (S : Strategy n)
    (hS : S.component n (by omega) le_rfl ∈ derangements (Fin n)) :
    (∑ d ∈ (derangements (Fin n)).toFinset, ((S.correctSet d 2).card : ℚ)) =
      (n : ℚ) / (n - 1 : ℚ) * (numDerangements n : ℚ) := by
  have hn1 : (n : ℚ) - 1 ≠ 0 := by linarith [show (2 : ℚ) ≤ n from by exact_mod_cast hn]
  have hid := congrArg (Nat.cast (R := ℚ))
    (sum_card_correctSet_two_eq_mul_numDerangements_of_top hn S hS)
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hid
  rw [div_mul_eq_mul_div, eq_div_iff hn1]
  linarith

/-- Proposition 3.1 (`\label{prop:derange}`) for any strategy `S` whose top component `S[n]` is a
derangement: the average size of `𝒥_2` across all derangements of `Fin n` is `n / (n - 1)`. -/
theorem avg_card_correctSet_two_eq_of_top {n : ℕ} (hn : 2 ≤ n) (S : Strategy n)
    (hS : S.component n (by omega) le_rfl ∈ derangements (Fin n)) :
    (∑ d ∈ (derangements (Fin n)).toFinset, ((S.correctSet d 2).card : ℚ)) /
        (numDerangements n : ℚ) = (n : ℚ) / (n - 1 : ℚ) := by
  have hDpos : (numDerangements n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (numDerangements_pos_of_two_le hn))
  rw [sum_card_correctSet_two_rat_eq_of_top hn S hS, mul_div_cancel_right₀ _ hDpos]

/-- For `n ≥ 2` and any deranged strategy `S`, summing `|𝒥_2|` over all derangements of `Fin n`
satisfies `(n - 1) * ∑ d ∈ D_n, |𝒥_2(d)| = n * |D_n|`. -/
theorem sum_card_correctSet_two_eq_mul_numDerangements {n : ℕ} (hn : 2 ≤ n)
    (S : Strategy n) (hS : S.IsDeranged) :
    (n - 1) * ∑ d ∈ (derangements (Fin n)).toFinset, (S.correctSet d 2).card =
      n * numDerangements n :=
  sum_card_correctSet_two_eq_mul_numDerangements_of_top hn S (hS n hn le_rfl)

/-- For `n ≥ 2` and any deranged strategy `S`, the average size of `𝒥_2` across all derangements
of `Fin n` is `n / (n - 1)`. -/
theorem avg_card_correctSet_two_eq {n : ℕ} (hn : 2 ≤ n) (S : Strategy n) (hS : S.IsDeranged) :
    (∑ d ∈ (derangements (Fin n)).toFinset, ((S.correctSet d 2).card : ℚ)) /
        (numDerangements n : ℚ) = (n : ℚ) / (n - 1 : ℚ) :=
  avg_card_correctSet_two_eq_of_top hn S (hS n hn le_rfl)

/-- Disproof of the prose typo at `main.tex:144`: for `n ≥ 2` and any strategy `S` with deranged
top component `S[n]`, the average size of `𝒥_2` over derangements is never `(n - 1) / n`. -/
theorem avg_card_correctSet_two_ne_sub_one_div {n : ℕ} (hn : 2 ≤ n) (S : Strategy n)
    (hS : S.component n (by omega) le_rfl ∈ derangements (Fin n)) :
    (∑ d ∈ (derangements (Fin n)).toFinset, ((S.correctSet d 2).card : ℚ)) /
      (numDerangements n : ℚ) ≠ ((n : ℚ) - 1) / (n : ℚ) := by
  rw [avg_card_correctSet_two_eq_of_top hn S hS]
  have hn0 : (n : ℚ) ≠ 0 := by linarith [show (2 : ℚ) ≤ n from by exact_mod_cast hn]
  have hn1 : (n : ℚ) - 1 ≠ 0 := by linarith [show (2 : ℚ) ≤ n from by exact_mod_cast hn]
  intro heq
  rw [div_eq_div_iff hn1 hn0] at heq
  nlinarith [show (2 : ℚ) ≤ n from by exact_mod_cast hn]

private lemma numDerangements_zero_to_eight :
    numDerangements 0 = 1 ∧ numDerangements 1 = 0 ∧ numDerangements 2 = 1 ∧
      numDerangements 3 = 2 ∧ numDerangements 4 = 9 ∧ numDerangements 5 = 44 ∧
      numDerangements 6 = 265 ∧ numDerangements 7 = 1854 ∧ numDerangements 8 = 14833 := by
  have h0 : numDerangements 0 = 1 := numDerangements_zero
  have h1 : numDerangements 1 = 0 := numDerangements_one
  have h2 : numDerangements 2 = 1 := by rw [numDerangements_add_two 0, h0, h1]
  have h3 : numDerangements 3 = 2 := by rw [numDerangements_add_two 1, h1, h2]
  have h4 : numDerangements 4 = 9 := by rw [numDerangements_add_two 2, h2, h3]
  have h5 : numDerangements 5 = 44 := by rw [numDerangements_add_two 3, h3, h4]
  have h6 : numDerangements 6 = 265 := by rw [numDerangements_add_two 4, h4, h5]
  have h7 : numDerangements 7 = 1854 := by rw [numDerangements_add_two 5, h5, h6]
  have h8 : numDerangements 8 = 14833 := by rw [numDerangements_add_two 6, h6, h7]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Concrete values of `∑ d ∈ D_n, |𝒥_2(d)|` for `S = cyclicShift n` and `1 ≤ n ≤ 8`
(`0, 2, 3, 12, 55, 318, 2163, 16952`, OEIS A284843, `main.tex:175`). -/
theorem sum_card_correctSet_two_range :
    (∑ d ∈ (derangements (Fin 1)).toFinset, ((cyclicShift 1).correctSet d 2).card) = 0 ∧
      (∑ d ∈ (derangements (Fin 2)).toFinset, ((cyclicShift 2).correctSet d 2).card) = 2 ∧
      (∑ d ∈ (derangements (Fin 3)).toFinset, ((cyclicShift 3).correctSet d 2).card) = 3 ∧
      (∑ d ∈ (derangements (Fin 4)).toFinset, ((cyclicShift 4).correctSet d 2).card) = 12 ∧
      (∑ d ∈ (derangements (Fin 5)).toFinset, ((cyclicShift 5).correctSet d 2).card) = 55 ∧
      (∑ d ∈ (derangements (Fin 6)).toFinset, ((cyclicShift 6).correctSet d 2).card) = 318 ∧
      (∑ d ∈ (derangements (Fin 7)).toFinset, ((cyclicShift 7).correctSet d 2).card) = 2163 ∧
      (∑ d ∈ (derangements (Fin 8)).toFinset, ((cyclicShift 8).correctSet d 2).card) = 16952 := by
  obtain ⟨_, _, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩ := numDerangements_zero_to_eight
  have h1 :
      (∑ d ∈ (derangements (Fin 1)).toFinset, ((cyclicShift 1).correctSet d 2).card) = 0 := by
    rw [Equiv.Perm.toFinset_derangements_one, Finset.sum_empty]
  have h2 :
      (∑ d ∈ (derangements (Fin 2)).toFinset, ((cyclicShift 2).correctSet d 2).card) = 2 := by
    have := sum_card_correctSet_two_eq_mul_numDerangements (by decide : 2 ≤ 2) (cyclicShift 2)
      (cyclicShift_isCyclic 2).isDeranged
    omega
  have h3 :
      (∑ d ∈ (derangements (Fin 3)).toFinset, ((cyclicShift 3).correctSet d 2).card) = 3 := by
    have := sum_card_correctSet_two_eq_mul_numDerangements (by decide : 2 ≤ 3) (cyclicShift 3)
      (cyclicShift_isCyclic 3).isDeranged
    omega
  have h4 :
      (∑ d ∈ (derangements (Fin 4)).toFinset, ((cyclicShift 4).correctSet d 2).card) = 12 := by
    have := sum_card_correctSet_two_eq_mul_numDerangements (by decide : 2 ≤ 4) (cyclicShift 4)
      (cyclicShift_isCyclic 4).isDeranged
    omega
  have h5 :
      (∑ d ∈ (derangements (Fin 5)).toFinset, ((cyclicShift 5).correctSet d 2).card) = 55 := by
    have := sum_card_correctSet_two_eq_mul_numDerangements (by decide : 2 ≤ 5) (cyclicShift 5)
      (cyclicShift_isCyclic 5).isDeranged
    omega
  have h6 :
      (∑ d ∈ (derangements (Fin 6)).toFinset, ((cyclicShift 6).correctSet d 2).card) = 318 := by
    have := sum_card_correctSet_two_eq_mul_numDerangements (by decide : 2 ≤ 6) (cyclicShift 6)
      (cyclicShift_isCyclic 6).isDeranged
    omega
  have h7 :
      (∑ d ∈ (derangements (Fin 7)).toFinset, ((cyclicShift 7).correctSet d 2).card) = 2163 := by
    have := sum_card_correctSet_two_eq_mul_numDerangements (by decide : 2 ≤ 7) (cyclicShift 7)
      (cyclicShift_isCyclic 7).isDeranged
    omega
  have h8 :
      (∑ d ∈ (derangements (Fin 8)).toFinset, ((cyclicShift 8).correctSet d 2).card) = 16952 := by
    have := sum_card_correctSet_two_eq_mul_numDerangements (by decide : 2 ≤ 8) (cyclicShift 8)
      (cyclicShift_isCyclic 8).isDeranged
    omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end DerangementAverage

/-! ### Section 4.1: Linear and quadratic generating-polynomial coefficients -/

section LinearAndQuadratic

private lemma eulerianNumber_succ_one_add (m : ℕ) :
    (m + 1).eulerianNumber 1 + (m + 1) + 1 = 2 ^ (m + 1) := by
  induction m with
  | zero =>
    rw [Nat.eulerianNumber_succ_succ 0 0, Nat.eulerianNumber_zero_succ,
      Nat.eulerianNumber_zero_zero]; simp
  | succ m ih =>
    rw [Nat.eulerianNumber_succ_succ (m + 1) 0, Nat.eulerianNumber_succ_zero, Nat.sub_zero]
    linarith [pow_succ 2 (m + 1)]

/-- Combinatorial identity $A(n, 1) = \sum_{k=2}^n \binom{n}{k}$. -/
theorem eulerianNumber_one_eq_sum_choose (n : ℕ) :
    n.eulerianNumber 1 = ∑ k ∈ Finset.Icc 2 n, n.choose k := by
  rcases n with _ | m
  · rw [Nat.eulerianNumber_zero_succ, Finset.Icc_eq_empty (by decide), Finset.sum_empty]
  · have hsplit : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Icc 2 (m + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsum := Nat.sum_range_choose (m + 1)
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.choose_zero_right,
      Nat.choose_one_right] at hsum
    have heul := eulerianNumber_succ_one_add m; omega

/-- For every strategy `S` of length `n`, the linear coefficient `[x¹] f_S(x)` equals `1`. -/
theorem coeff_one_genPoly {n : ℕ} (S : Strategy n) : S.genPoly.coeff 1 = 1 := by
  classical
  rw [S.coeff_genPoly_eq_winningCount 1, S.winningCount_eq_card_filter]
  have hset : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ S.WinsIn π 1) = {1} := by
    ext π; simp [S.winsIn_one_iff]
  rw [hset, Finset.card_singleton]

/-- For every deranged strategy `S` of length `n`, the quadratic coefficient `[x²] f_S(x)` equals
the Eulerian number `A(n, 1)`. -/
theorem coeff_two_genPoly {n : ℕ} (S : Strategy n) (hS : S.IsDeranged) :
    S.genPoly.coeff 2 = n.eulerianNumber 1 := by
  classical
  rw [S.coeff_genPoly_eq_winningCount 2, S.winningCount_eq_card_filter,
    eulerianNumber_one_eq_sum_choose]
  let A : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π ↦ S.WinsIn π 2
  let B : Finset (Finset (Fin n)) := Finset.univ.filter fun I ↦ 2 ≤ I.card
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun π _ ↦ incorrectPositions 1 π) ?_ ?_ ?_
    · intro π hπ; obtain ⟨hne, _⟩ := (S.winsIn_two_iff π).mp (Finset.mem_filter.mp hπ).2
      have h1 : 1 ≤ (incorrectPositions (1 : Equiv.Perm (Fin n)) π).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
          ((incorrectPositions_eq_empty_iff 1 π).not.mpr hne.symm))
      have hne1 := card_incorrectPositions_ne_one 1 π
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h1 := ((S.winsIn_two_iff π₁).mp (Finset.mem_filter.mp hπ₁).2).2
      have h2 := ((S.winsIn_two_iff π₂).mp (Finset.mem_filter.mp hπ₂).2).2
      rw [← h1, ← h2, S.guess_two, S.guess_two, Strategy.step_eq_stepBy, Strategy.step_eq_stepBy,
        heq]
    · intro I hI; have h2 : 2 ≤ I.card := (Finset.mem_filter.mp hI).2
      let π : Equiv.Perm (Fin n) := S.stepBy I 1
      have hinc : incorrectPositions (1 : Equiv.Perm (Fin n)) π = I := by
        ext i; rw [mem_incorrectPositions_iff, Equiv.Perm.one_apply]
        by_cases hi : i ∈ I
        · exact iff_of_true (Strategy.stepBy_ne_self_of_isDeranged hS (by omega) 1 hi).symm hi
        · exact iff_of_false (not_not.mpr (S.stepBy_apply_of_notMem I 1 hi).symm) hi
      have hne1 : π ≠ 1 := fun h1 ↦ by
        rw [h1, (incorrectPositions_eq_empty_iff 1 1).mpr rfl] at hinc
        rw [← hinc, Finset.card_empty] at h2; omega
      exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.winsIn_two_iff π).mpr ⟨hne1,
        by rw [S.guess_two, Strategy.step_eq_stepBy, hinc]⟩⟩, hinc⟩
  rw [hbij, Finset.card_eq_sum_card_fiberwise (fun I hI ↦ Finset.mem_Icc.mpr
    ⟨(Finset.mem_filter.mp hI).2, (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : B.filter (fun I ↦ I.card = k) = Finset.powersetCard k Finset.univ := by
    ext I; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hc.symm ▸ (Finset.mem_Icc.mp hk).1, hc⟩⟩
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For any inductive strategy `S`, a non-derangement `π` is guessed in two rounds by `S` if and
only if it is guessed in two rounds by `cyclicShift n` (`main.tex:224`). -/
theorem winsIn_two_iff_cyclicShift_of_not_mem_derangements {n : ℕ} (S : Strategy n)
    (hS : S.IsInductive) {π : Equiv.Perm (Fin n)} (hπ : π ∉ derangements (Fin n)) :
    S.WinsIn π 2 ↔ (cyclicShift n).WinsIn π 2 := by
  rw [S.winsIn_two_iff, (cyclicShift n).winsIn_two_iff,
    S.guess_two_eq_of_not_mem_derangements hS hπ]

/-- For `n ≥ 2` and any strategy `S` whose top component `S[n]` is a derangement, `(S[n])⁻¹` is
guessed in two rounds (`main.tex:224`). -/
theorem winsIn_two_inv_top {n : ℕ} (hn : 2 ≤ n) (S : Strategy n)
    (hS : S.component n (by omega) le_rfl ∈ derangements (Fin n)) :
    S.WinsIn (S.component n (by omega) le_rfl)⁻¹ 2 := by
  have hinv : (S.component n (by omega) le_rfl)⁻¹ ∈ derangements (Fin n) :=
    (Equiv.Perm.inv_mem_derangements_iff _).mpr hS
  have hne1 : (S.component n (by omega) le_rfl)⁻¹ ≠ 1 := fun h1 ↦
    (hinv ⟨0, by omega⟩) (by rw [h1, Equiv.Perm.one_apply])
  exact (S.winsIn_two_iff _).mpr ⟨hne1, S.guess_two_of_mem_derangements (by omega) hinv⟩

end LinearAndQuadratic

/-! ### Section 2: Termination of cyclic strategies and double-swap infinite loop -/

section CyclicTerminationAndDoubleSwap

private lemma iterGuess_eq_iterate {n : ℕ} (S : Strategy n) (π : Equiv.Perm (Fin n)) :
    ∀ k : ℕ, S.iterGuess π k = (S.step π)^[k] 1
  | 0 => rfl
  | k + 1 => by
    rw [Strategy.iterGuess_succ, iterGuess_eq_iterate S π k, Function.iterate_succ_apply']

private lemma exists_iterate_step_eq {n : ℕ} {S : Strategy n} (hS : S.IsCyclic)
    (π : Equiv.Perm (Fin n)) : ∀ g : Equiv.Perm (Fin n), ∃ k : ℕ, (S.step π)^[k] g = π := by
  intro g
  induction hcard : (incorrectPositions g π).card using Nat.strong_induction_on
      generalizing g with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Finset.card_eq_zero, incorrectPositions_eq_empty_iff] at hcard
      exact ⟨0, hcard⟩
    · by_cases hshrink : ∃ t : ℕ, (incorrectPositions ((S.step π)^[t] g) π).card < m
      · obtain ⟨t, ht⟩ := hshrink
        obtain ⟨k, hk⟩ := ih _ ht ((S.step π)^[t] g) rfl
        exact ⟨k + t, by rw [Function.iterate_add_apply, hk]⟩
      · push Not at hshrink
        set I : Finset (Fin n) := incorrectPositions g π
        have hne1 : I.card ≠ 1 := card_incorrectPositions_ne_one g π
        have hm2 : 2 ≤ I.card := by omega
        have hIn : I.card ≤ n := (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
        have hinv : ∀ t : ℕ, incorrectPositions ((S.step π)^[t] g) π = I := by
          intro t; induction t with
          | zero => rfl
          | succ t iht =>
            have hsub : incorrectPositions ((S.step π)^[t + 1] g) π ⊆ I := by
              rw [Function.iterate_succ_apply', ← iht]
              exact incorrectPositions_step_subset S π _
            exact Finset.eq_of_subset_of_card_le hsub (hcard ▸ hshrink (t + 1))
        let σ : Equiv.Perm (Fin I.card) := S.component I.card (by omega) hIn
        have hact : ∀ (t : ℕ) (j : Fin I.card),
            ((S.step π)^[t] g) (I.orderIsoOfFin rfl j) =
              g (I.orderIsoOfFin rfl (((σ⁻¹ : Equiv.Perm (Fin I.card)))^[t] j)) := by
          intro t; induction t with
          | zero => intro j; rfl
          | succ t iht =>
            intro j
            rw [Function.iterate_succ_apply', Strategy.step_eq_stepBy, hinv t,
              S.stepBy_apply_orderIsoOfFin I _ (by omega) j, iht (σ⁻¹ j),
              ← Function.iterate_succ_apply]
        let j₀ : Fin I.card := ⟨0, by omega⟩
        let x₀ : Fin n := (I.orderIsoOfFin rfl j₀ : Fin n)
        have hx₀ : x₀ ∈ I := Subtype.prop _
        have hg_inv : g⁻¹ (π x₀) ∈ I := by
          by_contra hnot
          have hcor : g⁻¹ (π x₀) ∈ correctPositions g π := by
            rw [correctPositions_eq_compl_incorrectPositions, Finset.mem_compl]; exact hnot
          rw [mem_correctPositions_iff, Equiv.Perm.inv_def, g.apply_symm_apply] at hcor
          exact hnot (π.injective hcor ▸ hx₀)
        let j₁ : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨g⁻¹ (π x₀), hg_inv⟩
        have hj₁ : (I.orderIsoOfFin rfl j₁ : Fin n) = g⁻¹ (π x₀) :=
          congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨g⁻¹ (π x₀), hg_inv⟩)
        obtain ⟨hcyc, hsupp⟩ := hS I.card hm2 hIn
        have hj₀_ne : σ⁻¹ j₀ ≠ j₀ := Equiv.Perm.mem_support.mp
          (by rw [Equiv.Perm.support_inv, hsupp]; exact Finset.mem_univ j₀)
        have hj₁_ne : σ⁻¹ j₁ ≠ j₁ := Equiv.Perm.mem_support.mp
          (by rw [Equiv.Perm.support_inv, hsupp]; exact Finset.mem_univ j₁)
        obtain ⟨t, ht⟩ := (Equiv.Perm.isCycle_inv.mpr hcyc).exists_pow_eq hj₀_ne hj₁_ne
        have hhit : ((S.step π)^[t] g) x₀ = π x₀ := by
          change ((S.step π)^[t] g) (I.orderIsoOfFin rfl j₀) = π x₀
          rw [hact t j₀, ← Equiv.Perm.coe_pow, ht, hj₁, Equiv.Perm.inv_def, g.apply_symm_apply]
        have hnot_inc : x₀ ∉ incorrectPositions ((S.step π)^[t] g) π := by
          rw [mem_incorrectPositions_iff, not_not]; exact hhit
        exact False.elim (hnot_inc (hinv t ▸ hx₀))

/-- Every cyclic strategy `S` terminates in finitely many rounds on every secret permutation `π`
(`main.tex:125`). -/
theorem Strategy.IsCyclic.exists_winsIn {n : ℕ} {S : Strategy n} (hS : S.IsCyclic)
    (π : Equiv.Perm (Fin n)) : ∃ r, S.WinsIn π r := by
  classical
  have hex : ∃ k : ℕ, S.iterGuess π k = π := by
    obtain ⟨k, hk⟩ := exists_iterate_step_eq hS π 1
    exact ⟨k, (iterGuess_eq_iterate S π k).trans hk⟩
  let k₀ := Nat.find hex
  refine ⟨k₀ + 1, by omega, ?_, fun t ht1 htk ↦ ?_⟩
  · rw [Strategy.guess_def, Nat.add_sub_cancel]; exact Nat.find_spec hex
  · rw [Strategy.guess_def]; exact Nat.find_min hex (by omega)

/-- The double-swap top strategy `Strategy.ofTop (Equiv.swap 0 1 * Equiv.swap 2 3)` is a deranged
strategy of length `4`. -/
theorem isDeranged_ofTop_doubleSwap :
    (Strategy.ofTop (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)).IsDeranged := by
  intro k hk1 hkn
  by_cases h : k = 4
  · subst h; rw [Strategy.ofTop_component_self]; decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Strategy.ofTop_component_lt _ (by omega) (lt_of_le_of_ne hkn h),
      Equiv.Perm.mem_derangements_iff_support_eq_univ]
    exact support_finRotate

/-- Non-termination of the deranged double-swap strategy `S[4] = [2, 1, 4, 3]` on the secret
derangement `π = [3, 4, 1, 2]` (`main.tex:125`): the guesses alternate between `1` and `σ`
forever and never reach `π`. -/
theorem not_exists_winsIn_doubleSwap :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let π : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    ¬ ∃ r, (Strategy.ofTop σ).WinsIn π r := by
  intro σ π ⟨r, _, hr, _⟩
  let S : Strategy 4 := Strategy.ofTop σ
  have hσ_inv : σ⁻¹ = σ := by decide
  have hπ_der : π ∈ derangements (Fin 4) := by decide
  have hinc_σ : incorrectPositions σ π = Finset.univ := by decide
  have hstep1 : S.step π 1 = σ := by
    rw [Strategy.step_eq_stepBy,
      (incorrectPositions_one_eq_univ_iff_mem_derangements π).mpr hπ_der,
      S.stepBy_univ (by decide) 1, one_mul, Strategy.ofTop_component_self, hσ_inv]
  have hstepσ : S.step π σ = 1 := by
    rw [Strategy.step_eq_stepBy, hinc_σ, S.stepBy_univ (by decide) σ,
      Strategy.ofTop_component_self, mul_inv_cancel]
  have hiter : ∀ k : ℕ, S.iterGuess π k = 1 ∨ S.iterGuess π k = σ := by
    intro k; induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Strategy.iterGuess_succ]
      rcases ih with hk | hk <;> rw [hk]
      · exact Or.inr hstep1
      · exact Or.inl hstepσ
  have h1π : (1 : Equiv.Perm (Fin 4)) ≠ π := by decide
  have hσπ : σ ≠ π := by decide
  rcases hiter (r - 1) with h | h
  · exact h1π (h.symm.trans hr)
  · exact hσπ (h.symm.trans hr)

end CyclicTerminationAndDoubleSwap

/-! ### Section 4.2: Length-3 cyclic strategies and the `ρ = 3` case -/

section LengthThreeAndRhoThree

/-- For `n ≥ 3` and any cyclic strategy `S`, exactly one permutation is first hit and won at round
`3`. -/
theorem firstHitWinCount_three_eq_one {n : ℕ} (hn : 3 ≤ n) (S : Strategy n) (hS : S.IsCyclic) :
    S.firstHitWinCount 3 = 1 := by
  classical
  rw [S.firstHitWinCount_eq_card_filter 3]
  let s : Equiv.Perm (Fin n) := S.component n (by omega) le_rfl
  let π₀ : Equiv.Perm (Fin n) := s⁻¹ * s⁻¹
  have hset : (Finset.univ.filter fun π ↦ S.WinsIn π 3 ∧ S.FirstHitAt π 3) = {π₀} := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hW, hF⟩; obtain ⟨hc1, hc2, _⟩ := (S.firstHitAt_three_iff π).mp hF
      have hg2 : S.guess π 2 = s⁻¹ := S.guess_two_of_mem_derangements (by omega)
        ((S.correctSet_one_eq_empty_iff_mem_derangements π).mp hc1)
      have hg3 : S.guess π 3 = π₀ := by
        rw [S.guess_three, Strategy.step_eq_stepBy, incorrectPositions_eq_compl_correctPositions,
          ← S.correctSet_def, hc2, Finset.compl_empty, S.stepBy_univ (by omega), hg2]
      exact (((S.winsIn_three_iff π).mp hW).2.2).symm.trans hg3
    · rintro rfl
      have hπ₀_der : π₀ ∈ derangements (Fin n) := fun x hx ↦
        hS.component_sq_ne_self hn le_rfl x
          (by simpa [π₀, Equiv.Perm.mul_apply] using (congrArg s (congrArg s hx)).symm)
      have hc1 : S.correctSet π₀ 1 = ∅ :=
        (S.correctSet_one_eq_empty_iff_mem_derangements π₀).mpr hπ₀_der
      have hg2 : S.guess π₀ 2 = s⁻¹ := S.guess_two_of_mem_derangements (by omega) hπ₀_der
      have hc2 : S.correctSet π₀ 2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx; rw [S.mem_correctSet_iff, hg2] at hx
        exact (Equiv.Perm.inv_mem_derangements_iff s).mpr (hS.isDeranged n (by omega) le_rfl) x
          (by simpa [π₀, Equiv.Perm.mul_apply] using (congrArg s hx).symm)
      have hg3 : S.guess π₀ 3 = π₀ := by
        rw [S.guess_three, Strategy.step_eq_stepBy, incorrectPositions_eq_compl_correctPositions,
          ← S.correctSet_def, hc2, Finset.compl_empty, S.stepBy_univ (by omega), hg2]
      let i0 : Fin n := ⟨0, by omega⟩
      have hne1 : π₀ ≠ 1 := fun h1 ↦ (hπ₀_der i0) (by rw [h1, Equiv.Perm.one_apply])
      have hne2 : S.guess π₀ 2 ≠ π₀ := fun heq ↦ Finset.notMem_empty i0
        (hc2 ▸ S.mem_correctSet_iff.mpr (congrFun (congrArg DFunLike.coe heq) i0))
      have hc3 : (S.correctSet π₀ 3).Nonempty := by
        rw [S.correctSet_def, hg3, (correctPositions_eq_univ_iff π₀ π₀).mpr rfl]
        exact ⟨i0, Finset.mem_univ _⟩
      exact ⟨(S.winsIn_three_iff π₀).mpr ⟨hne1, hne2, hg3⟩,
        (S.firstHitAt_three_iff π₀).mpr ⟨hc1, hc2, hc3⟩⟩
  rw [hset, Finset.card_singleton]

/-- There are precisely two cyclic strategies of length `3`: `cyclicShift 3` and
`cyclicShiftLeft 3`. -/
theorem isCyclic_fin_three_iff (S : Strategy 3) :
    S.IsCyclic ↔ S = cyclicShift 3 ∨ S = cyclicShiftLeft 3 := by
  refine ⟨fun hS ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ cyclicShift_isCyclic 3)
    (fun h ↦ h ▸ cyclicShiftLeft_isCyclic 3)⟩
  have h2_all : ∀ σ : Equiv.Perm (Fin 2), σ ∈ derangements (Fin 2) → σ = finRotate 2 := by decide
  have h3_all : ∀ σ : Equiv.Perm (Fin 3),
      σ ∈ derangements (Fin 3) → σ = finRotate 3 ∨ σ = (finRotate 3)⁻¹ := by decide
  have h2 : S.component 2 (by decide) (by decide) = finRotate 2 :=
    h2_all _ (hS.isDeranged 2 (by decide) (by decide))
  have h3 := h3_all _ (hS.isDeranged 3 (by decide) le_rfl)
  rcases h3 with h3 | h3
  · left; ext k hk1 hkn i
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · rw [Subsingleton.elim (S.component 1 hk1 hkn) (finRotate 1)]; rfl
    · rw [h2]; rfl
    · rw [h3]; rfl
  · right; ext k hk1 hkn i
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · rw [Subsingleton.elim (S.component 1 hk1 hkn) (finRotate 1)]; rfl
    · rw [h2]; rfl
    · rw [h3]; rfl

/-- For every cyclic strategy `S` of length `3`, `[x³] f_S(x) = A(3, 2) = 1`. -/
theorem coeff_three_genPoly_fin_three {S : Strategy 3} (hS : S.IsCyclic) :
    S.genPoly.coeff 3 = 1 ∧ (3 : ℕ).eulerianNumber 2 = 1 := by
  have heul : (3 : ℕ).eulerianNumber 2 = 1 := by
    rw [show (2 : ℕ) = 3 - 1 - 0 from rfl, Nat.eulerianNumber_sub (by decide) (by decide),
      Nat.eulerianNumber_succ_zero]
  refine ⟨?_, heul⟩
  rw [S.coeff_genPoly_eq_winningCount 3, S.winningCount_three_eq_sum_firstHitWinCount (by decide)]
  have h1 : S.firstHitWinCount 1 = 0 := by
    classical
    rw [S.firstHitWinCount_eq_card_filter 1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ ⟨hW, hF⟩
    have hc1 := (S.firstHitAt_one_iff π).mp hF
    rw [S.correctSet_def, S.guess_one] at hc1
    have hsum := card_correctPositions_add_card_incorrectPositions (1 : Equiv.Perm (Fin 3)) π
    have hne1 := card_incorrectPositions_ne_one (1 : Equiv.Perm (Fin 3)) π
    have hpos := Finset.card_pos.mpr hc1
    have hcard_inc : (incorrectPositions (1 : Equiv.Perm (Fin 3)) π).card = 0 ∨
        (incorrectPositions (1 : Equiv.Perm (Fin 3)) π).card = 2 := by omega
    rcases hcard_inc with h0 | h2
    · rw [Finset.card_eq_zero, incorrectPositions_eq_empty_iff] at h0
      exact ((S.winsIn_three_iff π).mp hW).1 h0.symm
    · obtain ⟨a, b, hab, hIab⟩ := Finset.card_eq_two.mp h2
      let I := incorrectPositions (1 : Equiv.Perm (Fin 3)) π
      let σ : Equiv.Perm (Fin 3) := S.stepBy I 1
      have hg2 : S.guess π 2 = π := by
        rw [S.guess_two, Strategy.step_eq_stepBy]
        change σ = π
        ext i; by_cases hi : i ∈ I
        · have hσ_ne : σ i ≠ i := by
            simpa [σ] using Strategy.stepBy_ne_self_of_isDeranged hS.isDeranged (by omega) 1 hi
          have hσ_mem : σ i ∈ I := by
            by_contra hnot
            have hfix : σ (σ i) = σ i := by
              simpa [σ] using S.stepBy_apply_of_notMem I 1 hnot
            exact hσ_ne (σ.injective hfix)
          have hπ_ne : π i ≠ i := fun hfix ↦
            (mem_incorrectPositions_iff.mp hi) (by simp [hfix])
          have hπ_mem : π i ∈ I := by
            rw [mem_incorrectPositions_iff, Equiv.Perm.one_apply]
            exact fun hfix ↦ hπ_ne (π.injective hfix.symm)
          have hi' : i ∈ ({a, b} : Finset (Fin 3)) := hIab ▸ hi
          have hσ_mem' : σ i ∈ ({a, b} : Finset (Fin 3)) := hIab ▸ hσ_mem
          have hπ_mem' : π i ∈ ({a, b} : Finset (Fin 3)) := hIab ▸ hπ_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hσ_mem' hπ_mem'
          rcases hi' with rfl | rfl <;> rcases hσ_mem' with h1' | h2' <;>
            rcases hπ_mem' with h3' | h4' <;> simp_all
        · have hfix : σ i = i := by
            simpa [σ] using S.stepBy_apply_of_notMem I 1 hi
          rw [mem_incorrectPositions_iff, Equiv.Perm.one_apply, not_not] at hi
          exact congrArg Fin.val (hfix.trans hi)
      exact ((S.winsIn_three_iff π).mp hW).2.1 hg2
  have h2 : S.firstHitWinCount 2 = 0 := by
    have h2_all : ∀ σ : Equiv.Perm (Fin 2), σ ∈ derangements (Fin 2) → σ = finRotate 2 := by decide
    have h3_all : ∀ σ : Equiv.Perm (Fin 3),
        σ ∈ derangements (Fin 3) → σ = finRotate 3 ∨ σ = (finRotate 3)⁻¹ := by decide
    have hpair_contra : ∀ (σ : Equiv.Perm (Fin 3)) (a b : Fin 3),
        (σ = finRotate 3 ∨ σ = (finRotate 3)⁻¹) → a ≠ b → σ a ≠ b → σ b ≠ a → False := by
      decide
    rw [firstHitWinCount_two_eq_card_legal (by decide) S
      ⟨hS, fun k hk1 hkn ↦ by
        have hk : k = 1 ∨ k = 2 := by omega
        rcases hk with rfl | rfl
        · exact Subsingleton.elim _ _
        · exact h2_all _ (hS.isDeranged 2 (by decide) (by decide))⟩]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro I _ ⟨h2, hlt, hlegal⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by omega : I.card = 2)
    have hpred_a : cyclePred ({a, b} : Finset (Fin 3)) a = b := by
      have hm := cyclePred_mem (I := ({a, b} : Finset (Fin 3))) (Finset.mem_insert_self _ _)
      have hne := cyclePred_ne_self (I := ({a, b} : Finset (Fin 3)))
        (by rw [Finset.card_pair hab]) (Finset.mem_insert_self _ _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hne
    have hpred_b : cyclePred ({a, b} : Finset (Fin 3)) b = a := by
      have hm := cyclePred_mem (I := ({a, b} : Finset (Fin 3)))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hne := cyclePred_ne_self (I := ({a, b} : Finset (Fin 3)))
        (by rw [Finset.card_pair hab]) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_right hne
    have ha := hlegal a (Finset.mem_insert_self _ _)
    have hb := hlegal b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hpred_a] at ha
    rw [hpred_b] at hb
    exact hpair_contra _ a b (h3_all _ (hS.isDeranged 3 (by decide) le_rfl)) hab ha hb
  rw [h1, h2, firstHitWinCount_three_eq_one (by decide) S hS]

end LengthThreeAndRhoThree

/-! ### Concrete non-vacuity and Table 1 verification checks (`n = 4`) -/

section ConcreteChecks

/-- Non-vacuity witness: there exists an inductive strategy of length `4` distinct from both
`cyclicShift 4` and `cyclicShiftLeft 4`. -/
theorem exists_inductive_ne_cyclicShift_and_cyclicShiftLeft :
    ∃ S : Strategy 4, S.IsInductive ∧ S ≠ cyclicShift 4 ∧ S ≠ cyclicShiftLeft 4 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * finRotate 4 * (Equiv.swap 2 3)⁻¹
  refine ⟨Strategy.ofTop σ, (Strategy.ofTop_isInductive_iff (by decide) _).mpr
    ⟨Equiv.Perm.IsCycle.conj (isCycle_finRotate_of_le (by decide)), by decide⟩, ?_, ?_⟩
  · intro heq; have h := congrArg (fun S : Strategy 4 ↦ S.component 4 (by decide) le_rfl) heq
    rw [Strategy.ofTop_component_self, cyclicShift_component] at h; exact absurd h (by decide)
  · intro heq; have h := congrArg (fun S : Strategy 4 ↦ S.component 4 (by decide) le_rfl) heq
    rw [Strategy.ofTop_component_self, cyclicShiftLeft_component_self] at h
    exact absurd h (by decide)

/-- The double transposition `Equiv.swap 0 1 * Equiv.swap 2 3` on `Fin 4` is not a single cycle
(witnessing the informal terminology slip at `main.tex:175, 182`). -/
theorem doubleSwap_not_isCycle :
    ¬ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3).IsCycle := by
  intro hcyc
  have hord := hcyc.orderOf
  have hdvd : orderOf (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by decide)
  have hle : orderOf (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ≤ 2 :=
    Nat.le_of_dvd (by decide) hdvd
  have hsupp : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3).support.card = 4 := by decide
  omega

private lemma card_filter_ofTop_correctSet_two_fin4 (σ : Equiv.Perm (Fin 4)) (k : ℕ) :
    ((derangements (Fin 4)).toFinset.filter fun d ↦
        ((Strategy.ofTop σ).correctSet d 2).card = k).card =
      ((derangements (Fin 4)).toFinset.filter fun d ↦ (correctPositions σ⁻¹ d).card = k).card := by
  congr 1; refine Finset.filter_congr fun d hd ↦ ?_
  rw [(Strategy.ofTop σ).correctSet_def,
    (Strategy.ofTop σ).guess_two_of_mem_derangements (by decide) (Set.mem_toFinset.mp hd),
    Strategy.ofTop_component_self]

/-- Table 1 (`n = 4`) round-2 match distribution for `cyclicShift 4`. -/
theorem table1_cyclicShift_fin4 :
    ((derangements (Fin 4)).toFinset.filter fun d ↦ ((cyclicShift 4).correctSet d 2).card = 4).card
        = 1 ∧
      ((derangements (Fin 4)).toFinset.filter fun d ↦
        ((cyclicShift 4).correctSet d 2).card = 2).card = 2 ∧
      ((derangements (Fin 4)).toFinset.filter fun d ↦
        ((cyclicShift 4).correctSet d 2).card = 1).card = 4 ∧
      ((derangements (Fin 4)).toFinset.filter fun d ↦
        ((cyclicShift 4).correctSet d 2).card = 0).card = 2 := by
  have hcs : cyclicShift 4 = Strategy.ofTop (finRotate 4) := by
    ext k hk1 hkn i; by_cases h : k = 4
    · subst h; rw [cyclicShift_component, Strategy.ofTop_component_self]
    · rw [cyclicShift_component, Strategy.ofTop_component_lt _ hk1 (lt_of_le_of_ne hkn h)]
  rw [hcs, card_filter_ofTop_correctSet_two_fin4 _ 4, card_filter_ofTop_correctSet_two_fin4 _ 2,
    card_filter_ofTop_correctSet_two_fin4 _ 1, card_filter_ofTop_correctSet_two_fin4 _ 0]; decide

/-- Table 1 (`n = 4`) round-2 match distribution for the double-swap strategy
`Strategy.ofTop (Equiv.swap 0 1 * Equiv.swap 2 3)`. -/
theorem table1_doubleSwap_fin4 :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    ((derangements (Fin 4)).toFinset.filter fun d ↦
        ((Strategy.ofTop σ).correctSet d 2).card = 4).card = 1 ∧
      ((derangements (Fin 4)).toFinset.filter fun d ↦
        ((Strategy.ofTop σ).correctSet d 2).card = 2).card = 4 ∧
      ((derangements (Fin 4)).toFinset.filter fun d ↦
        ((Strategy.ofTop σ).correctSet d 2).card = 1).card = 0 ∧
      ((derangements (Fin 4)).toFinset.filter fun d ↦
        ((Strategy.ofTop σ).correctSet d 2).card = 0).card = 4 := by
  dsimp only
  rw [card_filter_ofTop_correctSet_two_fin4 _ 4, card_filter_ofTop_correctSet_two_fin4 _ 2,
    card_filter_ofTop_correctSet_two_fin4 _ 1, card_filter_ofTop_correctSet_two_fin4 _ 0]; decide

end ConcreteChecks

end Papers.arxiv_2506_23452
