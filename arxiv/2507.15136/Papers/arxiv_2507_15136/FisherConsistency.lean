module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "Total Loss Functions
   for Measuring the Accuracy of Nonnegative Cross-Sectional Predictions", arXiv:2507.15136
   (v1), https://arxiv.org/abs/2507.15136v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2507_15136.Defs

/-!
# Fisher-Consistency of Total Loss Functions

This module formalizes Section 6 (Lemma 2 and Theorem 3: Fisher-consistency) of Charles D. Coleman,
*Total Loss Functions for Measuring the Accuracy of Nonnegative Cross-Sectional Predictions*
(`arXiv:2507.15136v1`), together with necessity counterexamples and a concrete joint non-vacuity
witness on `Fin 3` over `Set.Ioi (0 : ℝ)`, all proved under standard Lean axioms.

## Main declarations

* `individualLoss_strict_min_of_ne`, `individualLoss_min_at_actual`: Lemma 2 (pointwise strict
  and weak minimization of an individual loss at `P = A` under Assumption 3).
* `arithmeticTotalLoss_fisherConsistent`, `arithmeticTotalLoss_strict_fisherConsistent`:
  Theorem 3(i) (weak and strict Fisher-consistency of `arithmeticTotalLoss`).
* `multiplicativeTotalLoss_fisherConsistent`,
  `multiplicativeTotalLoss_fisherConsistent_of_bounded`,
  `multiplicativeTotalLoss_strict_fisherConsistent`: Theorem 3(ii) (weak and strict
  Fisher-consistency of `multiplicativeTotalLoss` under nonnegativity / Assumption 2).
* `signedAbsLoss`, `signedAbsLoss_monotone`, `signedAbsLoss_not_multiplicative_fisherConsistent`:
  counterexample showing nonnegativity is necessary for Theorem 3(ii) whenever `2 ≤ n`.
* `quantileTotalLoss_fisherConsistent`, `quantileTotalLoss_strict_fisherConsistent`,
  `maxTotalLoss_fisherConsistent`, `maxTotalLoss_strict_fisherConsistent`: Theorem 3(iii) (weak
  and strict Fisher-consistency of `quantileTotalLoss` and `maxTotalLoss`).
* `shiftedLinearAbsLoss`, `maxTotalLoss_strict_fisherConsistent_fails_of_exists_ne`,
  `quantileTotalLoss_strict_fisherConsistent_fails_of_le`: counterexamples showing strict
  Fisher-consistency can fail for `maxTotalLoss` and `quantileTotalLoss` when only
  `∃ i, P i ≠ A i`.
* `lTypeTotalLoss_fisherConsistent`, `lTypeTotalLossDesc_fisherConsistent`,
  `lTypeTotalLoss_strict_fisherConsistent`, `lTypeTotalLossDesc_strict_fisherConsistent`:
  Theorem 3(iv) (weak Fisher-consistency for `IsLTypeCoeffs`, strict Fisher-consistency for
  `IsLPlusCoeffs` whenever `∃ i, P i ≠ A i`).
* `shiftedApeLoss`, `witnessActuals`, `witnessPreds`, `witnessCoeffs`,
  `witness_joint_nonvacuity`: concrete joint non-vacuity witness on `Fin 3` over `Set.Ioi 0`.

## Source correspondence

* Section 6, Lemma 2 (`individualLoss_min_at_actual`, `individualLoss_strict_min_of_ne`) and
  Theorem 3(i)–(iv) in `Total_Loss_Functions.tex`.

## Formalization Notes

* In Section 6, the proof of Theorem 3(ii) (line 181 of `Total_Loss_Functions.tex`) cites
  Assumption 1 rather than Assumption 2 for $L(P_i, A_i) \ge 0$, and the label "Theorem 3"
  repeats the numbering of Section 3's Theorem 3. Both Lemma 2 and Theorem 3 are valid as stated
  under the paper's Assumptions 2–3.
-/

public section

namespace Papers.arxiv_2507_15136

/-! ### Section 6: Lemma 2 (Pointwise Minimization of Individual Loss) -/

/-- **Lemma 2 (strict form)**: under Assumption 3 (`IsMonotoneIndividualLossOn D L`), for any
`A ∈ D` and any prediction `P ≠ A`, the individual loss satisfies `L A A < L P A`. -/
theorem individualLoss_strict_min_of_ne {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) {P A : ℝ} (hA : A ∈ D) (hne : P ≠ A) :
    L A A < L P A := by
  rw [isMonotoneIndividualLossOn_def] at hmono
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono hA (Or.inl ⟨hlt, le_rfl⟩)
  · exact hmono hA (Or.inr ⟨le_rfl, hgt⟩)

/-- **Lemma 2**: under Assumption 3 (`IsMonotoneIndividualLossOn D L`), for any `A ∈ D` and any
prediction `P : ℝ`, the individual loss is minimized at `P = A`: `L A A ≤ L P A`. -/
theorem individualLoss_min_at_actual {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) {P A : ℝ} (hA : A ∈ D) :
    L A A ≤ L P A := by
  by_cases hne : P = A
  · subst hne
    exact le_rfl
  · exact le_of_lt (individualLoss_strict_min_of_ne hmono hA hne)

/-! ### Section 6: Theorem 3(i) (Arithmetic Total Loss) -/

/-- **Theorem 3(i)**: under Assumption 3 (`IsMonotoneIndividualLossOn D L`), the arithmetic total
loss is minimized when `P i = A i` for all `i`. -/
theorem arithmeticTotalLoss_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) :
    arithmeticTotalLoss (fun i ↦ L (A i) (A i)) ≤
      arithmeticTotalLoss (fun i ↦ L (P i) (A i)) := by
  rw [arithmeticTotalLoss_apply, arithmeticTotalLoss_apply]
  exact Finset.sum_le_sum fun i _ ↦ individualLoss_min_at_actual hmono (hA i)

/-- **Theorem 3(i) (strict form)**: if at least one unit satisfies `P i ≠ A i`, then
`arithmeticTotalLoss` strictly exceeds its minimum value at `P = A`. -/
theorem arithmeticTotalLoss_strict_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D)
    (hne : ∃ i, P i ≠ A i) :
    arithmeticTotalLoss (fun i ↦ L (A i) (A i)) <
      arithmeticTotalLoss (fun i ↦ L (P i) (A i)) := by
  rw [arithmeticTotalLoss_apply, arithmeticTotalLoss_apply]
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_lt_sum (fun i _ ↦ individualLoss_min_at_actual hmono (hA i))
    ⟨i₀, Finset.mem_univ i₀, individualLoss_strict_min_of_ne hmono (hA i₀) hi₀⟩

/-! ### Section 6: Theorem 3(ii) (Multiplicative Total Loss and Counterexample) -/

/-- **Theorem 3(ii)**: under Assumption 3 (`IsMonotoneIndividualLossOn D L`) and nonnegativity of
`L` on `ℝ × D`, the multiplicative total loss is minimized when `P i = A i` for all `i`. -/
theorem multiplicativeTotalLoss_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) (hnonneg : ∀ P A, A ∈ D → 0 ≤ L P A)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) :
    multiplicativeTotalLoss (fun i ↦ L (A i) (A i)) ≤
      multiplicativeTotalLoss (fun i ↦ L (P i) (A i)) := by
  rw [multiplicativeTotalLoss_apply, multiplicativeTotalLoss_apply]
  exact Finset.prod_le_prod₀ (fun i _ ↦ hnonneg (A i) (A i) (hA i))
    (fun i _ ↦ individualLoss_min_at_actual hmono (hA i))

/-- **Theorem 3(ii)** deduced directly from Assumption 2 (`IsBoundedImpartialLossOn D L`) and
Assumption 3 (`IsMonotoneIndividualLossOn D L`). -/
theorem multiplicativeTotalLoss_fisherConsistent_of_bounded {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) (hb : IsBoundedImpartialLossOn D L)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) :
    multiplicativeTotalLoss (fun i ↦ L (A i) (A i)) ≤
      multiplicativeTotalLoss (fun i ↦ L (P i) (A i)) := by
  rw [isBoundedImpartialLossOn_def] at hb
  exact multiplicativeTotalLoss_fisherConsistent hmono (fun P A hAD ↦ le_of_lt (hb P A hAD)) hA

/-- **Theorem 3(ii) (strict form)**: under Assumptions 2 and 3, if at least one unit satisfies
`P i ≠ A i`, then `multiplicativeTotalLoss` strictly exceeds its minimum value at `P = A`. -/
theorem multiplicativeTotalLoss_strict_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) (hb : IsBoundedImpartialLossOn D L)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) (hne : ∃ i, P i ≠ A i) :
    multiplicativeTotalLoss (fun i ↦ L (A i) (A i)) <
      multiplicativeTotalLoss (fun i ↦ L (P i) (A i)) := by
  rw [isBoundedImpartialLossOn_def] at hb
  rw [multiplicativeTotalLoss_apply, multiplicativeTotalLoss_apply]
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.prod_lt_prod₀ (fun i _ ↦ hb (A i) (A i) (hA i))
    (fun i _ ↦ individualLoss_min_at_actual hmono (hA i))
    ⟨i₀, Finset.mem_univ i₀, individualLoss_strict_min_of_ne hmono (hA i₀) hi₀⟩

/-- Signed shifted absolute error `|P - A| - 1`, which satisfies Assumption 3 on every domain
`D` while taking negative value `-1` at `P = A`. -/
@[nolint defsWithUnderscore]
noncomputable def signedAbsLoss (P A : ℝ) : ℝ :=
  |P - A| - 1

theorem signedAbsLoss_def (P A : ℝ) : signedAbsLoss P A = |P - A| - 1 := by
  rfl

@[simp]
theorem signedAbsLoss_apply (P A : ℝ) : signedAbsLoss P A = |P - A| - 1 := by
  rfl

/-- `signedAbsLoss` satisfies Assumption 3 (`IsMonotoneIndividualLossOn D`) for any `D`. -/
theorem signedAbsLoss_monotone (D : Set ℝ) :
    IsMonotoneIndividualLossOn D signedAbsLoss := by
  rw [isMonotoneIndividualLossOn_def]
  intro P' P A _ hord
  rw [signedAbsLoss_apply, signedAbsLoss_apply]
  have habs : |P - A| < |P' - A| := by
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.le.trans h2))]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2.le))]
      linarith
  linarith

/-- Necessity of nonnegativity in Theorem 3(ii): for every `n ≥ 2` and any actuals
`A : Fin n → ℝ`, there exists `P ≠ A` whose multiplicative `signedAbsLoss` is strictly smaller
than at `P = A`. -/
theorem signedAbsLoss_not_multiplicative_fisherConsistent {n : ℕ} (hn : 2 ≤ n)
    (A : Fin n → ℝ) :
    ∃ P : Fin n → ℝ, (∃ i, P i ≠ A i) ∧
      multiplicativeTotalLoss (fun i ↦ signedAbsLoss (P i) (A i)) <
        multiplicativeTotalLoss (fun i ↦ signedAbsLoss (A i) (A i)) := by
  have hstar : multiplicativeTotalLoss (fun i ↦ signedAbsLoss (A i) (A i)) = (-1 : ℝ) ^ n := by
    simp [multiplicativeTotalLoss_apply, signedAbsLoss_apply]
  by_cases heven : Even n
  · let P : Fin n → ℝ := fun i ↦ if (i : ℕ) = 0 then A i + 2 else A i
    refine ⟨P, ⟨⟨0, by omega⟩, by simp [P]⟩, ?_⟩
    have hP : multiplicativeTotalLoss (fun i ↦ signedAbsLoss (P i) (A i)) = (-1 : ℝ) ^ (n - 1) := by
      rw [multiplicativeTotalLoss_apply]
      have hfun : (fun i : Fin n ↦ signedAbsLoss (P i) (A i)) =
          fun i : Fin n ↦ if (i : ℕ) = 0 then (1 : ℝ) else (-1 : ℝ) := by
        ext i
        by_cases hi : (i : ℕ) = 0
        · simp [P, hi, signedAbsLoss_apply]
          norm_num
        · simp [P, hi, signedAbsLoss_apply]
      rw [hfun, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard0 : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) = 0).card = 1 := by
        have hsub : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) = 0) = {⟨0, by omega⟩} := by
          ext i
          simp [Fin.ext_iff]
        rw [hsub, Finset.card_singleton]
      have hcard1 : (Finset.univ.filter fun i : Fin n ↦ ¬ ((i : ℕ) = 0)).card = n - 1 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i : Fin n ↦ (i : ℕ) = 0)
        rw [Finset.card_univ, Fintype.card_fin, hcard0] at hpart
        omega
      rw [hcard0, hcard1, one_pow, one_mul]
    rw [hP, hstar, heven.neg_one_pow]
    have hodd : Odd (n - 1) := by
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    rw [hodd.neg_one_pow]
    norm_num
  · have hn3 : 3 ≤ n := by
      rcases Nat.even_or_odd n with hev | hodd
      · exact absurd hev heven
      · obtain ⟨k, hk⟩ := hodd
        omega
    let P : Fin n → ℝ := fun i ↦ if (i : ℕ) < 2 then A i + 3 else A i
    refine ⟨P, ⟨⟨0, by omega⟩, by simp [P]⟩, ?_⟩
    have hP : multiplicativeTotalLoss (fun i ↦ signedAbsLoss (P i) (A i)) =
        (2 : ℝ) ^ 2 * (-1 : ℝ) ^ (n - 2) := by
      rw [multiplicativeTotalLoss_apply]
      have hfun : (fun i : Fin n ↦ signedAbsLoss (P i) (A i)) =
          fun i : Fin n ↦ if (i : ℕ) < 2 then (2 : ℝ) else (-1 : ℝ) := by
        ext i
        by_cases hi : (i : ℕ) < 2
        · simp only [P, hi, ↓reduceIte, signedAbsLoss_apply, add_sub_cancel_left]
          norm_num
        · simp only [P, hi, ↓reduceIte, signedAbsLoss_apply, sub_self, abs_zero, zero_sub]
      rw [hfun, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard0 : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < 2).card = 2 := by
        have hsub : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < 2) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hsub, Finset.card_pair (by simp [Fin.ext_iff])]
      have hcard1 : (Finset.univ.filter fun i : Fin n ↦ ¬ ((i : ℕ) < 2)).card = n - 2 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i : Fin n ↦ (i : ℕ) < 2)
        rw [Finset.card_univ, Fintype.card_fin, hcard0] at hpart
        omega
      rw [hcard0, hcard1]
    have hoddn : Odd n := Nat.not_even_iff_odd.mp heven
    have hodd2 : Odd (n - 2) := by
      obtain ⟨k, hk⟩ := hoddn
      exact ⟨k - 1, by omega⟩
    rw [hP, hstar, hoddn.neg_one_pow, hodd2.neg_one_pow]
    norm_num

/-! ### Section 6: Theorem 3(iii) (Quantile and Maximum Total Losses) -/

/-- **Theorem 3(iii)**: under Assumption 3 (`IsMonotoneIndividualLossOn D L`), for `0 < n` and
any quantile level `q`, `quantileTotalLoss hn q` is minimized when `P i = A i` for all `i`. -/
theorem quantileTotalLoss_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) (hn : 0 < n) (q : ℝ)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) :
    quantileTotalLoss hn q (fun i ↦ L (A i) (A i)) ≤
      quantileTotalLoss hn q (fun i ↦ L (P i) (A i)) := by
  rw [quantileTotalLoss_apply, quantileTotalLoss_apply]
  exact Tuple.sortedFun_le_sortedFun_of_perm (σ := Equiv.refl _)
    (fun i ↦ individualLoss_min_at_actual hmono (hA i)) (quantileIndex n hn q)

/-- **Theorem 3(iii) (strict form for quantile loss)**: if `P i ≠ A i` for every unit `i`, then
`quantileTotalLoss hn q` strictly exceeds its minimum value at `P = A`. -/
theorem quantileTotalLoss_strict_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) (hn : 0 < n) (q : ℝ)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) (hne : ∀ i, P i ≠ A i) :
    quantileTotalLoss hn q (fun i ↦ L (A i) (A i)) <
      quantileTotalLoss hn q (fun i ↦ L (P i) (A i)) := by
  rw [quantileTotalLoss_apply, quantileTotalLoss_apply]
  exact Tuple.sortedFun_lt_sortedFun_of_perm (σ := Equiv.refl _)
    (fun i ↦ individualLoss_strict_min_of_ne hmono (hA i) (hne i)) (quantileIndex n hn q)

/-- **Theorem 3(iii) (`maxTotalLoss` case `q = 1`)**: under Assumption 3, `maxTotalLoss` is
minimized when `P i = A i` for all `i`. -/
theorem maxTotalLoss_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) (hn : 0 < n)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) :
    maxTotalLoss hn (fun i ↦ L (A i) (A i)) ≤
      maxTotalLoss hn (fun i ↦ L (P i) (A i)) := by
  rw [← quantileTotalLoss_one hn, ← quantileTotalLoss_one hn]
  exact quantileTotalLoss_fisherConsistent hmono hn 1 hA

/-- **Theorem 3(iii) (strict form for `maxTotalLoss`)**: if `P i ≠ A i` for every unit `i`, then
`maxTotalLoss` strictly exceeds its minimum value at `P = A`. -/
theorem maxTotalLoss_strict_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) (hn : 0 < n)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) (hne : ∀ i, P i ≠ A i) :
    maxTotalLoss hn (fun i ↦ L (A i) (A i)) <
      maxTotalLoss hn (fun i ↦ L (P i) (A i)) := by
  rw [← quantileTotalLoss_one hn, ← quantileTotalLoss_one hn]
  exact quantileTotalLoss_strict_fisherConsistent hmono hn 1 hA hne

/-- Auxiliary individual loss `A + |P - A|`, which satisfies Assumptions 2 and 3 on
`Set.Ioi (0 : ℝ)` while having baseline loss `L A A = A` varying with `A`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedLinearAbsLoss (P A : ℝ) : ℝ :=
  A + |P - A|

theorem shiftedLinearAbsLoss_def (P A : ℝ) :
    shiftedLinearAbsLoss P A = A + |P - A| := by
  rfl

@[simp]
theorem shiftedLinearAbsLoss_apply (P A : ℝ) :
    shiftedLinearAbsLoss P A = A + |P - A| := by
  rfl

/-- `shiftedLinearAbsLoss` satisfies Assumption 2 (`IsBoundedImpartialLossOn (Set.Ioi 0)`). -/
theorem shiftedLinearAbsLoss_isBoundedImpartialLossOn :
    IsBoundedImpartialLossOn (Set.Ioi (0 : ℝ)) shiftedLinearAbsLoss := by
  rw [isBoundedImpartialLossOn_def]
  intro P A hA
  rw [shiftedLinearAbsLoss_apply]
  have hApos : 0 < A := hA
  linarith [abs_nonneg (P - A)]

/-- `shiftedLinearAbsLoss` satisfies Assumption 3 (`IsMonotoneIndividualLossOn (Set.Ioi 0)`). -/
theorem shiftedLinearAbsLoss_isMonotoneIndividualLossOn :
    IsMonotoneIndividualLossOn (Set.Ioi (0 : ℝ)) shiftedLinearAbsLoss := by
  rw [isMonotoneIndividualLossOn_def]
  intro P' P A _ hord
  rw [shiftedLinearAbsLoss_apply, shiftedLinearAbsLoss_apply]
  have habs : |P - A| < |P' - A| := by
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.le.trans h2))]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2.le))]
      linarith
  linarith

/-- Counterexample showing strict Fisher-consistency can fail for `maxTotalLoss` (and
`quantileTotalLoss` at `q = 1`) if only `∃ i, P i ≠ A i`: another unit with larger baseline loss
can dominate the maximum. -/
theorem maxTotalLoss_strict_fisherConsistent_fails_of_exists_ne :
    let A : Fin 2 → ℝ := ![1, 10]
    let P : Fin 2 → ℝ := ![2, 10]
    (∀ i, A i ∈ Set.Ioi (0 : ℝ)) ∧ (∃ i, P i ≠ A i) ∧
      maxTotalLoss (by omega) (fun i ↦ shiftedLinearAbsLoss (P i) (A i)) =
        maxTotalLoss (by omega) (fun i ↦ shiftedLinearAbsLoss (A i) (A i)) := by
  intro A P
  refine ⟨?_, ⟨0, by norm_num [P, A]⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [A, Set.mem_Ioi]
  · have hP : maxTotalLoss (by omega) (fun i ↦ shiftedLinearAbsLoss (P i) (A i)) = 10 := by
      apply le_antisymm
      · rw [maxTotalLoss_le_iff]
        intro i
        fin_cases i <;> norm_num [P, A, shiftedLinearAbsLoss_apply]
      · refine le_trans ?_ (le_maxTotalLoss (by omega) _ (1 : Fin 2))
        norm_num [P, A, shiftedLinearAbsLoss_apply]
    have hA : maxTotalLoss (by omega) (fun i ↦ shiftedLinearAbsLoss (A i) (A i)) = 10 := by
      apply le_antisymm
      · rw [maxTotalLoss_le_iff]
        intro i
        fin_cases i <;> norm_num [A, shiftedLinearAbsLoss_apply]
      · refine le_trans ?_ (le_maxTotalLoss (by omega) _ (1 : Fin 2))
        norm_num [A, shiftedLinearAbsLoss_apply]
    rw [hP, hA]

/-! ### Section 6: Theorem 3(iv) (`L`-type and `L_+`-type Total Losses) -/

/-- If `v ≤ w` coordinatewise with strict inequality at some coordinate, then their sorted
rearrangements satisfy strict inequality at some rank. -/
private theorem exists_sortedFun_lt_of_le_of_exists_lt {n : ℕ} {v w : Fin n → ℝ}
    (hle : ∀ i, v i ≤ w i) (hlt : ∃ i, v i < w i) :
    ∃ k : Fin n, Tuple.sortedFun v k < Tuple.sortedFun w k := by
  have hsum : (∑ k : Fin n, Tuple.sortedFun v k) < ∑ k : Fin n, Tuple.sortedFun w k := by
    have hv : (∑ k : Fin n, Tuple.sortedFun v k) = ∑ i : Fin n, v i := by
      simpa only [Tuple.sortedFun_def, Function.comp_apply] using Equiv.sum_comp (Tuple.sort v) v
    have hw : (∑ k : Fin n, Tuple.sortedFun w k) = ∑ i : Fin n, w i := by
      simpa only [Tuple.sortedFun_def, Function.comp_apply] using Equiv.sum_comp (Tuple.sort w) w
    rw [hv, hw]
    obtain ⟨i₀, hi₀⟩ := hlt
    exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  by_contra hno
  push Not at hno
  have hle_sum : (∑ k : Fin n, Tuple.sortedFun w k) ≤ ∑ k : Fin n, Tuple.sortedFun v k :=
    Finset.sum_le_sum fun k _ ↦ hno k
  linarith

/-- **Theorem 3(iv)**: under Assumption 3 (`IsMonotoneIndividualLossOn D L`) and nonnegative
coefficients (`IsLTypeCoeffs c`), `lTypeTotalLoss c` is minimized when `P i = A i` for all `i`. -/
theorem lTypeTotalLoss_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) {c : Fin n → ℝ} (hc : IsLTypeCoeffs c)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) :
    lTypeTotalLoss c (fun i ↦ L (A i) (A i)) ≤
      lTypeTotalLoss c (fun i ↦ L (P i) (A i)) := by
  rw [isLTypeCoeffs_def] at hc
  rw [lTypeTotalLoss_apply, lTypeTotalLoss_apply]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hc k)
  exact Tuple.sortedFun_le_sortedFun_of_perm (σ := Equiv.refl _)
    (fun i ↦ individualLoss_min_at_actual hmono (hA i)) k

/-- **Theorem 3(iv) (descending variant)**: under Assumption 3 and `IsLTypeCoeffs c`,
`lTypeTotalLossDesc c` is minimized when `P i = A i` for all `i`. -/
theorem lTypeTotalLossDesc_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) {c : Fin n → ℝ} (hc : IsLTypeCoeffs c)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) :
    lTypeTotalLossDesc c (fun i ↦ L (A i) (A i)) ≤
      lTypeTotalLossDesc c (fun i ↦ L (P i) (A i)) := by
  rw [lTypeTotalLossDesc_eq_lTypeTotalLoss, lTypeTotalLossDesc_eq_lTypeTotalLoss]
  rw [isLTypeCoeffs_def] at hc
  have hcRev : IsLTypeCoeffs (c ∘ Fin.rev) := by
    rw [isLTypeCoeffs_def]
    intro i
    exact hc i.rev
  exact lTypeTotalLoss_fisherConsistent hmono hcRev hA

/-- **Theorem 3(iv) (strict form for `L_+`-type losses)**: under Assumption 3 and strictly
positive coefficients (`IsLPlusCoeffs c`), if at least one unit satisfies `P i ≠ A i`, then
`lTypeTotalLoss c` strictly exceeds its minimum value at `P = A`. -/
theorem lTypeTotalLoss_strict_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) {c : Fin n → ℝ} (hc : IsLPlusCoeffs c)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) (hne : ∃ i, P i ≠ A i) :
    lTypeTotalLoss c (fun i ↦ L (A i) (A i)) <
      lTypeTotalLoss c (fun i ↦ L (P i) (A i)) := by
  rw [isLPlusCoeffs_def] at hc
  rw [lTypeTotalLoss_apply, lTypeTotalLoss_apply]
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨k₀, hk₀⟩ := exists_sortedFun_lt_of_le_of_exists_lt
    (fun i ↦ individualLoss_min_at_actual hmono (hA i))
    ⟨i₀, individualLoss_strict_min_of_ne hmono (hA i₀) hi₀⟩
  refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (le_of_lt (hc k)))
    ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hk₀ (hc k₀)⟩
  exact Tuple.sortedFun_le_sortedFun_of_perm (σ := Equiv.refl _)
    (fun i ↦ individualLoss_min_at_actual hmono (hA i)) k

/-- **Theorem 3(iv) (strict form for descending `L_+`-type losses)**: under Assumption 3 and
`IsLPlusCoeffs c`, if `∃ i, P i ≠ A i`, then `lTypeTotalLossDesc c` strictly exceeds its minimum
value at `P = A`. -/
theorem lTypeTotalLossDesc_strict_fisherConsistent {n : ℕ} {D : Set ℝ} {L : ℝ → ℝ → ℝ}
    (hmono : IsMonotoneIndividualLossOn D L) {c : Fin n → ℝ} (hc : IsLPlusCoeffs c)
    {P A : Fin n → ℝ} (hA : ∀ i, A i ∈ D) (hne : ∃ i, P i ≠ A i) :
    lTypeTotalLossDesc c (fun i ↦ L (A i) (A i)) <
      lTypeTotalLossDesc c (fun i ↦ L (P i) (A i)) := by
  rw [lTypeTotalLossDesc_eq_lTypeTotalLoss, lTypeTotalLossDesc_eq_lTypeTotalLoss]
  rw [isLPlusCoeffs_def] at hc
  have hcRev : IsLPlusCoeffs (c ∘ Fin.rev) := by
    rw [isLPlusCoeffs_def]
    intro i
    exact hc i.rev
  exact lTypeTotalLoss_strict_fisherConsistent hmono hcRev hA hne

/-! ### Concrete Joint Non-Vacuity Witness (`Fin 3`, `D = Set.Ioi 0`) -/

/-- Shifted absolute percentage error `1 + |P - A| / A`, which satisfies Assumptions 1–4 on
`Set.Ioi (0 : ℝ)` and achieves minimum value `1` at `P = A`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedApeLoss (P A : ℝ) : ℝ :=
  1 + |P - A| / A

theorem shiftedApeLoss_def (P A : ℝ) : shiftedApeLoss P A = 1 + |P - A| / A := by
  rfl

@[simp]
theorem shiftedApeLoss_apply (P A : ℝ) : shiftedApeLoss P A = 1 + |P - A| / A := by
  rfl

/-- `shiftedApeLoss` satisfies Assumption 1 (`HasUnrestrictedDomain`) on `Set.Ioi (0 : ℝ)`. -/
theorem shiftedApeLoss_hasUnrestrictedDomain {n : ℕ} :
    HasUnrestrictedDomain (Set.Ioi (0 : ℝ)) (fun _ : Fin n ↦ shiftedApeLoss) := by
  simp

/-- `shiftedApeLoss` satisfies Assumption 2 (`IsBoundedImpartialLossOn`) on `Set.Ioi (0 : ℝ)`. -/
theorem shiftedApeLoss_isBoundedImpartialLossOn :
    IsBoundedImpartialLossOn (Set.Ioi (0 : ℝ)) shiftedApeLoss := by
  rw [isBoundedImpartialLossOn_def]
  intro P A hA
  rw [shiftedApeLoss_apply]
  have hApos : 0 < A := hA
  have hdiv : 0 ≤ |P - A| / A := div_nonneg (abs_nonneg _) hApos.le
  linarith

/-- `shiftedApeLoss` satisfies Assumption 3 (`IsMonotoneIndividualLossOn`) on
`Set.Ioi (0 : ℝ)`. -/
theorem shiftedApeLoss_isMonotoneIndividualLossOn :
    IsMonotoneIndividualLossOn (Set.Ioi (0 : ℝ)) shiftedApeLoss := by
  rw [isMonotoneIndividualLossOn_def]
  intro P' P A hA hord
  rw [shiftedApeLoss_apply, shiftedApeLoss_apply]
  have hApos : 0 < A := hA
  have habs : |P - A| < |P' - A| := by
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.le.trans h2))]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2.le))]
      linarith
  exact add_lt_add_right (div_lt_div_of_pos_right habs hApos) 1

/-- `shiftedApeLoss` satisfies Assumption 4 (`IsImpartialLoss`). -/
theorem shiftedApeLoss_isImpartialLoss {n : ℕ} :
    IsImpartialLoss (fun _ : Fin n ↦ shiftedApeLoss) shiftedApeLoss := by
  rw [isImpartialLoss_def]
  intro _ _ _
  rfl

/-- Counterexample showing strict Fisher-consistency fails for `quantileTotalLoss` whenever
`1 < n` and `q ≤ (n - 1) / n` if only `∃ i, P i ≠ A i`, even under Assumptions 1–4. -/
theorem quantileTotalLoss_strict_fisherConsistent_fails_of_le {n : ℕ} (hn : 1 < n) {q : ℝ}
    (hq : q ≤ ((n - 1 : ℕ) : ℝ) / n) :
    let A : Fin n → ℝ := fun _ ↦ 1
    let P : Fin n → ℝ := fun i ↦ if (i : ℕ) = n - 1 then 2 else 1
    (∀ i, A i ∈ Set.Ioi (0 : ℝ)) ∧ (∃ i, P i ≠ A i) ∧
      quantileTotalLoss (Nat.zero_lt_of_lt hn) q (fun i ↦ shiftedApeLoss (P i) (A i)) =
        quantileTotalLoss (Nat.zero_lt_of_lt hn) q (fun i ↦ shiftedApeLoss (A i) (A i)) := by
  intro A P
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  refine ⟨fun _ ↦ by norm_num [A, Set.mem_Ioi], ⟨⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩, ?_⟩, ?_⟩
  · simp [P, A]
  · rw [quantileTotalLoss_apply, quantileTotalLoss_apply]
    have hmonoP : Monotone (fun i : Fin n ↦ shiftedApeLoss (P i) (A i)) := by
      intro i j hij
      by_cases hi : (i : ℕ) = n - 1 <;> by_cases hj : (j : ℕ) = n - 1
      · simp [P, A, hi, hj, shiftedApeLoss_apply]
      · exfalso
        have : (j : ℕ) < n := j.isLt
        have : (i : ℕ) ≤ (j : ℕ) := hij
        omega
      · simp [P, A, hi, hj, shiftedApeLoss_apply]
      · simp [P, A, hi, hj, shiftedApeLoss_apply]
    have hmonoA : Monotone (fun i : Fin n ↦ shiftedApeLoss (A i) (A i)) := by
      intro i j _
      simp [A, shiftedApeLoss_apply]
    rw [Tuple.sortedFun_eq_self_of_monotone hmonoP, Tuple.sortedFun_eq_self_of_monotone hmonoA]
    have hidx : (quantileIndex n hn0 q : ℕ) < n - 1 := quantileIndex_lt_last_of_le hn hq
    simp [P, A, hidx.ne, shiftedApeLoss_apply]

/-- Concrete distinct actual values on `Fin 3` in `Set.Ioi (0 : ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessActuals : Fin 3 → ℝ := ![10, 20, 30]

theorem witnessActuals_def : witnessActuals = ![10, 20, 30] := by
  rfl

/-- Concrete predictions on `Fin 3` differing from `witnessActuals` at every unit. -/
@[nolint defsWithUnderscore]
noncomputable def witnessPreds : Fin 3 → ℝ := ![12, 18, 35]

theorem witnessPreds_def : witnessPreds = ![12, 18, 35] := by
  rfl

/-- Concrete strictly positive `L_+`-type coefficients on `Fin 3`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessCoeffs : Fin 3 → ℝ := ![1, 2, 3]

theorem witnessCoeffs_def : witnessCoeffs = ![1, 2, 3] := by
  rfl

theorem witnessActuals_mem_Ioi : ∀ i : Fin 3, witnessActuals i ∈ Set.Ioi (0 : ℝ) := by
  intro i
  rw [witnessActuals_def]
  fin_cases i <;> norm_num [Set.mem_Ioi]

theorem witnessActuals_injective : Function.Injective witnessActuals := by
  intro i j hij
  rw [witnessActuals_def] at hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem witnessPreds_ne_witnessActuals : ∀ i : Fin 3, witnessPreds i ≠ witnessActuals i := by
  intro i
  rw [witnessPreds_def, witnessActuals_def]
  fin_cases i <;> norm_num

theorem witnessCoeffs_isLPlus : IsLPlusCoeffs witnessCoeffs := by
  rw [isLPlusCoeffs_def, witnessCoeffs_def]
  intro i
  fin_cases i <;> norm_num

theorem witness_arithmeticTotalLoss_lt :
    arithmeticTotalLoss (fun i ↦ shiftedApeLoss (witnessActuals i) (witnessActuals i)) <
      arithmeticTotalLoss (fun i ↦ shiftedApeLoss (witnessPreds i) (witnessActuals i)) :=
  arithmeticTotalLoss_strict_fisherConsistent shiftedApeLoss_isMonotoneIndividualLossOn
    witnessActuals_mem_Ioi ⟨0, witnessPreds_ne_witnessActuals 0⟩

theorem witness_multiplicativeTotalLoss_lt :
    multiplicativeTotalLoss (fun i ↦ shiftedApeLoss (witnessActuals i) (witnessActuals i)) <
      multiplicativeTotalLoss (fun i ↦ shiftedApeLoss (witnessPreds i) (witnessActuals i)) :=
  multiplicativeTotalLoss_strict_fisherConsistent shiftedApeLoss_isMonotoneIndividualLossOn
    shiftedApeLoss_isBoundedImpartialLossOn witnessActuals_mem_Ioi
    ⟨0, witnessPreds_ne_witnessActuals 0⟩

theorem witness_lTypeTotalLoss_lt :
    lTypeTotalLoss witnessCoeffs
        (fun i ↦ shiftedApeLoss (witnessActuals i) (witnessActuals i)) <
      lTypeTotalLoss witnessCoeffs
        (fun i ↦ shiftedApeLoss (witnessPreds i) (witnessActuals i)) :=
  lTypeTotalLoss_strict_fisherConsistent shiftedApeLoss_isMonotoneIndividualLossOn
    witnessCoeffs_isLPlus witnessActuals_mem_Ioi ⟨0, witnessPreds_ne_witnessActuals 0⟩

/-- Joint non-vacuity witness on `Fin 3` over `Set.Ioi (0 : ℝ)`: `shiftedApeLoss` satisfies
Assumptions 1–4 (`HasUnrestrictedDomain`, `IsBoundedImpartialLossOn`,
`IsMonotoneIndividualLossOn`, `IsImpartialLoss`), `![1, 2, 3]` satisfies `IsLPlusCoeffs`,
`A = ![10, 20, 30]` consists of distinct positive actuals, and `P = ![12, 18, 35]` incurs
strictly higher `arithmeticTotalLoss`, `multiplicativeTotalLoss`, and `lTypeTotalLoss`. -/
theorem witness_joint_nonvacuity :
    HasUnrestrictedDomain (Set.Ioi (0 : ℝ)) (fun _ : Fin 3 ↦ shiftedApeLoss) ∧
      IsBoundedImpartialLossOn (Set.Ioi (0 : ℝ)) shiftedApeLoss ∧
      IsMonotoneIndividualLossOn (Set.Ioi (0 : ℝ)) shiftedApeLoss ∧
      IsImpartialLoss (fun _ : Fin 3 ↦ shiftedApeLoss) shiftedApeLoss ∧
      IsLPlusCoeffs (![1, 2, 3] : Fin 3 → ℝ) ∧
      (∀ i : Fin 3, (![10, 20, 30] : Fin 3 → ℝ) i ∈ Set.Ioi (0 : ℝ)) ∧
      Function.Injective (![10, 20, 30] : Fin 3 → ℝ) ∧
      arithmeticTotalLoss
          (fun i : Fin 3 ↦ shiftedApeLoss ((![10, 20, 30] : Fin 3 → ℝ) i)
            ((![10, 20, 30] : Fin 3 → ℝ) i)) <
        arithmeticTotalLoss
          (fun i : Fin 3 ↦ shiftedApeLoss ((![12, 18, 35] : Fin 3 → ℝ) i)
            ((![10, 20, 30] : Fin 3 → ℝ) i)) ∧
      multiplicativeTotalLoss
          (fun i : Fin 3 ↦ shiftedApeLoss ((![10, 20, 30] : Fin 3 → ℝ) i)
            ((![10, 20, 30] : Fin 3 → ℝ) i)) <
        multiplicativeTotalLoss
          (fun i : Fin 3 ↦ shiftedApeLoss ((![12, 18, 35] : Fin 3 → ℝ) i)
            ((![10, 20, 30] : Fin 3 → ℝ) i)) ∧
      lTypeTotalLoss (![1, 2, 3] : Fin 3 → ℝ)
          (fun i : Fin 3 ↦ shiftedApeLoss ((![10, 20, 30] : Fin 3 → ℝ) i)
            ((![10, 20, 30] : Fin 3 → ℝ) i)) <
        lTypeTotalLoss (![1, 2, 3] : Fin 3 → ℝ)
          (fun i : Fin 3 ↦ shiftedApeLoss ((![12, 18, 35] : Fin 3 → ℝ) i)
            ((![10, 20, 30] : Fin 3 → ℝ) i)) := by
  refine ⟨shiftedApeLoss_hasUnrestrictedDomain, shiftedApeLoss_isBoundedImpartialLossOn,
    shiftedApeLoss_isMonotoneIndividualLossOn, shiftedApeLoss_isImpartialLoss,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [← witnessCoeffs_def] using witnessCoeffs_isLPlus
  · simpa only [← witnessActuals_def] using witnessActuals_mem_Ioi
  · simpa only [← witnessActuals_def] using witnessActuals_injective
  · simpa only [← witnessActuals_def, ← witnessPreds_def] using witness_arithmeticTotalLoss_lt
  · simpa only [← witnessActuals_def, ← witnessPreds_def] using witness_multiplicativeTotalLoss_lt
  · simpa only [← witnessCoeffs_def, ← witnessActuals_def, ← witnessPreds_def] using
      witness_lTypeTotalLoss_lt

end Papers.arxiv_2507_15136
