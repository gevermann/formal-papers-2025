module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chijul B. Tripathy, "The Strong Birthday
   Problem Revisited", arXiv:2510.26056, https://arxiv.org/abs/2510.26056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RestrictedStirling
public import Papers.arxiv_2510_26056.Basic

/-!
# Associated Stirling Recurrence for the Strong Birthday Problem

Formalization of Sections 2.4 and 2.5
(`\label{subsec:complexitySummary}`, Table `\label{tab:complexity}`) of Chijul B. Tripathy,
*The Strong Birthday Problem Revisited* (`StrongBirthday.tex`).

We define the integer-indexed recurrence `assocStirlingInt`,
prove its agreement with `Nat.stirlingSecondAssoc` on nonnegative indices, and verify its
specializations at $r = 1$ and $r = 2$. We formalize labeled $r$-partitions
`labeledAssocCount`, derive the associated-Stirling
counting and probability formulas for both the strong birthday problem and its
$r$-generalization, implement the $m$-independent two-row rolling-array
bottom-up dynamic program `stirlingAssoc2RollingDP` and `sbpProbStirlingDP`, prove its
correctness and Table `\label{tab:complexity}` complexity bounds, and establish concrete examples
and counterexamples for the section's statement discrepancies.

## Main declarations

- `Papers.arxiv_2510_26056.binomInt`, `Papers.arxiv_2510_26056.assocStirlingInt`,
  `Papers.arxiv_2510_26056.assocStirlingInt_def`,
  `Papers.arxiv_2510_26056.assocStirlingInt_of_nonpos_left`,
  `Papers.arxiv_2510_26056.assocStirlingInt_of_neg_mid`,
  `Papers.arxiv_2510_26056.assocStirlingInt_of_neg_right`,
  `Papers.arxiv_2510_26056.assocStirlingInt_zero_zero`,
  `Papers.arxiv_2510_26056.assocStirlingInt_eq`,
  `Papers.arxiv_2510_26056.assocStirlingInt_eq_stirlingSecondAssoc`,
  `Papers.arxiv_2510_26056.assocStirlingInt_one_eq_stirlingSecond`,
  `Papers.arxiv_2510_26056.assocStirlingInt_one_rec`,
  `Papers.arxiv_2510_26056.assocStirlingInt_two_eq_stirlingSecondAssoc2`,
  `Papers.arxiv_2510_26056.assocStirlingInt_two_rec`: integer-indexed $r$-associated Stirling
  recurrence and its $r = 1$ and $r = 2$ specializations.
- `Papers.arxiv_2510_26056.labeledAssocCount`, `Papers.arxiv_2510_26056.labeledAssocCount_def`,
  `Papers.arxiv_2510_26056.labeledAssocCount_zero_zero`,
  `Papers.arxiv_2510_26056.labeledAssocCount_zero_succ`,
  `Papers.arxiv_2510_26056.labeledAssocCount_succ_zero`,
  `Papers.arxiv_2510_26056.labeledAssocCount_eq_zero_of_lt_mul`,
  `Papers.arxiv_2510_26056.labeledAssocCount_rec`,
  `Papers.arxiv_2510_26056.card_surjective_rStrong_eq_labeledAssocCount`,
  `Papers.arxiv_2510_26056.labeledAssocCount_two_rec`: labeled $r$-partitions and surjective
  birthday assignments.
- `Papers.arxiv_2510_26056.instDecidablePredMemRStrongBirthdayEvent`,
  `Papers.arxiv_2510_26056.instDecidablePredStrongBirthdayEvent`,
  `Papers.arxiv_2510_26056.card_rStrongBirthday_eq_sum_stirlingSecondAssoc`,
  `Papers.arxiv_2510_26056.card_strongBirthday_eq_sum_stirlingSecondAssoc2`,
  `Papers.arxiv_2510_26056.sbpProb_eq_sum_stirlingSecondAssoc2`,
  `Papers.arxiv_2510_26056.rSbpProb_eq_sum_stirlingSecondAssoc`: strong birthday and $r$-strong
  birthday counts and probabilities via associated Stirling numbers.
- `Papers.arxiv_2510_26056.stirlingAssoc2RollingDP`,
  `Papers.arxiv_2510_26056.stirlingAssoc2RollingDP_def`,
  `Papers.arxiv_2510_26056.stirlingAssoc2RollingDP_apply`,
  `Papers.arxiv_2510_26056.stirlingAssoc2RollingDP_eq`,
  `Papers.arxiv_2510_26056.sbpProbStirlingDP`, `Papers.arxiv_2510_26056.sbpProbStirlingDP_def`,
  `Papers.arxiv_2510_26056.sbpProb_eq_sbpProbStirlingDP`,
  `Papers.arxiv_2510_26056.stirlingDP_memo_states_le`,
  `Papers.arxiv_2510_26056.stirlingDP_rolling_space_le`,
  `Papers.arxiv_2510_26056.stirlingDP_transitions_le`,
  `Papers.arxiv_2510_26056.stirlingDP_space_le_countingDP_space`,
  `Papers.arxiv_2510_26056.stirlingDP_transitions_le_countingDP_transitions`: two-row
  rolling-array bottom-up dynamic program and Table 1 complexity bounds.
- `Papers.arxiv_2510_26056.stirlingSecond_four_two_eq`,
  `Papers.arxiv_2510_26056.stirlingSecondAssoc_three_seven_two_eq`,
  `Papers.arxiv_2510_26056.stirlingSecondAssoc_two_seven_two_eq`,
  `Papers.arxiv_2510_26056.stirlingSecondAssoc_two_seven_two_ne_105`,
  `Papers.arxiv_2510_26056.finpartition_fin7_two_ge_two_card_eq`,
  `Papers.arxiv_2510_26056.stirlingSecondAssoc_two_seven_three_eq`,
  `Papers.arxiv_2510_26056.stirlingSecondAssoc_self_eq_zero_of_two_le`,
  `Papers.arxiv_2510_26056.stirlingSecondAssoc_two_one_one_ne_one`,
  `Papers.arxiv_2510_26056.stirlingSecondAssoc_zero_zero_eq_one`,
  `Papers.arxiv_2510_26056.stirlingSecondAssoc_self_eq_one_iff`,
  `Papers.arxiv_2510_26056.stirlingSecondAssoc_eq_zero_iff`,
  `Papers.arxiv_2510_26056.stirlingAssoc2RollingDP_seven_two_eq`,
  `Papers.arxiv_2510_26056.sbpProbStirlingDP_three_four_eq`: small values, rolling-DP
  verification, and statement-discrepancy witnesses.

## Source correspondence

- `StrongBirthday.tex`:
  - `\label{eqn:strilingSecondKind}` (lines 317--328):
    `Papers.arxiv_2510_26056.stirlingSecond_four_two_eq`,
    `Papers.arxiv_2510_26056.assocStirlingInt_one_eq_stirlingSecond`,
    `Papers.arxiv_2510_26056.assocStirlingInt_one_rec`.
  - `\label{subsubsec:assocstr}` & `\label{eqn:assocStirlingSecondKind}` (lines 330--355):
    `Papers.arxiv_2510_26056.assocStirlingInt`, `Papers.arxiv_2510_26056.assocStirlingInt_eq`,
    `Papers.arxiv_2510_26056.assocStirlingInt_eq_stirlingSecondAssoc` (extending
    `assocStirlingInt` by `0` on negative indices `n < 0 ∨ k < 0` ensures well-founded recursion
    while preserving the recurrence on `ℕ × ℕ`).
  - `\label{eqn:assocStirlingSecondKindForRvalue2}` (lines 357--360):
    `Papers.arxiv_2510_26056.assocStirlingInt_two_eq_stirlingSecondAssoc2`,
    `Papers.arxiv_2510_26056.assocStirlingInt_two_rec`.
  - `\label{eqn:sbpAssocCountWaysRvalue2}` (lines 364--380):
    `Papers.arxiv_2510_26056.labeledAssocCount`,
    `Papers.arxiv_2510_26056.labeledAssocCount_rec`,
    `Papers.arxiv_2510_26056.card_surjective_rStrong_eq_labeledAssocCount`,
    `Papers.arxiv_2510_26056.labeledAssocCount_two_rec`.
  - `\label{eqn:sbpFinalAssocCountWaysRvalue2}` (lines 382--393):
    `Papers.arxiv_2510_26056.card_strongBirthday_eq_sum_stirlingSecondAssoc2`.
  - `\label{eqn:sbpProbabilityAssocSterlingRvalue2}` (lines 395--398):
    `Papers.arxiv_2510_26056.sbpProb_eq_sum_stirlingSecondAssoc2`.
  - `\label{eqn:sbpProbabilityGeneralizedFormula}` (lines 400--403):
    `Papers.arxiv_2510_26056.card_rStrongBirthday_eq_sum_stirlingSecondAssoc`,
    `Papers.arxiv_2510_26056.rSbpProb_eq_sum_stirlingSecondAssoc`.
  - `\label{subsec:complexitySummary}` & Table `\label{tab:complexity}` (lines 406--438):
    `Papers.arxiv_2510_26056.stirlingAssoc2RollingDP`,
    `Papers.arxiv_2510_26056.stirlingAssoc2RollingDP_eq`,
    `Papers.arxiv_2510_26056.sbpProbStirlingDP`,
    `Papers.arxiv_2510_26056.sbpProb_eq_sbpProbStirlingDP`,
    `Papers.arxiv_2510_26056.stirlingDP_memo_states_le`,
    `Papers.arxiv_2510_26056.stirlingDP_rolling_space_le`,
    `Papers.arxiv_2510_26056.stirlingDP_transitions_le`,
    `Papers.arxiv_2510_26056.stirlingDP_space_le_countingDP_space`,
    `Papers.arxiv_2510_26056.stirlingDP_transitions_le_countingDP_transitions`.

## Formalization Notes

- `StrongBirthday.tex` (Section 2.4.1, line 330):
  the text states `{7 \brace 2}_{\geq 2} = 105`. In fact,
  `Nat.stirlingSecondAssoc 2 7 2 = 56` (`stirlingSecondAssoc_two_seven_two_eq`, verified directly
  on `Finpartition (Finset.univ : Finset (Fin 7))` by `finpartition_fin7_two_ge_two_card_eq`), so
  `stirlingSecondAssoc_two_seven_two_ne_105` holds, while `Nat.stirlingSecondAssoc 2 7 3 = 105`
  (`stirlingSecondAssoc_two_seven_three_eq`).
- `StrongBirthday.tex` (Section 2.4.1, line 345):
  the base-case summary states `{n \brace n}_{\geq r} = 1` (in the context `r ≥ 2`) and states
  both `{0 \brace 0}_{\geq r} = 1` and `{n \brace k}_{\geq r} = 0` when `n ≤ 0` or `k ≤ 0`. For
  every `r ≥ 2` and `n ≥ 1`, `n < n * r` gives `Nat.stirlingSecondAssoc r n n = 0`
  (`stirlingSecondAssoc_self_eq_zero_of_two_le`, witnessed at `r = 2, n = 1` by
  `stirlingSecondAssoc_two_one_one_ne_one`), with sharp criterion `n = 0 ∨ r = 1`
  (`stirlingSecondAssoc_self_eq_one_iff`). Moreover `Nat.stirlingSecondAssoc r 0 0 = 1`
  (`stirlingSecondAssoc_zero_zero_eq_one`), and the exact vanishing condition for `1 ≤ r` is
  `(n = 0 ∧ 0 < k) ∨ (0 < n ∧ k = 0) ∨ n < k * r` (`stirlingSecondAssoc_eq_zero_iff`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2510_26056

/-! ### Integer-Indexed Associated Stirling Recurrence -/

section IntegerRecurrence

/-- Integer-indexed binomial coefficient returning `(n.toNat.choose k.toNat : ℤ)` when
`0 ≤ n` and `0 ≤ k`, and `0` otherwise. -/
def binomInt (n k : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ k then (n.toNat.choose k.toNat : ℤ) else 0

/-- Definitional unfolding of `binomInt`. -/
theorem binomInt_def (n k : ℤ) :
    binomInt n k = if 0 ≤ n ∧ 0 ≤ k then (n.toNat.choose k.toNat : ℤ) else 0 :=
  rfl

@[simp, grind =]
theorem binomInt_natCast (n k : ℕ) : binomInt (n : ℤ) (k : ℤ) = (n.choose k : ℤ) := by
  simp [binomInt_def]

@[simp, grind =]
theorem binomInt_zero_right_of_nonneg {n : ℤ} (hn : 0 ≤ n) : binomInt n 0 = 1 := by
  simp [binomInt_def, hn]

@[simp, grind =]
theorem binomInt_one_right_of_nonneg {n : ℤ} (hn : 0 ≤ n) : binomInt n 1 = n := by
  rw [binomInt_def, ite_eq_left ⟨hn, by decide⟩, Int.toNat_one, Nat.choose_one_right,
    Int.toNat_of_nonneg hn]

/-- Integer-indexed $r$-associated Stirling recurrence of the second kind matching
`\label{eqn:assocStirlingSecondKind}` for `1 ≤ r` (and returning `0` if `r ≤ 0` or `n < 0` or
`k < 0`). -/
def assocStirlingInt (r n k : ℤ) : ℤ :=
  if _ : r ≤ 0 then 0
  else if _ : n ≤ 0 then if n = 0 ∧ k = 0 then 1 else 0
  else if _ : k ≤ 0 then 0
  else if _ : n < k * r then 0
  else
    k * assocStirlingInt r (n - 1) k +
      binomInt (n - 1) (r - 1) * assocStirlingInt r (n - r) (k - 1)
termination_by n.toNat
decreasing_by
  · have : 0 < n := by omega
    omega
  · have : 0 < n := by omega
    have : 0 < r := by omega
    omega

/-- Definitional unfolding of `assocStirlingInt`. -/
theorem assocStirlingInt_def (r n k : ℤ) :
    assocStirlingInt r n k =
      if r ≤ 0 then 0
      else if n ≤ 0 then if n = 0 ∧ k = 0 then 1 else 0
      else if k ≤ 0 then 0
      else if n < k * r then 0
      else
        k * assocStirlingInt r (n - 1) k +
          binomInt (n - 1) (r - 1) * assocStirlingInt r (n - r) (k - 1) := by
  rw [assocStirlingInt]
  split_ifs <;> rfl

@[simp, grind =]
theorem assocStirlingInt_of_nonpos_left {r : ℤ} (hr : r ≤ 0) (n k : ℤ) :
    assocStirlingInt r n k = 0 := by
  rw [assocStirlingInt_def, ite_eq_left hr]

@[simp, grind =]
theorem assocStirlingInt_of_neg_mid (r : ℤ) {n : ℤ} (hn : n < 0) (k : ℤ) :
    assocStirlingInt r n k = 0 := by
  rw [assocStirlingInt_def]
  split_ifs <;> first | rfl | omega

@[simp, grind =]
theorem assocStirlingInt_of_neg_right (r n : ℤ) {k : ℤ} (hk : k < 0) :
    assocStirlingInt r n k = 0 := by
  rw [assocStirlingInt_def]
  split_ifs <;> first | rfl | omega

@[simp, grind =]
theorem assocStirlingInt_zero_zero {r : ℤ} (hr : 1 ≤ r) :
    assocStirlingInt r 0 0 = 1 := by
  rw [assocStirlingInt_def, ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_left ⟨rfl, rfl⟩]

/-- Exact piecewise recurrence characterization of `assocStirlingInt` for `1 ≤ r`, matching
`\label{eqn:assocStirlingSecondKind}`. -/
theorem assocStirlingInt_eq {r : ℤ} (hr : 1 ≤ r) (n k : ℤ) :
    assocStirlingInt r n k =
      if (n ≤ 0 ∧ k > 0) ∨ (n > 0 ∧ k ≤ 0) ∨ n < k * r then 0
      else if n = 0 ∧ k = 0 then 1
      else
        k * assocStirlingInt r (n - 1) k +
          binomInt (n - 1) (r - 1) * assocStirlingInt r (n - r) (k - 1) := by
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · rw [assocStirlingInt_of_neg_mid r hn_neg k]
    have h1 : assocStirlingInt r (n - 1) k = 0 := assocStirlingInt_of_neg_mid r (by omega) k
    have h2 : assocStirlingInt r (n - r) (k - 1) = 0 :=
      assocStirlingInt_of_neg_mid r (by omega) (k - 1)
    split_ifs
    · rfl
    · omega
    · rw [h1, h2]; ring
  · rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · rw [assocStirlingInt_of_neg_right r 0 hk_neg]
      have h1 : assocStirlingInt r (0 - 1) k = 0 := assocStirlingInt_of_neg_mid r (by omega) k
      have h2 : assocStirlingInt r (0 - r) (k - 1) = 0 :=
        assocStirlingInt_of_neg_mid r (by omega) (k - 1)
      have hkr : ¬(0 < k * r) := by nlinarith
      rw [ite_eq_right (by omega), ite_eq_right (by omega), h1, h2]
      ring
    · simp [assocStirlingInt_zero_zero hr]
    · rw [assocStirlingInt_def, ite_eq_right (by omega), ite_eq_left le_rfl,
        ite_eq_right (by omega), ite_eq_left (Or.inl ⟨le_rfl, hk_pos⟩)]
  · by_cases hk0 : k ≤ 0
    · rw [assocStirlingInt_def, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left hk0, ite_eq_left (Or.inr (Or.inl ⟨hn_pos, hk0⟩))]
    · by_cases hlt : n < k * r
      · rw [assocStirlingInt_def, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right hk0, ite_eq_left hlt, ite_eq_left (Or.inr (Or.inr hlt))]
      · rw [assocStirlingInt_def, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right hk0, ite_eq_right hlt, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Agreement of `assocStirlingInt` with `Nat.stirlingSecondAssoc` on all `1 ≤ r`, `0 ≤ n`,
and `0 ≤ k`. -/
theorem assocStirlingInt_eq_stirlingSecondAssoc {r n k : ℤ}
    (hr : 1 ≤ r) (hn : 0 ≤ n) (hk : 0 ≤ k) :
    assocStirlingInt r n k = (Nat.stirlingSecondAssoc r.toNat n.toNat k.toNat : ℤ) := by
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
  simp only [Int.toNat_natCast]
  have hr' : 1 ≤ r' := by omega
  clear hn hk
  induction n' using Nat.strong_induction_on generalizing k' with
  | _ n' ih =>
    rcases n' with _ | n'
    · rcases k' with _ | k'
      · simp [assocStirlingInt_zero_zero hr]
      · rw [assocStirlingInt_eq hr, ite_eq_left (Or.inl ⟨le_rfl, by omega⟩),
          Nat.stirlingSecondAssoc_zero_succ, Nat.cast_zero]
    · rcases k' with _ | k'
      · rw [assocStirlingInt_eq hr, ite_eq_left (Or.inr (Or.inl ⟨by omega, le_rfl⟩)),
          Nat.stirlingSecondAssoc_succ_zero, Nat.cast_zero]
      · by_cases hlt : n' + 1 < (k' + 1) * r'
        · have hltZ : ((n' + 1 : ℕ) : ℤ) < ((k' + 1 : ℕ) : ℤ) * (r' : ℤ) := by
            exact_mod_cast hlt
          rw [assocStirlingInt_eq hr, ite_eq_left (Or.inr (Or.inr hltZ)),
            Nat.stirlingSecondAssoc_eq_zero_of_lt_mul hr' hlt, Nat.cast_zero]
        · have hle : (k' + 1) * r' ≤ n' + 1 := Nat.not_lt.mp hlt
          have hleZ : ((k' + 1 : ℕ) : ℤ) * (r' : ℤ) ≤ ((n' + 1 : ℕ) : ℤ) := by
            exact_mod_cast hle
          have hnot : ¬((((n' + 1 : ℕ) : ℤ) ≤ 0 ∧ ((k' + 1 : ℕ) : ℤ) > 0) ∨
              (((n' + 1 : ℕ) : ℤ) > 0 ∧ ((k' + 1 : ℕ) : ℤ) ≤ 0) ∨
              ((n' + 1 : ℕ) : ℤ) < ((k' + 1 : ℕ) : ℤ) * (r' : ℤ)) := by omega
          rw [assocStirlingInt_eq hr, ite_eq_right hnot, ite_eq_right (by omega)]
          have hsub1 : ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) := by omega
          have hsubr1 : (r' : ℤ) - 1 = ((r' - 1 : ℕ) : ℤ) := by omega
          have hsubr : ((n' + 1 : ℕ) : ℤ) - (r' : ℤ) = ((n' + 1 - r' : ℕ) : ℤ) := by
            have hle_r : r' ≤ n' + 1 := (Nat.le_mul_of_pos_left r' (Nat.succ_pos k')).trans hle
            omega
          have hsubk : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by omega
          rw [hsub1, hsubr1, hsubr, hsubk, binomInt_natCast,
            ih n' (Nat.lt_succ_self n') (k' + 1), ih (n' + 1 - r') (by omega) k',
            Nat.stirlingSecondAssoc_succ_succ_of_le hr' hle]
          push_cast
          rfl

/-- At `r = 1`, `assocStirlingInt 1` agrees with `Nat.stirlingSecond` on nonnegative inputs. -/
theorem assocStirlingInt_one_eq_stirlingSecond {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    assocStirlingInt 1 n k = (Nat.stirlingSecond n.toNat k.toNat : ℤ) := by
  rw [assocStirlingInt_eq_stirlingSecondAssoc le_rfl hn hk, Int.toNat_one,
    Nat.stirlingSecondAssoc_one_left]

/-- At `r = 1`, `assocStirlingInt 1` satisfies the ordinary Stirling recurrence of the second
kind. -/
theorem assocStirlingInt_one_rec (n k : ℤ) :
    assocStirlingInt 1 n k =
      if (n = 0 ∧ k > 0) ∨ (n > 0 ∧ k = 0) then 0
      else if (n = 0 ∧ k = 0) ∨ (n > 0 ∧ k = 1) then 1
      else assocStirlingInt 1 (n - 1) (k - 1) + k * assocStirlingInt 1 (n - 1) k := by
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have h1 : assocStirlingInt 1 (n - 1) (k - 1) = 0 :=
      assocStirlingInt_of_neg_mid 1 (by omega) (k - 1)
    have h2 : assocStirlingInt 1 (n - 1) k = 0 := assocStirlingInt_of_neg_mid 1 (by omega) k
    rw [assocStirlingInt_of_neg_mid 1 hn_neg k, ite_eq_right (by omega),
      ite_eq_right (by omega), h1, h2]
    ring
  · rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have h1 : assocStirlingInt 1 (0 - 1) (k - 1) = 0 :=
        assocStirlingInt_of_neg_mid 1 (by omega) (k - 1)
      have h2 : assocStirlingInt 1 (0 - 1) k = 0 := assocStirlingInt_of_neg_mid 1 (by omega) k
      rw [assocStirlingInt_of_neg_right 1 0 hk_neg, ite_eq_right (by omega),
        ite_eq_right (by omega), h1, h2]
      ring
    · simp
    · rw [ite_eq_left (Or.inl ⟨rfl, hk_pos⟩),
        assocStirlingInt_one_eq_stirlingSecond le_rfl hk_pos.le, Int.toNat_zero]
      obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k.toNat = k' + 1 := ⟨k.toNat - 1, by omega⟩
      rw [hk', Nat.stirlingSecond_zero_succ, Nat.cast_zero]
  · rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have h1 : assocStirlingInt 1 (n - 1) (k - 1) = 0 :=
        assocStirlingInt_of_neg_right 1 (n - 1) (by omega)
      have h2 : assocStirlingInt 1 (n - 1) k = 0 := assocStirlingInt_of_neg_right 1 (n - 1) hk_neg
      rw [assocStirlingInt_of_neg_right 1 n hk_neg, ite_eq_right (by omega),
        ite_eq_right (by omega), h1, h2]
      ring
    · rw [ite_eq_left (Or.inr ⟨hn_pos, rfl⟩),
        assocStirlingInt_one_eq_stirlingSecond hn_pos.le le_rfl, Int.toNat_zero]
      obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n.toNat = n' + 1 := ⟨n.toNat - 1, by omega⟩
      rw [hn', Nat.stirlingSecond_succ_zero, Nat.cast_zero]
    · by_cases hk1 : k = 1
      · subst hk1
        rw [ite_eq_right (by omega), ite_eq_left (Or.inr ⟨hn_pos, rfl⟩),
          assocStirlingInt_one_eq_stirlingSecond hn_pos.le (by decide), Int.toNat_one]
        obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n.toNat = n' + 1 := ⟨n.toNat - 1, by omega⟩
        rw [hn', Nat.stirlingSecond_one_right, Nat.cast_one]
      · have hk2 : 2 ≤ k := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          assocStirlingInt_one_eq_stirlingSecond hn_pos.le hk_pos.le,
          assocStirlingInt_one_eq_stirlingSecond (by omega) (by omega),
          assocStirlingInt_one_eq_stirlingSecond (by omega) hk_pos.le]
        obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n = (n' : ℤ) + 1 := ⟨n.toNat - 1, by omega⟩
        obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = (k' : ℤ) + 1 := ⟨k.toNat - 1, by omega⟩
        subst hn'; subst hk'
        have htoNat_n : ((n' : ℤ) + 1).toNat = n' + 1 := by omega
        have htoNat_k : ((k' : ℤ) + 1).toNat = k' + 1 := by omega
        have htoNat_n1 : (((n' : ℤ) + 1) - 1).toNat = n' := by omega
        have htoNat_k1 : (((k' : ℤ) + 1) - 1).toNat = k' := by omega
        rw [htoNat_n, htoNat_k, htoNat_n1, htoNat_k1, Nat.stirlingSecond_succ_succ]
        push_cast
        ring

/-- At `r = 2`, `assocStirlingInt 2` agrees with `Nat.stirlingSecondAssoc2` on nonnegative
inputs. -/
theorem assocStirlingInt_two_eq_stirlingSecondAssoc2 {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    assocStirlingInt 2 n k = (Nat.stirlingSecondAssoc2 n.toNat k.toNat : ℤ) := by
  rw [assocStirlingInt_eq_stirlingSecondAssoc (by decide) hn hk,
    show (2 : ℤ).toNat = 2 by rfl, Nat.stirlingSecondAssoc_two_left]

/-- At `r = 2`, `assocStirlingInt 2` satisfies the two-term recurrence
`k * {n - 1 \brace k}_{\ge 2} + (n - 1) * {n - 2 \brace k - 1}_{\ge 2}` for all `(n, k) ≠ (0,
0)`. -/
theorem assocStirlingInt_two_rec {n k : ℤ} (hne : ¬(n = 0 ∧ k = 0)) :
    assocStirlingInt 2 n k =
      k * assocStirlingInt 2 (n - 1) k + (n - 1) * assocStirlingInt 2 (n - 2) (k - 1) := by
  by_cases hnonpos_n : n ≤ 0
  · have h1 : assocStirlingInt 2 (n - 1) k = 0 := assocStirlingInt_of_neg_mid 2 (by omega) k
    have h2 : assocStirlingInt 2 (n - 2) (k - 1) = 0 :=
      assocStirlingInt_of_neg_mid 2 (by omega) (k - 1)
    rw [h1, h2, mul_zero, mul_zero, add_zero]
    by_cases hn0 : n < 0
    · exact assocStirlingInt_of_neg_mid 2 hn0 k
    · have hn_eq : n = 0 := by omega
      subst hn_eq
      by_cases hk0 : k < 0
      · exact assocStirlingInt_of_neg_right 2 0 hk0
      · have hk_pos : 0 < k := by omega
        rw [assocStirlingInt_two_eq_stirlingSecondAssoc2 le_rfl hk_pos.le, Int.toNat_zero]
        obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k.toNat = k' + 1 := ⟨k.toNat - 1, by omega⟩
        rw [hk', Nat.stirlingSecondAssoc2_zero_succ, Nat.cast_zero]
  · have hnpos : 0 < n := by omega
    by_cases hk_le : k ≤ 0
    · have h2 : assocStirlingInt 2 (n - 2) (k - 1) = 0 :=
        assocStirlingInt_of_neg_right 2 (n - 2) (by omega)
      rw [h2, mul_zero, add_zero]
      by_cases hk_neg : k < 0
      · rw [assocStirlingInt_of_neg_right 2 n hk_neg,
          assocStirlingInt_of_neg_right 2 (n - 1) hk_neg, mul_zero]
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [assocStirlingInt_two_eq_stirlingSecondAssoc2 hnpos.le le_rfl, Int.toNat_zero,
          zero_mul]
        obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n.toNat = n' + 1 := ⟨n.toNat - 1, by omega⟩
        rw [hn', Nat.stirlingSecondAssoc2_succ_zero, Nat.cast_zero]
    · have hkpos : 0 < k := by omega
      rcases eq_or_lt_of_le (by omega : 1 ≤ n) with rfl | hn2
      · rw [show (1 : ℤ) - 1 = 0 by rfl,
          assocStirlingInt_two_eq_stirlingSecondAssoc2 (by decide) hkpos.le,
          assocStirlingInt_two_eq_stirlingSecondAssoc2 le_rfl hkpos.le,
          Int.toNat_one, Int.toNat_zero]
        obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k.toNat = k' + 1 := ⟨k.toNat - 1, by omega⟩
        rw [hk', Nat.stirlingSecondAssoc2_one_succ, Nat.stirlingSecondAssoc2_zero_succ]
        simp
      · rw [assocStirlingInt_two_eq_stirlingSecondAssoc2 hnpos.le hkpos.le,
          assocStirlingInt_two_eq_stirlingSecondAssoc2 (by omega) hkpos.le,
          assocStirlingInt_two_eq_stirlingSecondAssoc2 (by omega) (by omega)]
        obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n = (n' : ℤ) + 2 := ⟨n.toNat - 2, by omega⟩
        obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = (k' : ℤ) + 1 := ⟨k.toNat - 1, by omega⟩
        subst hn'; subst hk'
        have hn_eq : ((n' : ℤ) + 2).toNat = n' + 2 := by omega
        have hk_eq : ((k' : ℤ) + 1).toNat = k' + 1 := by omega
        have hn1_eq : (((n' : ℤ) + 2) - 1).toNat = n' + 1 := by omega
        have hn2_eq : (((n' : ℤ) + 2) - 2).toNat = n' := by omega
        have hk1_eq : (((k' : ℤ) + 1) - 1).toNat = k' := by omega
        rw [hn_eq, hk_eq, hn1_eq, hn2_eq, hk1_eq, Nat.stirlingSecondAssoc2_add_two_succ]
        push_cast
        ring

end IntegerRecurrence

/-! ### Labeled $r$-Partitions and Surjective Assignments -/

section LabeledPartitions

/-- The number `T_r(n, k) = k! * S_r(n, k)` of surjective assignments of `n` labeled individuals
to `k` labeled days such that every day receives at least `r` individuals. -/
def labeledAssocCount (r n k : ℕ) : ℕ :=
  k.factorial * Nat.stirlingSecondAssoc r n k

/-- Definitional unfolding of `labeledAssocCount`. -/
theorem labeledAssocCount_def (r n k : ℕ) :
    labeledAssocCount r n k = k.factorial * Nat.stirlingSecondAssoc r n k :=
  rfl

@[simp, grind =]
theorem labeledAssocCount_zero_zero (r : ℕ) : labeledAssocCount r 0 0 = 1 := by
  simp [labeledAssocCount_def]

@[simp, grind =]
theorem labeledAssocCount_zero_succ (r k : ℕ) : labeledAssocCount r 0 (k + 1) = 0 := by
  simp [labeledAssocCount_def]

@[simp, grind =]
theorem labeledAssocCount_succ_zero (r n : ℕ) : labeledAssocCount r (n + 1) 0 = 0 := by
  simp [labeledAssocCount_def]

/-- `labeledAssocCount r n k` vanishes whenever `1 ≤ r` and `n < k * r`. -/
theorem labeledAssocCount_eq_zero_of_lt_mul {r n k : ℕ} (hr : 1 ≤ r) (h : n < k * r) :
    labeledAssocCount r n k = 0 := by
  rw [labeledAssocCount_def, Nat.stirlingSecondAssoc_eq_zero_of_lt_mul hr h, mul_zero]

/-- General-$r$ recurrence for `labeledAssocCount` when `1 ≤ r` and `(k + 1) * r ≤ n + 1`. -/
theorem labeledAssocCount_rec {r n k : ℕ} (hr : 1 ≤ r) (h : (k + 1) * r ≤ n + 1) :
    labeledAssocCount r (n + 1) (k + 1) =
      (k + 1).factorial *
        ((k + 1) * Nat.stirlingSecondAssoc r n (k + 1) +
          n.choose (r - 1) * Nat.stirlingSecondAssoc r (n + 1 - r) k) := by
  rw [labeledAssocCount_def, Nat.stirlingSecondAssoc_succ_succ_of_le hr h]

/-- For `1 ≤ r`, the number of surjective assignments `f : Fin n → Fin k` whose every day has at
least `r` birthdays equals `labeledAssocCount r n k`. -/
theorem card_surjective_rStrong_eq_labeledAssocCount {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    #{f : Fin n → Fin k | Function.Surjective f ∧ ∀ d : Fin k, r ≤ birthdayCount f d} =
      labeledAssocCount r n k := by
  have hcard := Finset.card_filter_surjective_card_fiber_ge (α := Fin n) (β := Fin k) hr
  simp only [Fintype.card_fin] at hcard
  rw [← labeledAssocCount_def] at hcard
  rw [← hcard]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Specialization of `labeledAssocCount` at `r = 2`:
`T_2(n + 2, k + 1) = (k + 1)! * ((k + 1) * S_2(n + 1, k + 1) + (n + 1) * S_2(n, k))`. -/
theorem labeledAssocCount_two_rec (n k : ℕ) :
    labeledAssocCount 2 (n + 2) (k + 1) =
      (k + 1).factorial *
        ((k + 1) * Nat.stirlingSecondAssoc2 (n + 1) (k + 1) +
          (n + 1) * Nat.stirlingSecondAssoc2 n k) := by
  rw [labeledAssocCount_def, Nat.stirlingSecondAssoc_two_left,
    Nat.stirlingSecondAssoc2_add_two_succ]

end LabeledPartitions

/-! ### Strong Birthday Problem and $r$-Generalization via Associated Stirling Numbers -/

section BirthdayStirlingFormulas

/-- Decidability of membership in `rStrongBirthdayEvent r ι κ` for finite `ι`, `κ`. -/
instance instDecidablePredMemRStrongBirthdayEvent {r : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] :
    DecidablePred (· ∈ rStrongBirthdayEvent r ι κ) :=
  fun f ↦ decidable_of_iff (∀ d : κ, birthdayCount f d = 0 ∨ r ≤ birthdayCount f d)
    mem_rStrongBirthdayEvent_iff.symm

/-- Decidability of membership in `strongBirthdayEvent ι κ` for finite `ι`, `κ`. -/
instance instDecidablePredStrongBirthdayEvent {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] :
    DecidablePred (· ∈ strongBirthdayEvent ι κ) :=
  fun f ↦ decidable_of_iff (∀ d : κ, birthdayCount f d ≠ 1) mem_strongBirthdayEvent_iff.symm

/-- Exact count of `rStrongBirthdayEvent r (Fin n) (Fin m)` via $r$-associated Stirling numbers
for `1 ≤ r` and `1 ≤ n`. -/
theorem card_rStrongBirthday_eq_sum_stirlingSecondAssoc {r : ℕ} (hr : 1 ≤ r) (m : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    #{f : Fin n → Fin m | f ∈ rStrongBirthdayEvent r (Fin n) (Fin m)} =
      ∑ k ∈ Finset.Icc 1 (n / r), m.choose k * k.factorial * Nat.stirlingSecondAssoc r n k := by
  have hcard := Finset.card_filter_card_fiber_ge_or_eq_zero_eq_sum_Icc
    (α := Fin n) (β := Fin m) hr (by simpa using hn)
  simp only [Fintype.card_fin] at hcard
  rw [← hcard]
  congr 1

/-- Exact count of `strongBirthdayEvent (Fin n) (Fin m)` via $2$-associated Stirling numbers for
`1 ≤ n`. -/
theorem card_strongBirthday_eq_sum_stirlingSecondAssoc2 (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    #{f : Fin n → Fin m | f ∈ strongBirthdayEvent (Fin n) (Fin m)} =
      ∑ k ∈ Finset.Icc 1 (n / 2), m.choose k * k.factorial * Nat.stirlingSecondAssoc2 n k := by
  have hcongr :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ f ∈ strongBirthdayEvent (Fin n) (Fin m)) =
        Finset.univ.filter fun f : Fin n → Fin m ↦ f ∈ rStrongBirthdayEvent 2 (Fin n) (Fin m) := by
    ext f
    simp [strongBirthdayEvent_eq_rStrongBirthdayEvent_two]
  rw [hcongr, card_rStrongBirthday_eq_sum_stirlingSecondAssoc (by decide : 1 ≤ 2) m hn]
  simp_rw [Nat.stirlingSecondAssoc_two_left]

/-- Strong birthday probability expressed via $2$-associated Stirling numbers for `1 ≤ m` and `1
≤ n`. -/
theorem sbpProb_eq_sum_stirlingSecondAssoc2 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sbpProb m n =
      (∑ k ∈ Finset.Icc 1 (n / 2),
        (m.choose k * k.factorial * Nat.stirlingSecondAssoc2 n k : ℝ)) / (m : ℝ) ^ n := by
  rw [sbpProb_eq_card_div hm n]
  have hcongr :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ ∀ d : Fin m, birthdayCount f d ≠ 1) =
        Finset.univ.filter fun f : Fin n → Fin m ↦ f ∈ strongBirthdayEvent (Fin n) (Fin m) := by
    ext f
    simp [mem_strongBirthdayEvent_iff]
  rw [hcongr, card_strongBirthday_eq_sum_stirlingSecondAssoc2 m hn, Nat.cast_sum]
  push_cast
  rfl

/-- Generalized $r$-strong birthday probability expressed via $r$-associated Stirling numbers
for `1 ≤ r`, `1 ≤ m`, and `1 ≤ n`. -/
theorem rSbpProb_eq_sum_stirlingSecondAssoc {r m n : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    rSbpProb r m n =
      (∑ k ∈ Finset.Icc 1 (n / r),
        (m.choose k * k.factorial * Nat.stirlingSecondAssoc r n k : ℝ)) / (m : ℝ) ^ n := by
  rw [rSbpProb_eq_card_div r hm n]
  have hcongr :
      (Finset.univ.filter fun f : Fin n → Fin m ↦
          ∀ d : Fin m, birthdayCount f d = 0 ∨ r ≤ birthdayCount f d) =
        Finset.univ.filter fun f : Fin n → Fin m ↦ f ∈ rStrongBirthdayEvent r (Fin n) (Fin m) := by
    ext f
    simp [mem_rStrongBirthdayEvent_iff]
  rw [hcongr, card_rStrongBirthday_eq_sum_stirlingSecondAssoc hr m hn, Nat.cast_sum]
  push_cast
  rfl

end BirthdayStirlingFormulas

/-! ### Rolling-Array Bottom-Up Stirling DP and Table 1 Complexity -/

section RollingArrayDP

/-- Computable two-row rolling-array bottom-up dynamic programming algorithm computing the $n$-th
row `{S_2(n, k) | 0 ≤ k ≤ n / 2}` of $2$-associated Stirling numbers of the second kind. Notice
this computation depends solely on `n` and is independent of the number of days `m`. -/
def stirlingAssoc2RollingDP (n : ℕ) : Fin (n / 2 + 1) → ℕ :=
  let W := n / 2 + 1
  let row0 : Vector ℕ W := Vector.ofFn fun k : Fin W ↦ if k.val = 0 then 1 else 0
  let row1 : Vector ℕ W := Vector.replicate W 0
  let step (i : ℕ) (state : Vector ℕ W × Vector ℕ W) : Vector ℕ W × Vector ℕ W :=
    (state.2, Vector.ofFn fun k : Fin W ↦
      if k.val = 0 then 0
      else
        have hk' : k.val - 1 < W := Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt
        k.val * state.2[k.val] + i * state.1[k.val - 1])
  let row : Vector ℕ W :=
    match n with
    | 0 => row0
    | m + 1 =>
      (Nat.rec (motive := fun _ ↦ Vector ℕ W × Vector ℕ W)
        (row0, row1) (fun i acc ↦ step (i + 1) acc) m).2
  fun k ↦ row[k]

/-- Definitional unfolding of `stirlingAssoc2RollingDP`. -/
theorem stirlingAssoc2RollingDP_def (n : ℕ) :
    stirlingAssoc2RollingDP n =
      let W := n / 2 + 1
      let row0 : Vector ℕ W := Vector.ofFn fun k : Fin W ↦ if k.val = 0 then 1 else 0
      let row1 : Vector ℕ W := Vector.replicate W 0
      let step (i : ℕ) (state : Vector ℕ W × Vector ℕ W) : Vector ℕ W × Vector ℕ W :=
        (state.2, Vector.ofFn fun k : Fin W ↦
          if k.val = 0 then 0
          else
            have hk' : k.val - 1 < W := Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt
            k.val * state.2[k.val] + i * state.1[k.val - 1])
      let row : Vector ℕ W :=
        match n with
        | 0 => row0
        | m + 1 =>
          (Nat.rec (motive := fun _ ↦ Vector ℕ W × Vector ℕ W)
            (row0, row1) (fun i acc ↦ step (i + 1) acc) m).2
      fun k ↦ row[k] :=
  rfl

private lemma rollingDP_state_spec (W m : ℕ) :
    let row0 : Vector ℕ W := Vector.ofFn fun k : Fin W ↦ if k.val = 0 then 1 else 0
    let row1 : Vector ℕ W := Vector.replicate W 0
    let step (i : ℕ) (state : Vector ℕ W × Vector ℕ W) : Vector ℕ W × Vector ℕ W :=
      (state.2, Vector.ofFn fun k : Fin W ↦
        if k.val = 0 then 0
        else
          have hk' : k.val - 1 < W := Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt
          k.val * state.2[k.val] + i * state.1[k.val - 1])
    let st := Nat.rec (motive := fun _ ↦ Vector ℕ W × Vector ℕ W)
      (row0, row1) (fun i acc ↦ step (i + 1) acc) m
    (∀ k : Fin W, st.1[k] = Nat.stirlingSecondAssoc2 m k.val) ∧
      (∀ k : Fin W, st.2[k] = Nat.stirlingSecondAssoc2 (m + 1) k.val) := by
  induction m with
  | zero =>
    constructor
    · intro k
      change (Vector.ofFn fun k : Fin W ↦ if k.val = 0 then 1 else 0)[k.val] =
        Nat.stirlingSecondAssoc2 0 k.val
      rw [Vector.getElem_ofFn]
      rcases k.val with _ | k' <;> simp
    · intro k
      change (Vector.replicate W 0)[k.val] = Nat.stirlingSecondAssoc2 1 k.val
      rw [Vector.getElem_replicate]
      rcases k.val with _ | k' <;> simp
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    dsimp only
    constructor
    · exact ih2
    · intro k
      change (Vector.ofFn fun j : Fin W ↦ _)[k.val] = Nat.stirlingSecondAssoc2 (m + 2) k.val
      rw [Vector.getElem_ofFn]
      by_cases hk0 : k.val = 0
      · rw [ite_eq_left hk0, hk0, Nat.stirlingSecondAssoc2_succ_zero]
      · rw [ite_eq_right hk0]
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hk'_lt : k' < W := by omega
        have hk1_lt : k' + 1 < W := by omega
        have h2 : (Nat.rec (motive := fun _ ↦ Vector ℕ W × Vector ℕ W) _ _ m).2[k' + 1] =
            Nat.stirlingSecondAssoc2 (m + 1) (k' + 1) := ih2 ⟨k' + 1, hk1_lt⟩
        have h1 : (Nat.rec (motive := fun _ ↦ Vector ℕ W × Vector ℕ W) _ _ m).1[k'] =
            Nat.stirlingSecondAssoc2 m k' := ih1 ⟨k', hk'_lt⟩
        have hidx1 : k.val = k' + 1 := hk'
        simp_rw [hidx1, Nat.add_sub_cancel]
        rw [h2, h1, Nat.stirlingSecondAssoc2_add_two_succ]

/-- Correctness of `stirlingAssoc2RollingDP` for any index `k : Fin (n / 2 + 1)`. -/
@[simp, grind =]
theorem stirlingAssoc2RollingDP_apply (n : ℕ) (k : Fin (n / 2 + 1)) :
    stirlingAssoc2RollingDP n k = Nat.stirlingSecondAssoc2 n k.val := by
  rw [stirlingAssoc2RollingDP_def]
  cases n with
  | zero =>
    dsimp only
    change (Vector.ofFn fun k : Fin (0 / 2 + 1) ↦ if k.val = 0 then 1 else 0)[k.val] = _
    rw [Vector.getElem_ofFn]
    rcases k.val with _ | k' <;> simp
  | succ m =>
    exact (rollingDP_state_spec ((m + 1) / 2 + 1) m).2 k

/-- Correctness of `stirlingAssoc2RollingDP` for every `k ≤ n / 2`. -/
theorem stirlingAssoc2RollingDP_eq (n : ℕ) {k : ℕ} (hk : k ≤ n / 2) :
    stirlingAssoc2RollingDP n ⟨k, Nat.lt_succ_of_le hk⟩ = Nat.stirlingSecondAssoc2 n k :=
  stirlingAssoc2RollingDP_apply n ⟨k, Nat.lt_succ_of_le hk⟩

noncomputable section ProbDP

/-- Strong birthday probability computed from the $m$-independent rolling-array Stirling DP row
`stirlingAssoc2RollingDP n`. -/
def sbpProbStirlingDP (m n : ℕ) : ℝ :=
  let row := stirlingAssoc2RollingDP n
  (∑ k : Fin (n / 2 + 1),
    if 1 ≤ k.val then (m.choose k.val * k.val.factorial * row k : ℝ) else 0) / (m : ℝ) ^ n

/-- Definitional unfolding of `sbpProbStirlingDP`. -/
theorem sbpProbStirlingDP_def (m n : ℕ) :
    sbpProbStirlingDP m n =
      let row := stirlingAssoc2RollingDP n
      (∑ k : Fin (n / 2 + 1),
        if 1 ≤ k.val then (m.choose k.val * k.val.factorial * row k : ℝ) else 0) / (m : ℝ) ^ n :=
  rfl

/-- Equivalence between `sbpProb m n` and the rolling-array Stirling DP evaluation
`sbpProbStirlingDP m n` for `1 ≤ m` and `1 ≤ n`. -/
theorem sbpProb_eq_sbpProbStirlingDP {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sbpProb m n = sbpProbStirlingDP m n := by
  rw [sbpProb_eq_sum_stirlingSecondAssoc2 hm hn, sbpProbStirlingDP_def]
  congr 1
  have hsum :
      (∑ k : Fin (n / 2 + 1),
        if 1 ≤ k.val then
          (m.choose k.val * k.val.factorial * stirlingAssoc2RollingDP n k : ℝ)
        else 0) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          if 1 ≤ k then (m.choose k * k.factorial * Nat.stirlingSecondAssoc2 n k : ℝ) else 0 := by
    simp_rw [stirlingAssoc2RollingDP_apply]
    exact Fin.sum_univ_eq_sum_range (fun k ↦
      if 1 ≤ k then (m.choose k * k.factorial * Nat.stirlingSecondAssoc2 n k : ℝ) else 0)
      (n / 2 + 1)
  rw [hsum, Finset.sum_range_succ' _ (n / 2), ite_eq_right (by omega), add_zero]
  have hIcc : Finset.Icc 1 (n / 2) = (Finset.range (n / 2)).image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hIcc, Finset.sum_image fun a _ b _ h ↦ Nat.succ_injective h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

end ProbDP

/-- Table 1 memoization state bound for the Stirling recurrence:
`(n + 1) * (n / 2 + 1) ≤ (n + 1) ^ 2` (`O(n^2)`). -/
theorem stirlingDP_memo_states_le (n : ℕ) : (n + 1) * (n / 2 + 1) ≤ (n + 1) ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul_left (n + 1) (Nat.succ_le_succ (Nat.div_le_self n 2))

/-- Table 1 rolling-array space bound for the Stirling DP: storing two rows of width `n / 2 + 1`
requires `2 * (n / 2 + 1) ≤ n + 2` entries (`O(n)`). -/
theorem stirlingDP_rolling_space_le (n : ℕ) : 2 * (n / 2 + 1) ≤ n + 2 := by omega

/-- Table 1 transition count bound for the Stirling DP: `n * (n / 2 + 1) ≤ (n + 1) ^ 2`
(`O(n^2)`). -/
theorem stirlingDP_transitions_le (n : ℕ) : n * (n / 2 + 1) ≤ (n + 1) ^ 2 :=
  (Nat.mul_le_mul_right (n / 2 + 1) (Nat.le_succ n)).trans (stirlingDP_memo_states_le n)

/-- Table 1 space comparison: the Stirling DP two-row rolling space `2 * (n / 2 + 1)` is bounded
above by the Counting/Probability DP two-layer rolling space `2 * ((n / 2 + 1) * (n + 1))`. -/
theorem stirlingDP_space_le_countingDP_space (n : ℕ) :
    2 * (n / 2 + 1) ≤ 2 * ((n / 2 + 1) * (n + 1)) :=
  Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right (n / 2 + 1) (Nat.succ_pos n))

/-- Table 1 transition comparison: the Stirling DP transition count `n * (n / 2 + 1)` is bounded
above by the Counting/Probability DP transition count `n * ((n / 2 + 1) * (n + 1))`. -/
theorem stirlingDP_transitions_le_countingDP_transitions (n : ℕ) :
    n * (n / 2 + 1) ≤ n * ((n / 2 + 1) * (n + 1)) :=
  Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right (n / 2 + 1) (Nat.succ_pos n))

end RollingArrayDP

/-! ### Exact Small Examples and Errata Counterexamples -/

section ExamplesAndErrata

/-- Exact small example from Section 2.4.1 (line 317): `{4 \brace 2} = 7`. -/
theorem stirlingSecond_four_two_eq : Nat.stirlingSecond 4 2 = 7 := by decide

/-- Exact small example from Section 2.4.1 (line 330): `{7 \brace 2}_{\ge 3} = 35`. -/
theorem stirlingSecondAssoc_three_seven_two_eq : Nat.stirlingSecondAssoc 3 7 2 = 35 :=
  Nat.exists_restrictedStirling_witness.2.1

/-- Corrected value for Section 2.4.1 (line 330): `{7 \brace 2}_{\ge 2} = 56`. -/
theorem stirlingSecondAssoc_two_seven_two_eq : Nat.stirlingSecondAssoc 2 7 2 = 56 :=
  Nat.exists_restrictedStirling_witness.2.2.1

/-- Counterexample to the claim `{7 \brace 2}_{\ge 2} = 105` in Section 2.4.1 (line 330). -/
theorem stirlingSecondAssoc_two_seven_two_ne_105 : Nat.stirlingSecondAssoc 2 7 2 ≠ 105 := by
  rw [stirlingSecondAssoc_two_seven_two_eq]; decide

/-- Combinatorial verification on `Finpartition (Finset.univ : Finset (Fin 7))`: there are
`56` partitions of `Fin 7` into `2` blocks of cardinality at least `2`. -/
theorem finpartition_fin7_two_ge_two_card_eq :
    #{P : Finpartition (Finset.univ : Finset (Fin 7)) | #P.parts = 2 ∧ ∀ B ∈ P.parts, 2 ≤ #B} =
      56 := by
  convert Finpartition.card_filter_card_parts_eq_all_ge
    (Finset.univ : Finset (Fin 7)) (r := 2) (by decide) 2
  rw [Finset.card_univ, Fintype.card_fin, stirlingSecondAssoc_two_seven_two_eq]

/-- Intended value for `105` in Section 2.4.1 (line 330): `{7 \brace 3}_{\ge 2} = 105`. -/
theorem stirlingSecondAssoc_two_seven_three_eq : Nat.stirlingSecondAssoc 2 7 3 = 105 :=
  Nat.exists_restrictedStirling_witness.2.2.2.1

/-- Diagonal vanishing for `r ≥ 2` and `n ≥ 1`: `{n \brace n}_{\ge r} = 0` (counterexample to the
unrestricted claim `{n \brace n}_{\ge r} = 1` at line 345). -/
theorem stirlingSecondAssoc_self_eq_zero_of_two_le {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Nat.stirlingSecondAssoc r n n = 0 :=
  Nat.stirlingSecondAssoc_self_eq_zero hr hn

/-- Concrete counterexample to `{n \brace n}_{\ge r} = 1` (line 345) at `r = 2, n = 1`:
`{1 \brace 1}_{\ge 2} ≠ 1`. -/
theorem stirlingSecondAssoc_two_one_one_ne_one : Nat.stirlingSecondAssoc 2 1 1 ≠ 1 := by
  rw [stirlingSecondAssoc_self_eq_zero_of_two_le (by decide) (by decide)]; decide

/-- Base value `{0 \brace 0}_{\ge r} = 1` for all `r : ℕ`, contrasting with the overly broad
prose `n ≤ 0 ∨ k ≤ 0 → 0` at line 345. -/
theorem stirlingSecondAssoc_zero_zero_eq_one (r : ℕ) : Nat.stirlingSecondAssoc r 0 0 = 1 :=
  Nat.stirlingSecondAssoc_zero_zero r

/-- Sharp diagonal repair for `1 ≤ r`: `{n \brace n}_{\ge r} = 1 ↔ n = 0 ∨ r = 1`. -/
theorem stirlingSecondAssoc_self_eq_one_iff {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Nat.stirlingSecondAssoc r n n = 1 ↔ n = 0 ∨ r = 1 :=
  Nat.stirlingSecondAssoc_self_eq_one_iff hr n

/-- Sharp vanishing characterization for `1 ≤ r`:
`{n \brace k}_{\ge r} = 0 ↔ (n = 0 ∧ 0 < k) ∨ (0 < n ∧ k = 0) ∨ n < k * r`. -/
theorem stirlingSecondAssoc_eq_zero_iff {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    Nat.stirlingSecondAssoc r n k = 0 ↔ (n = 0 ∧ 0 < k) ∨ (0 < n ∧ k = 0) ∨ n < k * r := by
  have h0 : Nat.stirlingSecondAssoc r n k = 0 ↔ ¬ 0 < Nat.stirlingSecondAssoc r n k := by omega
  rw [h0, Nat.stirlingSecondAssoc_pos_iff hr]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hmul : 1 ≤ k * r := Nat.mul_pos (Nat.pos_of_ne_zero hk0) hr
    omega

/-- Computable verification of the rolling-array DP at `n = 7, k = 2`:
`stirlingAssoc2RollingDP 7 ⟨2, by decide⟩ = 56`. -/
theorem stirlingAssoc2RollingDP_seven_two_eq :
    stirlingAssoc2RollingDP 7 ⟨2, by decide⟩ = 56 := by decide

/-- Exact rolling-array DP probability verification at `m = 3, n = 4`:
`sbpProbStirlingDP 3 4 = 7 / 27`. -/
theorem sbpProbStirlingDP_three_four_eq : sbpProbStirlingDP 3 4 = 7 / 27 := by
  rw [← sbpProb_eq_sbpProbStirlingDP (by decide) (by decide),
    sbpProb_eq_sum_stirlingSecondAssoc2 (by decide) (by decide)]
  have h41 : Nat.stirlingSecondAssoc2 4 1 = 1 := by decide
  have h42 : Nat.stirlingSecondAssoc2 4 2 = 3 :=
    Nat.exists_associatedStirling_sharpness_witness.2.2.1
  rw [show (4 / 2 : ℕ) = 2 by decide, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), h41, h42]
  norm_num

end ExamplesAndErrata

end Papers.arxiv_2510_26056

end
