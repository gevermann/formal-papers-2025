module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12909.CaterpillarSigmaMax

import Mathlib.Tactic.FinCases

/-!
# Explicit Caterpillar $\sigma$-Irregularity Extrema and Errata (`r = 3, 4, 5, 6`)

This module formalizes under standard Lean axioms the explicit polynomial formulas and sharp
two-sided bounds for caterpillar $\sigma$-irregularity over spine permutations on `Fin r` for
`r ∈ {3, 4, 5, 6}`, together with genuine-carrier counterexamples documenting statement
discrepancies in Section 3.2 of Hamoud and Abdullah (`arXiv:2503.12909`) and the `Fin 6` strict
separation witness.

## Main declarations

- **Spine length `r = 3`**:
  `sigmaIrregularity_r3_monotone_eq`, `sigmaIrregularity_r3_min_eq`,
  `sigmaIrregularity_r3_max_eq`, `sigmaIrregularity_r3_bounds`,
  `sigmaIrregularity_le_segma3_counterexample`.
- **Spine length `r = 4`**:
  `sigmaIrregularity_r4_monotone_eq`, `sigmaIrregularity_r4_min_eq`,
  `sigmaIrregularity_r4_max_eq`, `sigmaIrregularity_r4_bounds`,
  `sigmaIrregularity_le_sigma2_counterexample`.
- **Spine length `r = 5`**:
  `sigmaIrregularity_r5_monotone_eq`, `sigmaIrregularity_r5_unit_step_eq`,
  `sigmaIrregularity_r5_min_eq`, `sigmaIrregularity_r5_max_eq`,
  `sigmaIrregularity_r5_bounds`, `sigmaIrregularity_hy_sigma5_counterexample`.
- **Spine length `r = 6`**:
  `sigmaIrregularity_r6_monotone_eq`, `sigmaIrregularity_r6_unit_step_eq`,
  `sigmaIrregularity_r6_min_eq`, `sigmaIrregularity_r6_max_eq`,
  `sigmaIrregularity_r6_bounds`, `sigmaIrregularity_hy_sigma6_counterexample`,
  `sigmaIrregularity_fin_six_strict_sep`.

## Source correspondence

Corresponds to Section 3.2 of `main.tex`:
- Lemma 3.7 (`\label{le.segma3}`, `main.tex` L464–472): `sigmaIrregularity_r3_monotone_eq`,
  `sigmaIrregularity_r3_min_eq`, `sigmaIrregularity_r3_max_eq`, `sigmaIrregularity_r3_bounds`,
  `sigmaIrregularity_le_segma3_counterexample`.
- Lemma 3.8 (`\label{le.sigma2}`, `main.tex` L476–484): `sigmaIrregularity_r4_monotone_eq`,
  `sigmaIrregularity_r4_min_eq`, `sigmaIrregularity_r4_max_eq`, `sigmaIrregularity_r4_bounds`,
  `sigmaIrregularity_le_sigma2_counterexample`.
- Hypothesize 2 (`\label{hy.sigma5}`, `main.tex` L486–575): `sigmaIrregularity_r5_monotone_eq`,
  `sigmaIrregularity_r5_unit_step_eq`, `sigmaIrregularity_r5_min_eq`,
  `sigmaIrregularity_r5_max_eq`, `sigmaIrregularity_r5_bounds`,
  `sigmaIrregularity_hy_sigma5_counterexample`.
- Hypothesize 3 (`\label{hy.sigma6}`, `main.tex` L578–659): `sigmaIrregularity_r6_monotone_eq`,
  `sigmaIrregularity_r6_unit_step_eq`, `sigmaIrregularity_r6_min_eq`,
  `sigmaIrregularity_r6_max_eq`, `sigmaIrregularity_r6_bounds`,
  `sigmaIrregularity_hy_sigma6_counterexample`, `sigmaIrregularity_fin_six_strict_sep`.

## Formalization Notes

In `arXiv:2503.12909`:
1. Lemma 3.7 (`\label{le.segma3}`, `main.tex` L468–469) writes $(d_i + 1)(d_i - 1)^2$ instead of
   $(d_i - 1)^3$ at spine endpoints and omits the interior spine-vertex term
   $(d_j - 1)^2 (d_j - 2)$, evaluating to $6 \ne 2$ on $(2, 2, 2)$ for both displayed branches.
2. Lemma 3.8 (`\label{le.sigma2}`, `main.tex` L480–481) evaluates to $22 \ne 2$ under zero-padding
   and $14 \ne 2$ after truncating out-of-range terms $i \in \{3, 4\}$ in
   $\sum_{i=1}^4 (d_i - d_{i+2})^2$ on $(2, 2, 2, 2)$.
3. Hypothesize 2 (`\label{hy.sigma5}`, `main.tex` L489, L570–571) mismatches the exact values on
   $(2, 3, 4, 5, 6)$: L489 gives $296 \ne 200$ (index shift in $\sum_{i=1}^3 d_i d_{i+1}^2$),
   L570 gives $46 \ne 236$, and L571 gives $24 \ne 188$ (and $-1 < 0$ on $(2, 2, 2, 2, 2)$).
4. Hypothesize 3 (`\label{hy.sigma6}`, `main.tex` L581, L632–633) mismatches the exact values on
   $(2, 3, 4, 5, 6, 7)$: L581 gives $563 \ne 392$, L632 gives $435 \ne 456$, and L633 gives
   $408 \ne 372$.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### 1. Explicit Formulas and Bounds for `r = 3` -/

section SpineLengthThree

/-- Exact $\sigma$-irregularity of `caterpillarOfSpineDeg d` in identity spine order for `r = 3`
under `IsValidSpineDeg d`. -/
theorem sigmaIrregularity_r3_monotone_eq {d : Fin 3 → ℕ} (hd : IsValidSpineDeg d) :
    (caterpillarOfSpineDeg d).sigmaIrregularity =
      ((d 0 : ℝ) - 1) ^ 3 + ((d 2 : ℝ) - 1) ^ 3 +
        ((d 1 : ℝ) - 1) ^ 2 * ((d 1 : ℝ) - 2) +
        ((d 0 : ℝ) - (d 1 : ℝ)) ^ 2 + ((d 1 : ℝ) - (d 2 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_caterpillarOfSpineDeg hd, Fin.sum_univ_two,
    show Finset.univ.filter (fun i : Fin 3 ↦ 0 < i.val ∧ i.val + 1 < 3) = {1} from by decide,
    Finset.sum_singleton]
  norm_num; ring

private lemma sigmaIrregularity_r3_perm_eq {d : Fin 3 → ℕ} (hd : ∀ i, 2 ≤ d i)
    (π : Equiv.Perm (Fin 3)) :
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity =
      ((d (π 0) : ℝ) - 1) ^ 3 + ((d (π 2) : ℝ) - 1) ^ 3 +
        ((d (π 1) : ℝ) - 1) ^ 2 * ((d (π 1) : ℝ) - 2) +
        ((d (π 0) : ℝ) - (d (π 1) : ℝ)) ^ 2 + ((d (π 1) : ℝ) - (d (π 2) : ℝ)) ^ 2 :=
  sigmaIrregularity_r3_monotone_eq (isValidSpineDeg_comp_perm (by decide) hd π)

/-- Exact minimum $\sigma$-irregularity for `r = 3`, achieved at `d ∘ pipeOrganPerm 3`. -/
theorem sigmaIrregularity_r3_min_eq {d : Fin 3 → ℕ} (hd : ∀ i, 2 ≤ d i) :
    (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 3)).sigmaIrregularity =
      ((d 0 : ℝ) - 1) ^ 3 + ((d 1 : ℝ) - 1) ^ 3 +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 0 : ℝ) - (d 2 : ℝ)) ^ 2 + ((d 2 : ℝ) - (d 1 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_r3_perm_eq hd, pipeOrganPerm3_coe_eq]
  simp

/-- Exact maximum $\sigma$-irregularity for `r = 3`, achieved at `d ∘ sigmaMaxPerm3`. -/
theorem sigmaIrregularity_r3_max_eq {d : Fin 3 → ℕ} (hd : ∀ i, 2 ≤ d i) :
    (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm3)).sigmaIrregularity =
      ((d 1 : ℝ) - 1) ^ 3 + ((d 2 : ℝ) - 1) ^ 3 +
        ((d 0 : ℝ) - 1) ^ 2 * ((d 0 : ℝ) - 2) +
        ((d 1 : ℝ) - (d 0 : ℝ)) ^ 2 + ((d 0 : ℝ) - (d 2 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_r3_perm_eq hd, sigmaMaxPerm3_coe_eq]
  simp

/-- Sharp upper and lower $\sigma$-irregularity bounds for all `π : Equiv.Perm (Fin 3)`. -/
theorem sigmaIrregularity_r3_bounds {d : Fin 3 → ℕ} (hmono : Monotone d) (hd0 : 2 ≤ d 0)
    (π : Equiv.Perm (Fin 3)) :
    ((d 0 : ℝ) - 1) ^ 3 + ((d 1 : ℝ) - 1) ^ 3 +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 0 : ℝ) - (d 2 : ℝ)) ^ 2 + ((d 2 : ℝ) - (d 1 : ℝ)) ^ 2 ≤
      (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ∧
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ≤
      ((d 1 : ℝ) - 1) ^ 3 + ((d 2 : ℝ) - 1) ^ 3 +
        ((d 0 : ℝ) - 1) ^ 2 * ((d 0 : ℝ) - 2) +
        ((d 1 : ℝ) - (d 0 : ℝ)) ^ 2 + ((d 0 : ℝ) - (d 2 : ℝ)) ^ 2 := by
  have hd : ∀ i, 2 ≤ d i := fun i ↦ hd0.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  exact ⟨(sigmaIrregularity_r3_min_eq hd).symm ▸ sigmaIrregularity_pipeOrganPerm_le (by decide)
      hmono hd0 π,
    (sigmaIrregularity_r3_max_eq hd).symm ▸ sigmaIrregularity_le_sigmaMaxPerm3 hmono hd0 π⟩

/-- Counterexample on the constant spine-degree sequence `d = ![2, 2, 2]` showing that replacing
endpoint cubes `(d_i - 1)^3` by `(d_i + 1)(d_i - 1)^2` and omitting the interior vertex term
yields `6 ≠ 2` for both extremal expressions. -/
theorem sigmaIrregularity_le_segma3_counterexample :
    let d : Fin 3 → ℕ := ![2, 2, 2]
    let fMax : ℝ := ((d 1 : ℝ) + 1) * ((d 1 : ℝ) - 1) ^ 2 +
      ((d 2 : ℝ) + 1) * ((d 2 : ℝ) - 1) ^ 2 +
      ((d 2 : ℝ) - (d 0 : ℝ)) ^ 2 + ((d 0 : ℝ) - (d 1 : ℝ)) ^ 2
    let fMin : ℝ := ((d 0 : ℝ) + 1) * ((d 0 : ℝ) - 1) ^ 2 +
      ((d 2 : ℝ) + 1) * ((d 2 : ℝ) - 1) ^ 2 +
      ((d 0 : ℝ) - (d 2 : ℝ)) ^ 2 + ((d 2 : ℝ) - (d 1 : ℝ)) ^ 2
    IsValidSpineDeg d ∧ Monotone d ∧ (caterpillarOfSpineDeg d).IsTree ∧
      (caterpillarOfSpineDeg d).IsCaterpillar ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity = 2 ∧
      fMax = 6 ∧ fMin = 6 ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity ≠ fMax ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity ≠ fMin := by
  dsimp only
  have hd : IsValidSpineDeg (![2, 2, 2] : Fin 3 → ℕ) :=
    isValidSpineDeg_of_two_le (by decide) fun i ↦ by fin_cases i <;> decide
  have hmono : Monotone (![2, 2, 2] : Fin 3 → ℕ) :=
    fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide
  have hsig : (caterpillarOfSpineDeg (![2, 2, 2] : Fin 3 → ℕ)).sigmaIrregularity = 2 := by
    rw [sigmaIrregularity_r3_monotone_eq hd]; norm_num
  refine ⟨hd, hmono, isTree_caterpillarOfSpineDeg _,
    isCaterpillar_caterpillarOfSpineDeg _, hsig, by norm_num, by norm_num, ?_, ?_⟩ <;>
    · rw [hsig]; norm_num

end SpineLengthThree

/-! ### 2. Explicit Formulas and Bounds for `r = 4` -/

section SpineLengthFour

/-- Exact $\sigma$-irregularity of `caterpillarOfSpineDeg d` in identity spine order for `r = 4`
under `IsValidSpineDeg d`. -/
theorem sigmaIrregularity_r4_monotone_eq {d : Fin 4 → ℕ} (hd : IsValidSpineDeg d) :
    (caterpillarOfSpineDeg d).sigmaIrregularity =
      ((d 0 : ℝ) - 1) ^ 3 + ((d 3 : ℝ) - 1) ^ 3 +
        ((d 1 : ℝ) - 1) ^ 2 * ((d 1 : ℝ) - 2) +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 0 : ℝ) - (d 1 : ℝ)) ^ 2 + ((d 1 : ℝ) - (d 2 : ℝ)) ^ 2 +
        ((d 2 : ℝ) - (d 3 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_caterpillarOfSpineDeg hd, Fin.sum_univ_three,
    show Finset.univ.filter (fun i : Fin 4 ↦ 0 < i.val ∧ i.val + 1 < 4) = {1, 2} from by decide,
    Finset.sum_pair (by decide)]
  norm_num; ring

private lemma sigmaIrregularity_r4_perm_eq {d : Fin 4 → ℕ} (hd : ∀ i, 2 ≤ d i)
    (π : Equiv.Perm (Fin 4)) :
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity =
      ((d (π 0) : ℝ) - 1) ^ 3 + ((d (π 3) : ℝ) - 1) ^ 3 +
        ((d (π 1) : ℝ) - 1) ^ 2 * ((d (π 1) : ℝ) - 2) +
        ((d (π 2) : ℝ) - 1) ^ 2 * ((d (π 2) : ℝ) - 2) +
        ((d (π 0) : ℝ) - (d (π 1) : ℝ)) ^ 2 + ((d (π 1) : ℝ) - (d (π 2) : ℝ)) ^ 2 +
        ((d (π 2) : ℝ) - (d (π 3) : ℝ)) ^ 2 :=
  sigmaIrregularity_r4_monotone_eq (isValidSpineDeg_comp_perm (by decide) hd π)

/-- Exact minimum $\sigma$-irregularity for `r = 4`, achieved at `d ∘ pipeOrganPerm 4`. -/
theorem sigmaIrregularity_r4_min_eq {d : Fin 4 → ℕ} (hd : ∀ i, 2 ≤ d i) :
    (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 4)).sigmaIrregularity =
      ((d 0 : ℝ) - 1) ^ 3 + ((d 1 : ℝ) - 1) ^ 3 +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 3 : ℝ) - 1) ^ 2 * ((d 3 : ℝ) - 2) +
        ((d 0 : ℝ) - (d 2 : ℝ)) ^ 2 + ((d 2 : ℝ) - (d 3 : ℝ)) ^ 2 +
        ((d 3 : ℝ) - (d 1 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_r4_perm_eq hd, pipeOrganPerm4_coe_eq]
  simp

/-- Exact maximum $\sigma$-irregularity for `r = 4`, achieved at `d ∘ sigmaMaxPerm4`. -/
theorem sigmaIrregularity_r4_max_eq {d : Fin 4 → ℕ} (hd : ∀ i, 2 ≤ d i) :
    (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm4)).sigmaIrregularity =
      ((d 2 : ℝ) - 1) ^ 3 + ((d 3 : ℝ) - 1) ^ 3 +
        ((d 1 : ℝ) - 1) ^ 2 * ((d 1 : ℝ) - 2) +
        ((d 0 : ℝ) - 1) ^ 2 * ((d 0 : ℝ) - 2) +
        ((d 2 : ℝ) - (d 1 : ℝ)) ^ 2 + ((d 1 : ℝ) - (d 0 : ℝ)) ^ 2 +
        ((d 0 : ℝ) - (d 3 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_r4_perm_eq hd, sigmaMaxPerm4_coe_eq]
  simp

/-- Sharp upper and lower $\sigma$-irregularity bounds for all `π : Equiv.Perm (Fin 4)`. -/
theorem sigmaIrregularity_r4_bounds {d : Fin 4 → ℕ} (hmono : Monotone d) (hd0 : 2 ≤ d 0)
    (π : Equiv.Perm (Fin 4)) :
    ((d 0 : ℝ) - 1) ^ 3 + ((d 1 : ℝ) - 1) ^ 3 +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 3 : ℝ) - 1) ^ 2 * ((d 3 : ℝ) - 2) +
        ((d 0 : ℝ) - (d 2 : ℝ)) ^ 2 + ((d 2 : ℝ) - (d 3 : ℝ)) ^ 2 +
        ((d 3 : ℝ) - (d 1 : ℝ)) ^ 2 ≤
      (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ∧
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ≤
      ((d 2 : ℝ) - 1) ^ 3 + ((d 3 : ℝ) - 1) ^ 3 +
        ((d 1 : ℝ) - 1) ^ 2 * ((d 1 : ℝ) - 2) +
        ((d 0 : ℝ) - 1) ^ 2 * ((d 0 : ℝ) - 2) +
        ((d 2 : ℝ) - (d 1 : ℝ)) ^ 2 + ((d 1 : ℝ) - (d 0 : ℝ)) ^ 2 +
        ((d 0 : ℝ) - (d 3 : ℝ)) ^ 2 := by
  have hd : ∀ i, 2 ≤ d i := fun i ↦ hd0.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  exact ⟨(sigmaIrregularity_r4_min_eq hd).symm ▸ sigmaIrregularity_pipeOrganPerm_le (by decide)
      hmono hd0 π,
    (sigmaIrregularity_r4_max_eq hd).symm ▸ sigmaIrregularity_le_sigmaMaxPerm4 hmono hd0 π⟩

/-- Counterexample on the constant spine-degree sequence `d = ![2, 2, 2, 2]` showing that the
unrepaired four-vertex extremal expressions evaluate to `22 ≠ 2` under zero-padding and `14 ≠ 2`
after truncating out-of-range terms. -/
theorem sigmaIrregularity_le_sigma2_counterexample :
    let d : Fin 4 → ℕ := ![2, 2, 2, 2]
    let dPad : ℕ → ℝ := fun k ↦ if h : k < 4 then (d ⟨k, h⟩ : ℝ) else 0
    let polyMax := ((d 1 : ℝ) + 1) * ((d 1 : ℝ) - 1) ^ 2 +
      ((d 2 : ℝ) + 1) * ((d 2 : ℝ) - 1) ^ 2 +
      ((d 0 : ℝ) + 2) * ((d 0 : ℝ) - 1) ^ 2 + ((d 3 : ℝ) + 2) * ((d 3 : ℝ) - 1) ^ 2 +
      ((d 3 : ℝ) - (d 0 : ℝ)) ^ 2
    let polyMin := ((d 0 : ℝ) + 1) * ((d 0 : ℝ) - 1) ^ 2 +
      ((d 3 : ℝ) + 1) * ((d 3 : ℝ) - 1) ^ 2 +
      ((d 1 : ℝ) + 2) * ((d 1 : ℝ) - 1) ^ 2 + ((d 2 : ℝ) + 2) * ((d 2 : ℝ) - 1) ^ 2
    let sumPad : ℝ := ∑ i : Fin 4, (dPad i.val - dPad (i.val + 2)) ^ 2
    let sumTrunc : ℝ :=
      ∑ i : Fin 2, ((d ⟨i.val, by omega⟩ : ℝ) - (d ⟨i.val + 2, by omega⟩ : ℝ)) ^ 2
    IsValidSpineDeg d ∧ Monotone d ∧ (caterpillarOfSpineDeg d).sigmaIrregularity = 2 ∧
      polyMax + sumPad = 22 ∧ polyMin + sumPad = 22 ∧
      polyMax + sumTrunc = 14 ∧ polyMin + sumTrunc = 14 ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity ≠ polyMax + sumPad ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity ≠ polyMin + sumPad ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity ≠ polyMax + sumTrunc ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity ≠ polyMin + sumTrunc := by
  dsimp only
  have hd : IsValidSpineDeg (![2, 2, 2, 2] : Fin 4 → ℕ) :=
    isValidSpineDeg_of_two_le (by decide) fun i ↦ by fin_cases i <;> decide
  have hmono : Monotone (![2, 2, 2, 2] : Fin 4 → ℕ) :=
    fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide
  have hsig : (caterpillarOfSpineDeg (![2, 2, 2, 2] : Fin 4 → ℕ)).sigmaIrregularity = 2 := by
    rw [sigmaIrregularity_r4_monotone_eq hd]; norm_num
  have hpad : (∑ i : Fin 4, ((if h : i.val < 4 then ((![2, 2, 2, 2] : Fin 4 → ℕ) ⟨i.val, h⟩ : ℝ)
      else 0) - (if h : i.val + 2 < 4 then ((![2, 2, 2, 2] : Fin 4 → ℕ) ⟨i.val + 2, h⟩ : ℝ)
      else 0)) ^ 2) = 8 := by rw [Fin.sum_univ_four]; norm_num
  have htrunc : (∑ i : Fin 2, (((![2, 2, 2, 2] : Fin 4 → ℕ) ⟨i.val, by omega⟩ : ℝ) -
      ((![2, 2, 2, 2] : Fin 4 → ℕ) ⟨i.val + 2, by omega⟩ : ℝ)) ^ 2) = 0 := by
    rw [Fin.sum_univ_two]; norm_num
  refine ⟨hd, hmono, hsig, by rw [hpad]; norm_num, by rw [hpad]; norm_num,
    by rw [htrunc]; norm_num, by rw [htrunc]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [hsig, hpad]; norm_num) | (rw [hsig, htrunc]; norm_num)

end SpineLengthFour

/-! ### 3. Explicit Formulas and Bounds for `r = 5` -/

section SpineLengthFive

/-- Exact $\sigma$-irregularity of `caterpillarOfSpineDeg d` in identity spine order for `r = 5`
under `IsValidSpineDeg d`. -/
theorem sigmaIrregularity_r5_monotone_eq {d : Fin 5 → ℕ} (hd : IsValidSpineDeg d) :
    (caterpillarOfSpineDeg d).sigmaIrregularity =
      ((d 0 : ℝ) - 1) ^ 3 + ((d 4 : ℝ) - 1) ^ 3 +
        ((d 1 : ℝ) - 1) ^ 2 * ((d 1 : ℝ) - 2) +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 3 : ℝ) - 1) ^ 2 * ((d 3 : ℝ) - 2) +
        ((d 0 : ℝ) - (d 1 : ℝ)) ^ 2 + ((d 1 : ℝ) - (d 2 : ℝ)) ^ 2 +
        ((d 2 : ℝ) - (d 3 : ℝ)) ^ 2 + ((d 3 : ℝ) - (d 4 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_caterpillarOfSpineDeg hd, Fin.sum_univ_four,
    show Finset.univ.filter (fun i : Fin 5 ↦ 0 < i.val ∧ i.val + 1 < 5) = {1, 2, 3}
      from by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num; ring

/-- Exact unit-step specialization for `r = 5`: when `1 ≤ d 0` and `d_{i+1} = d_i + 1` for all
`i : Fin 4`, `(caterpillarOfSpineDeg d).sigmaIrregularity` equals
`((d 0 : ℝ) - 1) * (d 0 : ℝ) ^ 2 + ∑_{i < 2} d_i d_{i+1}^2 + (d_0 - 1)^3 + d_3^3 + 4`. -/
theorem sigmaIrregularity_r5_unit_step_eq {d : Fin 5 → ℕ} (hd0 : 1 ≤ d 0)
    (hstep : ∀ i : Fin 4, d ⟨i.val + 1, by omega⟩ = d ⟨i.val, by omega⟩ + 1) :
    (caterpillarOfSpineDeg d).sigmaIrregularity =
      ((d 0 : ℝ) - 1) * (d 0 : ℝ) ^ 2 +
        (∑ i : Fin 2, (d ⟨i.val, by omega⟩ : ℝ) * (d ⟨i.val + 1, by omega⟩ : ℝ) ^ 2) +
        ((d 0 : ℝ) - 1) ^ 3 + (d 3 : ℝ) ^ 3 +
        ∑ i : Fin 4, ((d ⟨i.val, by omega⟩ : ℝ) - (d ⟨i.val + 1, by omega⟩ : ℝ)) ^ 2 := by
  have hs0 : d 1 = d 0 + 1 := hstep 0
  have hs1 : d 2 = d 1 + 1 := hstep 1
  have hs2 : d 3 = d 2 + 1 := hstep 2
  have hs3 : d 4 = d 3 + 1 := hstep 3
  have hd : IsValidSpineDeg d := by
    rw [isValidSpineDeg_iff]
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> simp <;> omega
  rw [sigmaIrregularity_r5_monotone_eq hd, Fin.sum_univ_two, Fin.sum_univ_four]
  have e0 : (⟨(0 : Fin 2).val, by omega⟩ : Fin 5) = 0 := rfl
  have e1 : (⟨(0 : Fin 2).val + 1, by omega⟩ : Fin 5) = 1 := rfl
  have e2 : (⟨(1 : Fin 2).val, by omega⟩ : Fin 5) = 1 := rfl
  have e3 : (⟨(1 : Fin 2).val + 1, by omega⟩ : Fin 5) = 2 := rfl
  have f0 : (⟨(0 : Fin 4).val, by omega⟩ : Fin 5) = 0 := rfl
  have f1 : (⟨(0 : Fin 4).val + 1, by omega⟩ : Fin 5) = 1 := rfl
  have f2 : (⟨(1 : Fin 4).val, by omega⟩ : Fin 5) = 1 := rfl
  have f3 : (⟨(1 : Fin 4).val + 1, by omega⟩ : Fin 5) = 2 := rfl
  have f4 : (⟨(2 : Fin 4).val, by omega⟩ : Fin 5) = 2 := rfl
  have f5 : (⟨(2 : Fin 4).val + 1, by omega⟩ : Fin 5) = 3 := rfl
  have f6 : (⟨(3 : Fin 4).val, by omega⟩ : Fin 5) = 3 := rfl
  have f7 : (⟨(3 : Fin 4).val + 1, by omega⟩ : Fin 5) = 4 := rfl
  rw [e0, e1, e2, e3, f0, f1, f2, f3, f4, f5, f6, f7, hs3, hs2, hs1, hs0]
  push_cast; ring

private lemma sigmaIrregularity_r5_perm_eq {d : Fin 5 → ℕ} (hd : ∀ i, 2 ≤ d i)
    (π : Equiv.Perm (Fin 5)) :
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity =
      ((d (π 0) : ℝ) - 1) ^ 3 + ((d (π 4) : ℝ) - 1) ^ 3 +
        ((d (π 1) : ℝ) - 1) ^ 2 * ((d (π 1) : ℝ) - 2) +
        ((d (π 2) : ℝ) - 1) ^ 2 * ((d (π 2) : ℝ) - 2) +
        ((d (π 3) : ℝ) - 1) ^ 2 * ((d (π 3) : ℝ) - 2) +
        ((d (π 0) : ℝ) - (d (π 1) : ℝ)) ^ 2 + ((d (π 1) : ℝ) - (d (π 2) : ℝ)) ^ 2 +
        ((d (π 2) : ℝ) - (d (π 3) : ℝ)) ^ 2 + ((d (π 3) : ℝ) - (d (π 4) : ℝ)) ^ 2 :=
  sigmaIrregularity_r5_monotone_eq (isValidSpineDeg_comp_perm (by decide) hd π)

/-- Exact minimum $\sigma$-irregularity for `r = 5`, achieved at `d ∘ pipeOrganPerm 5`. -/
theorem sigmaIrregularity_r5_min_eq {d : Fin 5 → ℕ} (hd : ∀ i, 2 ≤ d i) :
    (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 5)).sigmaIrregularity =
      ((d 0 : ℝ) - 1) ^ 3 + ((d 1 : ℝ) - 1) ^ 3 +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 4 : ℝ) - 1) ^ 2 * ((d 4 : ℝ) - 2) +
        ((d 3 : ℝ) - 1) ^ 2 * ((d 3 : ℝ) - 2) +
        ((d 0 : ℝ) - (d 2 : ℝ)) ^ 2 + ((d 2 : ℝ) - (d 4 : ℝ)) ^ 2 +
        ((d 4 : ℝ) - (d 3 : ℝ)) ^ 2 + ((d 3 : ℝ) - (d 1 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_r5_perm_eq hd, pipeOrganPerm5_coe_eq]
  simp

/-- Exact maximum $\sigma$-irregularity for `r = 5`, achieved at `d ∘ sigmaMaxPerm5`. -/
theorem sigmaIrregularity_r5_max_eq {d : Fin 5 → ℕ} (hd : ∀ i, 2 ≤ d i) :
    (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm5)).sigmaIrregularity =
      ((d 3 : ℝ) - 1) ^ 3 + ((d 4 : ℝ) - 1) ^ 3 +
        ((d 1 : ℝ) - 1) ^ 2 * ((d 1 : ℝ) - 2) +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 0 : ℝ) - 1) ^ 2 * ((d 0 : ℝ) - 2) +
        ((d 3 : ℝ) - (d 1 : ℝ)) ^ 2 + ((d 1 : ℝ) - (d 2 : ℝ)) ^ 2 +
        ((d 2 : ℝ) - (d 0 : ℝ)) ^ 2 + ((d 0 : ℝ) - (d 4 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_r5_perm_eq hd, sigmaMaxPerm5_coe_eq]
  simp

/-- Sharp upper and lower $\sigma$-irregularity bounds for all `π : Equiv.Perm (Fin 5)`. -/
theorem sigmaIrregularity_r5_bounds {d : Fin 5 → ℕ} (hmono : Monotone d) (hd0 : 2 ≤ d 0)
    (π : Equiv.Perm (Fin 5)) :
    (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 5)).sigmaIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ∧
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm5)).sigmaIrregularity :=
  ⟨sigmaIrregularity_pipeOrganPerm_le (by decide) hmono hd0 π,
    sigmaIrregularity_le_sigmaMaxPerm5 hmono hd0 π⟩

/-- Counterexample on `![2, 3, 4, 5, 6]` and `![2, 2, 2, 2, 2]` showing that the unrepaired
five-vertex monotone, maximum, and minimum expressions evaluate to `296 ≠ 200`, `46 ≠ 236`, and
`24 ≠ 188`, with the unrepaired minimum expression taking the negative value `-1 < 0` on
`![2, 2, 2, 2, 2]`. -/
theorem sigmaIrregularity_hy_sigma5_counterexample :
    let d : Fin 5 → ℕ := ![2, 3, 4, 5, 6]
    let fMon : ℝ :=
      (∑ i : Fin 3, (d ⟨i.val, by omega⟩ : ℝ) * (d ⟨i.val + 1, by omega⟩ : ℝ) ^ 2) +
        ((d 0 : ℝ) - 1) ^ 3 + (d 3 : ℝ) ^ 3 +
        ∑ i : Fin 4, ((d ⟨i.val, by omega⟩ : ℝ) - (d ⟨i.val + 1, by omega⟩ : ℝ)) ^ 2
    let fMax : ℝ := (d 0 : ℝ) ^ 3 + 2 * (d 0 : ℝ) ^ 2 + (d 0 : ℝ) +
      (d 1 : ℝ) * (d 2 : ℝ) ^ 2 - (d 0 : ℝ) * (d 1 : ℝ) ^ 2 +
      (d 3 : ℝ) ^ 3 - (d 2 : ℝ) * (d 3 : ℝ) ^ 2 - (d 1 : ℝ) ^ 3
    let fMin : ℝ :=
      -((d 0 : ℝ) ^ 2) + 2 * (d 0 : ℝ) - (d 2 : ℝ) * (d 3 : ℝ) ^ 2 + (d 3 : ℝ) ^ 3 - 1
    let dConst : Fin 5 → ℕ := ![2, 2, 2, 2, 2]
    let fMinConst : ℝ := -((dConst 0 : ℝ) ^ 2) + 2 * (dConst 0 : ℝ) -
      (dConst 2 : ℝ) * (dConst 3 : ℝ) ^ 2 + (dConst 3 : ℝ) ^ 3 - 1
    (∀ i : Fin 4, d ⟨i.val + 1, by omega⟩ = d ⟨i.val, by omega⟩ + 1) ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity = 200 ∧
      (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm5)).sigmaIrregularity = 236 ∧
      (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 5)).sigmaIrregularity = 188 ∧
      fMon = 296 ∧ fMax = 46 ∧ fMin = 24 ∧ fMinConst = -1 ∧ fMinConst < 0 ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity ≠ fMon ∧
      (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm5)).sigmaIrregularity ≠ fMax ∧
      (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 5)).sigmaIrregularity ≠ fMin := by
  dsimp only
  have hd : ∀ i : Fin 5, 2 ≤ (![2, 3, 4, 5, 6] : Fin 5 → ℕ) i :=
    fun i ↦ by fin_cases i <;> decide
  have h0 := sigmaIrregularity_r5_monotone_eq (isValidSpineDeg_of_two_le (by decide) hd)
  have h1 := sigmaIrregularity_r5_max_eq hd
  have h2 := sigmaIrregularity_r5_min_eq hd
  refine ⟨fun i ↦ by fin_cases i <;> rfl, by rw [h0]; norm_num, by rw [h1]; norm_num,
    by rw [h2]; norm_num, by rw [Fin.sum_univ_three, Fin.sum_univ_four]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [h0, Fin.sum_univ_three, Fin.sum_univ_four]; norm_num
  · rw [h1]; norm_num
  · rw [h2]; norm_num

end SpineLengthFive

/-! ### 4. Explicit Formulas, Bounds, and Separation Witness for `r = 6` -/

section SpineLengthSix

/-- Exact $\sigma$-irregularity of `caterpillarOfSpineDeg d` in identity spine order for `r = 6`
under `IsValidSpineDeg d`. -/
theorem sigmaIrregularity_r6_monotone_eq {d : Fin 6 → ℕ} (hd : IsValidSpineDeg d) :
    (caterpillarOfSpineDeg d).sigmaIrregularity =
      ((d 0 : ℝ) - 1) ^ 3 + ((d 5 : ℝ) - 1) ^ 3 +
        ((d 1 : ℝ) - 1) ^ 2 * ((d 1 : ℝ) - 2) +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 3 : ℝ) - 1) ^ 2 * ((d 3 : ℝ) - 2) +
        ((d 4 : ℝ) - 1) ^ 2 * ((d 4 : ℝ) - 2) +
        ((d 0 : ℝ) - (d 1 : ℝ)) ^ 2 + ((d 1 : ℝ) - (d 2 : ℝ)) ^ 2 +
        ((d 2 : ℝ) - (d 3 : ℝ)) ^ 2 + ((d 3 : ℝ) - (d 4 : ℝ)) ^ 2 +
        ((d 4 : ℝ) - (d 5 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_caterpillarOfSpineDeg hd, Fin.sum_univ_five,
    show Finset.univ.filter (fun i : Fin 6 ↦ 0 < i.val ∧ i.val + 1 < 6) = {1, 2, 3, 4}
      from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num; ring

/-- Exact unit-step specialization for `r = 6`: when `1 ≤ d 0` and `d_{i+1} = d_i + 1` for all
`i : Fin 5`, `(caterpillarOfSpineDeg d).sigmaIrregularity` equals
`((d 0 : ℝ) - 1) * (d 0 : ℝ) ^ 2 + ∑_{i < 3} d_i d_{i+1}^2 + (d_0 - 1)^3 + (d_5 - 1)^3 + 5`. -/
theorem sigmaIrregularity_r6_unit_step_eq {d : Fin 6 → ℕ} (hd0 : 1 ≤ d 0)
    (hstep : ∀ i : Fin 5, d ⟨i.val + 1, by omega⟩ = d ⟨i.val, by omega⟩ + 1) :
    (caterpillarOfSpineDeg d).sigmaIrregularity =
      ((d 0 : ℝ) - 1) * (d 0 : ℝ) ^ 2 +
        (∑ i : Fin 3, (d ⟨i.val, by omega⟩ : ℝ) * (d ⟨i.val + 1, by omega⟩ : ℝ) ^ 2) +
        ((d 0 : ℝ) - 1) ^ 3 + ((d 5 : ℝ) - 1) ^ 3 +
        ∑ i : Fin 5, ((d ⟨i.val, by omega⟩ : ℝ) - (d ⟨i.val + 1, by omega⟩ : ℝ)) ^ 2 := by
  have hs0 : d 1 = d 0 + 1 := hstep 0
  have hs1 : d 2 = d 1 + 1 := hstep 1
  have hs2 : d 3 = d 2 + 1 := hstep 2
  have hs3 : d 4 = d 3 + 1 := hstep 3
  have hs4 : d 5 = d 4 + 1 := hstep 4
  have hd : IsValidSpineDeg d := by
    rw [isValidSpineDeg_iff]
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> simp <;> omega
  rw [sigmaIrregularity_r6_monotone_eq hd, Fin.sum_univ_three, Fin.sum_univ_five]
  have e0 : (⟨(0 : Fin 3).val, by omega⟩ : Fin 6) = 0 := rfl
  have e1 : (⟨(0 : Fin 3).val + 1, by omega⟩ : Fin 6) = 1 := rfl
  have e2 : (⟨(1 : Fin 3).val, by omega⟩ : Fin 6) = 1 := rfl
  have e3 : (⟨(1 : Fin 3).val + 1, by omega⟩ : Fin 6) = 2 := rfl
  have e4 : (⟨(2 : Fin 3).val, by omega⟩ : Fin 6) = 2 := rfl
  have e5 : (⟨(2 : Fin 3).val + 1, by omega⟩ : Fin 6) = 3 := rfl
  have f0 : (⟨(0 : Fin 5).val, by omega⟩ : Fin 6) = 0 := rfl
  have f1 : (⟨(0 : Fin 5).val + 1, by omega⟩ : Fin 6) = 1 := rfl
  have f2 : (⟨(1 : Fin 5).val, by omega⟩ : Fin 6) = 1 := rfl
  have f3 : (⟨(1 : Fin 5).val + 1, by omega⟩ : Fin 6) = 2 := rfl
  have f4 : (⟨(2 : Fin 5).val, by omega⟩ : Fin 6) = 2 := rfl
  have f5 : (⟨(2 : Fin 5).val + 1, by omega⟩ : Fin 6) = 3 := rfl
  have f6 : (⟨(3 : Fin 5).val, by omega⟩ : Fin 6) = 3 := rfl
  have f7 : (⟨(3 : Fin 5).val + 1, by omega⟩ : Fin 6) = 4 := rfl
  have f8 : (⟨(4 : Fin 5).val, by omega⟩ : Fin 6) = 4 := rfl
  have f9 : (⟨(4 : Fin 5).val + 1, by omega⟩ : Fin 6) = 5 := rfl
  rw [e0, e1, e2, e3, e4, e5, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9,
    hs4, hs3, hs2, hs1, hs0]
  push_cast; ring

private lemma sigmaIrregularity_r6_perm_eq {d : Fin 6 → ℕ} (hd : ∀ i, 2 ≤ d i)
    (π : Equiv.Perm (Fin 6)) :
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity =
      ((d (π 0) : ℝ) - 1) ^ 3 + ((d (π 5) : ℝ) - 1) ^ 3 +
        ((d (π 1) : ℝ) - 1) ^ 2 * ((d (π 1) : ℝ) - 2) +
        ((d (π 2) : ℝ) - 1) ^ 2 * ((d (π 2) : ℝ) - 2) +
        ((d (π 3) : ℝ) - 1) ^ 2 * ((d (π 3) : ℝ) - 2) +
        ((d (π 4) : ℝ) - 1) ^ 2 * ((d (π 4) : ℝ) - 2) +
        ((d (π 0) : ℝ) - (d (π 1) : ℝ)) ^ 2 + ((d (π 1) : ℝ) - (d (π 2) : ℝ)) ^ 2 +
        ((d (π 2) : ℝ) - (d (π 3) : ℝ)) ^ 2 + ((d (π 3) : ℝ) - (d (π 4) : ℝ)) ^ 2 +
        ((d (π 4) : ℝ) - (d (π 5) : ℝ)) ^ 2 :=
  sigmaIrregularity_r6_monotone_eq (isValidSpineDeg_comp_perm (by decide) hd π)

/-- Exact minimum $\sigma$-irregularity for `r = 6`, achieved at `d ∘ pipeOrganPerm 6`. -/
theorem sigmaIrregularity_r6_min_eq {d : Fin 6 → ℕ} (hd : ∀ i, 2 ≤ d i) :
    (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 6)).sigmaIrregularity =
      ((d 0 : ℝ) - 1) ^ 3 + ((d 1 : ℝ) - 1) ^ 3 +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 4 : ℝ) - 1) ^ 2 * ((d 4 : ℝ) - 2) +
        ((d 5 : ℝ) - 1) ^ 2 * ((d 5 : ℝ) - 2) +
        ((d 3 : ℝ) - 1) ^ 2 * ((d 3 : ℝ) - 2) +
        ((d 0 : ℝ) - (d 2 : ℝ)) ^ 2 + ((d 2 : ℝ) - (d 4 : ℝ)) ^ 2 +
        ((d 4 : ℝ) - (d 5 : ℝ)) ^ 2 + ((d 5 : ℝ) - (d 3 : ℝ)) ^ 2 +
        ((d 3 : ℝ) - (d 1 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_r6_perm_eq hd, pipeOrganPerm6_coe_eq]
  simp

/-- Exact maximum $\sigma$-irregularity for `r = 6`, achieved at `d ∘ sigmaMaxPerm6`. -/
theorem sigmaIrregularity_r6_max_eq {d : Fin 6 → ℕ} (hd : ∀ i, 2 ≤ d i) :
    (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm6)).sigmaIrregularity =
      ((d 4 : ℝ) - 1) ^ 3 + ((d 5 : ℝ) - 1) ^ 3 +
        ((d 1 : ℝ) - 1) ^ 2 * ((d 1 : ℝ) - 2) +
        ((d 2 : ℝ) - 1) ^ 2 * ((d 2 : ℝ) - 2) +
        ((d 3 : ℝ) - 1) ^ 2 * ((d 3 : ℝ) - 2) +
        ((d 0 : ℝ) - 1) ^ 2 * ((d 0 : ℝ) - 2) +
        ((d 4 : ℝ) - (d 1 : ℝ)) ^ 2 + ((d 1 : ℝ) - (d 2 : ℝ)) ^ 2 +
        ((d 2 : ℝ) - (d 3 : ℝ)) ^ 2 + ((d 3 : ℝ) - (d 0 : ℝ)) ^ 2 +
        ((d 0 : ℝ) - (d 5 : ℝ)) ^ 2 := by
  rw [sigmaIrregularity_r6_perm_eq hd, sigmaMaxPerm6_coe_eq]
  simp

/-- Sharp upper and lower $\sigma$-irregularity bounds for all `π : Equiv.Perm (Fin 6)`. -/
theorem sigmaIrregularity_r6_bounds {d : Fin 6 → ℕ} (hmono : Monotone d) (hd0 : 2 ≤ d 0)
    (π : Equiv.Perm (Fin 6)) :
    (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 6)).sigmaIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ∧
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm6)).sigmaIrregularity :=
  ⟨sigmaIrregularity_pipeOrganPerm_le (by decide) hmono hd0 π,
    sigmaIrregularity_le_sigmaMaxPerm6 hmono hd0 π⟩

/-- Counterexample on `![2, 3, 4, 5, 6, 7]` showing that the unrepaired six-vertex monotone,
maximum, and minimum expressions evaluate to `563 ≠ 392`, `435 ≠ 456`, and `408 ≠ 372`. -/
theorem sigmaIrregularity_hy_sigma6_counterexample :
    let d : Fin 6 → ℕ := ![2, 3, 4, 5, 6, 7]
    let fMon : ℝ :=
      (∑ i : Fin 4, (d ⟨i.val, by omega⟩ : ℝ) * (d ⟨i.val + 1, by omega⟩ : ℝ) ^ 2) +
        ((d 0 : ℝ) - 1) ^ 3 + ((d 5 : ℝ) - 1) ^ 3
    let gamma : ℝ := (d 3 : ℝ) * (d 4 : ℝ) ^ 2 + 2 * (d 3 : ℝ) ^ 2 + (d 1 : ℝ) * (d 3 : ℝ) ^ 2
    let beta : ℝ := (d 1 : ℝ) * (d 2 : ℝ) ^ 2 + (d 2 : ℝ) ^ 3 + 2 * (d 2 : ℝ) ^ 2 +
      (d 2 : ℝ) + (d 4 : ℝ) ^ 3
    let fMax : ℝ := 2 * (d 0 : ℝ) ^ 3 - 4 * (d 0 : ℝ) ^ 2 + 3 * (d 0 : ℝ) +
      2 * (d 1 : ℝ) ^ 3 + 2 * (d 1 : ℝ) ^ 2 + (d 1 : ℝ) + gamma + 49
    let fMin : ℝ := (d 1 : ℝ) ^ 3 + ((d 0 : ℝ) - 1) * (d 0 : ℝ) ^ 2 +
      ((d 0 : ℝ) - 2) * ((d 0 : ℝ) - 1) ^ 2 + beta + 13
    (∀ i : Fin 5, d ⟨i.val + 1, by omega⟩ = d ⟨i.val, by omega⟩ + 1) ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity = 392 ∧
      (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm6)).sigmaIrregularity = 456 ∧
      (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 6)).sigmaIrregularity = 372 ∧
      fMon = 563 ∧ fMax = 435 ∧ fMin = 408 ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity ≠ fMon ∧
      (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm6)).sigmaIrregularity ≠ fMax ∧
      (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 6)).sigmaIrregularity ≠ fMin := by
  dsimp only
  have hd : ∀ i : Fin 6, 2 ≤ (![2, 3, 4, 5, 6, 7] : Fin 6 → ℕ) i :=
    fun i ↦ by fin_cases i <;> decide
  have h0 := sigmaIrregularity_r6_monotone_eq (isValidSpineDeg_of_two_le (by decide) hd)
  have h1 := sigmaIrregularity_r6_max_eq hd
  have h2 := sigmaIrregularity_r6_min_eq hd
  refine ⟨fun i ↦ by fin_cases i <;> rfl, by rw [h0]; norm_num, by rw [h1]; norm_num,
    by rw [h2]; norm_num, by rw [Fin.sum_univ_four]; norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [h0, Fin.sum_univ_four]; norm_num
  · rw [h1]; norm_num
  · rw [h2]; norm_num

/-- Non-degenerate benchmark witness on `d = ![2, 3, 4, 5, 6, 7]`: the pipe-organ minimum,
monotone ordering, and `sigmaMaxPerm6` maximum are strictly separated (`372 < 392 < 456`). -/
theorem sigmaIrregularity_fin_six_strict_sep :
    let d : Fin 6 → ℕ := ![2, 3, 4, 5, 6, 7]
    IsValidSpineDeg d ∧ StrictMono d ∧ (caterpillarOfSpineDeg d).IsTree ∧
      (caterpillarOfSpineDeg d).IsCaterpillar ∧
      (caterpillarOfSpineDeg (d ∘ pipeOrganPerm 6)).sigmaIrregularity <
        (caterpillarOfSpineDeg d).sigmaIrregularity ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity <
        (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm6)).sigmaIrregularity := by
  have hd : IsValidSpineDeg (![2, 3, 4, 5, 6, 7] : Fin 6 → ℕ) :=
    isValidSpineDeg_of_two_le (by decide) fun i ↦ by fin_cases i <;> decide
  have hst : StrictMono (![2, 3, 4, 5, 6, 7] : Fin 6 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hvals := sigmaIrregularity_hy_sigma6_counterexample
  exact ⟨hd, hst, isTree_caterpillarOfSpineDeg _, isCaterpillar_caterpillarOfSpineDeg _,
    by linarith [hvals.2.1, hvals.2.2.2.1], by linarith [hvals.2.1, hvals.2.2.1]⟩

end SpineLengthSix

end Papers.arxiv_2503_12909
