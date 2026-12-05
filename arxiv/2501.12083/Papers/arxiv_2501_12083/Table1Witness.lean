module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Sherry H. F. Yan, "Further
   results on $r$-Euler-Mahonian statistics", arXiv:2501.12083,
   https://arxiv.org/abs/2501.12083v1, DOI: https://doi.org/10.1016/j.aam.2025.102882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12083.GammaProofs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Table 1 Enumeration and Boundary Witness for `arxiv-2501.12083`

This module provides concrete verification witnesses for Kaimei Huang and Sherry H. F. Yan,
*Further results on $r$-Euler-Mahonian statistics* (`arXiv:2501.12083v1`), under standard Lean
axioms:

1. **Table 1 (`main.tex:219--262`)**: exact row-by-row enumeration of `(rDescentCount 3,
   rMajorIndex 3)` and `(gGapLevelExcedanceCount 2 2, gGapLevelDenert 2 4)` across all 24
   permutations in `Equiv.Perm (Fin 4)` (`table1_all_rows`), together with the resulting equality
   of bivariate generating polynomials (`table1_bivariate_poly`).
2. **Lemma 3.8 / 3.9 boundary witness (`main.tex:1216--1217, 1229, 1262`)**: explicit witness on
   `Equiv.Perm (Fin 2)` with `g = 1, ℓ = 2` (`gammaAt_level_eq_boundary_witness`) showing that
   `(π x).val + 1 = ℓ` and `(τ' L[j]).val + 1 = ℓ` occur at equality, refuting the strict `> ℓ`
   wording while confirming improperness (`¬ IsProperPerm 1 2 τ'` and `InPermSet3 1 2 _ τ'`).

## Main declarations

* `table1_all_rows`: exact `(3des, 3maj)` and `(2exc_2, 2den_4)` pairs for all 24 permutations in
  `Perm (Fin 4)` together with exhaustiveness.
* `table1_bivariate_poly`: bivariate generating polynomial identity for `n = 4, r = 3, g = 2, ℓ = 2`
  over any commutative semiring `R`.
* `gammaAt_level_eq_boundary_witness`: concrete `g = 1, ℓ = 2` boundary witness for Lemmas 3.8
  and 3.9 at `(π x).val + 1 = 2` and `(τ' L[j]).val + 1 = 2`.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L219--262: Table 1 and bivariate polynomial on $\mathfrak{S}_4$.
  - L1216--1217, L1229, L1262: strict `> \ell`
    inequality remark in Lemma 3.8 / Lemma 3.9.

## Formalization Notes

In `main.tex` L1217, L1229, and L1262, the proof text writes $\tau'_{r_k} > \ell$ and
$\tau_{c_{k'}} > \ell$ (via $\pi_x > \ell$). At $g = 1, \ell = 2, \pi = 21 \in \mathfrak{S}_2,
x = 1$ (`0` in 0-indexed coordinates), $\pi_x = 2 = \ell$ and $\tau'_{r_0} = 2 = \ell$
(`gammaAt_level_eq_boundary_witness`), refuting the strict `> \ell` wording while confirming the
intended weak bound `ℓ ≤ (τ' L[j]).val + 1` and `¬ IsProperPerm 1 2 τ'`.
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

section Table1

private lemma eval_table1_row (σ : Perm (Fin 4)) (d m e den : ℕ)
    (h : σ.rDescentCount 3 = d ∧
      (∑ i ∈ σ.rDescentSet 3, ((i : ℕ) + 1)) +
        ((Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          p.1 < p.2 ∧ σ p.2 < σ p.1).filter fun p ↦
          (σ p.1).val < (σ p.2).val + 3).card = m ∧
      σ.gGapLevelExcedanceCount 2 2 = e ∧
      (∑ i ∈ σ.gGapLevelExcedanceLetterPos 2 4, ((i : ℕ) + 2)) +
        ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p ↦
          p.1 < p.2 ∧ p.1 ∈ σ.gGapLevelExcedanceLetterPos 2 4 ∧
            p.2 ∈ σ.gGapLevelExcedanceLetterPos 2 4 ∧ σ p.2 < σ p.1).card +
        ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p ↦
          p.1 < p.2 ∧ p.1 ∉ σ.gGapLevelExcedanceLetterPos 2 4 ∧
            p.2 ∉ σ.gGapLevelExcedanceLetterPos 2 4 ∧ σ p.2 < σ p.1).card = den) :
    σ.rDescentCount 3 = d ∧ σ.rMajorIndex 3 = m ∧
      σ.gGapLevelExcedanceCount 2 2 = e ∧ σ.gGapLevelDenert 2 4 = den := by
  refine ⟨h.1, ?_, h.2.2.1, ?_⟩
  · rw [Perm.rMajorIndex_def, Perm.rInversions_def, Perm.inversionsSet_def,
      Finset.inversions_univ]
    exact h.2.1
  · rw [Perm.gGapLevelDenert_eq_sum_add_wordInvCount, wordInvCount_gapLevelExcWord_eq_card,
      wordInvCount_gapLevelNexcWord_eq_card]
    exact h.2.2.2

private def table1Perms : List (Perm (Fin 4)) :=
  [ Equiv.mk ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide),
    Equiv.mk ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide),
    Equiv.mk ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide),
    Equiv.mk ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide),
    Equiv.mk ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide),
    Equiv.mk ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide),
    Equiv.mk ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    Equiv.mk ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide),
    Equiv.mk ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide),
    Equiv.mk ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
    Equiv.mk ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide),
    Equiv.mk ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide),
    Equiv.mk ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide),
    Equiv.mk ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide),
    Equiv.mk ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide),
    Equiv.mk ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide),
    Equiv.mk ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide),
    Equiv.mk ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide),
    Equiv.mk ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    Equiv.mk ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide),
    Equiv.mk ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide),
    Equiv.mk ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide),
    Equiv.mk ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide),
    Equiv.mk ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide) ]

private lemma table1Perms_nodup : table1Perms.Nodup := by decide

private lemma table1Perms_toFinset : table1Perms.toFinset = Finset.univ :=
  Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup table1Perms_nodup, Fintype.card_perm, Fintype.card_fin]
    decide)

/-- Exact values of `(3des, 3maj)` and `(2exc_2, 2den_4)` for all 24 permutations in
`Perm (Fin 4)` (Table 1 of `main.tex`), together with exhaustiveness over `Perm (Fin 4)`. -/
theorem table1_all_rows :
    let σ₁₂₃₄ : Perm (Fin 4) := Equiv.mk ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)
    let σ₁₂₄₃ : Perm (Fin 4) := Equiv.mk ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)
    let σ₁₃₂₄ : Perm (Fin 4) := Equiv.mk ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)
    let σ₁₃₄₂ : Perm (Fin 4) := Equiv.mk ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)
    let σ₁₄₂₃ : Perm (Fin 4) := Equiv.mk ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)
    let σ₁₄₃₂ : Perm (Fin 4) := Equiv.mk ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)
    let σ₂₁₃₄ : Perm (Fin 4) := Equiv.mk ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)
    let σ₂₁₄₃ : Perm (Fin 4) := Equiv.mk ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)
    let σ₂₃₁₄ : Perm (Fin 4) := Equiv.mk ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide)
    let σ₂₃₄₁ : Perm (Fin 4) := Equiv.mk ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)
    let σ₂₄₁₃ : Perm (Fin 4) := Equiv.mk ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide)
    let σ₂₄₃₁ : Perm (Fin 4) := Equiv.mk ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide)
    let σ₃₁₂₄ : Perm (Fin 4) := Equiv.mk ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide)
    let σ₃₁₄₂ : Perm (Fin 4) := Equiv.mk ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide)
    let σ₃₂₁₄ : Perm (Fin 4) := Equiv.mk ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide)
    let σ₃₂₄₁ : Perm (Fin 4) := Equiv.mk ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)
    let σ₃₄₁₂ : Perm (Fin 4) := Equiv.mk ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)
    let σ₃₄₂₁ : Perm (Fin 4) := Equiv.mk ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide)
    let σ₄₁₂₃ : Perm (Fin 4) := Equiv.mk ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide)
    let σ₄₁₃₂ : Perm (Fin 4) := Equiv.mk ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)
    let σ₄₂₁₃ : Perm (Fin 4) := Equiv.mk ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)
    let σ₄₂₃₁ : Perm (Fin 4) := Equiv.mk ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)
    let σ₄₃₁₂ : Perm (Fin 4) := Equiv.mk ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)
    let σ₄₃₂₁ : Perm (Fin 4) := Equiv.mk ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)
    (σ₁₂₃₄.rDescentCount 3 = 0 ∧ σ₁₂₃₄.rMajorIndex 3 = 0 ∧
      σ₁₂₃₄.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₁₂₃₄.gGapLevelDenert 2 4 = 0) ∧
    (σ₁₂₄₃.rDescentCount 3 = 0 ∧ σ₁₂₄₃.rMajorIndex 3 = 1 ∧
      σ₁₂₄₃.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₁₂₄₃.gGapLevelDenert 2 4 = 1) ∧
    (σ₁₃₂₄.rDescentCount 3 = 0 ∧ σ₁₃₂₄.rMajorIndex 3 = 1 ∧
      σ₁₃₂₄.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₁₃₂₄.gGapLevelDenert 2 4 = 1) ∧
    (σ₁₃₄₂.rDescentCount 3 = 0 ∧ σ₁₃₄₂.rMajorIndex 3 = 2 ∧
      σ₁₃₄₂.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₁₃₄₂.gGapLevelDenert 2 4 = 2) ∧
    (σ₁₄₂₃.rDescentCount 3 = 0 ∧ σ₁₄₂₃.rMajorIndex 3 = 2 ∧
      σ₁₄₂₃.gGapLevelExcedanceCount 2 2 = 1 ∧ σ₁₄₂₃.gGapLevelDenert 2 4 = 3) ∧
    (σ₁₄₃₂.rDescentCount 3 = 0 ∧ σ₁₄₃₂.rMajorIndex 3 = 3 ∧
      σ₁₄₃₂.gGapLevelExcedanceCount 2 2 = 1 ∧ σ₁₄₃₂.gGapLevelDenert 2 4 = 4) ∧
    (σ₂₁₃₄.rDescentCount 3 = 0 ∧ σ₂₁₃₄.rMajorIndex 3 = 1 ∧
      σ₂₁₃₄.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₂₁₃₄.gGapLevelDenert 2 4 = 1) ∧
    (σ₂₁₄₃.rDescentCount 3 = 0 ∧ σ₂₁₄₃.rMajorIndex 3 = 2 ∧
      σ₂₁₄₃.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₂₁₄₃.gGapLevelDenert 2 4 = 2) ∧
    (σ₂₃₁₄.rDescentCount 3 = 0 ∧ σ₂₃₁₄.rMajorIndex 3 = 2 ∧
      σ₂₃₁₄.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₂₃₁₄.gGapLevelDenert 2 4 = 2) ∧
    (σ₂₃₄₁.rDescentCount 3 = 1 ∧ σ₂₃₄₁.rMajorIndex 3 = 5 ∧
      σ₂₃₄₁.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₂₃₄₁.gGapLevelDenert 2 4 = 3) ∧
    (σ₂₄₁₃.rDescentCount 3 = 1 ∧ σ₂₄₁₃.rMajorIndex 3 = 4 ∧
      σ₂₄₁₃.gGapLevelExcedanceCount 2 2 = 1 ∧ σ₂₄₁₃.gGapLevelDenert 2 4 = 4) ∧
    (σ₂₄₃₁.rDescentCount 3 = 0 ∧ σ₂₄₃₁.rMajorIndex 3 = 3 ∧
      σ₂₄₃₁.gGapLevelExcedanceCount 2 2 = 1 ∧ σ₂₄₃₁.gGapLevelDenert 2 4 = 5) ∧
    (σ₃₁₂₄.rDescentCount 3 = 0 ∧ σ₃₁₂₄.rMajorIndex 3 = 2 ∧
      σ₃₁₂₄.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₃₁₂₄.gGapLevelDenert 2 4 = 2) ∧
    (σ₃₁₄₂.rDescentCount 3 = 0 ∧ σ₃₁₄₂.rMajorIndex 3 = 3 ∧
      σ₃₁₄₂.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₃₁₄₂.gGapLevelDenert 2 4 = 3) ∧
    (σ₃₂₁₄.rDescentCount 3 = 0 ∧ σ₃₂₁₄.rMajorIndex 3 = 3 ∧
      σ₃₂₁₄.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₃₂₁₄.gGapLevelDenert 2 4 = 3) ∧
    (σ₃₂₄₁.rDescentCount 3 = 1 ∧ σ₃₂₄₁.rMajorIndex 3 = 6 ∧
      σ₃₂₄₁.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₃₂₄₁.gGapLevelDenert 2 4 = 4) ∧
    (σ₃₄₁₂.rDescentCount 3 = 1 ∧ σ₃₄₁₂.rMajorIndex 3 = 5 ∧
      σ₃₄₁₂.gGapLevelExcedanceCount 2 2 = 1 ∧ σ₃₄₁₂.gGapLevelDenert 2 4 = 5) ∧
    (σ₃₄₂₁.rDescentCount 3 = 0 ∧ σ₃₄₂₁.rMajorIndex 3 = 4 ∧
      σ₃₄₂₁.gGapLevelExcedanceCount 2 2 = 1 ∧ σ₃₄₂₁.gGapLevelDenert 2 4 = 6) ∧
    (σ₄₁₂₃.rDescentCount 3 = 1 ∧ σ₄₁₂₃.rMajorIndex 3 = 3 ∧
      σ₄₁₂₃.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₄₁₂₃.gGapLevelDenert 2 4 = 2) ∧
    (σ₄₁₃₂.rDescentCount 3 = 1 ∧ σ₄₁₃₂.rMajorIndex 3 = 4 ∧
      σ₄₁₃₂.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₄₁₃₂.gGapLevelDenert 2 4 = 3) ∧
    (σ₄₂₁₃.rDescentCount 3 = 0 ∧ σ₄₂₁₃.rMajorIndex 3 = 3 ∧
      σ₄₂₁₃.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₄₂₁₃.gGapLevelDenert 2 4 = 3) ∧
    (σ₄₂₃₁.rDescentCount 3 = 0 ∧ σ₄₂₃₁.rMajorIndex 3 = 4 ∧
      σ₄₂₃₁.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₄₂₃₁.gGapLevelDenert 2 4 = 4) ∧
    (σ₄₃₁₂.rDescentCount 3 = 0 ∧ σ₄₃₁₂.rMajorIndex 3 = 4 ∧
      σ₄₃₁₂.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₄₃₁₂.gGapLevelDenert 2 4 = 4) ∧
    (σ₄₃₂₁.rDescentCount 3 = 0 ∧ σ₄₃₂₁.rMajorIndex 3 = 5 ∧
      σ₄₃₂₁.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₄₃₂₁.gGapLevelDenert 2 4 = 5) ∧
    (∀ σ : Perm (Fin 4), σ ∈ [σ₁₂₃₄, σ₁₂₄₃, σ₁₃₂₄, σ₁₃₄₂, σ₁₄₂₃, σ₁₄₃₂,
      σ₂₁₃₄, σ₂₁₄₃, σ₂₃₁₄, σ₂₃₄₁, σ₂₄₁₃, σ₂₄₃₁,
      σ₃₁₂₄, σ₃₁₄₂, σ₃₂₁₄, σ₃₂₄₁, σ₃₄₁₂, σ₃₄₂₁,
      σ₄₁₂₃, σ₄₁₃₂, σ₄₂₁₃, σ₄₂₃₁, σ₄₃₁₂, σ₄₃₂₁]) := by
  intro σ₁₂₃₄ σ₁₂₄₃ σ₁₃₂₄ σ₁₃₄₂ σ₁₄₂₃ σ₁₄₃₂ σ₂₁₃₄ σ₂₁₄₃ σ₂₃₁₄ σ₂₃₄₁ σ₂₄₁₃ σ₂₄₃₁
    σ₃₁₂₄ σ₃₁₄₂ σ₃₂₁₄ σ₃₂₄₁ σ₃₄₁₂ σ₃₄₂₁ σ₄₁₂₃ σ₄₁₃₂ σ₄₂₁₃ σ₄₂₃₁ σ₄₃₁₂ σ₄₃₂₁
  refine ⟨eval_table1_row _ 0 0 0 0 (by decide), eval_table1_row _ 0 1 0 1 (by decide),
    eval_table1_row _ 0 1 0 1 (by decide), eval_table1_row _ 0 2 0 2 (by decide),
    eval_table1_row _ 0 2 1 3 (by decide), eval_table1_row _ 0 3 1 4 (by decide),
    eval_table1_row _ 0 1 0 1 (by decide), eval_table1_row _ 0 2 0 2 (by decide),
    eval_table1_row _ 0 2 0 2 (by decide), eval_table1_row _ 1 5 0 3 (by decide),
    eval_table1_row _ 1 4 1 4 (by decide), eval_table1_row _ 0 3 1 5 (by decide),
    eval_table1_row _ 0 2 0 2 (by decide), eval_table1_row _ 0 3 0 3 (by decide),
    eval_table1_row _ 0 3 0 3 (by decide), eval_table1_row _ 1 6 0 4 (by decide),
    eval_table1_row _ 1 5 1 5 (by decide), eval_table1_row _ 0 4 1 6 (by decide),
    eval_table1_row _ 1 3 0 2 (by decide), eval_table1_row _ 1 4 0 3 (by decide),
    eval_table1_row _ 0 3 0 3 (by decide), eval_table1_row _ 0 4 0 4 (by decide),
    eval_table1_row _ 0 4 0 4 (by decide), eval_table1_row _ 0 5 0 5 (by decide), ?_⟩
  intro σ
  exact List.mem_toFinset.mp (table1Perms_toFinset.symm ▸ Finset.mem_univ σ)

/-- Bivariate generating-polynomial identity for `(3des, 3maj)` and `(2exc_2, 2den_4)` on
`Perm (Fin 4)` (`main.tex:220--223`). -/
theorem table1_bivariate_poly {R : Type*} [CommSemiring R] (t q : R) :
    ∑ σ : Perm (Fin 4), t ^ σ.rDescentCount 3 * q ^ σ.rMajorIndex 3 =
      1 + 3 * q + 5 * q ^ 2 + 5 * q ^ 3 + 3 * q ^ 4 + q ^ 5 +
        t * q ^ 3 + 2 * t * q ^ 4 + 2 * t * q ^ 5 + t * q ^ 6 ∧
    ∑ σ : Perm (Fin 4), t ^ σ.gGapLevelExcedanceCount 2 2 * q ^ σ.gGapLevelDenert 2 4 =
      1 + 3 * q + 5 * q ^ 2 + 5 * q ^ 3 + 3 * q ^ 4 + q ^ 5 +
        t * q ^ 3 + 2 * t * q ^ 4 + 2 * t * q ^ 5 + t * q ^ 6 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12,
    r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, _⟩ := table1_all_rows
  constructor
  · rw [← table1Perms_toFinset, List.sum_toFinset _ table1Perms_nodup]
    simp only [table1Perms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [r1.1, r1.2.1, r2.1, r2.2.1, r3.1, r3.2.1, r4.1, r4.2.1,
      r5.1, r5.2.1, r6.1, r6.2.1, r7.1, r7.2.1, r8.1, r8.2.1,
      r9.1, r9.2.1, r10.1, r10.2.1, r11.1, r11.2.1, r12.1, r12.2.1,
      r13.1, r13.2.1, r14.1, r14.2.1, r15.1, r15.2.1, r16.1, r16.2.1,
      r17.1, r17.2.1, r18.1, r18.2.1, r19.1, r19.2.1, r20.1, r20.2.1,
      r21.1, r21.2.1, r22.1, r22.2.1, r23.1, r23.2.1, r24.1, r24.2.1]
    ring
  · rw [← table1Perms_toFinset, List.sum_toFinset _ table1Perms_nodup]
    simp only [table1Perms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [r1.2.2.1, r1.2.2.2, r2.2.2.1, r2.2.2.2, r3.2.2.1, r3.2.2.2, r4.2.2.1, r4.2.2.2,
      r5.2.2.1, r5.2.2.2, r6.2.2.1, r6.2.2.2, r7.2.2.1, r7.2.2.2, r8.2.2.1, r8.2.2.2,
      r9.2.2.1, r9.2.2.2, r10.2.2.1, r10.2.2.2, r11.2.2.1, r11.2.2.2, r12.2.2.1, r12.2.2.2,
      r13.2.2.1, r13.2.2.2, r14.2.2.1, r14.2.2.2, r15.2.2.1, r15.2.2.2, r16.2.2.1, r16.2.2.2,
      r17.2.2.1, r17.2.2.2, r18.2.2.1, r18.2.2.2, r19.2.2.1, r19.2.2.2, r20.2.2.1, r20.2.2.2,
      r21.2.2.1, r21.2.2.2, r22.2.2.1, r22.2.2.2, r23.2.2.1, r23.2.2.2, r24.2.2.1, r24.2.2.2]
    ring

end Table1

section BoundaryWitness

/-- Explicit boundary witness for Lemmas 3.8 and 3.9 (`main.tex:1216--1217, 1229, 1262`):
for `π = Equiv.swap 0 1 : Perm (Fin 2)` (1-indexed `21`), `g = 1, ℓ = 2`, and `x = 0`
(1-indexed `1`), we have `x ∈ prefixC π 1 2` with `(π x).val + 1 = 2` (so `π_x = ℓ`, not `> ℓ`),
and `τ' = gammaAt π 1 2 _ _ x hx` lies in `InPermSet3 1 2 _ τ'` (`¬ IsProperPerm 1 2 τ'`) with
witness `j < L.length` realizing the boundary equality `(τ' L[j]).val + 1 = 2`. -/
theorem gammaAt_level_eq_boundary_witness :
    let π : Perm (Fin 2) := Equiv.swap 0 1
    let x : Fin 2 := 0
    ∃ hx : x ∈ prefixC π 1 2,
      let τ' := gammaAt π 1 2 le_rfl (by decide) x hx
      (π x).val + 1 = 2 ∧
      ¬ IsProperPerm 1 2 τ' ∧
      InPermSet3 1 2 (by decide) τ' ∧
      ∀ hne : (leftExcpSet 1 2 τ').Nonempty,
        let x' := maxLeftExcpPos 1 2 τ' hne
        let L := betweenNexcpDesc 1 2 τ' x'
        ∃ (j : ℕ) (hj : j < L.length),
          let nextPos : Fin 3 := if h : j + 1 < L.length then L[j + 1] else x'
          (τ' (L[j]'hj)).val + 1 = 2 ∧
          nextPos.val + 1 ≤ (τ' (L[j]'hj)).val ∧
          ¬ ((τ' (L[j]'hj)).val + 1 < 2 ∨ (τ' (L[j]'hj)).val < nextPos.val + 1) := by
  intro π x
  have hπ0 : π 0 = 1 := by decide
  have hx : x ∈ prefixC π 1 2 := by
    rw [mem_prefixC_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff]
    simp only [x, hπ0]
    decide
  refine ⟨hx, ?_⟩
  intro τ'
  have hπ1 : π 1 = 0 := by decide
  have hI : gammaIList π 1 2 x = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro i hi
    rw [mem_gammaIList_iff] at hi
    have h0 : (π x).val = 1 := by simp [x, hπ0]
    omega
  have hnotExcp : ∀ i : Fin 2, i ∉ π.gGapLevelExcedanceLetterPos 1 3 := fun i hi ↦ by
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi
    have hlt := (π i).isLt
    omega
  let θ := gammaStep2 π 1 2 le_rfl (by decide) x hx
  have hθ1 : θ 1 = 1 := by
    have h := gammaStep2_apply_Iext_val π le_rfl (by decide) hx (r := 0) (Nat.zero_lt_succ _)
    dsimp only at h
    rw [List.getElem_cons_zero] at h
    have hlen : ¬ 0 < (gammaIList π 1 2 x).length := by rw [hI]; decide
    rw [dite_eq_right hlen] at h
    simpa [θ, x, hπ0] using h
  have hθ2 : θ 2 = 0 := by
    have h := gammaStep2_apply_succ π le_rfl (by decide) hx (i := (1 : Fin 2)) (by decide)
    rw [shiftAddLevelVal_of_not_excp π 1 2 (hnotExcp 1)] at h
    simpa [θ, hπ1] using h
  have hτ'1 : τ' 1 = 1 := by
    have h := gammaAt_apply_of_ge π le_rfl (by decide) hx (z := (1 : Fin 3)) (by decide)
    exact h.trans hθ1
  have hτ'2 : τ' 2 = 0 := by
    have h := gammaAt_apply_of_ge π le_rfl (by decide) hx (z := (2 : Fin 3)) (by decide)
    exact h.trans hθ2
  have hτ'0 : τ' 0 = 2 := by
    have hinj := τ'.injective
    have hcases : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := fun y ↦ by fin_cases y <;> simp
    rcases hcases (τ' 0) with h0 | h1 | h2
    · exact absurd (hinj (h0.trans hτ'2.symm)) (by decide)
    · exact absurd (hinj (h1.trans hτ'1.symm)) (by decide)
    · exact h2
  have hτ'_eq : τ' = Equiv.swap (0 : Fin 3) 2 := by
    ext i
    fin_cases i
    · change (τ' 0).val = ((Equiv.swap (0 : Fin 3) 2) 0).val; rw [hτ'0]; decide
    · change (τ' 1).val = ((Equiv.swap (0 : Fin 3) 2) 1).val; rw [hτ'1]; decide
    · change (τ' 2).val = ((Equiv.swap (0 : Fin 3) 2) 2).val; rw [hτ'2]; decide
  have hwit : ∀ hne : (leftExcpSet 1 2 τ').Nonempty,
      let x' := maxLeftExcpPos 1 2 τ' hne
      let L := betweenNexcpDesc 1 2 τ' x'
      ∃ (j : ℕ) (hj : j < L.length),
        let nextPos : Fin 3 := if h : j + 1 < L.length then L[j + 1] else x'
        (τ' (L[j]'hj)).val + 1 = 2 ∧
        nextPos.val + 1 ≤ (τ' (L[j]'hj)).val ∧
        ¬ ((τ' (L[j]'hj)).val + 1 < 2 ∨ (τ' (L[j]'hj)).val < nextPos.val + 1) := by
    intro hne x' L
    have hx'_mem : x' ∈ leftExcpSet 1 2 τ' := maxLeftExcpPos_mem 1 2 τ' hne
    have hx'_eq : x' = 0 := by
      rw [hτ'_eq] at hx'_mem
      have hset : leftExcpSet 1 2 (Equiv.swap (0 : Fin 3) 2) = {0} := by
        ext i
        rw [mem_leftExcpSet_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff, Finset.mem_singleton]
        fin_cases i <;> decide
      rw [hset, Finset.mem_singleton] at hx'_mem
      exact hx'_mem
    have hL_eq : L = [1] := by
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
          (0 : Fin 3).val < i.val ∧ i.val ≤ 2 - 1 ∧
            i ∉ (Equiv.swap (0 : Fin 3) 2).gGapLevelExcedanceLetterPos 1 2) = {1} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Perm.mem_gGapLevelExcedanceLetterPos_iff, Finset.mem_singleton]
        fin_cases i <;> decide
      dsimp only [L]
      rw [hx'_eq, hτ'_eq, betweenNexcpDesc_def, hfilt, Finset.sort_singleton]
      rfl
    have hlen : L.length = 1 := by rw [hL_eq]; rfl
    have hj : 0 < L.length := by omega
    refine ⟨0, hj, ?_⟩
    have hL0 : L[0]'hj = 1 := by simp [hL_eq]
    have hnext : (if h : 0 + 1 < L.length then L[0 + 1] else x') = 0 := by
      rw [dite_eq_right (by omega), hx'_eq]
    dsimp only
    rw [hnext, hL0, hτ'1]
    decide
  have hnot_prop : ¬ IsProperPerm 1 2 τ' := by
    rw [isProperPerm_iff]
    rintro ⟨hne, hprop⟩
    obtain ⟨j, hj, _, _, hbad⟩ := hwit hne
    exact hbad (hprop j hj)
  have hS3 : InPermSet3 1 2 (by decide) τ' := by
    rw [inPermSet3_iff, hτ'_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [inPermSet_iff]
      intro z hz hgf
      rw [Perm.isGapLevelGrandeFixedAt_iff] at hgf
      have hval : (Equiv.swap (0 : Fin 3) 2 z).val + 1 < 3 := by
        fin_cases z
        · exact absurd hz (by decide)
        · decide
        · decide
      rcases hgf with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
      · omega
      · omega
      · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at h3; omega
    · rw [inPermSet1_iff]
      rintro ⟨_, hge⟩
      exact absurd hge (by decide)
    · rw [← hτ'_eq]; exact hnot_prop
  refine ⟨by simp [x, hπ0], hnot_prop, hS3, hwit⟩

end BoundaryWitness

end Papers.arxiv_2501_12083
