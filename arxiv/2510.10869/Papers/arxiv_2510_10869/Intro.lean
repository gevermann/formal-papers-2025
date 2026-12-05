module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataly Brukhim, Ariel Bruner, Orit E. Raz,
   "A note on the distinct distances problem over finite fields", arXiv:2510.10869v1,
   https://arxiv.org/abs/2510.10869. Original paper copyright (c) 2025 Nataly Brukhim, Ariel
   Bruner, Orit E. Raz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.HammingDistance.Basic
public import PaperLib.Combinatorics.SetFamily.HammingDistance.XuGe
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Section 1: Xu--Ge Bound and Rainbow Distance Lower Bound

This module formalizes the Section 1 literature theorem of Xu and Ge (2020) and the elementary
rainbow distance lower bound from `arXiv:2510.10869` (`1-intro.tex`):

1. `Papers.arxiv_2510_10869.xu_ge_2020`: restatement of the Xu--Ge exponential-density Hamming
   distance lower bound over finite fields `F` with `4 ≤ Fintype.card F` (via
   `Finset.xu_ge_hammingDistSet`, proved unconditionally under standard Lean axioms).
2. `Papers.arxiv_2510_10869.xu_ge_2020_primePow`: prime-power specialization via `GaloisField`.
3. `Papers.arxiv_2510_10869.xu_ge_2020_posDist`: nonzero distance lower bound `α * n - 1`.
4. `Papers.arxiv_2510_10869.card_hammingDistSet_ge_choose_two_maxRainbowCard` and
   `Papers.arxiv_2510_10869.card_hammingPosDistSet_ge_choose_two_maxRainbowCard`: the Section 1
   inequality `|\Delta(S)| \ge \binom{\rho(S)}{2}` (proved under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2510_10869.xu_ge_2020`
* `Papers.arxiv_2510_10869.xu_ge_2020_primePow`
* `Papers.arxiv_2510_10869.xu_ge_2020_posDist`
* `Papers.arxiv_2510_10869.card_hammingDistSet_ge_choose_two_maxRainbowCard`
* `Papers.arxiv_2510_10869.card_hammingPosDistSet_ge_choose_two_maxRainbowCard`
* `Papers.arxiv_2510_10869.intro_domain_witness`

## Source correspondence

* `1-intro.tex:18-23` (Theorem 1, citing Xu and Ge, 2020): `xu_ge_2020`, `xu_ge_2020_primePow`,
  `xu_ge_2020_posDist`.
* `1-intro.tex:46-57` (rainbow set and `|\Delta(S)| \ge \binom{\rho(S)}{2}`):
  `card_hammingDistSet_ge_choose_two_maxRainbowCard`,
  `card_hammingPosDistSet_ge_choose_two_maxRainbowCard`.
-/

public section

namespace Papers.arxiv_2510_10869

open PaperLib

/-- The Xu--Ge Hamming distance set theorem (Xu and Ge, 2020): for every `α ∈ (0, 1)`, there
exists `β ∈ (0, 1)` such that every subset `S ⊆ Fin n → F` over a finite field `F` with
`4 ≤ Fintype.card F` satisfying `|S| ≥ |F|^(β * n)` spans at least `α * n` Hamming distances. -/
theorem xu_ge_2020 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], 4 ≤ Fintype.card F →
        ∀ (n : ℕ) (S : Finset (Fin n → F)),
          (Fintype.card F : ℝ) ^ (β * n) ≤ (S.card : ℝ) →
            α * n ≤ ((Finset.hammingDistSet S).card : ℝ) :=
  Finset.xu_ge_hammingDistSet hα0 hα1

/-- Prime-power realization of `xu_ge_2020`: for every `α ∈ (0, 1)`, there exists `β ∈ (0, 1)`
such that every prime power `q ≥ 4` is realized by a finite field `F` of cardinality `q` satisfying
the Xu--Ge lower bound on `Fin n → F`. -/
theorem xu_ge_2020_primePow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (q : ℕ), IsPrimePow q → 4 ≤ q →
        ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
          Fintype.card F = q ∧
          ∀ (n : ℕ) (S : Finset (Fin n → F)),
            (q : ℝ) ^ (β * n) ≤ (S.card : ℝ) →
              α * n ≤ ((Finset.hammingDistSet S).card : ℝ) := by
  obtain ⟨β, hβ0, hβ1, h⟩ := xu_ge_2020 hα0 hα1
  refine ⟨β, hβ0, hβ1, fun q hq hq4 ↦ ?_⟩
  obtain ⟨p, k, hp, hk_pos, hpk⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  classical
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk_pos.ne', hpk]
  have hqF : 4 ≤ Fintype.card (GaloisField p k) := hcard ▸ hq4
  refine ⟨GaloisField p k, inferInstance, inferInstance, inferInstance, hcard, fun n S hS ↦ ?_⟩
  exact h (GaloisField p k) hqF n S (hcard ▸ hS)

/-- Positive-distance version of `xu_ge_2020`: under the same hypotheses,
`|(Finset.hammingPosDistSet S)| ≥ α * n - 1`. -/
theorem xu_ge_2020_posDist {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], 4 ≤ Fintype.card F →
        ∀ (n : ℕ) (S : Finset (Fin n → F)),
          (Fintype.card F : ℝ) ^ (β * n) ≤ (S.card : ℝ) →
            α * n - 1 ≤ ((Finset.hammingPosDistSet S).card : ℝ) := by
  obtain ⟨β, hβ0, hβ1, h⟩ := Finset.xu_ge_hammingPosDistSet hα0 hα1
  refine ⟨β, hβ0, hβ1, ?_⟩
  intro F _ _ _ hq n S hS
  exact (h F hq n S hS).2

/-- Elementary rainbow distance lower bound: any finite subset `S ⊆ ∀ i, β i` spans at least
`(Finset.maxRainbowCard S).choose 2` distinct Hamming distances. -/
theorem card_hammingDistSet_ge_choose_two_maxRainbowCard {ι : Type*} {β : ι → Type*}
    [Fintype ι] [∀ i, DecidableEq (β i)] (S : Finset (∀ i, β i)) :
    (Finset.maxRainbowCard S).choose 2 ≤ (Finset.hammingDistSet S).card := by
  obtain ⟨R, hRS, hR, hcard⟩ := Finset.exists_isRainbow_subset_card_eq_maxRainbowCard S
  rw [← hcard]
  exact hR.card_choose_two_le_card_hammingDistSet.trans
    (Finset.card_le_card (Finset.hammingDistSet_mono hRS))

/-- Positive-distance form of the rainbow lower bound: any finite subset `S ⊆ ∀ i, β i` spans at
least `(Finset.maxRainbowCard S).choose 2` distinct nonzero Hamming distances. -/
theorem card_hammingPosDistSet_ge_choose_two_maxRainbowCard {ι : Type*} {β : ι → Type*}
    [Fintype ι] [∀ i, DecidableEq (β i)] (S : Finset (∀ i, β i)) :
    (Finset.maxRainbowCard S).choose 2 ≤ (Finset.hammingPosDistSet S).card := by
  obtain ⟨R, hRS, hR, hcard⟩ := Finset.exists_isRainbow_subset_card_eq_maxRainbowCard S
  rw [← hcard]
  exact hR.card_choose_two_le_card_hammingPosDistSet.trans
    (Finset.card_le_card (Finset.hammingPosDistSet_mono hRS))

/-- Joint domain sanity check for Section 1 (proved under standard Lean axioms): `GaloisField 2 2`
satisfies `4 ≤ Nat.card F`, and on `Fin 3 → ZMod 2` the extremal rainbow size `3` satisfies
`3.choose 2 ≤ #(hammingDistSet univ)`. -/
theorem intro_domain_witness :
    IsPrimePow 4 ∧ Nat.card (GaloisField 2 2) = 4 ∧
      (Finset.maxRainbowCard (Finset.univ : Finset (Fin 3 → ZMod 2))).choose 2 ≤
        (Finset.hammingDistSet (Finset.univ : Finset (Fin 3 → ZMod 2))).card := by
  have h4 : IsPrimePow 4 := (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by omega, by norm_num⟩
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by omega)
  refine ⟨h4, hcard, ?_⟩
  exact card_hammingDistSet_ge_choose_two_maxRainbowCard _

end Papers.arxiv_2510_10869
