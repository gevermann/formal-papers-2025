module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiao, "Remark on a determinant
   involving prime numbers", arXiv:2512.20684 (v1), https://arxiv.org/abs/2512.20684v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2512_20684.RankOneDeterminant

import Mathlib.Data.Nat.PrimeFin

/-!
# Determinant of the Prime-Diagonal All-Ones Matrix

This module formalizes the Corollary and concrete values (OEIS A067549) from Huan Xiao,
*Remark on a determinant involving prime numbers* (`arXiv:2512.20684v1`).

## Main declarations

* `Papers.arxiv_2512_20684.primeDiagOnes`: the `n × n` matrix whose diagonal entries are the
  first `n` prime numbers `p₁ = 2, p₂ = 3, …, pₙ` (`Nat.nth Nat.Prime i`) and whose
  off-diagonal entries are `1`.
* `Papers.arxiv_2512_20684.primeDet`: the determinant `Dₙ` of `primeDiagOnes n R`.
* `Papers.arxiv_2512_20684.primeDet_eq_one_add_sum_inv_mul_prod`: the main Corollary, proving
  `Dₙ = (1 + ∑ k, (pₖ - 1)⁻¹) * ∏ k, (pₖ - 1)` over any characteristic-zero field `K`.
* `Papers.arxiv_2512_20684.primeDet_eq_prod_add_sum_erase`: division-free formula for `Dₙ`
  over any commutative ring `R`.
* `Papers.arxiv_2512_20684.primeDet_succ`: recurrence `Dₙ₊₁ = (pₙ₊₁ - 1) Dₙ + ∏ k < n, (pₖ - 1)`.
* `Papers.arxiv_2512_20684.primeDet_one` through `Papers.arxiv_2512_20684.primeDet_six`:
  exact evaluation of the first six terms `2, 5, 22, 140, 1448, 17856` (OEIS A067549).

## Source correspondence

* `Remark_on_a_determinant_involving_prime_numbers.tex`
  (`arXiv:2512.20684v1`):
  - Lines 48–56 (Definition of `Dₙ`): `primeDiagOnes`, `primeDet`
  - Line 57 (OEIS A067549 values `2, 5, 22, 140, 1448, 17856`): `primeDet_one`, `primeDet_two`,
    `primeDet_three`, `primeDet_four`, `primeDet_five`, `primeDet_six`
  - Line 58 (Recurrence relation on `Dₙ`): `primeDet_succ`
  - Lines 104–114 (Corollary, eq. `(0.5)`): `primeDiagOnes_eq_onesAddDiag`,
    `primeDet_eq_one_add_sum_inv_mul_prod`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_20684

public section

section Definitions

/-- The `n × n` matrix whose diagonal entries are the first `n` prime numbers
`Nat.nth Nat.Prime i` (`i : Fin n`, starting at `Nat.nth Nat.Prime 0 = 2`) and whose
off-diagonal entries are `1`. -/
@[expose]
noncomputable def primeDiagOnes (n : ℕ) (R : Type*) [Ring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ if i = j then (Nat.nth Nat.Prime i : R) else 1

theorem primeDiagOnes_def (n : ℕ) (R : Type*) [Ring R] :
    primeDiagOnes n R =
      Matrix.of fun (i j : Fin n) ↦ if i = j then (Nat.nth Nat.Prime i : R) else 1 :=
  rfl

@[simp, grind =]
theorem primeDiagOnes_apply {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) :
    primeDiagOnes n R i j = if i = j then (Nat.nth Nat.Prime i : R) else 1 :=
  rfl

/-- The determinant `Dₙ` of the `n × n` matrix with the first `n` prime numbers on the diagonal
and `1` in all off-diagonal positions. -/
@[expose]
noncomputable def primeDet (n : ℕ) (R : Type*) [CommRing R] : R :=
  (primeDiagOnes n R).det

theorem primeDet_def (n : ℕ) (R : Type*) [CommRing R] :
    primeDet n R = (primeDiagOnes n R).det :=
  rfl

end Definitions

section MainCorollary

/-- Writing `pₖ = 1 + (pₖ - 1)` identifies `primeDiagOnes n R` with `onesAddDiag` evaluated at
`aₖ = pₖ - 1`. -/
theorem primeDiagOnes_eq_onesAddDiag (n : ℕ) (R : Type*) [CommRing R] :
    primeDiagOnes n R = onesAddDiag (fun k : Fin n ↦ (Nat.nth Nat.Prime k : R) - 1) := by
  ext i j
  simp only [primeDiagOnes_apply, onesAddDiag_apply]
  split_ifs <;> ring

/-- In characteristic zero, `pₖ - 1 ≠ 0` for every prime `pₖ`, so `∏ k < n, (pₖ - 1) ≠ 0`. -/
theorem prod_nth_prime_sub_one_ne_zero (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    ∏ k : Fin n, ((Nat.nth Nat.Prime k : K) - 1) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k _ hk ↦ ?_
  have hp : 2 ≤ Nat.nth Nat.Prime k :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).two_le
  have hcast : (Nat.nth Nat.Prime k : K) = 1 := sub_eq_zero.mp hk
  have hnat : Nat.nth Nat.Prime k = 1 := by exact_mod_cast hcast
  omega

/-- **Corollary (`arXiv:2512.20684v1`, lines 105–114)**: Over any field `K` of characteristic
zero, the prime-diagonal determinant `Dₙ` equals
`(1 + ∑ k, (pₖ - 1)⁻¹) * ∏ k, (pₖ - 1)`. -/
theorem primeDet_eq_one_add_sum_inv_mul_prod (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    primeDet n K =
      (1 + ∑ k : Fin n, ((Nat.nth Nat.Prime k : K) - 1)⁻¹) *
        ∏ k : Fin n, ((Nat.nth Nat.Prime k : K) - 1) := by
  rw [primeDet_def, primeDiagOnes_eq_onesAddDiag]
  exact det_onesAddDiag_eq_one_add_sum_inv_mul_prod _ (prod_nth_prime_sub_one_ne_zero n K)

/-- Division-free formula for `Dₙ` over any commutative ring `R`:
`Dₙ = ∏ k, (pₖ - 1) + ∑ k, ∏ j ≠ k, (pⱼ - 1)`. -/
theorem primeDet_eq_prod_add_sum_erase (n : ℕ) (R : Type*) [CommRing R] :
    primeDet n R =
      (∏ k : Fin n, ((Nat.nth Nat.Prime k : R) - 1)) +
        ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, ((Nat.nth Nat.Prime j : R) - 1) := by
  rw [primeDet_def, primeDiagOnes_eq_onesAddDiag]
  exact det_onesAddDiag_commRing _

/-- Recurrence relation satisfied by `Dₙ`:
`Dₙ₊₁ = (pₙ₊₁ - 1) * Dₙ + ∏ k < n, (pₖ - 1)`. -/
theorem primeDet_succ (n : ℕ) (R : Type*) [CommRing R] :
    primeDet (n + 1) R =
      ((Nat.nth Nat.Prime n : R) - 1) * primeDet n R +
        ∏ k : Fin n, ((Nat.nth Nat.Prime k : R) - 1) := by
  rw [primeDet_eq_prod_add_sum_erase (n + 1) R, primeDet_eq_prod_add_sum_erase n R,
    Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
  have herase_last :
      (∏ j ∈ Finset.univ.erase (Fin.last n), ((Nat.nth Nat.Prime j : R) - 1)) =
        ∏ k : Fin n, ((Nat.nth Nat.Prime k : R) - 1) := by
    symm
    refine Finset.prod_bij (fun (k : Fin n) _ ↦ k.castSucc)
      (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last k, Finset.mem_univ _⟩)
      (fun k₁ _ k₂ _ h ↦ Fin.castSucc_inj.mp h)
      (fun j hj ↦ ?_)
      (fun k _ ↦ by simp)
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hj).1
    exact ⟨k, Finset.mem_univ k, rfl⟩
  have herase_castSucc (k : Fin n) :
      (∏ j ∈ Finset.univ.erase k.castSucc, ((Nat.nth Nat.Prime j : R) - 1)) =
        ((Nat.nth Nat.Prime n : R) - 1) *
          ∏ j ∈ Finset.univ.erase k, ((Nat.nth Nat.Prime j : R) - 1) := by
    have hset : Finset.univ.erase k.castSucc =
        insert (Fin.last n)
          ((Finset.univ.erase k).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hj
        by_cases hlast : j = Fin.last n
        · exact Or.inl hlast
        · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
          exact Or.inr ⟨j', Fin.castSucc_inj.ne.mp hj, rfl⟩
      · rintro (rfl | ⟨j', hj', rfl⟩)
        · exact (Fin.castSucc_ne_last k).symm
        · exact Fin.castSucc_inj.ne.mpr hj'
    have hnotmem :
        Fin.last n ∉ (Finset.univ.erase k).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
      simp [Fin.castSucc_ne_last]
    rw [hset, Finset.prod_insert hnotmem, Finset.prod_map]
    simp
  simp only [Fin.val_castSucc, Fin.val_last, herase_last, herase_castSucc, ← Finset.mul_sum]
  ring

end MainCorollary

section ConcreteValues

private lemma nth_prime_five_eq_thirteen : Nat.nth Nat.Prime 5 = 13 :=
  Nat.nth_count (by decide : Nat.Prime 13)

/-- `D₀ = 1` (the determinant of the `0 × 0` prime-diagonal matrix). -/
theorem primeDet_zero (R : Type*) [CommRing R] : primeDet 0 R = 1 := by
  simp [primeDet_eq_prod_add_sum_erase]

/-- `D₁ = 2` (first term of OEIS A067549). -/
theorem primeDet_one (R : Type*) [CommRing R] : primeDet 1 R = 2 := by
  rw [primeDet_succ, primeDet_zero]
  simp [Nat.nth_prime_zero_eq_two]

/-- `D₂ = 5` (second term of OEIS A067549). -/
theorem primeDet_two (R : Type*) [CommRing R] : primeDet 2 R = 5 := by
  rw [primeDet_succ, primeDet_one, Fin.prod_univ_one]
  simp only [Nat.nth_prime_one_eq_three, Fin.val_zero, Nat.nth_prime_zero_eq_two,
    Nat.cast_ofNat]
  norm_num

/-- `D₃ = 22` (third term of OEIS A067549). -/
theorem primeDet_three (R : Type*) [CommRing R] : primeDet 3 R = 22 := by
  rw [primeDet_succ, primeDet_two, Fin.prod_univ_two]
  simp only [Nat.nth_prime_two_eq_five, Fin.val_zero, Nat.nth_prime_zero_eq_two,
    Fin.val_one, Nat.nth_prime_one_eq_three, Nat.cast_ofNat]
  norm_num

/-- `D₄ = 140` (fourth term of OEIS A067549). -/
theorem primeDet_four (R : Type*) [CommRing R] : primeDet 4 R = 140 := by
  rw [primeDet_succ, primeDet_three, Fin.prod_univ_three]
  simp only [Nat.nth_prime_three_eq_seven, Fin.val_zero, Nat.nth_prime_zero_eq_two,
    Fin.val_one, Nat.nth_prime_one_eq_three, Fin.val_two, Nat.nth_prime_two_eq_five,
    Nat.cast_ofNat]
  norm_num

/-- `D₅ = 1448` (fifth term of OEIS A067549). -/
theorem primeDet_five (R : Type*) [CommRing R] : primeDet 5 R = 1448 := by
  rw [primeDet_succ, primeDet_four, Fin.prod_univ_succ, Fin.prod_univ_three]
  simp [Nat.nth_prime_four_eq_eleven, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
  norm_num

/-- `D₆ = 17856` (sixth term of OEIS A067549). -/
theorem primeDet_six (R : Type*) [CommRing R] : primeDet 6 R = 17856 := by
  rw [primeDet_succ, primeDet_five, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_three]
  simp [nth_prime_five_eq_thirteen, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
  norm_num

end ConcreteValues

end

end Papers.arxiv_2512_20684
