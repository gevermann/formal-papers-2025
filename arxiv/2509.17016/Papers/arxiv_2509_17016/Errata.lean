module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Bar-Shalom, Alexander Ovseevich,
   Michael Margaliot, "Guardian maps for continuous-time systems: A Lie-algebraic approach",
   arXiv:2509.17016, https://arxiv.org/abs/2509.17016v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17016.Bialternate
public import Papers.arxiv_2509_17016.Schlaflian

/-!
# Counterexamples and Repairs for Compiled Statement Discrepancies

This module collects compiling Lean counterexamples and repaired statements for two discrepancies in
Bar-Shalom, Ovseevich, and Margaliot, *Guardian maps for continuous-time systems: A Lie-algebraic
approach* (`arXiv:2509.17016`, compiled LaTeX source):

1. **Corollary (line 1274)**: the compiled statement writes $\rho(A) = \det(A \diamondplus A)$ as a
   guardian representation, whereas the determinant map fails linearity for $n \ge 3$ and the proof
   yields $\rho(A) = A \diamondplus A$.
2. **Schläflian exponent range (lines 1040, 1084, 1149)**: the compiled text constrains exponents by
   $p_i \in \{0, 1, \dots, n\}$ rather than $p_i \in \{0, 1, \dots, p\}$, which omits monomials and
   eigenvalues whenever $p > n$ (witnessed concretely at $n = 2, p = 3$).

## Main declarations

* `schlaflian_boundedByN_card_fin_two_three`: cardinality $2 \neq \binom{4}{3} = 4$ under the
  compiled exponent constraint $p_i \le 2$ for $n = 2, p = 3$.
* `schlaflian_diag_counterexample_fin_two_three`: for $A = \mathrm{diag}(1, 2)$ and $p = 3$, the
  eigenvalues $1 \in \mathrm{Spec}(U_3(A))$ and $3 \in \mathrm{Spec}(L_3(A))$ cannot be attained
  with $p_1, p_2 \le 2$ and $p_1 + p_2 = 3$.
* `corollary_nonlinear_counterexample_and_repair`: bundled counterexample (`n = 3`) and repaired
  statement for the bialternate-sum corollary.

## Source correspondence

- Lines 1040, 1084, 1149 (`Section III`): `schlaflian_boundedByN_card_fin_two_three`,
  `schlaflian_diag_counterexample_fin_two_three`.
- Line 1274 (`Corollary`): `corollary_nonlinear_counterexample_and_repair`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_17016

open Polynomial

/-- Under the literal compiled constraint `p_i ≤ n` for `n = 2, p = 3`, only `2` exponent pairs
exist (`(2, 1)` and `(1, 2)`), disagreeing with `r_3(2) = Nat.choose (2 + 3 - 1) 3 = 4`. -/
theorem schlaflian_boundedByN_card_fin_two_three :
    (Finset.univ.filter fun e : Fin 2 → Fin 3 ↦ (e 0 : ℕ) + (e 1 : ℕ) = 3).card = 2 ∧
      Nat.choose (2 + 3 - 1) 3 = 4 := by
  decide

/-- Diagonal `2 × 2` matrix `diag(1, 2)` exhibiting the `p_i ≤ n` vs `p_i ≤ p` discrepancy at
`n = 2, p = 3`. -/
@[expose] def schlaflianCounterexampleDiag : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 2]

/-- Entry `(0, 0)` of `schlaflianCounterexampleDiag` is `1` and `(1, 1)` is `2`. -/
@[simp]
theorem schlaflianCounterexampleDiag_diag (i : Fin 2) :
    schlaflianCounterexampleDiag i i = if i = 0 then 1 else 2 := by
  fin_cases i <;> simp [schlaflianCounterexampleDiag]

/-- For `A = diag(1, 2)` (`n = 2`) and `p = 3`, `U_3(A)` has eigenvalue `1` (`1^3 * 2^0`) and
`L_3(A)` has eigenvalue `3` (`3 * 1 + 0 * 2`), neither of which is realized by exponents
`p₁, p₂ ∈ {0, 1, 2}` summing to `3`, whereas the repaired exponent bound `p_i ≤ p` accounts for all
`4` eigenvalues (`monoExpCount_le` and `charpoly_lowerSchlaflian_real_eq_prod`). -/
theorem schlaflian_diag_counterexample_fin_two_three :
    (upperSchlaflian 3 schlaflianCounterexampleDiag).charpoly.eval (1 : ℝ) = 0 ∧
      (lowerSchlaflian 3 schlaflianCounterexampleDiag).charpoly.eval (3 : ℝ) = 0 ∧
      (∀ p₁ p₂ : ℕ, p₁ ≤ 2 → p₂ ≤ 2 → p₁ + p₂ = 3 →
        (1 : ℝ) ^ p₁ * (2 : ℝ) ^ p₂ ≠ 1 ∧ (p₁ : ℝ) * 1 + (p₂ : ℝ) * 2 ≠ 3) := by
  let α₀ : MonoTuple 2 3 :=
    ⟨fun _ ↦ (0 : Fin 2), fun _ _ _ ↦ le_rfl⟩
  let i₀ : Fin (Nat.choose (2 + 3 - 1) 3) := monoTupleOrderIsoFin 2 3 α₀
  have hα₀ : ∀ k : Fin 2, monoExpCount α₀ k = if k = 0 then 3 else 0 := by
    intro k
    fin_cases k
    · change (Finset.univ.filter fun m : Fin 3 ↦ (0 : Fin 2) = 0).card = 3
      simp
    · change (Finset.univ.filter fun m : Fin 3 ↦ (0 : Fin 2) = 1).card = 0
      simp
  have hU_diag : upperSchlaflian 3 schlaflianCounterexampleDiag =
      Matrix.diagonal (fun i : Fin (Nat.choose (2 + 3 - 1) 3) ↦
        ∏ k : Fin 2, (if k = 0 then (1 : ℝ) else 2) ^
          monoExpCount ((monoTupleOrderIsoFin 2 3).symm i) k) := by
    simpa [schlaflianCounterexampleDiag] using
      upperSchlaflian_diagonal (R := ℝ) 3 (![1, 2] : Fin 2 → ℝ)
  have hU_eval :
      (upperSchlaflian 3 schlaflianCounterexampleDiag).charpoly.eval (1 : ℝ) = 0 := by
    rw [hU_diag, Matrix.charpoly_diagonal, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [i₀, hα₀]
  have hL_tri : (lowerSchlaflian 3 schlaflianCounterexampleDiag).IsUpperTriangular := by
    refine lowerSchlaflian_isUpperTriangular (p := 3) ?_
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  have hL_eval :
      (lowerSchlaflian 3 schlaflianCounterexampleDiag).charpoly.eval (3 : ℝ) = 0 := by
    rw [Matrix.charpoly_of_isUpperTriangular _ hL_tri, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hdiag_i₀ :
        lowerSchlaflian 3 schlaflianCounterexampleDiag i₀ i₀ =
          ∑ k : Fin 3, schlaflianCounterexampleDiag (α₀ k) (α₀ k) := by
      rw [lowerSchlaflian_apply]
      refine lowerSchlaflianIdx_isUpperTriangular_diag (p := 3) (n := 2)
        (T := schlaflianCounterexampleDiag) ?_ α₀
      intro i j hij
      exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hdiag_i₀]
    norm_num [α₀, schlaflianCounterexampleDiag]
  refine ⟨hU_eval, hL_eval, fun p₁ p₂ hp₁ hp₂ hsum ↦ ?_⟩
  have h12 : (p₁ = 2 ∧ p₂ = 1) ∨ (p₁ = 1 ∧ p₂ = 2) := by omega
  rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- Combined counterexample and repair summary for the compiled `Corollary` on line 1274:
`A ↦ det(A ⋄₊ A)` is not linear (nor a guardian representation) for `n = 3`, while
`A ↦ A ⋄₊ A` (`bialternateSumLinearMap n`) is a guardian representation for every `n : ℕ`. -/
theorem corollary_nonlinear_counterexample_and_repair :
    (¬ ∃ ρ : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ,
        (∀ A, ρ A 0 0 = (bialternateSum A).det) ∧ IsGuardianRep ρ) ∧
      (∀ n : ℕ, IsGuardianRep (bialternateSumLinearMap n)) :=
  ⟨not_exists_isGuardianRep_det_bialternateSum_fin_three, bialternateSum_isGuardianRep⟩

end Papers.arxiv_2509_17016
