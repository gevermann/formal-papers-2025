module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Smirnov, "Darboux formulae for
   linear hyperbolic equations in discrete case", arXiv:2506.18603 (v1),
   https://arxiv.org/abs/2506.18603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18603.DiscreteDarboux
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-!
# Discrete Darboux Cramer Formulae, Lemma 4, Proposition 6, and Lemma 5

This module formalizes the projective Cramer and Casoratian machinery of Section 5 (Lemma 4,
Proposition 6, and Lemma 5) of Sergey V. Smirnov, *"Darboux formulae for linear hyperbolic
equations in discrete case"* (`arXiv:2506.18603v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_18603.discreteCasoratian`,
  `Papers.arxiv_2506_18603.discreteCasoratianDet`: Casoratian matrix and determinant
  `\Delta_{n,m}` (`\ref{ajj}`).
- `Papers.arxiv_2506_18603.discreteDarbouxMatrix`,
  `Papers.arxiv_2506_18603.discreteDarbouxSol`: discrete Darboux determinant matrix and
  solution formula (`\ref{darb}`), cofactor expansion `discreteDarbouxSol_eq_expansion`, and
  projective Cramer reconstruction `discreteDarbouxExpansion_eq_discreteDarbouxSol`.
- `Papers.arxiv_2506_18603.fundamentalSystem1D`,
  `Papers.arxiv_2506_18603.discreteCasoratianDet_fundamentalSystem1D_ne_zero`: fundamental
  system of solutions for higher-order 1D difference equations with nowhere-vanishing Casoratian.
- `Papers.arxiv_2506_18603.lemma4_alpha_difference_eq`,
  `Papers.arxiv_2506_18603.lemma4_indep_of_fundamental_sol`: Lemma 4 (`\ref{diffeq}`).
- `Papers.arxiv_2506_18603.proposition6_cramer_ratio`,
  `Papers.arxiv_2506_18603.proposition6_general_sol_cramer`: Proposition 6 (`\ref{ahh}`,
  `\ref{ajj}`).
- `Papers.arxiv_2506_18603.cramerCoeffA`, `Papers.arxiv_2506_18603.cramerAlpha`,
  `Papers.arxiv_2506_18603.cramerDiffOp`,
  `Papers.arxiv_2506_18603.lemma5_operator_of_casoratian`: Lemma 5 (`\ref{all}`).

## Formalization Notes notes

In Lemma 4 (`\ref{diffeq}`, lines 641–648), expanding `T_n^i(\alpha_{n,m}\lambda_{r+s-i,n})`
yields `\sum_{k=0}^{r+s+1} \lambda_{k, n+r+s+1-k} \alpha_{n+r+s+1-k, m} = 0` rather than
unshifted `\lambda_{k,n}` when `\lambda_k` depends on `n`; moreover, the fundamental system
`\nu_i` making `\sum_{j=0}^{r+s} A_{j,n,m} \nu_{i,n+j}` independent of `n` solves the direct
equation `\sum_{k=0}^{r+s+1} \lambda_{k,n} \nu_{i,n+k} = 0` rather than the adjoint equation for
`\alpha_{n,m}` (the `r = s = 0`, constant-`\lambda` case `\lambda_0 = 1, \lambda_1 = -2` gives
`\alpha_n = 2^n`, `\nu_n = 2^{-n}`).
-/

public section

namespace Papers.arxiv_2506_18603

open DiscreteHyperbolicOp Matrix

/-! ## 1. Projective Cramer Helpers, Casoratian, and Discrete Darboux Matrix -/

/-- Projective Cramer's rule in multiplicative form: if `(A *ᵥ v) i.succ = 0` for all `i : Fin n`,
then `A.adjugate k 0 * (A *ᵥ v) 0 = A.det * v k` for every `k : Fin (n + 1)`. -/
theorem discrete_adjugate_mul_eval_zero_of_tail_eq_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ)
    (htail : ∀ i : Fin n, (A *ᵥ v) i.succ = 0) (k : Fin (n + 1)) :
    A.adjugate k 0 * (A *ᵥ v) 0 = A.det * v k := by
  have hmul : (A.adjugate *ᵥ (A *ᵥ v)) k = A.det * v k := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
  have hsum : (A.adjugate *ᵥ (A *ᵥ v)) k = A.adjugate k 0 * (A *ᵥ v) 0 := by
    change ∑ j : Fin (n + 1), A.adjugate k j * (A *ᵥ v) j = A.adjugate k 0 * (A *ᵥ v) 0
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ ↦ by rw [htail i, mul_zero], add_zero]
  linarith

/-- Projective Cramer's rule in division form: if `(A *ᵥ v) i.succ = 0` for all `i : Fin n` and
`A.adjugate k 0 ≠ 0`, then `(A *ᵥ v) 0 = (v k / A.adjugate k 0) * A.det`. -/
theorem discrete_eval_zero_eq_div_mul_det_of_tail_eq_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ)
    (htail : ∀ i : Fin n, (A *ᵥ v) i.succ = 0) {k : Fin (n + 1)} (hadj : A.adjugate k 0 ≠ 0) :
    (A *ᵥ v) 0 = (v k / A.adjugate k 0) * A.det :=
  mul_left_cancel₀ hadj ((discrete_adjugate_mul_eval_zero_of_tail_eq_zero A v htail k).trans
    (by field_simp [hadj]))

/-- The row-0 cofactors `A.adjugate k 0` depend only on rows `i.succ` for `i : Fin n`. -/
theorem discrete_adjugate_apply_zero_indep_of_row_zero {n : ℕ}
    (A₁ A₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hrows : ∀ (i : Fin n) (j : Fin (n + 1)), A₁ i.succ j = A₂ i.succ j) (k : Fin (n + 1)) :
    A₁.adjugate k 0 = A₂.adjugate k 0 := by
  classical
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]; congr 1; ext i j
  refine Fin.cases (by simp [Matrix.updateRow_self]) (fun i' ↦ ?_) i
  rw [Matrix.updateRow_ne (Fin.succ_ne_zero i'), Matrix.updateRow_ne (Fin.succ_ne_zero i')]
  exact hrows i' j

/-- Cofactor expansion of `A.det` along row `0` in terms of `A.adjugate k 0`. -/
theorem discrete_det_eq_sum_row_zero_mul_adjugate {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    A.det = ∑ k : Fin (n + 1), A 0 k * A.adjugate k 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    (congr_fun (congr_fun (Matrix.mul_adjugate A) 0) 0).symm

/-- The `k × k` discrete Casoratian matrix `(ν_i(n + j))_{i, j < k}` (`\ref{ajj}`). -/
@[expose] def discreteCasoratian (k : ℕ) (ν : Fin k → ℤ → ℝ) (n : ℤ) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ν i (n + (j.val : ℤ))

/-- Definitional unfolding of `discreteCasoratian`. -/
@[simp, grind =] theorem discreteCasoratian_apply (k : ℕ) (ν : Fin k → ℤ → ℝ) (n : ℤ)
    (i j : Fin k) : discreteCasoratian k ν n i j = ν i (n + (j.val : ℤ)) := rfl

/-- The discrete Casoratian determinant `\Delta_{n,m} = \det(\nu_i(n + j))` (`\ref{ajj}`). -/
@[expose] noncomputable def discreteCasoratianDet (k : ℕ) (ν : Fin k → ℤ → ℝ) (n : ℤ) : ℝ :=
  (discreteCasoratian k ν n).det

/-- Definitional unfolding of `discreteCasoratianDet`. -/
@[simp, grind =] theorem discreteCasoratianDet_apply (k : ℕ) (ν : Fin k → ℤ → ℝ) (n : ℤ) :
    discreteCasoratianDet k ν n = (discreteCasoratian k ν n).det := rfl

/-- Row vector of length `r + s + 2` for `(M_m, ..., M_{m+r}, N_n, ..., N_{n+s})`. -/
@[expose] def discreteDarbouxRow (r s : ℕ) (N M : ℤ → ℝ) (n m : ℤ)
    (j : Fin (r + s + 2)) : ℝ :=
  if j.val < r + 1 then M (m + (j.val : ℤ)) else N (n + ((j.val - (r + 1) : ℕ) : ℤ))

/-- Definitional unfolding of `discreteDarbouxRow`. -/
@[simp, grind =] theorem discreteDarbouxRow_apply (r s : ℕ) (N M : ℤ → ℝ) (n m : ℤ)
    (j : Fin (r + s + 2)) :
    discreteDarbouxRow r s N M n m j =
      if j.val < r + 1 then M (m + (j.val : ℤ)) else N (n + ((j.val - (r + 1) : ℕ) : ℤ)) := rfl

/-- Column index in `Fin (r + s + 2)` corresponding to `M_{m+j}` for `j : Fin (r + 1)`. -/
@[expose] def discreteDarbouxColM (r s : ℕ) (j : Fin (r + 1)) : Fin (r + s + 2) := ⟨j.val, by omega⟩

/-- Column index in `Fin (r + s + 2)` corresponding to `N_{n+i}` for `i : Fin (s + 1)`. -/
@[expose] def discreteDarbouxColN (r s : ℕ) (i : Fin (s + 1)) : Fin (r + s + 2) :=
  ⟨r + 1 + i.val, by omega⟩

/-- Evaluation of `discreteDarbouxRow` at `discreteDarbouxColM r s j`. -/
theorem discreteDarbouxRow_colM (r s : ℕ) (N M : ℤ → ℝ) (n m : ℤ)
    (j : Fin (r + 1)) :
    discreteDarbouxRow r s N M n m (discreteDarbouxColM r s j) = M (m + (j.val : ℤ)) := by
  simp [discreteDarbouxRow, discreteDarbouxColM, j.isLt]

/-- Evaluation of `discreteDarbouxRow` at `discreteDarbouxColN r s i`. -/
theorem discreteDarbouxRow_colN (r s : ℕ) (N M : ℤ → ℝ) (n m : ℤ)
    (i : Fin (s + 1)) :
    discreteDarbouxRow r s N M n m (discreteDarbouxColN r s i) = N (n + (i.val : ℤ)) := by
  have hnot : ¬ (r + 1 + i.val < r + 1) := by omega
  simp [discreteDarbouxRow, discreteDarbouxColN, hnot]

/-- Splitting a finite sum over `Fin (r + s + 2)` into `M`-columns and `N`-columns. -/
theorem sum_fin_split_discreteDarbouxCol {r s : ℕ} (F : Fin (r + s + 2) → ℝ) :
    (∑ k : Fin (r + s + 2), F k) =
      (∑ j : Fin (r + 1), F (discreteDarbouxColM r s j)) +
        (∑ i : Fin (s + 1), F (discreteDarbouxColN r s i)) := by
  rw [(Fin.sum_congr' F (by omega : (r + 1) + (s + 1) = r + s + 2)).symm, Fin.sum_univ_add]; rfl

/-- The `(r + s + 2) × (r + s + 2)` discrete Darboux determinant matrix (`\ref{darb}`) whose
row `0` is `(M_m, ..., M_{m+r}, N_n, ..., N_{n+s})` and rows `i.succ` are
`(\mu_{i,m}, ..., \nu_{i,n+s})`. -/
@[expose] def discreteDarbouxMatrix (r s : ℕ) (ν μ : Fin (r + s + 1) → ℤ → ℝ)
    (N M : ℤ → ℝ) (n m : ℤ) : Matrix (Fin (r + s + 2)) (Fin (r + s + 2)) ℝ :=
  Fin.cases (discreteDarbouxRow r s N M n m) (fun i ↦ discreteDarbouxRow r s (ν i) (μ i) n m)

/-- Row `0` of `discreteDarbouxMatrix`. -/
@[simp, grind =] theorem discreteDarbouxMatrix_zero (r s : ℕ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ) (j : Fin (r + s + 2)) :
    discreteDarbouxMatrix r s ν μ N M n m 0 j = discreteDarbouxRow r s N M n m j := rfl

/-- Row `i.succ` of `discreteDarbouxMatrix`. -/
@[simp, grind =] theorem discreteDarbouxMatrix_succ (r s : ℕ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ)
    (i : Fin (r + s + 1)) (j : Fin (r + s + 2)) :
    discreteDarbouxMatrix r s ν μ N M n m i.succ j =
      discreteDarbouxRow r s (ν i) (μ i) n m j := rfl

/-- Discrete Darboux determinant formula `\psi_{0,n,m} = \omega_{n,m} \det(...)` (`\ref{darb}`).
-/
@[expose] noncomputable def discreteDarbouxSol (r s : ℕ) (ω : ℤ → ℤ → ℝ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ) : ℝ :=
  ω n m * (discreteDarbouxMatrix r s ν μ N M n m).det

/-- Definitional unfolding of `discreteDarbouxSol`. -/
@[simp, grind =] theorem discreteDarbouxSol_apply (r s : ℕ) (ω : ℤ → ℤ → ℝ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ) :
    discreteDarbouxSol r s ω ν μ N M n m =
      ω n m * (discreteDarbouxMatrix r s ν μ N M n m).det := rfl

/-- The discrete Darboux determinant solution vanishes identically on each seed `(ν i, μ i)`. -/
theorem discreteDarbouxSol_eq_zero_of_eq_seed (r s : ℕ) (ω : ℤ → ℤ → ℝ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (i : Fin (r + s + 1)) (n m : ℤ) :
    discreteDarbouxSol r s ω ν μ (ν i) (μ i) n m = 0 := by
  rw [discreteDarbouxSol_apply, Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm rfl, mul_zero]

/-- `N`-shift coefficient `A_{i,n,m}` from expanding `discreteDarbouxSol` along row `0`. -/
@[expose] noncomputable def discreteDarbouxCoeffA (r s : ℕ) (ω : ℤ → ℤ → ℝ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (i : Fin (s + 1)) (n m : ℤ) : ℝ :=
  ω n m * (discreteDarbouxMatrix r s ν μ 0 0 n m).adjugate (discreteDarbouxColN r s i) 0

/-- `M`-shift coefficient `B_{j,n,m}` from expanding `discreteDarbouxSol` along row `0`. -/
@[expose] noncomputable def discreteDarbouxCoeffB (r s : ℕ) (ω : ℤ → ℤ → ℝ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (j : Fin (r + 1)) (n m : ℤ) : ℝ :=
  ω n m * (discreteDarbouxMatrix r s ν μ 0 0 n m).adjugate (discreteDarbouxColM r s j) 0

/-- Row-`0` adjugate entries of `discreteDarbouxMatrix` are independent of `N` and `M`. -/
theorem discreteDarbouxMatrix_adjugate_zero_eq (r s : ℕ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (N₁ M₁ N₂ M₂ : ℤ → ℝ) (n m : ℤ) (k : Fin (r + s + 2)) :
    (discreteDarbouxMatrix r s ν μ N₁ M₁ n m).adjugate k 0 =
      (discreteDarbouxMatrix r s ν μ N₂ M₂ n m).adjugate k 0 :=
  discrete_adjugate_apply_zero_indep_of_row_zero
    (discreteDarbouxMatrix r s ν μ N₁ M₁ n m) (discreteDarbouxMatrix r s ν μ N₂ M₂ n m)
    (fun _ _ ↦ rfl) k

/-- Row-`0` cofactor expansion of `discreteDarbouxSol` as a `discreteDarbouxExpansion`. -/
theorem discreteDarbouxSol_eq_expansion (r s : ℕ) (ω : ℤ → ℤ → ℝ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ) :
    discreteDarbouxSol r s ω ν μ N M n m =
      discreteDarbouxExpansion (discreteDarbouxCoeffA r s ω ν μ)
        (discreteDarbouxCoeffB r s ω ν μ) N M n m := by
  rw [discreteDarbouxSol_apply, discrete_det_eq_sum_row_zero_mul_adjugate, Finset.mul_sum,
    sum_fin_split_discreteDarbouxCol, discreteDarbouxExpansion_apply, add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ ?_
  · rw [discreteDarbouxMatrix_zero, discreteDarbouxRow_colN,
      discreteDarbouxMatrix_adjugate_zero_eq r s ν μ N M 0 0 n m _]
    dsimp only [discreteDarbouxCoeffA]; ring
  · rw [discreteDarbouxMatrix_zero, discreteDarbouxRow_colM,
      discreteDarbouxMatrix_adjugate_zero_eq r s ν μ N M 0 0 n m _]
    dsimp only [discreteDarbouxCoeffB]; ring

/-- Combined coefficient vector `(B_0, ..., B_r, A_0, ..., A_s)` in `ℝ^{r + s + 2}`. -/
@[expose] def discreteDarbouxCoeffVec {r s : ℕ} (A : Fin (s + 1) → ℤ → ℤ → ℝ)
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (n m : ℤ) (k : Fin (r + s + 2)) : ℝ :=
  if h : k.val < r + 1 then B ⟨k.val, h⟩ n m else A ⟨k.val - (r + 1), by omega⟩ n m

/-- Evaluation of `discreteDarbouxCoeffVec` at `discreteDarbouxColM r s j`. -/
@[simp, grind =] theorem discreteDarbouxCoeffVec_colM {r s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ) (n m : ℤ) (j : Fin (r + 1)) :
    discreteDarbouxCoeffVec A B n m (discreteDarbouxColM r s j) = B j n m := by
  simp [discreteDarbouxCoeffVec, discreteDarbouxColM, j.isLt]

/-- Evaluation of `discreteDarbouxCoeffVec` at `discreteDarbouxColN r s i`. -/
@[simp, grind =] theorem discreteDarbouxCoeffVec_colN {r s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ) (n m : ℤ) (i : Fin (s + 1)) :
    discreteDarbouxCoeffVec A B n m (discreteDarbouxColN r s i) = A i n m := by
  have hnot : ¬ (r + 1 + i.val < r + 1) := by omega
  simp [discreteDarbouxCoeffVec, discreteDarbouxColN, hnot]

/-- Dot product of `discreteDarbouxRow` with `discreteDarbouxCoeffVec` equals
`discreteDarbouxExpansion`. -/
theorem sum_discreteDarbouxRow_mul_coeffVec {r s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (f g : ℤ → ℝ) (n m : ℤ) :
    (∑ k : Fin (r + s + 2),
        discreteDarbouxRow r s f g n m k * discreteDarbouxCoeffVec A B n m k) =
      discreteDarbouxExpansion A B f g n m := by
  rw [sum_fin_split_discreteDarbouxCol, discreteDarbouxExpansion_apply, add_comm]
  simp only [discreteDarbouxRow_colM, discreteDarbouxCoeffVec_colM,
    discreteDarbouxRow_colN, discreteDarbouxCoeffVec_colN]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Projective Cramer reconstruction of `discreteDarbouxSol` from `discreteDarbouxExpansion`: if
the expansion vanishes on all seeds `(ν i, μ i)` and the `k`-th row-`0` cofactor is nonzero, then
the expansion equals `discreteDarbouxSol r s ω ν μ N M n m` for `ω` independent of `N, M`. -/
theorem discreteDarbouxExpansion_eq_discreteDarbouxSol {r s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ)
    (hseeds : ∀ i : Fin (r + s + 1), discreteDarbouxExpansion A B (ν i) (μ i) n m = 0)
    {k : Fin (r + s + 2)}
    (hadj : (discreteDarbouxMatrix r s ν μ 0 0 n m).adjugate k 0 ≠ 0) :
    discreteDarbouxExpansion A B N M n m =
      discreteDarbouxSol r s
        (fun n' m' ↦ discreteDarbouxCoeffVec A B n' m' k /
          (discreteDarbouxMatrix r s ν μ 0 0 n' m').adjugate k 0)
        ν μ N M n m := by
  let D := discreteDarbouxMatrix r s ν μ N M n m
  have htail : ∀ i : Fin (r + s + 1),
      (D *ᵥ discreteDarbouxCoeffVec A B n m) i.succ = 0 := fun i ↦ by
    change (∑ j, discreteDarbouxRow r s (ν i) (μ i) n m j * discreteDarbouxCoeffVec A B n m j) = 0
    rw [sum_discreteDarbouxRow_mul_coeffVec, hseeds i]
  have hadj_eq := discreteDarbouxMatrix_adjugate_zero_eq r s ν μ N M 0 0 n m k
  have hcramer := discrete_eval_zero_eq_div_mul_det_of_tail_eq_zero D
    (discreteDarbouxCoeffVec A B n m) htail (hadj_eq ▸ hadj)
  calc discreteDarbouxExpansion A B N M n m
      = (D *ᵥ discreteDarbouxCoeffVec A B n m) 0 :=
        (sum_discreteDarbouxRow_mul_coeffVec A B N M n m).symm
    _ = (discreteDarbouxCoeffVec A B n m k / D.adjugate k 0) * D.det := hcramer
    _ = (discreteDarbouxCoeffVec A B n m k /
          (discreteDarbouxMatrix r s ν μ 0 0 n m).adjugate k 0) * D.det := by rw [hadj_eq]
    _ = _ := rfl

/-! ## 2. Higher-Order 1D Difference Equations and Fundamental Systems -/

private noncomputable def solveOrderPos {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ)
    (init : Fin (k + 1) → ℝ) : ℕ → ℝ
  | n => if h : n < k + 1 then init ⟨n, h⟩ else
      let t := n - (k + 1)
      (f (t : ℤ) - ∑ j : Fin (k + 1),
        C j.castSucc (t : ℤ) * solveOrderPos C f init (t + j.val)) / C (Fin.last (k + 1)) (t : ℤ)
termination_by n => n

private noncomputable def solveOrderNeg {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ)
    (init : Fin (k + 1) → ℝ) : ℕ → ℝ
  | t => (f (Int.negSucc t) - ∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
      (if t ≤ j.val then solveOrderPos C f init (j.val - t)
       else solveOrderNeg C f init (t - j.val - 1))) / C 0 (Int.negSucc t)
termination_by t => t

private noncomputable def solveOrder1D {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ)
    (init : Fin (k + 1) → ℝ) : ℤ → ℝ
  | Int.ofNat n => solveOrderPos C f init n
  | Int.negSucc t => solveOrderNeg C f init t

private lemma solveOrder1D_eq {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ)
    (init : Fin (k + 1) → ℝ) (hC0 : ∀ n, C 0 n ≠ 0)
    (hClast : ∀ n, C (Fin.last (k + 1)) n ≠ 0) (n : ℤ) :
    ∑ j : Fin (k + 2), C j n * solveOrder1D C f init (n + (j.val : ℤ)) = f n := by
  cases n with
  | ofNat t =>
    rw [Fin.sum_univ_castSucc]
    have hrec : solveOrderPos C f init (t + (k + 1)) =
        (f (t : ℤ) - ∑ j : Fin (k + 1),
          C j.castSucc (t : ℤ) * solveOrderPos C f init (t + j.val)) /
            C (Fin.last (k + 1)) (t : ℤ) := by
      rw [solveOrderPos]; simp [show ¬ t + (k + 1) < k + 1 by omega]
    change (∑ j : Fin (k + 1), C j.castSucc (t : ℤ) * solveOrderPos C f init (t + j.val)) +
      C (Fin.last (k + 1)) (t : ℤ) * solveOrderPos C f init (t + (k + 1)) = f (t : ℤ)
    rw [hrec]; field_simp [hClast (t : ℤ)]; ring
  | negSucc t =>
    rw [Fin.sum_univ_succ]
    have hrec : solveOrder1D C f init (Int.negSucc t + ((0 : Fin (k + 2)).val : ℤ)) =
        (f (Int.negSucc t) - ∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
          (if t ≤ j.val then solveOrderPos C f init (j.val - t)
           else solveOrderNeg C f init (t - j.val - 1))) / C 0 (Int.negSucc t) := by
      change solveOrderNeg C f init t = _; conv_lhs => rw [solveOrderNeg]
    have hsum : (∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
          solveOrder1D C f init (Int.negSucc t + (j.succ.val : ℤ))) =
        ∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
          (if t ≤ j.val then solveOrderPos C f init (j.val - t)
           else solveOrderNeg C f init (t - j.val - 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      by_cases h : t ≤ j.val
      · rw [show Int.negSucc t + (j.succ.val : ℤ) = Int.ofNat (j.val - t) by
          simp only [Fin.val_succ, Int.negSucc_eq, Int.ofNat_eq_natCast]; omega]
        simp [h, solveOrder1D]
      · rw [show Int.negSucc t + (j.succ.val : ℤ) = Int.negSucc (t - j.val - 1) by
          simp only [Fin.val_succ, Int.negSucc_eq]; omega]; simp [h, solveOrder1D]
    rw [hrec, hsum]; field_simp [hC0 (Int.negSucc t)]; ring

/-- Fundamental system of `k + 1` solutions of `\sum_{j=0}^{k+1} C_j(n) \nu_{n+j} = 0`
initialized to the `(k + 1) × (k + 1)` identity matrix at `n = 0`. -/
noncomputable def fundamentalSystem1D {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ)
    (i : Fin (k + 1)) (n : ℤ) : ℝ := solveOrder1D C 0 (fun j ↦ if i = j then 1 else 0) n

/-- Each member of `fundamentalSystem1D C` solves `\sum_j C_j(n) \nu(n + j) = 0`. -/
theorem fundamentalSystem1D_solves {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ)
    (hC0 : ∀ n, C 0 n ≠ 0) (hClast : ∀ n, C (Fin.last (k + 1)) n ≠ 0)
    (i : Fin (k + 1)) (n : ℤ) :
    ∑ j : Fin (k + 2), C j n * fundamentalSystem1D C i (n + (j.val : ℤ)) = 0 :=
  solveOrder1D_eq C 0 (fun j ↦ if i = j then 1 else 0) hC0 hClast n

private lemma discreteCasoratian_fundamentalSystem1D_zero {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) :
    discreteCasoratian (k + 1) (fundamentalSystem1D C) 0 = 1 := by
  ext i j; simp only [discreteCasoratian_apply, zero_add, Matrix.one_apply, fundamentalSystem1D]
  change solveOrderPos C 0 (fun j' ↦ if i = j' then 1 else 0) j.val = if i = j then 1 else 0
  rw [solveOrderPos]; simp [j.isLt]

private noncomputable def companionMatrix1D {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (n : ℤ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r c ↦ if c.val < k then (if r.val = c.val + 1 then 1 else 0)
    else -(C r.castSucc n / C (Fin.last (k + 1)) n)

private lemma discreteCasoratian_add_one_eq_mul_companion {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ)
    (ν : Fin (k + 1) → ℤ → ℝ) (hClast : ∀ n, C (Fin.last (k + 1)) n ≠ 0)
    (hsol : ∀ i n, ∑ j : Fin (k + 2), C j n * ν i (n + (j.val : ℤ)) = 0) (n : ℤ) :
    discreteCasoratian (k + 1) ν (n + 1) =
      discreteCasoratian (k + 1) ν n * companionMatrix1D C n := by
  ext i c
  simp only [discreteCasoratian_apply, Matrix.mul_apply, companionMatrix1D, Matrix.of_apply]
  by_cases hc : c.val < k
  · simp only [hc, ↓reduceIte]; rw [Finset.sum_eq_single (⟨c.val + 1, by omega⟩ : Fin (k + 1))]
    · simp only [Nat.cast_add, Nat.cast_one, ↓reduceIte, mul_one]; ring_nf
    · intro r _ hr; simp [show r.val ≠ c.val + 1 from fun hv ↦ hr (Fin.ext hv)]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · have hclast : c.val = k := by have := c.isLt; omega
    simp only [hc, ↓reduceIte]; have heq := hsol i n; rw [Fin.sum_univ_castSucc] at heq
    have hlast_arg : n + ((Fin.last (k + 1)).val : ℤ) = n + 1 + (c.val : ℤ) := by
      simp only [Fin.val_last, hclast]; push_cast; ring
    have hsolve : ν i (n + 1 + (c.val : ℤ)) =
        -(∑ r : Fin (k + 1), C r.castSucc n * ν i (n + (r.castSucc.val : ℤ))) /
          C (Fin.last (k + 1)) n := by
      rw [← hlast_arg]; exact eq_div_of_mul_eq (hClast n) (by linarith)
    rw [hsolve, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [Fin.val_castSucc]; ring

private lemma companionMatrix1D_det {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (n : ℤ) :
    (companionMatrix1D C n).det = (-1 : ℝ) ^ k * -(C 0 n / C (Fin.last (k + 1)) n) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun j _ ↦ by simp [companionMatrix1D, Fin.val_castSucc, j.isLt], zero_add]
  have hsub : (companionMatrix1D C n).submatrix Fin.succ (Fin.last k).succAbove = 1 := by
    ext r c; rw [Fin.succAbove_last]
    simp only [Matrix.submatrix_apply, companionMatrix1D, Matrix.of_apply, Fin.val_castSucc,
      c.isLt, ↓reduceIte, Fin.val_succ, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, show r.val ≠ c.val from fun h ↦ hrc (Fin.ext h)]
  rw [hsub, Matrix.det_one, mul_one]; simp [companionMatrix1D, Fin.val_last]

/-- Any fundamental system constructed via `fundamentalSystem1D` has nowhere-vanishing
Casoratian determinant across all `n : ℤ`. -/
theorem discreteCasoratianDet_fundamentalSystem1D_ne_zero {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ)
    (hC0 : ∀ n, C 0 n ≠ 0) (hClast : ∀ n, C (Fin.last (k + 1)) n ≠ 0) (n : ℤ) :
    discreteCasoratianDet (k + 1) (fundamentalSystem1D C) n ≠ 0 := by
  have hstep : ∀ m : ℤ, discreteCasoratianDet (k + 1) (fundamentalSystem1D C) (m + 1) =
      discreteCasoratianDet (k + 1) (fundamentalSystem1D C) m *
        ((-1 : ℝ) ^ k * -(C 0 m / C (Fin.last (k + 1)) m)) := fun m ↦ by
    rw [discreteCasoratianDet_apply, discreteCasoratianDet_apply,
      discreteCasoratian_add_one_eq_mul_companion C _ hClast
        (fundamentalSystem1D_solves C hC0 hClast), Matrix.det_mul, companionMatrix1D_det]
  have hcomp_ne : ∀ m : ℤ, (-1 : ℝ) ^ k * -(C 0 m / C (Fin.last (k + 1)) m) ≠ 0 := fun m ↦
    mul_ne_zero (pow_ne_zero k (by norm_num)) (neg_ne_zero.mpr (div_ne_zero (hC0 m) (hClast m)))
  induction n using Int.induction_on with
  | zero => simp [discreteCasoratian_fundamentalSystem1D_zero]
  | succ m ih => rw [hstep (m : ℤ)]; exact mul_ne_zero ih (hcomp_ne (m : ℤ))
  | pred m ih =>
    have h := hstep (-(m : ℤ) - 1); rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by omega] at h
    intro h0; rw [h0, zero_mul] at h; exact ih h

/-! ## 3. Lemma 4 (`\label{diffeq}`, lines 625–643) -/

private lemma eq_at_zero_of_add_one (f : ℤ → ℝ) (hf : ∀ n, f (n + 1) = f n) (n : ℤ) :
    f n = f 0 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ t ih => rw [hf (t : ℤ), ih]
  | pred t ih =>
    have h := hf (-(t : ℤ) - 1); rw [show -(t : ℤ) - 1 + 1 = -(t : ℤ) by omega] at h; linarith

private lemma shiftPairCoeff_succ_castSucc {k : ℕ} (u v : Fin (k + 1) → ℝ) (i : Fin k) :
    shiftPairCoeff u v i.succ.castSucc = u i.castSucc + v i.succ := by
  have hlt : i.val + 1 < k + 1 := by omega
  simp only [shiftPairCoeff_apply, Fin.val_castSucc, Fin.val_succ, Nat.succ_pos, ↓reduceIte,
    hlt, ↓reduceDIte, Nat.add_sub_cancel]
  rfl

private lemma sum_shiftPairCoeff_local {k : ℕ} (u v : Fin (k + 1) → ℝ) (f : ℤ → ℝ) (z : ℤ) :
    (∑ i : Fin (k + 1), u i * f (z + 1 + (i.val : ℤ))) +
      (∑ i : Fin (k + 1), v i * f (z + (i.val : ℤ))) =
      ∑ j : Fin (k + 2), shiftPairCoeff u v j * f (z + (j.val : ℤ)) := by
  have hs1 : (∑ j : Fin (k + 2),
      (if 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) * f (z + (j.val : ℤ))) =
      ∑ i : Fin (k + 1), u i * f (z + 1 + (i.val : ℤ)) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_mul,
      zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 2; push_cast; ring
  have hs2 : (∑ j : Fin (k + 2),
      (if h : j.val < k + 1 then v ⟨j.val, h⟩ else 0) * f (z + (j.val : ℤ))) =
      ∑ i : Fin (k + 1), v i * f (z + (i.val : ℤ)) := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte,
      zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
  rw [← hs1, ← hs2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [shiftPairCoeff_apply]; ring

/-- Difference `(T_n - 1)` acting on a pure-`N` discrete Darboux expansion (`\ref{agg}`). -/
theorem diffN_discreteDarbouxExpansionN {k : ℕ} (A : Fin (k + 1) → ℤ → ℤ → ℝ) (N : ℤ → ℝ)
    (n m : ℤ) :
    discreteDarbouxExpansionN A N (n + 1) m - discreteDarbouxExpansionN A N n m =
      ∑ j : Fin (k + 2),
        shiftPairCoeff (fun i ↦ A i (n + 1) m) (fun i ↦ -A i n m) j * N (n + (j.val : ℤ)) := by
  rw [← sum_shiftPairCoeff_local (fun i ↦ A i (n + 1) m) (fun i ↦ -A i n m) N n,
    discreteDarbouxExpansionN_apply, discreteDarbouxExpansionN_apply]
  simp_rw [neg_mul, Finset.sum_neg_distrib]; ring

private lemma shiftPairCoeff_eq_mul_of_rec {k : ℕ} (A : Fin (k + 1) → ℤ → ℤ → ℝ)
    (α : ℤ → ℤ → ℝ) (lam : Fin (k + 2) → ℤ → ℝ)
    (h0 : ∀ n m, A 0 n m = -α n m * lam 0 n)
    (hstep : ∀ i : Fin k, ∀ n m,
      A i.succ n m = A i.castSucc (n + 1) m - α n m * lam i.succ.castSucc n)
    (hlast : ∀ n m, A (Fin.last k) (n + 1) m = α n m * lam (Fin.last (k + 1)) n)
    (n m : ℤ) (j : Fin (k + 2)) :
    shiftPairCoeff (fun r ↦ A r (n + 1) m) (fun r ↦ -A r n m) j = α n m * lam j n := by
  refine Fin.lastCases ?_ (Fin.cases ?_ fun i ↦ ?_) j
  · simp only [shiftPairCoeff_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero,
      Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
    exact hlast n m
  · rw [Fin.castSucc_zero]; simp only [shiftPairCoeff_apply, Fin.val_zero, lt_self_iff_false,
      ↓reduceIte, Nat.zero_lt_succ, ↓reduceDIte, zero_add]
    have h0' := h0 n m; change A ⟨0, Nat.zero_lt_succ k⟩ n m = -α n m * lam 0 n at h0'; linarith
  · rw [shiftPairCoeff_succ_castSucc]; linarith [hstep i n m]

/-- Extracting `m`-independent coefficients `\lambda_{j,n}` from `(T_n - 1) \psi_r = \alpha_{n,m}
\tilde N_n` when `\alpha_{n,m}` vanishes nowhere. -/
theorem lemma4_shiftCoeff_factor {k : ℕ} (A : Fin (k + 1) → ℤ → ℤ → ℝ) (α : ℤ → ℤ → ℝ)
    (hα : ∀ n m, α n m ≠ 0)
    (hfac : ∀ N : ℤ → ℝ, ∃ Ntilde : ℤ → ℝ, ∀ n m : ℤ,
      discreteDarbouxExpansionN A N (n + 1) m - discreteDarbouxExpansionN A N n m =
        α n m * Ntilde n) :
    ∃ lam : Fin (k + 2) → ℤ → ℝ,
      (∀ n m, A 0 n m = -α n m * lam 0 n) ∧
      (∀ i : Fin k, ∀ n m,
        A i.succ n m = A i.castSucc (n + 1) m - α n m * lam i.succ.castSucc n) ∧
      (∀ n m, A (Fin.last k) (n + 1) m = α n m * lam (Fin.last (k + 1)) n) := by
  let lam : Fin (k + 2) → ℤ → ℝ :=
    fun j n ↦ shiftPairCoeff (fun i ↦ A i (n + 1) 0) (fun i ↦ -A i n 0) j / α n 0
  have hshift : ∀ (j : Fin (k + 2)) (n m : ℤ),
      shiftPairCoeff (fun i ↦ A i (n + 1) m) (fun i ↦ -A i n m) j = α n m * lam j n := by
    intro j n m; obtain ⟨Ntilde, hNt⟩ := hfac (fun z ↦ if z = n + (j.val : ℤ) then 1 else 0)
    have heval : ∀ m',
        shiftPairCoeff (fun i ↦ A i (n + 1) m') (fun i ↦ -A i n m') j = α n m' * Ntilde n :=
      fun m' ↦ by
        have hm' := hNt n m'; rw [diffN_discreteDarbouxExpansionN] at hm'
        rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
          simp [show n + (j'.val : ℤ) ≠ n + (j.val : ℤ) from fun h ↦ hj' (Fin.ext (by omega))])
          (fun hm ↦ (hm (Finset.mem_univ j)).elim)] at hm'
        simpa using hm'
    have hNt_eq : Ntilde n = lam j n := by dsimp only [lam]; rw [heval 0]; field_simp [hα n 0]
    rw [heval m, hNt_eq]
  refine ⟨lam, fun n m ↦ ?_, fun i n m ↦ ?_, fun n m ↦ ?_⟩
  · have h0 := hshift 0 n m; simp only [shiftPairCoeff_apply, Fin.val_zero, lt_self_iff_false,
      ↓reduceIte, Nat.zero_lt_succ, ↓reduceDIte, zero_add] at h0
    change -A 0 n m = α n m * lam 0 n at h0; linarith
  · have hi := hshift i.succ.castSucc n m; rw [shiftPairCoeff_succ_castSucc] at hi; linarith
  · have hl := hshift (Fin.last (k + 1)) n m; simpa [shiftPairCoeff_apply, Fin.last] using hl

/-- Explicit telescoping formula for `A_{i,n,m}` from the recurrence in Lemma 4. -/
theorem lemma4_coeffA_explicit {k : ℕ} (A : Fin (k + 1) → ℤ → ℤ → ℝ) (α : ℤ → ℤ → ℝ)
    (lam : Fin (k + 2) → ℤ → ℝ)
    (h0 : ∀ n m, A 0 n m = -α n m * lam 0 n)
    (hstep : ∀ i : Fin k, ∀ n m,
      A i.succ n m = A i.castSucc (n + 1) m - α n m * lam i.succ.castSucc n)
    (i : Fin (k + 1)) (n m : ℤ) :
    A i n m = -∑ j : Fin (i.val + 1),
      lam ⟨i.val - j.val, by omega⟩ (n + (j.val : ℤ)) * α (n + (j.val : ℤ)) m := by
  rcases i with ⟨iv, hiv⟩
  induction iv generalizing n with
  | zero =>
    change A 0 n m =
      -∑ j : Fin 1, lam ⟨0 - j.val, by omega⟩ (n + (j.val : ℤ)) * α (n + (j.val : ℤ)) m
    rw [h0 n m, Fin.sum_univ_one]; simp only [Fin.val_zero, tsub_zero, Int.ofNat_zero, add_zero]
    rw [show (⟨0, by omega⟩ : Fin (k + 2)) = 0 from rfl]; ring
  | succ iv ih =>
    have hst := hstep ⟨iv, by omega⟩ n m
    change A ⟨iv + 1, hiv⟩ n m = A ⟨iv, by omega⟩ (n + 1) m - α n m * lam ⟨iv + 1, by omega⟩ n
      at hst
    rw [hst, ih (n + 1) (by omega)]; conv_rhs => arg 1; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, tsub_zero, Int.ofNat_zero, add_zero, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    have hcongr : (∑ j : Fin (iv + 1),
        lam ⟨iv - j.val, by omega⟩ (n + 1 + (j.val : ℤ)) * α (n + 1 + (j.val : ℤ)) m) =
        ∑ j : Fin (iv + 1),
          lam ⟨iv + 1 - (j.val + 1), by omega⟩ (n + ((j.val : ℤ) + 1)) *
            α (n + ((j.val : ℤ) + 1)) m :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show n + 1 + (j.val : ℤ) = n + ((j.val : ℤ) + 1) by ring,
          show (⟨iv - j.val, by omega⟩ : Fin (k + 2)) = ⟨iv + 1 - (j.val + 1), by omega⟩ from
            Fin.ext (by dsimp; omega)]
    rw [hcongr]; ring

/-- **Lemma 4 (`\ref{diffeq}`)**: Under the factorized recurrence for `A`, `\alpha_{n,m}`
satisfies `\sum_{j=0}^{k+1} \lambda_{j, n + k + 1 - j} \alpha_{n + k + 1 - j, m} = 0`. -/
theorem lemma4_alpha_difference_eq {k : ℕ} (A : Fin (k + 1) → ℤ → ℤ → ℝ) (α : ℤ → ℤ → ℝ)
    (lam : Fin (k + 2) → ℤ → ℝ)
    (h0 : ∀ n m, A 0 n m = -α n m * lam 0 n)
    (hstep : ∀ i : Fin k, ∀ n m,
      A i.succ n m = A i.castSucc (n + 1) m - α n m * lam i.succ.castSucc n)
    (hlast : ∀ n m, A (Fin.last k) (n + 1) m = α n m * lam (Fin.last (k + 1)) n)
    (n m : ℤ) :
    ∑ j : Fin (k + 2),
      lam j (n + ((k + 1 - j.val : ℕ) : ℤ)) * α (n + ((k + 1 - j.val : ℕ) : ℤ)) m = 0 := by
  have hexp := lemma4_coeffA_explicit A α lam h0 hstep (Fin.last k) (n + 1) m
  rw [hlast n m] at hexp
  have hreidx :
      (∑ j : Fin (k + 2),
          lam j (n + ((k + 1 - j.val : ℕ) : ℤ)) * α (n + ((k + 1 - j.val : ℕ) : ℤ)) m) =
        ∑ j : Fin (k + 2),
          lam ⟨k + 1 - j.val, by omega⟩ (n + (j.val : ℤ)) * α (n + (j.val : ℤ)) m :=
    Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by
      have hj : (Fin.revPerm j).val = k + 1 - j.val := by simp [Fin.val_rev]
      rw [show (⟨k + 1 - (Fin.revPerm j).val, by omega⟩ : Fin (k + 2)) = j from
        Fin.ext (by change k + 1 - (Fin.revPerm j).val = j.val
                    rw [hj]; exact Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt)),
        show Fin.revPerm j = ⟨k + 1 - j.val, by omega⟩ from Fin.ext hj]
  rw [hreidx, Fin.sum_univ_succ]
  simp only [Fin.val_zero, tsub_zero, Int.ofNat_zero, add_zero, Fin.val_succ,
    Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one]
  have hsum : (∑ j : Fin (k + 1),
      lam ⟨k - j.val, by omega⟩ (n + ((j.val : ℤ) + 1)) * α (n + ((j.val : ℤ) + 1)) m) =
      ∑ j : Fin ((Fin.last k).val + 1),
        lam ⟨(Fin.last k).val - j.val, by omega⟩ (n + 1 + (j.val : ℤ)) *
          α (n + 1 + (j.val : ℤ)) m :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [Fin.val_last, show n + ((j.val : ℤ) + 1) = n + 1 + (j.val : ℤ) by ring]
  rw [show (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) from rfl, hsum]; linarith

/-- **Lemma 4 (solution-factorization form)**: If `(T_n - 1) \psi_r = \alpha_{n,m} \tilde N_n`
with `\alpha_{n,m}` nowhere zero, then `\alpha` solves the resulting order `k + 1` linear
difference equation in `n`. -/
theorem lemma4_alpha_difference_eq_of_factor {k : ℕ} (A : Fin (k + 1) → ℤ → ℤ → ℝ)
    (α : ℤ → ℤ → ℝ) (hα : ∀ n m, α n m ≠ 0)
    (hfac : ∀ N : ℤ → ℝ, ∃ Ntilde : ℤ → ℝ, ∀ n m : ℤ,
      discreteDarbouxExpansionN A N (n + 1) m - discreteDarbouxExpansionN A N n m =
        α n m * Ntilde n) :
    ∃ lam : Fin (k + 2) → ℤ → ℝ,
      (∀ n m, A 0 n m = -α n m * lam 0 n) ∧
      (∀ i : Fin k, ∀ n m,
        A i.succ n m = A i.castSucc (n + 1) m - α n m * lam i.succ.castSucc n) ∧
      (∀ n m, A (Fin.last k) (n + 1) m = α n m * lam (Fin.last (k + 1)) n) ∧
      (∀ n m, ∑ j : Fin (k + 2),
        lam j (n + ((k + 1 - j.val : ℕ) : ℤ)) * α (n + ((k + 1 - j.val : ℕ) : ℤ)) m = 0) := by
  obtain ⟨lam, h0, hstep, hlast⟩ := lemma4_shiftCoeff_factor A α hα hfac
  exact ⟨lam, h0, hstep, hlast, fun n m ↦ lemma4_alpha_difference_eq A α lam h0 hstep hlast n m⟩

/-- **Lemma 4 (independence of `\mu_{i,m}`)**: Any family `\nu_i` solving the direct order `k + 1`
difference equation `\sum_{j=0}^{k+1} \lambda_{j,n} \nu_{i, n+j} = 0` makes
`\sum_{j=0}^k A_{j,n,m} \nu_{i, n+j}` (and its negation `\mu_{i,m}`) independent of `n`. -/
theorem lemma4_indep_of_fundamental_sol {k : ℕ} (A : Fin (k + 1) → ℤ → ℤ → ℝ)
    (α : ℤ → ℤ → ℝ) (lam : Fin (k + 2) → ℤ → ℝ)
    (h0 : ∀ n m, A 0 n m = -α n m * lam 0 n)
    (hstep : ∀ i : Fin k, ∀ n m,
      A i.succ n m = A i.castSucc (n + 1) m - α n m * lam i.succ.castSucc n)
    (hlast : ∀ n m, A (Fin.last k) (n + 1) m = α n m * lam (Fin.last (k + 1)) n)
    (ν : Fin (k + 1) → ℤ → ℝ)
    (hν : ∀ i n, ∑ j : Fin (k + 2), lam j n * ν i (n + (j.val : ℤ)) = 0) :
    ∃ μ : Fin (k + 1) → ℤ → ℝ,
      (∀ i n m, (∑ j : Fin (k + 1), A j n m * ν i (n + (j.val : ℤ))) = -μ i m) ∧
      (∀ i n m, -(∑ j : Fin (k + 1), A j n m * ν i (n + (j.val : ℤ))) = μ i m) := by
  let μ : Fin (k + 1) → ℤ → ℝ := fun i m ↦ -∑ j : Fin (k + 1), A j 0 m * ν i (j.val : ℤ)
  have hconst : ∀ i n m,
      (∑ j : Fin (k + 1), A j n m * ν i (n + (j.val : ℤ))) = -μ i m := fun i n m ↦ by
    have hz := eq_at_zero_of_add_one (fun n' ↦ discreteDarbouxExpansionN A (ν i) n' m)
      (fun n' ↦ by
        have hdiff := diffN_discreteDarbouxExpansionN A (ν i) n' m
        simp_rw [shiftPairCoeff_eq_mul_of_rec A α lam h0 hstep hlast n' m, mul_assoc,
          ← Finset.mul_sum, hν i n', mul_zero] at hdiff
        linarith) n
    change discreteDarbouxExpansionN A (ν i) n m = -μ i m
    rw [hz, discreteDarbouxExpansionN_apply]; simp [μ]
  exact ⟨μ, hconst, fun i n m ↦ by rw [hconst i n m, neg_neg]⟩

/-! ## 4. Proposition 6 (`\label{ahh,ajj}`, lines 654–691) -/

/-- The `(k + 2) × (k + 2)` Cramer matrix `\Delta_{1,n,m}` (`\ref{ahh}`) with row `0` given by
`(M_m, N_n, ..., N_{n+k})` and rows `i.succ` given by `(\mu_{i,m}, \nu_{i,n}, ..., \nu_{i,n+k})`.
-/
@[expose] def discreteCramerMatrix (k : ℕ) (ν μ : Fin (k + 1) → ℤ → ℝ)
    (N M : ℤ → ℝ) (n m : ℤ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Fin.cases (Fin.cons (M m) fun j ↦ N (n + (j.val : ℤ)))
    (fun i ↦ Fin.cons (μ i m) fun j ↦ ν i (n + (j.val : ℤ)))

/-- Definitional unfolding of `discreteCramerMatrix` at row `0`. -/
@[simp, grind =] theorem discreteCramerMatrix_zero (k : ℕ)
    (ν μ : Fin (k + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ) :
    discreteCramerMatrix k ν μ N M n m 0 = Fin.cons (M m) (fun j ↦ N (n + (j.val : ℤ))) := rfl

/-- Definitional unfolding of `discreteCramerMatrix` at row `i.succ`. -/
@[simp, grind =] theorem discreteCramerMatrix_succ (k : ℕ)
    (ν μ : Fin (k + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ) (i : Fin (k + 1)) :
    discreteCramerMatrix k ν μ N M n m i.succ =
      Fin.cons (μ i m) (fun j ↦ ν i (n + (j.val : ℤ))) := rfl

/-- Compatibility between `discreteCramerMatrix k` and `discreteDarbouxMatrix 0 k`. -/
theorem discreteCramerMatrix_eq_discreteDarbouxMatrix (k : ℕ)
    (ν μ : Fin (k + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ) :
    discreteCramerMatrix k ν μ N M n m =
      (discreteDarbouxMatrix 0 k (fun i ↦ ν (i.cast (Nat.zero_add (k + 1))))
        (fun i ↦ μ (i.cast (Nat.zero_add (k + 1)))) N M n m).reindex
        (finCongr (by omega)) (finCongr (by omega)) := by
  ext i j
  refine Fin.cases (fun j' ↦ Fin.cases ?_ ?_ j') (fun i' j' ↦ Fin.cases ?_ ?_ j') i j <;>
    simp [discreteDarbouxRow]

/-- The `(0, 0)` adjugate cofactor of `discreteCramerMatrix k ν μ N M n m` is the Casoratian
determinant `discreteCasoratianDet (k + 1) ν n`. -/
theorem discreteCramerMatrix_adjugate_zero_zero (k : ℕ)
    (ν μ : Fin (k + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ) :
    (discreteCramerMatrix k ν μ N M n m).adjugate 0 0 =
      discreteCasoratianDet (k + 1) ν n := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun j _ ↦ by simp [Matrix.updateRow_self]), add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, Pi.single_eq_same]
  have hsub : (((discreteCramerMatrix k ν μ N M n m).updateRow 0 (Pi.single 0 (1 : ℝ))).submatrix
      Fin.succ (0 : Fin (k + 2)).succAbove) = discreteCasoratian (k + 1) ν n := by
    ext i j; rw [Fin.succAbove_zero]; simp
  rw [hsub, discreteCasoratianDet_apply]

/-- **Proposition 6 (Cramer's rule ratio, `\ref{ahh}`, `\ref{ajj}`)**: If `\psi_r` solves system
`(\ref{akk})` and `\Delta(n) \ne 0`, then `\psi_r = \Delta_1 / \Delta`. -/
theorem proposition6_cramer_ratio (r s : ℕ) (A : Fin (r + s + 1) → ℤ → ℤ → ℝ)
    (ν μ : Fin (r + s + 1) → ℤ → ℝ) (N M : ℤ → ℝ) (ψr : ℤ → ℤ → ℝ)
    (hψ : ∀ n m, ψr n m = discreteDarbouxExpansionN A N n m + M m)
    (hsys : ∀ i : Fin (r + s + 1), ∀ n m : ℤ,
      -(∑ j : Fin (r + s + 1), A j n m * ν i (n + (j.val : ℤ))) = μ i m)
    (hΔ : ∀ n, discreteCasoratianDet (r + s + 1) ν n ≠ 0) (n m : ℤ) :
    ψr n m =
      (discreteCramerMatrix (r + s) ν μ N M n m).det /
        discreteCasoratianDet (r + s + 1) ν n := by
  let D := discreteCramerMatrix (r + s) ν μ N M n m
  let v : Fin (r + s + 2) → ℝ := Fin.cons 1 (fun j ↦ A j n m)
  have hrow0 : (D *ᵥ v) 0 = ψr n m := by
    change (∑ k, D 0 k * v k) = ψr n m
    rw [Fin.sum_univ_succ, hψ n m, discreteDarbouxExpansionN_apply]
    simp only [D, v, discreteCramerMatrix_zero, Fin.cons_zero, Fin.cons_succ, mul_one]
    rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have htail : ∀ i : Fin (r + s + 1), (D *ᵥ v) i.succ = 0 := fun i ↦ by
    change (∑ k, D i.succ k * v k) = 0; rw [Fin.sum_univ_succ]
    simp only [D, v, discreteCramerMatrix_succ, Fin.cons_zero, Fin.cons_succ, mul_one]
    simp_rw [mul_comm (ν i _) (A _ n m)]; linarith [hsys i n m]
  have hadj := discreteCramerMatrix_adjugate_zero_zero (r + s) ν μ N M n m
  have hcramer := discrete_eval_zero_eq_div_mul_det_of_tail_eq_zero D v htail (hadj ▸ hΔ n)
  rw [hrow0] at hcramer; have hv0 : v 0 = 1 := rfl; rw [hcramer, hadj, hv0]; ring

/-- Construction of seed functions `(\nu, \mu)` with nowhere-vanishing Casoratian determinant
solving `(\ref{akk})` from a factorized terminal operator `L_r = (T_m + a_{r,n,m})(T_n - 1)`
with nowhere-vanishing boundary coefficients. -/
theorem exists_cramer_seeds_of_op {k : ℕ} (L_r : DiscreteHyperbolicOp)
    (A : Fin (k + 1) → ℤ → ℤ → ℝ)
    (hL_r : L_r.IsNonDegenerate) (hb : L_r.b = fun _ _ ↦ -1) (hc : L_r.c = -L_r.a)
    (hA0 : ∀ n m, A 0 n m ≠ 0) (hAlast : ∀ n m, A (Fin.last k) n m ≠ 0)
    (hgen : ∀ ψ : ℤ → ℤ → ℝ,
      L_r.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = fun n m ↦ discreteDarbouxExpansionN A N n m + M m) :
    ∃ (ν μ : Fin (k + 1) → ℤ → ℝ),
      (∀ n, discreteCasoratianDet (k + 1) ν n ≠ 0) ∧
      (∀ i n m, -(∑ j : Fin (k + 1), A j n m * ν i (n + (j.val : ℤ))) = μ i m) := by
  let α : ℤ → ℤ → ℝ := fun n m ↦ solveRec1D (fun m' ↦ -L_r.a n m') 1 m
  have hα : ∀ n m, α n m ≠ 0 := fun n m ↦
    solveRec1D_ne_zero (fun m' ↦ neg_ne_zero.mpr (hL_r.1 n m')) one_ne_zero m
  obtain ⟨lam, h0, hstep, hlast⟩ := lemma4_shiftCoeff_factor A α hα fun N ↦ by
    have hsolN := (hgen (fun n m ↦ discreteDarbouxExpansionN A N n m)).mpr ⟨N, 0, by ext; simp⟩
    let φ := fun n m ↦ discreteDarbouxExpansionN A N (n + 1) m - discreteDarbouxExpansionN A N n m
    refine ⟨fun n ↦ φ n 0, fun n m ↦ ?_⟩
    have heq := @eq_solveRec1D_of_add_one _ (fun m' ↦ φ n m')
      (fun m' ↦ neg_ne_zero.mpr (hL_r.1 n m')) (fun m' ↦ by
        have hev := hsolN n m'; simp only [eval_apply, hb, hc, Pi.neg_apply] at hev
        dsimp only [φ]; linarith) m
    change φ n m = α n m * φ n 0; rw [heq, solveRec1D_eq_mul_one, mul_comm]
  have hlam0 : ∀ n, lam 0 n ≠ 0 := fun n hz ↦
    hA0 n 0 (by have := h0 n 0; rw [hz, mul_zero] at this; exact this)
  have hlamlast : ∀ n, lam (Fin.last (k + 1)) n ≠ 0 := fun n hz ↦
    hAlast (n + 1) 0 (by have := hlast n 0; rw [hz, mul_zero] at this; exact this)
  obtain ⟨μ, _, hμ_neg⟩ := lemma4_indep_of_fundamental_sol A α lam h0 hstep hlast
    (fundamentalSystem1D lam) (fundamentalSystem1D_solves lam hlam0 hlamlast)
  exact ⟨fundamentalSystem1D lam, μ,
    discreteCasoratianDet_fundamentalSystem1D_ne_zero lam hlam0 hlamlast, hμ_neg⟩

/-- **Proposition 6 (general solution of `L_r \psi = 0`)**: For `L_r = (T_m + a_{r,n,m})(T_n - 1)`
with general solution `\psi_{r,n,m} = \sum_{j=0}^{r+s} A_{j,n,m} N_{n+j} + M_m` and nowhere-zero
boundary coefficients, there exist `\nu, \mu` with `\Delta(n) \ne 0` such that the general
solution of `L_r \psi = 0` is given by `\Delta_1 / \Delta`. -/
theorem proposition6_general_sol_cramer (r s : ℕ) (L_r : DiscreteHyperbolicOp)
    (A : Fin (r + s + 1) → ℤ → ℤ → ℝ)
    (hL_r : L_r.IsNonDegenerate) (hb : L_r.b = fun _ _ ↦ -1) (hc : L_r.c = -L_r.a)
    (hA0 : ∀ n m, A 0 n m ≠ 0) (hAlast : ∀ n m, A (Fin.last (r + s)) n m ≠ 0)
    (hgen : ∀ ψ : ℤ → ℤ → ℝ,
      L_r.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = fun n m ↦ discreteDarbouxExpansionN A N n m + M m) :
    ∃ (ν μ : Fin (r + s + 1) → ℤ → ℝ),
      (∀ n, discreteCasoratianDet (r + s + 1) ν n ≠ 0) ∧
      (∀ ψ : ℤ → ℤ → ℝ, L_r.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ∀ n m : ℤ,
        ψ n m = (discreteCramerMatrix (r + s) ν μ N M n m).det /
          discreteCasoratianDet (r + s + 1) ν n) := by
  obtain ⟨ν, μ, hΔ, hμ_neg⟩ := exists_cramer_seeds_of_op L_r A hL_r hb hc hA0 hAlast hgen
  refine ⟨ν, μ, hΔ, fun ψ ↦ ?_⟩; rw [hgen ψ]; constructor
  · rintro ⟨N, M, rfl⟩
    exact ⟨N, M, fun n m ↦ proposition6_cramer_ratio r s A ν μ N M _ (fun _ _ ↦ rfl) hμ_neg hΔ n m⟩
  · rintro ⟨N, M, hratio⟩
    exact ⟨N, M, by ext n m; rw [hratio n m]; exact
      (proposition6_cramer_ratio r s A ν μ N M _ (fun _ _ ↦ rfl) hμ_neg hΔ n m).symm⟩

/-! ## 5. Lemma 5 (`\label{all}`, lines 716–743) -/

/-- Cramer-solved `N`-shift coefficients `A_{j,n,m}` of system `(\ref{akk})`. -/
@[expose] noncomputable def cramerCoeffA {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ)
    (j : Fin (k + 1)) (n m : ℤ) : ℝ :=
  -(discreteCasoratianDet (k + 1) ν n)⁻¹ *
    ∑ i : Fin (k + 1), (discreteCasoratian (k + 1) ν n).adjugate j i * μ i m

/-- Definitional unfolding of `cramerCoeffA`. -/
@[simp, grind =] theorem cramerCoeffA_apply {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ)
    (j : Fin (k + 1)) (n m : ℤ) :
    cramerCoeffA ν μ j n m =
      -(discreteCasoratianDet (k + 1) ν n)⁻¹ *
        ∑ i : Fin (k + 1), (discreteCasoratian (k + 1) ν n).adjugate j i * μ i m := rfl

/-- `cramerCoeffA ν μ` solves linear system `(\ref{akk})` whenever `\Delta(n) \ne 0`. -/
theorem cramerCoeffA_solves {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ) {n : ℤ}
    (hΔ : discreteCasoratianDet (k + 1) ν n ≠ 0) (i : Fin (k + 1)) (m : ℤ) :
    -(∑ j : Fin (k + 1), cramerCoeffA ν μ j n m * ν i (n + (j.val : ℤ))) = μ i m := by
  let C := discreteCasoratian (k + 1) ν n; let v : Fin (k + 1) → ℝ := fun r ↦ μ r m
  have hCdet : C.det ≠ 0 := hΔ
  have hmul : (C *ᵥ (C.adjugate *ᵥ v)) i = C.det * v i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
  have hsum : (C *ᵥ (C.adjugate *ᵥ v)) i =
      C.det * -(∑ j : Fin (k + 1), cramerCoeffA ν μ j n m * ν i (n + (j.val : ℤ))) := by
    change ∑ j, ν i (n + (j.val : ℤ)) * ∑ r, C.adjugate j r * μ r m = _
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [cramerCoeffA_apply]
    change ν i (n + (j.val : ℤ)) * ∑ r, C.adjugate j r * μ r m =
      -(C.det * ((-C.det⁻¹ * ∑ r, C.adjugate j r * μ r m) * ν i (n + (j.val : ℤ))))
    field_simp [hCdet]
  rw [hsum] at hmul; exact mul_left_cancel₀ hCdet hmul

/-- Uniqueness of the solution `cramerCoeffA ν μ` of `(\ref{akk})` when `\Delta(n) \ne 0`. -/
theorem cramerCoeffA_unique {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ) {n m : ℤ}
    (hΔ : discreteCasoratianDet (k + 1) ν n ≠ 0) (A' : Fin (k + 1) → ℝ)
    (hsol : ∀ i : Fin (k + 1), -(∑ j : Fin (k + 1), A' j * ν i (n + (j.val : ℤ))) = μ i m)
    (j : Fin (k + 1)) : A' j = cramerCoeffA ν μ j n m := by
  let C := discreteCasoratian (k + 1) ν n; let u : Fin (k + 1) → ℝ := fun r ↦ -A' r
  have hCdet : C.det ≠ 0 := hΔ
  have hCu : ∀ i, (C *ᵥ u) i = μ i m := fun i ↦ by
    change (∑ r, ν i (n + (r.val : ℤ)) * (-A' r)) = μ i m
    have := hsol i; rw [← Finset.sum_neg_distrib] at this; simpa [mul_comm] using this
  have hmul : (C.adjugate *ᵥ (C *ᵥ u)) j = C.det * u j := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
  have hrhs : (C.adjugate *ᵥ (C *ᵥ u)) j = -(C.det * cramerCoeffA ν μ j n m) := by
    change ∑ i, C.adjugate j i * (C *ᵥ u) i = _
    simp only [hCu, cramerCoeffA_apply, discreteCasoratianDet_apply]
    dsimp only [C]
    set S := ∑ i : Fin (k + 1), (discreteCasoratian (k + 1) ν n).adjugate j i * μ i m
    have hCdet' : (discreteCasoratian (k + 1) ν n).det ≠ 0 := hΔ
    field_simp [hCdet']
  rw [hrhs] at hmul
  have hu := mul_left_cancel₀ hCdet (by linarith : C.det * u j = C.det * -cramerCoeffA ν μ j n m)
  dsimp only [u] at hu; linarith

/-- Explicit `\alpha_{n,m}` associated with `(\nu, \mu)` via `A_{k, n+1, m}` in Lemma 5. -/
@[expose] noncomputable def cramerAlpha {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ) (n m : ℤ) : ℝ :=
  cramerCoeffA ν μ (Fin.last k) (n + 1) m

/-- Definitional unfolding of `cramerAlpha`. -/
@[simp, grind =] theorem cramerAlpha_apply {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ) (n m : ℤ) :
    cramerAlpha ν μ n m = cramerCoeffA ν μ (Fin.last k) (n + 1) m := rfl

/-- Factorized terminal operator `L_r = (T_m + \gamma_{n,m})(T_n - 1)` from Lemma 5, with
`\gamma_{n,m} = -\alpha_{n,m+1} / \alpha_{n,m}`. -/
@[expose] noncomputable def cramerDiffOp {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ) :
    DiscreteHyperbolicOp where
  a n m := -(cramerAlpha ν μ n (m + 1) / cramerAlpha ν μ n m)
  b _ _ := -1
  c n m := cramerAlpha ν μ n (m + 1) / cramerAlpha ν μ n m

@[simp, grind =] theorem cramerDiffOp_a {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ) (n m : ℤ) :
    (cramerDiffOp ν μ).a n m = -(cramerAlpha ν μ n (m + 1) / cramerAlpha ν μ n m) := rfl

@[simp, grind =] theorem cramerDiffOp_b {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ) (n m : ℤ) :
    (cramerDiffOp ν μ).b n m = -1 := rfl

@[simp, grind =] theorem cramerDiffOp_c {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ) (n m : ℤ) :
    (cramerDiffOp ν μ).c n m = cramerAlpha ν μ n (m + 1) / cramerAlpha ν μ n m := rfl

/-- Normalized coefficients `\lambda_{j,n}` (`\lambda_{k+1,n} = 1`) of the order `k + 1`
difference equation annihilating `\nu_0, ..., \nu_k`. -/
@[expose] noncomputable def cramerLambda {k : ℕ} (ν : Fin (k + 1) → ℤ → ℝ)
    (j : Fin (k + 2)) (n : ℤ) : ℝ :=
  if h : j.val < k + 1 then
    -((discreteCasoratianDet (k + 1) ν n)⁻¹ *
      ∑ i : Fin (k + 1),
        (discreteCasoratian (k + 1) ν n).adjugate ⟨j.val, h⟩ i * ν i (n + ((k + 1 : ℕ) : ℤ)))
  else 1

private lemma cramerLambda_last {k : ℕ} (ν : Fin (k + 1) → ℤ → ℝ) (n : ℤ) :
    cramerLambda ν (Fin.last (k + 1)) n = 1 := by simp [cramerLambda, Fin.last]

private lemma cramerLambda_solves {k : ℕ} (ν : Fin (k + 1) → ℤ → ℝ) {n : ℤ}
    (hΔ : discreteCasoratianDet (k + 1) ν n ≠ 0) (i : Fin (k + 1)) :
    ∑ j : Fin (k + 2), cramerLambda ν j n * ν i (n + (j.val : ℤ)) = 0 := by
  rw [Fin.sum_univ_castSucc, cramerLambda_last]
  have hsol := cramerCoeffA_solves ν (fun r _ ↦ ν r (n + ((k + 1 : ℕ) : ℤ))) hΔ i 0
  have hcongr : (∑ j : Fin (k + 1),
      cramerLambda ν j.castSucc n * ν i (n + (j.castSucc.val : ℤ))) =
      ∑ j, cramerCoeffA ν (fun r _ ↦ ν r (n + ((k + 1 : ℕ) : ℤ))) j n 0 *
        ν i (n + (j.val : ℤ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [cramerLambda, Fin.val_castSucc, j.isLt, ↓reduceDIte, cramerCoeffA_apply]
      rw [Fin.eta j j.isLt]; ring
  rw [hcongr]; simp only [Fin.val_last]; linarith

private lemma cramerLambda_zero_ne_zero {k : ℕ} (ν : Fin (k + 1) → ℤ → ℝ) {n : ℤ}
    (hΔ0 : discreteCasoratianDet (k + 1) ν n ≠ 0)
    (hΔ1 : discreteCasoratianDet (k + 1) ν (n + 1) ≠ 0) : cramerLambda ν 0 n ≠ 0 := by
  intro hz; let C₁ := discreteCasoratian (k + 1) ν (n + 1)
  let u : Fin (k + 1) → ℝ := fun r ↦ cramerLambda ν r.succ n
  have hCu : ∀ i : Fin (k + 1), (C₁ *ᵥ u) i = 0 := fun i ↦ by
    change (∑ r : Fin (k + 1), ν i (n + 1 + (r.val : ℤ)) * cramerLambda ν r.succ n) = 0
    have hsum := cramerLambda_solves ν hΔ0 i
    rw [Fin.sum_univ_succ, hz, zero_mul, zero_add] at hsum; rw [← hsum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_comm]; congr 2; simp only [Fin.val_succ]; push_cast; ring
  have hmul : (C₁.adjugate *ᵥ (C₁ *ᵥ u)) (Fin.last k) = C₁.det * u (Fin.last k) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
  have hzero : (C₁.adjugate *ᵥ (C₁ *ᵥ u)) (Fin.last k) = 0 := by
    change ∑ i, C₁.adjugate (Fin.last k) i * (C₁ *ᵥ u) i = 0; simp [hCu]
  rw [hzero, show u (Fin.last k) = 1 from cramerLambda_last ν n, mul_one] at hmul
  exact hΔ1 hmul.symm

private lemma cramerCoeffA_shiftPair {k : ℕ} (ν μ : Fin (k + 1) → ℤ → ℝ)
    (hΔ : ∀ n, discreteCasoratianDet (k + 1) ν n ≠ 0) (j : Fin (k + 2)) (n m : ℤ) :
    shiftPairCoeff (fun r ↦ cramerCoeffA ν μ r (n + 1) m)
        (fun r ↦ -cramerCoeffA ν μ r n m) j = cramerAlpha ν μ n m * cramerLambda ν j n := by
  let D := shiftPairCoeff (fun r ↦ cramerCoeffA ν μ r (n + 1) m)
    (fun r ↦ -cramerCoeffA ν μ r n m)
  let α := cramerAlpha ν μ n m; change D j = α * cramerLambda ν j n
  have hDlast : D (Fin.last (k + 1)) = α := by simp [D, shiftPairCoeff_apply, Fin.last, α]
  have hDsol : ∀ i : Fin (k + 1), ∑ r, D r * ν i (n + (r.val : ℤ)) = 0 := fun i ↦ by
    dsimp only [D]; rw [← sum_shiftPairCoeff_local]
    have h1 := cramerCoeffA_solves ν μ (hΔ (n + 1)) i m
    have h2 := cramerCoeffA_solves ν μ (hΔ n) i m
    simp_rw [neg_mul, Finset.sum_neg_distrib]; linarith
  rcases j with ⟨jv, hjv⟩
  by_cases hlt : jv < k + 1
  · let C := discreteCasoratian (k + 1) ν n
    let w : Fin (k + 1) → ℝ := fun r ↦ D r.castSucc - α * cramerLambda ν r.castSucc n
    have hCw : ∀ i, (C *ᵥ w) i = 0 := fun i ↦ by
      have h1 := hDsol i; rw [Fin.sum_univ_castSucc, hDlast] at h1
      have h2 := cramerLambda_solves ν (hΔ n) i; rw [Fin.sum_univ_castSucc, cramerLambda_last] at h2
      have hexp : (C *ᵥ w) i =
          (∑ r : Fin (k + 1), D r.castSucc * ν i (n + (r.castSucc.val : ℤ))) -
            α * (∑ r : Fin (k + 1),
              cramerLambda ν r.castSucc n * ν i (n + (r.castSucc.val : ℤ))) := by
        simp only [Matrix.mulVec, dotProduct, C, w, discreteCasoratian_apply, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by simp only [Fin.val_castSucc]; ring
      rw [hexp]; linear_combination h1 - α * h2
    have hmul : (C.adjugate *ᵥ (C *ᵥ w)) ⟨jv, hlt⟩ = C.det * w ⟨jv, hlt⟩ := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]
    have hzero : (C.adjugate *ᵥ (C *ᵥ w)) ⟨jv, hlt⟩ = 0 := by
      change ∑ i, C.adjugate ⟨jv, hlt⟩ i * (C *ᵥ w) i = 0; simp [hCw]
    have hw0 := (mul_eq_zero.mp (hmul.symm.trans hzero)).resolve_left (hΔ n)
    rw [show (⟨jv, hjv⟩ : Fin (k + 2)) = (⟨jv, hlt⟩ : Fin (k + 1)).castSucc from rfl]
    dsimp only [w] at hw0; linarith
  · obtain rfl : jv = k + 1 := by omega
    rw [show (⟨k + 1, hjv⟩ : Fin (k + 2)) = Fin.last (k + 1) from rfl, hDlast, cramerLambda_last,
      mul_one]

/-- **Lemma 5 (`\ref{all}`, lines 716–743)**: Given `\nu, \mu` with `\Delta(n) \ne 0` and
`\alpha_{n,m} \ne 0` everywhere, `cramerDiffOp ν μ` is non-degenerate with `h_r = 0`, its
Cramer-solved coefficients `A = cramerCoeffA ν μ` have non-vanishing boundary entries, and the
full general solution of `L_r \psi = 0` is `\sum_{j=0}^{r+s} A_{j,n,m} N_{n+j} + M_m`. -/
theorem lemma5_operator_of_casoratian (r s : ℕ) (ν μ : Fin (r + s + 1) → ℤ → ℝ)
    (hΔ : ∀ n, discreteCasoratianDet (r + s + 1) ν n ≠ 0)
    (hα : ∀ n m, cramerAlpha ν μ n m ≠ 0) :
    let L_r := cramerDiffOp ν μ
    let A := cramerCoeffA ν μ
    L_r.IsNonDegenerate ∧
    (∀ n m, L_r.hInv n m = 0) ∧
    (∀ n m, A 0 n m ≠ 0) ∧
    (∀ n m, A (Fin.last (r + s)) n m ≠ 0) ∧
    (∀ ψ : ℤ → ℤ → ℝ,
      L_r.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = fun n m ↦ discreteDarbouxExpansionN A N n m + M m) := by
  let L_r := cramerDiffOp ν μ; let A := cramerCoeffA ν μ
  refine ⟨⟨fun n m ↦ neg_ne_zero.mpr (div_ne_zero (hα n (m + 1)) (hα n m)),
      fun _ _ ↦ by norm_num [L_r, cramerDiffOp]⟩,
    fun n m ↦ by
      rw [hInv_apply]; dsimp only [L_r, cramerDiffOp]
      have := hα n (m + 1); have := hα n m; field_simp; ring,
    fun n m hz ↦ by
      have hsp := cramerCoeffA_shiftPair ν μ hΔ 0 n m
      simp only [shiftPairCoeff_apply, Fin.val_zero, lt_self_iff_false, ↓reduceIte,
        Nat.zero_lt_succ, ↓reduceDIte, zero_add] at hsp
      change -cramerCoeffA ν μ 0 n m = _ at hsp
      change cramerCoeffA ν μ 0 n m = 0 at hz; rw [hz, neg_zero] at hsp
      exact mul_ne_zero (hα n m) (cramerLambda_zero_ne_zero ν (hΔ n) (hΔ (n + 1))) hsp.symm,
    fun n m ↦ by
      have h1 := hα (n - 1) m; dsimp only [cramerAlpha] at h1
      rwa [show n - 1 + 1 = n by omega] at h1,
    fun ψ ↦ ?_⟩
  have hdiffN : ∀ (N : ℤ → ℝ) (n m : ℤ),
      discreteDarbouxExpansionN A N (n + 1) m - discreteDarbouxExpansionN A N n m =
        cramerAlpha ν μ n m * ∑ j, cramerLambda ν j n * N (n + (j.val : ℤ)) := fun N n m ↦ by
    rw [diffN_discreteDarbouxExpansionN]
    have hsum : (∑ j : Fin (r + s + 2),
        shiftPairCoeff (fun i ↦ A i (n + 1) m) (fun i ↦ -A i n m) j * N (n + (j.val : ℤ))) =
        ∑ j : Fin (r + s + 2),
          cramerAlpha ν μ n m * (cramerLambda ν j n * N (n + (j.val : ℤ))) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [cramerCoeffA_shiftPair ν μ hΔ j n m, mul_assoc]
    rw [hsum, ← Finset.mul_sum]
  constructor
  · intro hψ; let φ : ℤ → ℤ → ℝ := fun n m ↦ ψ (n + 1) m - ψ n m
    have hφ_rec : ∀ n m, φ n m = cramerAlpha ν μ n m * (φ n 0 / cramerAlpha ν μ n 0) :=
      fun n m ↦ by
        have hstep : ∀ m' : ℤ,
            φ n (m' + 1) / cramerAlpha ν μ n (m' + 1) = φ n m' / cramerAlpha ν μ n m' :=
          fun m' ↦ by
            have hev := hψ n m'; simp only [eval_apply, cramerDiffOp] at hev
            have ha1 := hα n m'; have ha2 := hα n (m' + 1)
            dsimp only [φ] at hev ⊢; field_simp [ha1, ha2] at hev ⊢; linarith
        exact ((div_eq_iff (hα n m)).mp
          (eq_at_zero_of_add_one (fun m' ↦ φ n m' / cramerAlpha ν μ n m') hstep m)).trans
          (mul_comm _ _)
    let N : ℤ → ℝ := solveOrder1D (cramerLambda ν) (fun n ↦ φ n 0 / cramerAlpha ν μ n 0) 0
    have hN := solveOrder1D_eq (cramerLambda ν) (fun n ↦ φ n 0 / cramerAlpha ν μ n 0) 0
      (fun n ↦ cramerLambda_zero_ne_zero ν (hΔ n) (hΔ (n + 1)))
      (fun n ↦ by rw [cramerLambda_last]; exact one_ne_zero)
    refine ⟨N, fun m ↦ ψ 0 m - discreteDarbouxExpansionN A N 0 m, ?_⟩; ext n m
    have hc := eq_at_zero_of_add_one (fun n' ↦ ψ n' m - discreteDarbouxExpansionN A N n' m)
      (fun n' ↦ by
        have h1 := hφ_rec n' m; have h2 := hdiffN N n' m; rw [hN n'] at h2
        dsimp only [φ] at h1; linarith) n
    linarith
  · rintro ⟨N, M, rfl⟩ n m; rw [eval_apply]; dsimp only [L_r, cramerDiffOp]
    have h1 := eq_add_of_sub_eq (hdiffN N n (m + 1))
    have h2 := eq_add_of_sub_eq (hdiffN N n m)
    dsimp only [A] at h1 h2
    rw [h1, h2]
    have ha := hα n m
    field_simp [ha]
    ring

end Papers.arxiv_2506_18603
end
