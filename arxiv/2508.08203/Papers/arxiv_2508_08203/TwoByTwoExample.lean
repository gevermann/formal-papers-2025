module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Ren-Cang Li, "A Note on
   Eigenvalues of Perturbed Hermitian Matrices", arXiv:2508.08203,
   https://arxiv.org/abs/2508.08203, DOI: https://doi.org/10.1016/j.laa.2004.08.026. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockPerturbation
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Two-by-Two Perturbed Hermitian Matrix Example (`arXiv:2508.08203v1`)

Motivating `2 × 2` Hermitian matrix example from Section 1 of Chi-Kwong Li and Ren-Cang Li,
*A Note on Eigenvalues of Perturbed Hermitian Matrices* (`arXiv:2508.08203v1`,
`lili4arXiv.tex`, lines 186–228), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `\label{eq:2by2H}`: `twoByTwoHermitian`, `twoByTwoHermitian_apply` (`@[simp]` entry lemmas),
  `twoByTwoHermitian_isHermitian`, `twoByTwoHermitian_charpoly`,
  `twoByTwoHermitian_eigenvalues₀_zero`, `twoByTwoHermitian_eigenvalues₀_one`,
  `twoByTwoHermitian_eigenvalues₀_zero_eq_add_discrim`,
  `twoByTwoHermitian_eigenvalues₀_one_eq_sub_discrim`, `twoByTwoHermitian_eigenvalues₀_charEq`,
  and `twoByTwoHermitian_nonvacuity`.
- `\label{eq:diff-2x2}`: `twoByTwoHermitian_eigenvalues₀_zero_sub`,
  `sub_twoByTwoHermitian_eigenvalues₀_one`, `twoByTwoHermitian_eigenvalues₀_zero_sub_eq_sub_one`,
  `twoByTwoHermitian_eigenvalues₀_zero_sub_eq_liLiBound`,
  `sub_twoByTwoHermitian_eigenvalues₀_one_eq_liLiBound`, unconditional nonnegativity
  (`twoByTwoHermitian_eigenvalues₀_zero_sub_nonneg`,
  `sub_twoByTwoHermitian_eigenvalues₀_one_nonneg`), strict positivity under `ε ≠ 0`
  (`twoByTwoHermitian_eigenvalues₀_zero_sub_pos`, `sub_twoByTwoHermitian_eigenvalues₀_one_pos`),
  and `twoByTwoHermitian_zero_eps_counterexample`.
- Lines 220–228: `|ε|` and `ε` bounds (`twoByTwoHermitian_eigenvalues₀_zero_sub_le_abs`,
  `sub_twoByTwoHermitian_eigenvalues₀_one_le_abs`, `..._of_nonneg`), `ε ^ 2 / (α - β)` bounds
  (`liLiBound_sub_le_sq_div`, `twoByTwoHermitian_eigenvalues₀_zero_sub_le_sq_div`,
  `sub_twoByTwoHermitian_eigenvalues₀_one_le_sq_div`), right-hand limits `α → β⁺`
  (`tendsto_liLiBound_sub_right`, `tendsto_twoByTwoHermitian_eigenvalues₀_zero_sub_right`,
  `tendsto_sub_twoByTwoHermitian_eigenvalues₀_one_right`, and `_of_nonneg` variants), and
  `twoByTwoHermitian_neg_eps_counterexample`.

## Formalization notes

Two statement discrepancies in `lili4arXiv.tex`
(`arXiv:2508.08203v1`, lines 198–228) are reflected in the formalized hypotheses:
1. At `\label{eq:diff-2x2}` (line 211), `0 < λ₊ - α` and `0 < β - λ₋` require `ε ≠ 0`
   (witnessed at `α = 2, β = 1, ε = 0` in `twoByTwoHermitian_zero_eps_counterexample`).
2. At lines 224–225, the source assumes only `ε ∈ ℝ` (line 199) yet writes `≤ ε` and `→ ε` as
   `α → β⁺`; for general `ε : ℝ`, both hold with `|ε|`, and with `ε` under `0 ≤ ε` (witnessed
   at `ε = -1` in `twoByTwoHermitian_neg_eps_counterexample`).
-/

public section

namespace Papers.arxiv_2508_08203

open Matrix
open scoped Topology

section MatrixDefinition

/-- The `2 × 2` Hermitian matrix with diagonal entries `α, β : ℝ` and off-diagonal entries
`ε : ℝ`, viewed over an `RCLike` scalar field `𝕜`. -/
def twoByTwoHermitian (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (α : 𝕜) else (ε : 𝕜))
    else (if j = 0 then (ε : 𝕜) else (β : 𝕜))

/-- Entrywise expansion of `twoByTwoHermitian`. -/
theorem twoByTwoHermitian_apply (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) (i j : Fin 2) :
    twoByTwoHermitian 𝕜 α β ε i j =
      if i = 0 then (if j = 0 then (α : 𝕜) else (ε : 𝕜))
      else (if j = 0 then (ε : 𝕜) else (β : 𝕜)) := by
  rw [twoByTwoHermitian, Matrix.of_apply]

@[simp]
theorem twoByTwoHermitian_zero_zero (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    twoByTwoHermitian 𝕜 α β ε 0 0 = (α : 𝕜) := by
  simp [twoByTwoHermitian_apply]

@[simp]
theorem twoByTwoHermitian_zero_one (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    twoByTwoHermitian 𝕜 α β ε 0 1 = (ε : 𝕜) := by
  simp [twoByTwoHermitian_apply]

@[simp]
theorem twoByTwoHermitian_one_zero (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    twoByTwoHermitian 𝕜 α β ε 1 0 = (ε : 𝕜) := by
  simp [twoByTwoHermitian_apply]

@[simp]
theorem twoByTwoHermitian_one_one (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    twoByTwoHermitian 𝕜 α β ε 1 1 = (β : 𝕜) := by
  simp [twoByTwoHermitian_apply]

/-- The `2 × 2` real-parameterized matrix `twoByTwoHermitian 𝕜 α β ε` is Hermitian. -/
theorem twoByTwoHermitian_isHermitian (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    (twoByTwoHermitian 𝕜 α β ε).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

end MatrixDefinition

section CharacteristicAndEigenvalues

open Polynomial

/-- Characteristic polynomial of `twoByTwoHermitian 𝕜 α β ε`. -/
theorem twoByTwoHermitian_charpoly (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    (twoByTwoHermitian 𝕜 α β ε).charpoly =
      X ^ 2 - C ((α + β : ℝ) : 𝕜) * X + C ((α * β - ε ^ 2 : ℝ) : 𝕜) := by
  rw [charpoly, det_fin_two, charmatrix_apply_eq, charmatrix_apply_eq,
    charmatrix_apply_ne _ 0 1 (by decide), charmatrix_apply_ne _ 1 0 (by decide)]
  simp only [twoByTwoHermitian_zero_zero, twoByTwoHermitian_one_one,
    twoByTwoHermitian_zero_one, twoByTwoHermitian_one_zero,
    RCLike.ofReal_add, RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_pow,
    C_add, C_sub, C_mul, C_pow]
  ring

private lemma twoByTwoHermitian_charpoly_factor (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    (twoByTwoHermitian 𝕜 α β ε).charpoly =
      (X - C (((α + β + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 : ℝ) : 𝕜)) *
        (X - C (((α + β - √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 : ℝ) : 𝕜)) := by
  set s := √((α - β) ^ 2 + 4 * ε ^ 2)
  have hsq : s ^ 2 = (α - β) ^ 2 + 4 * ε ^ 2 := Real.sq_sqrt (by positivity)
  have hsum : (α + β + s) / 2 + (α + β - s) / 2 = α + β := by ring
  have hprod : ((α + β + s) / 2) * ((α + β - s) / 2) = α * β - ε ^ 2 := by nlinarith
  calc (twoByTwoHermitian 𝕜 α β ε).charpoly
      = X ^ 2 - C ((α + β : ℝ) : 𝕜) * X + C ((α * β - ε ^ 2 : ℝ) : 𝕜) :=
        twoByTwoHermitian_charpoly 𝕜 α β ε
    _ = X ^ 2 - C (((((α + β + s) / 2) + ((α + β - s) / 2) : ℝ) : 𝕜)) * X +
          C (((((α + β + s) / 2) * ((α + β - s) / 2) : ℝ) : 𝕜)) := by rw [hsum, hprod]
    _ = (X - C (((α + β + s) / 2 : ℝ) : 𝕜)) * (X - C (((α + β - s) / 2 : ℝ) : 𝕜)) := by
        rw [RCLike.ofReal_add, RCLike.ofReal_mul, C_add, C_mul]; ring

private lemma twoByTwoHermitian_eigenvalues₀_pair (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 =
        (α + β + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 ∧
      (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 =
        (α + β - √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 := by
  set hA := twoByTwoHermitian_isHermitian 𝕜 α β ε
  set lamPlus : ℝ := (α + β + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2
  set lamMinus : ℝ := (α + β - √((α - β) ^ 2 + 4 * ε ^ 2)) / 2
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  have hroots :
      (twoByTwoHermitian 𝕜 α β ε).charpoly.roots = (lamPlus : 𝕜) ::ₘ {(lamMinus : 𝕜)} := by
    rw [twoByTwoHermitian_charpoly_factor,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hmap :
      ((twoByTwoHermitian 𝕜 α β ε).charpoly.roots.map RCLike.re) = lamPlus ::ₘ {lamMinus} := by
    rw [hroots, Multiset.map_cons, Multiset.map_singleton, RCLike.ofReal_re, RCLike.ofReal_re]
  have hle : lamMinus ≤ lamPlus := by
    have hsqrt : 0 ≤ √((α - β) ^ 2 + 4 * ε ^ 2) := Real.sqrt_nonneg _
    dsimp [lamPlus, lamMinus]; linarith
  have hlistSort :
      ((lamPlus ::ₘ {lamMinus} : Multiset ℝ)).sort (· ≥ ·) = [lamPlus, lamMinus] := by
    change (([lamPlus, lamMinus] : List ℝ) : Multiset ℝ).sort (· ≥ ·) = [lamPlus, lamMinus]
    rw [Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (List.pairwise_pair.mpr (decide_eq_true hle))
  have hfn : List.ofFn hA.eigenvalues₀ = [hA.eigenvalues₀ 0, hA.eigenvalues₀ 1] := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_ofFn, Fintype.card_fin] at hi
    rcases i with _ | _ | i <;> [rfl; rfl; omega]
  rw [hmap, hlistSort, hfn] at hsort
  injection hsort with h0 htail
  injection htail with h1 _
  exact ⟨h0.symm, h1.symm⟩

/-- Exact formula for the larger eigenvalue `λ₊` (`eigenvalues₀ 0`) of
`twoByTwoHermitian 𝕜 α β ε`. -/
theorem twoByTwoHermitian_eigenvalues₀_zero (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 =
      (α + β + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 :=
  (twoByTwoHermitian_eigenvalues₀_pair 𝕜 α β ε).1

/-- Exact formula for the smaller eigenvalue `λ₋` (`eigenvalues₀ 1`) of
`twoByTwoHermitian 𝕜 α β ε`. -/
theorem twoByTwoHermitian_eigenvalues₀_one (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 =
      (α + β - √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 :=
  (twoByTwoHermitian_eigenvalues₀_pair 𝕜 α β ε).2

/-- Alternative discriminant form of the larger eigenvalue `λ₊` of
`twoByTwoHermitian 𝕜 α β ε`. -/
theorem twoByTwoHermitian_eigenvalues₀_zero_eq_add_discrim (𝕜 : Type*) [RCLike 𝕜]
    (α β ε : ℝ) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 =
      (α + β + √((α + β) ^ 2 - 4 * (α * β - ε ^ 2))) / 2 := by
  rw [twoByTwoHermitian_eigenvalues₀_zero,
    show (α + β) ^ 2 - 4 * (α * β - ε ^ 2) = (α - β) ^ 2 + 4 * ε ^ 2 by ring]

/-- Alternative discriminant form of the smaller eigenvalue `λ₋` of
`twoByTwoHermitian 𝕜 α β ε`. -/
theorem twoByTwoHermitian_eigenvalues₀_one_eq_sub_discrim (𝕜 : Type*) [RCLike 𝕜]
    (α β ε : ℝ) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 =
      (α + β - √((α + β) ^ 2 - 4 * (α * β - ε ^ 2))) / 2 := by
  rw [twoByTwoHermitian_eigenvalues₀_one,
    show (α + β) ^ 2 - 4 * (α * β - ε ^ 2) = (α - β) ^ 2 + 4 * ε ^ 2 by ring]

/-- Both ordered eigenvalues of `twoByTwoHermitian 𝕜 α β ε` satisfy the quadratic characteristic
equation `λ ^ 2 - (α + β) * λ + (α * β - ε ^ 2) = 0`. -/
theorem twoByTwoHermitian_eigenvalues₀_charEq (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ)
    (i : Fin 2) :
    ((twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ i) ^ 2 -
        (α + β) * (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ i +
        (α * β - ε ^ 2) = 0 := by
  have hsq : (√((α - β) ^ 2 + 4 * ε ^ 2)) ^ 2 = (α - β) ^ 2 + 4 * ε ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h01 : i = 0 ∨ i = 1 := by omega
  rcases h01 with rfl | rfl
  · rw [show (0 : Fin 2) = (0 : Fin (Fintype.card (Fin 2))) from rfl,
      twoByTwoHermitian_eigenvalues₀_zero]; nlinarith
  · rw [show (1 : Fin 2) = (1 : Fin (Fintype.card (Fin 2))) from rfl,
      twoByTwoHermitian_eigenvalues₀_one]; nlinarith

end CharacteristicAndEigenvalues

section GapDifference

/-- Exact radical formula for `λ₊ - α` (holds unconditionally for all `α, β, ε : ℝ`). -/
theorem twoByTwoHermitian_eigenvalues₀_zero_sub (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 - α =
      (-(α - β) + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 := by
  rw [twoByTwoHermitian_eigenvalues₀_zero]; ring

/-- Exact radical formula for `β - λ₋` (holds unconditionally for all `α, β, ε : ℝ`). -/
theorem sub_twoByTwoHermitian_eigenvalues₀_one (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    β - (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 =
      (-(α - β) + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 := by
  rw [twoByTwoHermitian_eigenvalues₀_one]; ring

/-- Symmetry of the two perturbation gaps `λ₊ - α = β - λ₋`. -/
theorem twoByTwoHermitian_eigenvalues₀_zero_sub_eq_sub_one (𝕜 : Type*) [RCLike 𝕜]
    (α β ε : ℝ) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 - α =
      β - (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 := by
  rw [twoByTwoHermitian_eigenvalues₀_zero_sub, sub_twoByTwoHermitian_eigenvalues₀_one]

private lemma radical_gap_eq_liLiBound {α β : ℝ} (hge : β ≤ α) (ε : ℝ) :
    (-(α - β) + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 = Matrix.liLiBound (α - β) ε := by
  rw [Matrix.liLiBound_eq_sqrt_sub_div (sub_nonneg.mpr hge)]; ring

/-- Identification of `λ₊ - α` with `Matrix.liLiBound (α - β) ε` when `β ≤ α`. -/
theorem twoByTwoHermitian_eigenvalues₀_zero_sub_eq_liLiBound (𝕜 : Type*) [RCLike 𝕜]
    {α β : ℝ} (hge : β ≤ α) (ε : ℝ) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 - α = Matrix.liLiBound (α - β) ε := by
  rw [twoByTwoHermitian_eigenvalues₀_zero_sub, radical_gap_eq_liLiBound hge]

/-- Identification of `β - λ₋` with `Matrix.liLiBound (α - β) ε` when `β ≤ α`. -/
theorem sub_twoByTwoHermitian_eigenvalues₀_one_eq_liLiBound (𝕜 : Type*) [RCLike 𝕜]
    {α β : ℝ} (hge : β ≤ α) (ε : ℝ) :
    β - (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 = Matrix.liLiBound (α - β) ε := by
  rw [sub_twoByTwoHermitian_eigenvalues₀_one, radical_gap_eq_liLiBound hge]

private lemma radical_gap_nonneg (α β ε : ℝ) :
    0 ≤ (-(α - β) + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 := by
  have hle : |α - β| ≤ √((α - β) ^ 2 + 4 * ε ^ 2) :=
    Real.abs_le_sqrt (by linarith [sq_nonneg ε])
  linarith [le_abs_self (α - β)]

private lemma radical_gap_pos (α β : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    0 < (-(α - β) + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 := by
  have hlt : |α - β| < √((α - β) ^ 2 + 4 * ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [show (0 : ℝ) < 4 * ε ^ 2 by positivity])
  linarith [le_abs_self (α - β)]

/-- Unconditional nonnegativity of `λ₊ - α`. -/
theorem twoByTwoHermitian_eigenvalues₀_zero_sub_nonneg (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    0 ≤ (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 - α := by
  rw [twoByTwoHermitian_eigenvalues₀_zero_sub]; exact radical_gap_nonneg α β ε

/-- Unconditional nonnegativity of `β - λ₋`. -/
theorem sub_twoByTwoHermitian_eigenvalues₀_one_nonneg (𝕜 : Type*) [RCLike 𝕜] (α β ε : ℝ) :
    0 ≤ β - (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 := by
  rw [sub_twoByTwoHermitian_eigenvalues₀_one]; exact radical_gap_nonneg α β ε

/-- Strict positivity of `λ₊ - α` when `ε ≠ 0`. -/
theorem twoByTwoHermitian_eigenvalues₀_zero_sub_pos (𝕜 : Type*) [RCLike 𝕜] (α β : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    0 < (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 - α := by
  rw [twoByTwoHermitian_eigenvalues₀_zero_sub]; exact radical_gap_pos α β hε

/-- Strict positivity of `β - λ₋` when `ε ≠ 0`. -/
theorem sub_twoByTwoHermitian_eigenvalues₀_one_pos (𝕜 : Type*) [RCLike 𝕜] (α β : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    0 < β - (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 := by
  rw [sub_twoByTwoHermitian_eigenvalues₀_one]; exact radical_gap_pos α β hε

end GapDifference

section GapBoundsAndLimit

/-- Uniform bound `λ₊ - α ≤ |ε|` when `β ≤ α`. -/
theorem twoByTwoHermitian_eigenvalues₀_zero_sub_le_abs (𝕜 : Type*) [RCLike 𝕜]
    {α β : ℝ} (hge : β ≤ α) (ε : ℝ) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 - α ≤ |ε| := by
  rw [twoByTwoHermitian_eigenvalues₀_zero_sub_eq_liLiBound 𝕜 hge]
  exact Matrix.liLiBound_le_abs (sub_nonneg.mpr hge) ε

/-- Uniform bound `λ₊ - α ≤ ε` when `β ≤ α` and `0 ≤ ε`. -/
theorem twoByTwoHermitian_eigenvalues₀_zero_sub_le_of_nonneg (𝕜 : Type*) [RCLike 𝕜]
    {α β : ℝ} (hge : β ≤ α) {ε : ℝ} (hε : 0 ≤ ε) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 - α ≤ ε :=
  (twoByTwoHermitian_eigenvalues₀_zero_sub_le_abs 𝕜 hge ε).trans_eq (abs_of_nonneg hε)

/-- Uniform bound `β - λ₋ ≤ |ε|` when `β ≤ α`. -/
theorem sub_twoByTwoHermitian_eigenvalues₀_one_le_abs (𝕜 : Type*) [RCLike 𝕜]
    {α β : ℝ} (hge : β ≤ α) (ε : ℝ) :
    β - (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 ≤ |ε| := by
  rw [sub_twoByTwoHermitian_eigenvalues₀_one_eq_liLiBound 𝕜 hge]
  exact Matrix.liLiBound_le_abs (sub_nonneg.mpr hge) ε

/-- Uniform bound `β - λ₋ ≤ ε` when `β ≤ α` and `0 ≤ ε`. -/
theorem sub_twoByTwoHermitian_eigenvalues₀_one_le_of_nonneg (𝕜 : Type*) [RCLike 𝕜]
    {α β : ℝ} (hge : β ≤ α) {ε : ℝ} (hε : 0 ≤ ε) :
    β - (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 ≤ ε :=
  (sub_twoByTwoHermitian_eigenvalues₀_one_le_abs 𝕜 hge ε).trans_eq (abs_of_nonneg hε)

/-- Gap-ratio bound `Matrix.liLiBound (α - β) ε ≤ ε ^ 2 / (α - β)` when `β < α`. -/
theorem liLiBound_sub_le_sq_div {α β : ℝ} (hgt : β < α) (ε : ℝ) :
    Matrix.liLiBound (α - β) ε ≤ ε ^ 2 / (α - β) := by
  have hsub : 0 < α - β := sub_pos.mpr hgt
  rw [le_div_iff₀ hsub]
  linarith [sq_nonneg (Matrix.liLiBound (α - β) ε), Matrix.liLiBound_sq_add_mul hsub.le ε]

/-- Gap-ratio bound `λ₊ - α ≤ ε ^ 2 / (α - β)` when `β < α`. -/
theorem twoByTwoHermitian_eigenvalues₀_zero_sub_le_sq_div (𝕜 : Type*) [RCLike 𝕜]
    {α β : ℝ} (hgt : β < α) (ε : ℝ) :
    (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 - α ≤ ε ^ 2 / (α - β) := by
  rw [twoByTwoHermitian_eigenvalues₀_zero_sub_eq_liLiBound 𝕜 hgt.le]
  exact liLiBound_sub_le_sq_div hgt ε

/-- Gap-ratio bound `β - λ₋ ≤ ε ^ 2 / (α - β)` when `β < α`. -/
theorem sub_twoByTwoHermitian_eigenvalues₀_one_le_sq_div (𝕜 : Type*) [RCLike 𝕜]
    {α β : ℝ} (hgt : β < α) (ε : ℝ) :
    β - (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1 ≤ ε ^ 2 / (α - β) := by
  rw [sub_twoByTwoHermitian_eigenvalues₀_one_eq_liLiBound 𝕜 hgt.le]
  exact liLiBound_sub_le_sq_div hgt ε

private lemma tendsto_radical_gap_right {f : ℝ → ℝ} (β ε c : ℝ) (hc : |ε| = c)
    (hf : ∀ᶠ α in 𝓝[>] β, f α = (-(α - β) + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2) :
    Filter.Tendsto f (𝓝[>] β) (𝓝 c) := by
  subst hc
  have hcont : Continuous fun α : ℝ ↦ (-(α - β) + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 := by
    fun_prop
  have hval : (-(β - β) + √((β - β) ^ 2 + 4 * ε ^ 2)) / 2 = |ε| := by
    have h4 : √(4 * ε ^ 2) = 2 * |ε| := by
      rw [show (4 * ε ^ 2 : ℝ) = (2 * |ε|) ^ 2 by nlinarith [sq_abs ε]]
      exact Real.sqrt_sq (by positivity)
    simp [h4]
  exact ((hval ▸ hcont.tendsto β).mono_left nhdsWithin_le_nhds).congr'
    (hf.mono fun _ h ↦ h.symm)

private lemma eventually_liLiBound_eq_radical_gap (β ε : ℝ) :
    ∀ᶠ α in 𝓝[>] β,
      Matrix.liLiBound (α - β) ε = (-(α - β) + √((α - β) ^ 2 + 4 * ε ^ 2)) / 2 := by
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (radical_gap_eq_liLiBound (le_of_lt hα) ε).symm

/-- Right-hand limit `Matrix.liLiBound (α - β) ε → |ε|` as `α → β⁺`. -/
theorem tendsto_liLiBound_sub_right (β ε : ℝ) :
    Filter.Tendsto (fun α ↦ Matrix.liLiBound (α - β) ε) (𝓝[>] β) (𝓝 |ε|) :=
  tendsto_radical_gap_right β ε |ε| rfl (eventually_liLiBound_eq_radical_gap β ε)

/-- Right-hand limit `Matrix.liLiBound (α - β) ε → ε` as `α → β⁺` when `0 ≤ ε`. -/
theorem tendsto_liLiBound_sub_right_of_nonneg (β : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Filter.Tendsto (fun α ↦ Matrix.liLiBound (α - β) ε) (𝓝[>] β) (𝓝 ε) :=
  tendsto_radical_gap_right β ε ε (abs_of_nonneg hε) (eventually_liLiBound_eq_radical_gap β ε)

/-- Right-hand limit `λ₊ - α → |ε|` as `α → β⁺`. -/
theorem tendsto_twoByTwoHermitian_eigenvalues₀_zero_sub_right (𝕜 : Type*) [RCLike 𝕜] (β ε : ℝ) :
    Filter.Tendsto (fun α ↦ (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 - α)
      (𝓝[>] β) (𝓝 |ε|) :=
  tendsto_radical_gap_right β ε |ε| rfl
    (Filter.Eventually.of_forall fun α ↦ twoByTwoHermitian_eigenvalues₀_zero_sub 𝕜 α β ε)

/-- Right-hand limit `λ₊ - α → ε` as `α → β⁺` when `0 ≤ ε`. -/
theorem tendsto_twoByTwoHermitian_eigenvalues₀_zero_sub_right_of_nonneg (𝕜 : Type*) [RCLike 𝕜]
    (β : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Filter.Tendsto (fun α ↦ (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 0 - α)
      (𝓝[>] β) (𝓝 ε) :=
  tendsto_radical_gap_right β ε ε (abs_of_nonneg hε)
    (Filter.Eventually.of_forall fun α ↦ twoByTwoHermitian_eigenvalues₀_zero_sub 𝕜 α β ε)

/-- Right-hand limit `β - λ₋ → |ε|` as `α → β⁺`. -/
theorem tendsto_sub_twoByTwoHermitian_eigenvalues₀_one_right (𝕜 : Type*) [RCLike 𝕜] (β ε : ℝ) :
    Filter.Tendsto (fun α ↦ β - (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1)
      (𝓝[>] β) (𝓝 |ε|) :=
  tendsto_radical_gap_right β ε |ε| rfl
    (Filter.Eventually.of_forall fun α ↦ sub_twoByTwoHermitian_eigenvalues₀_one 𝕜 α β ε)

/-- Right-hand limit `β - λ₋ → ε` as `α → β⁺` when `0 ≤ ε`. -/
theorem tendsto_sub_twoByTwoHermitian_eigenvalues₀_one_right_of_nonneg (𝕜 : Type*) [RCLike 𝕜]
    (β : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Filter.Tendsto (fun α ↦ β - (twoByTwoHermitian_isHermitian 𝕜 α β ε).eigenvalues₀ 1)
      (𝓝[>] β) (𝓝 ε) :=
  tendsto_radical_gap_right β ε ε (abs_of_nonneg hε)
    (Filter.Eventually.of_forall fun α ↦ sub_twoByTwoHermitian_eigenvalues₀_one 𝕜 α β ε)

end GapBoundsAndLimit

section NonVacuity

/-- Concrete non-vacuity check on `α = 3`, `β = 1`, `ε = 1 / 2`: verifies strict positivity,
exact eigenvalues `(4 ± √5) / 2`, identification with `Matrix.liLiBound`, and both upper bounds. -/
theorem twoByTwoHermitian_nonvacuity (𝕜 : Type*) [RCLike 𝕜] :
    let hA := twoByTwoHermitian_isHermitian 𝕜 3 1 (1 / 2)
    0 < hA.eigenvalues₀ 0 - 3 ∧
      0 < 1 - hA.eigenvalues₀ 1 ∧
      hA.eigenvalues₀ 0 = (4 + √5) / 2 ∧
      hA.eigenvalues₀ 1 = (4 - √5) / 2 ∧
      hA.eigenvalues₀ 0 - 3 = Matrix.liLiBound (3 - 1) (1 / 2) ∧
      1 - hA.eigenvalues₀ 1 = Matrix.liLiBound (3 - 1) (1 / 2) ∧
      Matrix.liLiBound (3 - 1) (1 / 2) ≤ 1 / 2 ∧
      Matrix.liLiBound (3 - 1) (1 / 2) ≤ (1 / 2 : ℝ) ^ 2 / (3 - 1) := by
  have hgt : (1 : ℝ) < 3 := by norm_num
  have hε0 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h5 : ((3 : ℝ) - 1) ^ 2 + 4 * (1 / 2 : ℝ) ^ 2 = 5 := by norm_num
  refine ⟨twoByTwoHermitian_eigenvalues₀_zero_sub_pos 𝕜 3 1 hε0,
    sub_twoByTwoHermitian_eigenvalues₀_one_pos 𝕜 3 1 hε0, ?_, ?_,
    twoByTwoHermitian_eigenvalues₀_zero_sub_eq_liLiBound 𝕜 hgt.le (1 / 2),
    sub_twoByTwoHermitian_eigenvalues₀_one_eq_liLiBound 𝕜 hgt.le (1 / 2),
    (Matrix.liLiBound_le_abs (sub_nonneg.mpr hgt.le) (1 / 2)).trans_eq (by norm_num),
    liLiBound_sub_le_sq_div hgt (1 / 2)⟩
  · rw [twoByTwoHermitian_eigenvalues₀_zero, h5]; norm_num
  · rw [twoByTwoHermitian_eigenvalues₀_one, h5]; norm_num

end NonVacuity

section StatementRefinementCounterexamples

/-- Counterexample showing that strict positivity `0 < λ₊ - α` and `0 < β - λ₋` requires
`ε ≠ 0`: at `α = 2 > 1 = β` and `ε = 0`, both eigenvalue differences vanish. -/
theorem twoByTwoHermitian_zero_eps_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    let hA := twoByTwoHermitian_isHermitian 𝕜 2 1 0
    (1 : ℝ) < 2 ∧
      hA.eigenvalues₀ 0 - 2 = 0 ∧
      1 - hA.eigenvalues₀ 1 = 0 ∧
      ¬ (0 < hA.eigenvalues₀ 0 - 2) ∧
      ¬ (0 < 1 - hA.eigenvalues₀ 1) := by
  have h0 : (twoByTwoHermitian_isHermitian 𝕜 2 1 0).eigenvalues₀ 0 - 2 = 0 := by
    rw [twoByTwoHermitian_eigenvalues₀_zero_sub]; norm_num
  have h1 : 1 - (twoByTwoHermitian_isHermitian 𝕜 2 1 0).eigenvalues₀ 1 = 0 := by
    rw [sub_twoByTwoHermitian_eigenvalues₀_one]; norm_num
  exact ⟨by norm_num, h0, h1, by linarith, by linarith⟩

/-- Counterexample showing that the signed `ε` bound `≤ ε` and right-hand limit `→ ε` require
`0 ≤ ε`: at `α = 2 > 1 = β` and `ε = -1`, `λ₊ - α > -1` and the right-hand limit as `α → β⁺`
is `1 ≠ -1`. -/
theorem twoByTwoHermitian_neg_eps_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    let hA := twoByTwoHermitian_isHermitian 𝕜 2 1 (-1)
    (1 : ℝ) < 2 ∧
      (-1 : ℝ) < hA.eigenvalues₀ 0 - 2 ∧
      (-1 : ℝ) < Matrix.liLiBound (2 - 1) (-1) ∧
      ¬ (hA.eigenvalues₀ 0 - 2 ≤ -1) ∧
      ¬ (Matrix.liLiBound (2 - 1) (-1) ≤ -1) ∧
      Filter.Tendsto (fun α ↦ Matrix.liLiBound (α - 1) (-1)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) ∧
      ¬ Filter.Tendsto (fun α ↦ Matrix.liLiBound (α - 1) (-1)) (𝓝[>] (1 : ℝ)) (𝓝 (-1 : ℝ)) ∧
      Filter.Tendsto (fun α ↦ (twoByTwoHermitian_isHermitian 𝕜 α 1 (-1)).eigenvalues₀ 0 - α)
        (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) ∧
      ¬ Filter.Tendsto (fun α ↦ (twoByTwoHermitian_isHermitian 𝕜 α 1 (-1)).eigenvalues₀ 0 - α)
        (𝓝[>] (1 : ℝ)) (𝓝 (-1 : ℝ)) := by
  have h1 : (-1 : ℝ) < (twoByTwoHermitian_isHermitian 𝕜 2 1 (-1)).eigenvalues₀ 0 - 2 := by
    linarith [twoByTwoHermitian_eigenvalues₀_zero_sub_nonneg 𝕜 2 1 (-1)]
  have h2 : (-1 : ℝ) < Matrix.liLiBound (2 - 1) (-1) := by
    linarith [Matrix.liLiBound_nonneg (2 - 1) (-1)]
  have : Filter.NeBot (𝓝[>] (1 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hlim₁ : Filter.Tendsto (fun α ↦ Matrix.liLiBound (α - 1) (-1))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using tendsto_liLiBound_sub_right 1 (-1)
  have hlim₂ :
      Filter.Tendsto (fun α ↦ (twoByTwoHermitian_isHermitian 𝕜 α 1 (-1)).eigenvalues₀ 0 - α)
        (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using tendsto_twoByTwoHermitian_eigenvalues₀_zero_sub_right 𝕜 1 (-1)
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  refine ⟨by norm_num, h1, h2, not_le.mpr h1, not_le.mpr h2, hlim₁,
    fun h ↦ hne (tendsto_nhds_unique hlim₁ h), hlim₂,
    fun h ↦ hne (tendsto_nhds_unique hlim₂ h)⟩

end StatementRefinementCounterexamples

end Papers.arxiv_2508_08203
