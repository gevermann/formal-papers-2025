module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixiao Wang, Zishan Shao, Ting Jiang,
   Aditya Devarakonda, "Enhanced Cyclic Coordinate Descent Methods for Elastic Net Penalized
   Linear Models", arXiv:2510.19999 (v1), https://arxiv.org/abs/2510.19999. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2510_19999.ElasticNetCD

import Mathlib.Tactic

/-!
# Enhanced Cyclic Coordinate Descent: Vector, Taylor, and Matrix Formulations

This module formalizes the Enhanced Cyclic Coordinate Descent (ECCD) vector and Taylor-expansion
recurrence, its matrix-form representation, exact matrix-to-vector equivalence, single-coordinate
(`s = 1`) reduction to standard coordinate descent, and exactness for Gaussian generalized linear
models from Section 4.2 and Appendices A.2 and B.2 of Wang, Shao, Jiang, and Devarakonda
(`arXiv:2510.19999v1`), under standard Lean axioms.

## Main declarations

- **ECCD Vector and Taylor Formulation**: `blockCoord`, `blockIterate`, `mulVec_blockIterate`,
  `taylorMeanApprox`, `eccdNum`, `eccdDen`, `eccdInterimStep`, `eccdCoordUpdate`,
  `interceptNewtonUpdate`, `cdStepVector`, `eccdBlockRec`, `eccdBlockDeltas`, `eccdBlockVector`,
  `eccdBlock_of_injective`.
- **ECCD Matrix Form Representation and Equivalence**: `selectionMatrix`, `blockSubmatrix`,
  `eccdMatA`, `eccdMatB`, `eccdMatB_transpose`, `eccdMatB_posSemidef`, `eccdMatNum`,
  `eccdMatDen`, `eccdMatCoordUpdate`, `eccdMatNum_eq_eccdNum`, `eccdMatDen_eq_eccdDen`,
  `eccdMatCoordUpdate_eq_eccdCoordUpdate`.
- **Specializations (`s = 1` Reduction and Gaussian Exactness)**:
  `eccdCoordUpdate_one_eq_cdCoordUpdate`, `eccdBlockVector_one_eq_cd`,
  `taylorMeanApprox_gaussian_eq`, `eccdCoordUpdate_gaussian_eq_cd`,
  `eccdBlockVector_gaussian_eq_foldl_cd`.

## Source correspondence

Anchored to `arXiv:2510.19999v1`:
- Section 4.2, Equations (9)-(13) and Algorithm 1 (`\label{eq:taylor-Aprime}`,
  `\label{alg:ECCD-GLM-modified}`, `text/methodology.tex`): `blockCoord`, `blockIterate`,
  `mulVec_blockIterate`, `taylorMeanApprox`, `eccdNum`, `eccdDen`, `eccdInterimStep`,
  `eccdCoordUpdate`, `interceptNewtonUpdate`, `eccdBlockRec`, `eccdBlockDeltas`,
  `eccdBlockVector`.
- Appendix A.2, Equations (22)-(30) (`\label{sec:matrix-update}`, `text/appendix_theory.tex`):
  `selectionMatrix`, `blockSubmatrix`, `eccdMatA`, `eccdMatB`, `eccdMatNum`, `eccdMatDen`,
  `eccdMatCoordUpdate`, and matrix-to-vector equivalence theorems.
- Appendix B.2, Algorithm 4 (`\label{alg:ccd-glm-elnet}`, `text/appendix_algorithm.tex`) and
  Gaussian exactness: `eccdCoordUpdate_one_eq_cdCoordUpdate`, `eccdBlockVector_one_eq_cd`,
  `taylorMeanApprox_gaussian_eq`, `eccdCoordUpdate_gaussian_eq_cd`,
  `eccdBlockVector_gaussian_eq_foldl_cd`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_19999

/-! ### Enhanced Cyclic Coordinate Descent (ECCD): Vector and Taylor Formulation -/

section ECCDVectorForm

/-- Cyclic coordinate index `(start + ℓ) mod p` in `Fin p` for positive dimension `p`. -/
def blockCoord (p : ℕ) [NeZero p] (start ℓ : ℕ) : Fin p := Fin.ofNat p (start + ℓ)

/-- Definitional unfolding of `blockCoord`. -/
theorem blockCoord_def (p : ℕ) [NeZero p] (start ℓ : ℕ) :
    blockCoord p start ℓ = Fin.ofNat p (start + ℓ) := rfl

/-- Underlying natural-number value of `blockCoord p start ℓ`. -/
@[simp]
theorem blockCoord_val (p : ℕ) [NeZero p] (start ℓ : ℕ) :
    (blockCoord p start ℓ).val = (start + ℓ) % p := rfl

/-- When `s ≤ p`, the `s` consecutive cyclic indices starting at `start` are pairwise distinct. -/
theorem blockCoord_injective_of_le {p s : ℕ} [NeZero p] (hs : s ≤ p) (start : ℕ) :
    Function.Injective (fun ℓ : Fin s ↦ blockCoord p start ℓ.val) := by
  intro ℓ₁ ℓ₂ heq
  have hval : (start + ℓ₁.val) % p = (start + ℓ₂.val) % p := congrArg Fin.val heq
  have hd1 := Nat.div_add_mod (start + ℓ₁.val) p
  have hd2 := Nat.div_add_mod (start + ℓ₂.val) p
  have h1 : ℓ₁.val < s := ℓ₁.isLt
  have h2 : ℓ₂.val < s := ℓ₂.isLt
  have hq : (start + ℓ₁.val) / p = (start + ℓ₂.val) / p := by
    rcases lt_trichotomy ((start + ℓ₁.val) / p) ((start + ℓ₂.val) / p) with hlt | heq' | hgt
    · have hstep : p * ((start + ℓ₁.val) / p + 1) ≤ p * ((start + ℓ₂.val) / p) :=
        Nat.mul_le_mul_left p hlt
      nlinarith
    · exact heq'
    · have hstep : p * ((start + ℓ₂.val) / p + 1) ≤ p * ((start + ℓ₁.val) / p) :=
        Nat.mul_le_mul_left p hgt
      nlinarith
  rw [hq] at hd1
  ext
  linarith

/-- Intermediate coefficient vector at step `ℓ : Fin s` within a block anchored at `β_anchor`,
accumulating the preceding coordinate changes `Δβ i` for `i < ℓ`. -/
noncomputable def blockIterate {p s : ℕ} (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) : Fin p → ℝ :=
  fun j ↦ β_anchor j + ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ ∧ idx i = j), Δβ i

/-- Definitional unfolding of `blockIterate`. -/
theorem blockIterate_def {p s : ℕ} (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    blockIterate β_anchor idx Δβ ℓ =
      fun j ↦ β_anchor j +
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ ∧ idx i = j), Δβ i := rfl

/-- Coordinate evaluation of `blockIterate`. -/
@[simp]
theorem blockIterate_apply {p s : ℕ} (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) (j : Fin p) :
    blockIterate β_anchor idx Δβ ℓ j =
      β_anchor j + ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ ∧ idx i = j), Δβ i := rfl

/-- If coordinate `idx ℓ` does not appear earlier in the block (`∀ i < ℓ, idx i ≠ idx ℓ`), its
value in `blockIterate` remains equal to `β_anchor (idx ℓ)`. -/
theorem blockIterate_apply_self_of_fresh {p s : ℕ} (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    (hfresh : ∀ i : Fin s, i < ℓ → idx i ≠ idx ℓ) :
    blockIterate β_anchor idx Δβ ℓ (idx ℓ) = β_anchor (idx ℓ) := by
  rw [blockIterate_apply]
  have hempty : Finset.univ.filter (fun i : Fin s ↦ i < ℓ ∧ idx i = idx ℓ) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    exact fun hilt ↦ hfresh i hilt
  rw [hempty, Finset.sum_empty, add_zero]

/-- When `idx : Fin s → Fin p` is injective, `blockIterate` at `idx ℓ` equals `β_anchor (idx ℓ)`. -/
theorem blockIterate_apply_self_of_injective {p s : ℕ} (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) (hidx : Function.Injective idx) :
    blockIterate β_anchor idx Δβ ℓ (idx ℓ) = β_anchor (idx ℓ) :=
  blockIterate_apply_self_of_fresh β_anchor idx Δβ ℓ fun _ hilt heq ↦ hilt.ne (hidx heq)

/-- Design-matrix action on `blockIterate`: `(X *ᵥ blockIterate β_anchor idx Δβ ℓ) r` equals
`(X *ᵥ β_anchor) r` plus the cumulative column perturbations `∑ i < ℓ, X r (idx i) * Δβ i`. -/
theorem mulVec_blockIterate {n p s : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ)
    (ℓ : Fin s) (r : Fin n) :
    (X *ᵥ blockIterate β_anchor idx Δβ ℓ) r =
      (X *ᵥ β_anchor) r +
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ), X r (idx i) * Δβ i := by
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
  have hexpand :
      (∑ j : Fin p, X r j * blockIterate β_anchor idx Δβ ℓ j) =
        (∑ j : Fin p, X r j * β_anchor j) +
          ∑ j : Fin p,
            ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ ∧ idx i = j),
              X r (idx i) * Δβ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockIterate_apply, mul_add, Finset.mul_sum]
    refine congrArg (X r j * β_anchor j + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [(Finset.mem_filter.mp hi).2.2]
  have hswap :
      (∑ j : Fin p,
          ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ ∧ idx i = j),
            X r (idx i) * Δβ i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ), X r (idx i) * Δβ i := by
    have hfilter :
        ∀ j : Fin p,
          (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ ∧ idx i = j),
              X r (idx i) * Δβ i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
              if idx i = j then X r (idx i) * Δβ i else 0 := fun j ↦ by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : i < ℓ
      · by_cases h2 : idx i = j
        · simp only [h1, h2, and_self, ↓reduceIte]
        · simp only [h1, h2, and_false, ↓reduceIte]
      · simp only [h1, false_and, ↓reduceIte]
    simp_rw [hfilter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hexpand, hswap]

/-- Linear predictor expansion along `blockIterate`. -/
theorem linearPredictor_blockIterate {n p s : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ)
    (ℓ : Fin s) (r : Fin n) :
    linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r =
      linearPredictor X β₀ β_anchor r +
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ), X r (idx i) * Δβ i := by
  rw [linearPredictor_apply, linearPredictor_apply, mulVec_blockIterate]
  ring

/-- First-order Taylor mean approximation `F'_q` around `linearPredictor X β₀ β_anchor`. -/
noncomputable def taylorMeanApprox {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) : Fin n → ℝ :=
  fun r ↦ M.meanFn (linearPredictor X β₀ β_anchor r) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
      M.varFn (linearPredictor X β₀ β_anchor r) * X r (idx i) * Δβ i

/-- Definitional unfolding of `taylorMeanApprox`. -/
theorem taylorMeanApprox_def {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ =
      fun r ↦ M.meanFn (linearPredictor X β₀ β_anchor r) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
          M.varFn (linearPredictor X β₀ β_anchor r) * X r (idx i) * Δβ i := rfl

/-- Observation evaluation of `taylorMeanApprox`. -/
@[simp]
theorem taylorMeanApprox_apply {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) (r : Fin n) :
    taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r =
      M.meanFn (linearPredictor X β₀ β_anchor r) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
          M.varFn (linearPredictor X β₀ β_anchor r) * X r (idx i) * Δβ i := rfl

/-- First-order Taylor expansion identity expressing `taylorMeanApprox` in terms of the change in
`linearPredictor` between `β_anchor` and `blockIterate β_anchor idx Δβ ℓ`. -/
theorem taylorMeanApprox_eq_firstOrder {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) (r : Fin n) :
    taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r =
      M.meanFn (linearPredictor X β₀ β_anchor r) +
        M.varFn (linearPredictor X β₀ β_anchor r) *
          (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r -
            linearPredictor X β₀ β_anchor r) := by
  rw [taylorMeanApprox_apply, linearPredictor_blockIterate, add_sub_cancel_left, Finset.mul_sum]
  refine congrArg (M.meanFn (linearPredictor X β₀ β_anchor r) + ·)
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- ECCD Taylor-corrected coordinate numerator `ϕ_{j_ℓ}` at block step `ℓ`. -/
noncomputable def eccdNum {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) : ℝ :=
  (1 / ((n : ℝ) * M.dispersion)) *
    ((∑ r : Fin n, y r * X r (idx ℓ)) -
      (∑ r : Fin n, X r (idx ℓ) * taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r)) -
    lam * (1 - α) * β_anchor (idx ℓ)

/-- Definitional unfolding of `eccdNum`. -/
theorem eccdNum_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ =
      (1 / ((n : ℝ) * M.dispersion)) *
        ((∑ r : Fin n, y r * X r (idx ℓ)) -
          (∑ r : Fin n, X r (idx ℓ) * taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r)) -
        lam * (1 - α) * β_anchor (idx ℓ) := rfl

/-- Residual-form expansion of `eccdNum`. -/
theorem eccdNum_eq_sum_residual {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ =
      (1 / ((n : ℝ) * M.dispersion)) *
        (∑ r : Fin n, (y r - taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r) * X r (idx ℓ)) -
        lam * (1 - α) * β_anchor (idx ℓ) := by
  rw [eccdNum_def, ← Finset.sum_sub_distrib]
  refine congrArg (fun z ↦ (1 / ((n : ℝ) * M.dispersion)) * z - lam * (1 - α) * β_anchor (idx ℓ))
    (Finset.sum_congr rfl fun r _ ↦ ?_)
  ring

/-- ECCD frozen-Hessian block denominator `ψ_{j_ℓ}` at block step `ℓ`. -/
noncomputable def eccdDen {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (ℓ : Fin s) : ℝ :=
  (1 / ((n : ℝ) * M.dispersion)) *
    (∑ r : Fin n, M.varFn (linearPredictor X β₀ β_anchor r) * (X r (idx ℓ)) ^ 2) +
    lam * (1 - α)

/-- Definitional unfolding of `eccdDen`. -/
theorem eccdDen_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (ℓ : Fin s) :
    eccdDen M X lam α β₀ β_anchor idx ℓ =
      (1 / ((n : ℝ) * M.dispersion)) *
        (∑ r : Fin n, M.varFn (linearPredictor X β₀ β_anchor r) * (X r (idx ℓ)) ^ 2) +
        lam * (1 - α) := rfl

/-- `eccdDen` equals the coordinate-descent curvature denominator at `β_anchor` and `idx ℓ`. -/
theorem eccdDen_eq_cdCoordDenom {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (ℓ : Fin s) :
    eccdDen M X lam α β₀ β_anchor idx ℓ =
      -(1 / (n : ℝ)) * coordHess M X β₀ β_anchor (idx ℓ) + lam * (1 - α) := by
  rw [eccdDen_def, coordHess_def, neg_mul_neg, Finset.mul_sum, Finset.mul_sum]
  refine congrArg (· + lam * (1 - α)) (Finset.sum_congr rfl fun r _ ↦ ?_)
  ring

/-- Strict positivity of `eccdDen` when `0 < lam`, `α < 1`, `M.varFn ≥ 0`,
and `M.dispersion > 0`. -/
theorem eccdDen_pos_of_lt_one {n p s : ℕ} {M : CanonicalGLM} (X : Matrix (Fin n) (Fin p) ℝ)
    {lam α : ℝ} (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (ℓ : Fin s)
    (hlam : 0 < lam) (hα : α < 1)
    (hvar : ∀ r : Fin n, 0 ≤ M.varFn (linearPredictor X β₀ β_anchor r))
    (hdisp : 0 < M.dispersion) :
    0 < eccdDen M X lam α β₀ β_anchor idx ℓ := by
  rw [eccdDen_eq_cdCoordDenom]
  exact cdCoordDenom_pos_of_lt_one X β₀ β_anchor (idx ℓ) hlam hα hvar hdisp

/-- Strict positivity of `eccdDen` when `0 < n`, `0 ≤ lam`, `α ≤ 1`, `M.varFn > 0`,
`M.dispersion > 0`, and column `idx ℓ` of `X` has a nonzero entry. -/
theorem eccdDen_pos_of_col_ne_zero {n p s : ℕ} {M : CanonicalGLM} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam α : ℝ} (β₀ : ℝ) (β_anchor : Fin p → ℝ)
    (idx : Fin s → Fin p) (ℓ : Fin s) (hlam : 0 ≤ lam) (hα : α ≤ 1)
    (hvar : ∀ r : Fin n, 0 < M.varFn (linearPredictor X β₀ β_anchor r))
    (hdisp : 0 < M.dispersion) {r₀ : Fin n} (hx : X r₀ (idx ℓ) ≠ 0) :
    0 < eccdDen M X lam α β₀ β_anchor idx ℓ := by
  rw [eccdDen_eq_cdCoordDenom]
  exact cdCoordDenom_pos_of_col_ne_zero hn X β₀ β_anchor (idx ℓ) hlam hα hvar hdisp hx

/-- Unpenalized interim ECCD step `Δβ_{j_ℓ} = ϕ_{j_ℓ} / ψ_{j_ℓ}`. -/
noncomputable def eccdInterimStep {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) : ℝ :=
  eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ / eccdDen M X lam α β₀ β_anchor idx ℓ

/-- Definitional unfolding of `eccdInterimStep`. -/
theorem eccdInterimStep_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ =
      eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ / eccdDen M X lam α β₀ β_anchor idx ℓ := rfl

/-- Soft-thresholded ECCD coordinate update at block step `ℓ`. -/
noncomputable def eccdCoordUpdate {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) : ℝ :=
  Real.softThreshold (lam * α / eccdDen M X lam α β₀ β_anchor idx ℓ)
    (β_anchor (idx ℓ) +
      eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ / eccdDen M X lam α β₀ β_anchor idx ℓ)

/-- Definitional unfolding of `eccdCoordUpdate`. -/
theorem eccdCoordUpdate_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdCoordUpdate M X y lam α β₀ β_anchor idx Δβ ℓ =
      Real.softThreshold (lam * α / eccdDen M X lam α β₀ β_anchor idx ℓ)
        (β_anchor (idx ℓ) +
          eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ / eccdDen M X lam α β₀ β_anchor idx ℓ) := rfl

/-- Expressing `eccdCoordUpdate` in terms of `eccdInterimStep`. -/
theorem eccdCoordUpdate_eq_softThreshold_interim {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdCoordUpdate M X y lam α β₀ β_anchor idx Δβ ℓ =
      Real.softThreshold (lam * α / eccdDen M X lam α β₀ β_anchor idx ℓ)
        (β_anchor (idx ℓ) + eccdInterimStep M X y lam α β₀ β_anchor idx Δβ ℓ) := rfl

/-- One-step Newton intercept update `β₀ + 1ᵀ (y - ∇F) / (1ᵀ ∇²F)` applied before each block. -/
noncomputable def interceptNewtonUpdate {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) : ℝ :=
  β₀ + (∑ r : Fin n, (y r - M.meanFn (linearPredictor X β₀ β r))) /
    (∑ r : Fin n, M.varFn (linearPredictor X β₀ β r))

/-- Definitional unfolding of `interceptNewtonUpdate`. -/
theorem interceptNewtonUpdate_def {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) :
    interceptNewtonUpdate M X y β₀ β =
      β₀ + (∑ r : Fin n, (y r - M.meanFn (linearPredictor X β₀ β r))) /
        (∑ r : Fin n, M.varFn (linearPredictor X β₀ β r)) := rfl

/-- For `gaussianGLM σ` with `0 < n`, `interceptNewtonUpdate` sets `β₀` to the exact residual
sample mean `(1 / n) * ∑ r, (y r - (X *ᵥ β) r)`. -/
theorem interceptNewtonUpdate_gaussian {n p : ℕ} (hn : 0 < n) (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) :
    interceptNewtonUpdate (gaussianGLM σ) X y β₀ β =
      (1 / (n : ℝ)) * ∑ r : Fin n, (y r - (X *ᵥ β) r) := by
  rw [interceptNewtonUpdate_def]
  simp only [gaussianGLM_meanFn, gaussianGLM_varFn, linearPredictor_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum :
      (∑ r : Fin n, (y r - (β₀ + (X *ᵥ β) r))) =
        (∑ r : Fin n, (y r - (X *ᵥ β) r)) - (n : ℝ) * β₀ := by
    have hsplit :
        ∀ r : Fin n, y r - (β₀ + (X *ᵥ β) r) = (y r - (X *ᵥ β) r) - β₀ := fun r ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [hsum]; field_simp; ring

/-- Single-coordinate standard CD vector update operator. -/
noncomputable def cdStepVector {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) : Fin p → ℝ :=
  Function.update β j (cdCoordUpdate M X y lam α β₀ β j)

/-- Definitional unfolding of `cdStepVector`. -/
theorem cdStepVector_def {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) (j : Fin p) :
    cdStepVector M X y lam α β₀ β j =
      Function.update β j (cdCoordUpdate M X y lam α β₀ β j) := rfl

/-- Full sequential ECCD block recurrence over `k : ℕ` (`0 ≤ k ≤ s`), returning `(Δβ, β_cur)`. -/
noncomputable def eccdBlockRec {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) :
    ℕ → (Fin s → ℝ) × (Fin p → ℝ)
  | 0 => (0, β_anchor)
  | k + 1 =>
    let prev := eccdBlockRec M X y lam α β₀ β_anchor idx k
    if hk : k < s then
      let ℓ : Fin s := ⟨k, hk⟩
      let u := eccdCoordUpdate M X y lam α β₀ β_anchor idx prev.1 ℓ
      (Function.update prev.1 ℓ (u - prev.2 (idx ℓ)), Function.update prev.2 (idx ℓ) u)
    else
      prev

/-- Base equation of `eccdBlockRec` at `k = 0`. -/
@[simp]
theorem eccdBlockRec_zero {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) :
    eccdBlockRec M X y lam α β₀ β_anchor idx 0 = (0, β_anchor) := rfl

/-- Definitional recurrence unfolding of `eccdBlockRec` at `k + 1`. -/
theorem eccdBlockRec_succ {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (k : ℕ) :
    eccdBlockRec M X y lam α β₀ β_anchor idx (k + 1) =
      let prev := eccdBlockRec M X y lam α β₀ β_anchor idx k
      if hk : k < s then
        let ℓ : Fin s := ⟨k, hk⟩
        let u := eccdCoordUpdate M X y lam α β₀ β_anchor idx prev.1 ℓ
        (Function.update prev.1 ℓ (u - prev.2 (idx ℓ)), Function.update prev.2 (idx ℓ) u)
      else
        prev := rfl

/-- Active-step unfolding of `eccdBlockRec` when `k < s`. -/
theorem eccdBlockRec_succ_of_lt {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    {k : ℕ} (hk : k < s) :
    eccdBlockRec M X y lam α β₀ β_anchor idx (k + 1) =
      let prev := eccdBlockRec M X y lam α β₀ β_anchor idx k
      let ℓ : Fin s := ⟨k, hk⟩
      let u := eccdCoordUpdate M X y lam α β₀ β_anchor idx prev.1 ℓ
      (Function.update prev.1 ℓ (u - prev.2 (idx ℓ)), Function.update prev.2 (idx ℓ) u) := by
  simp only [eccdBlockRec_succ, hk, ↓reduceDIte]

/-- Sequence of coordinate changes `Δβ : Fin s → ℝ` produced after `s` sequential ECCD steps. -/
noncomputable def eccdBlockDeltas {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) : Fin s → ℝ :=
  (eccdBlockRec M X y lam α β₀ β_anchor idx s).1

/-- Definitional unfolding of `eccdBlockDeltas`. -/
theorem eccdBlockDeltas_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) :
    eccdBlockDeltas M X y lam α β₀ β_anchor idx =
      (eccdBlockRec M X y lam α β₀ β_anchor idx s).1 := rfl

/-- Updated coefficient vector `β_new : Fin p → ℝ` produced after `s` sequential ECCD steps. -/
noncomputable def eccdBlockVector {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) : Fin p → ℝ :=
  (eccdBlockRec M X y lam α β₀ β_anchor idx s).2

/-- Definitional unfolding of `eccdBlockVector`. -/
theorem eccdBlockVector_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) :
    eccdBlockVector M X y lam α β₀ β_anchor idx =
      (eccdBlockRec M X y lam α β₀ β_anchor idx s).2 := rfl

/-- Exact loop invariant linking the second and first components of `eccdBlockRec` for all
`k ≤ s`. -/
theorem eccdBlockRec_snd_eq {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (k : ℕ) (hk : k ≤ s) (j : Fin p) :
    (eccdBlockRec M X y lam α β₀ β_anchor idx k).2 j =
      β_anchor j +
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.val < k ∧ idx i = j),
          (eccdBlockRec M X y lam α β₀ β_anchor idx k).1 i := by
  induction k with
  | zero =>
    rw [eccdBlockRec_zero]
    have hempty : Finset.univ.filter (fun i : Fin s ↦ i.val < 0 ∧ idx i = j) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      exact fun hlt ↦ absurd hlt (Nat.not_lt_zero i.val)
    rw [hempty, Finset.sum_empty, add_zero]
  | succ k ih =>
    have hklt : k < s := Nat.lt_of_succ_le hk
    rw [eccdBlockRec_succ_of_lt M X y lam α β₀ β_anchor idx hklt]
    dsimp only
    let prev := eccdBlockRec M X y lam α β₀ β_anchor idx k
    let ℓ : Fin s := ⟨k, hklt⟩
    let u := eccdCoordUpdate M X y lam α β₀ β_anchor idx prev.1 ℓ
    have hprev := ih hklt.le
    change prev.2 j =
      β_anchor j + ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.val < k ∧ idx i = j), prev.1 i
      at hprev
    rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
    rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)] at hprev
    have herase :
        (∑ i ∈ Finset.univ.erase ℓ,
            if i.val < k + 1 ∧ idx i = j then
              Function.update prev.1 ℓ (u - prev.2 (idx ℓ)) i
            else 0) =
          ∑ i ∈ Finset.univ.erase ℓ, if i.val < k ∧ idx i = j then prev.1 i else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ ℓ := Finset.ne_of_mem_erase hi
      have hval_ne : i.val ≠ k := fun hv ↦ hne (Fin.ext hv)
      have hlt_iff : i.val < k + 1 ↔ i.val < k :=
        ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hval_ne, Nat.lt_succ_of_lt⟩
      rw [Function.update_of_ne hne]
      by_cases h1 : i.val < k
      · have h1' : i.val < k + 1 := hlt_iff.mpr h1
        by_cases h2 : idx i = j
        · simp only [h1, h1', h2, and_self, ↓reduceIte]
        · simp only [h1, h1', h2, and_false, ↓reduceIte]
      · have h1' : ¬ i.val < k + 1 := fun h ↦ h1 (hlt_iff.mp h)
        simp only [h1, h1', false_and, ↓reduceIte]
    have hℓ_prev : (if ℓ.val < k ∧ idx ℓ = j then prev.1 ℓ else 0) = 0 := by
      simp only [ℓ, Nat.lt_irrefl, false_and, ↓reduceIte]
    have hℓ_curr :
        (if ℓ.val < k + 1 ∧ idx ℓ = j then
          Function.update prev.1 ℓ (u - prev.2 (idx ℓ)) ℓ
        else 0) = if idx ℓ = j then u - prev.2 (idx ℓ) else 0 := by
      simp only [ℓ, Nat.lt_succ_self, true_and, Function.update_self]
    rw [hℓ_prev, zero_add] at hprev
    rw [herase, hℓ_curr]
    by_cases hj : idx ℓ = j
    · subst hj; rw [Function.update_self]; simp only [↓reduceIte]; linarith
    · rw [Function.update_of_ne (Ne.symm hj)]; simp only [hj, ↓reduceIte, zero_add]; exact hprev

/-- At step `k < s`, the second component of `eccdBlockRec` equals `blockIterate` at `⟨k, hk⟩`. -/
theorem eccdBlockRec_snd_eq_blockIterate {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) {k : ℕ} (hk : k < s) :
    (eccdBlockRec M X y lam α β₀ β_anchor idx k).2 =
      blockIterate β_anchor idx (eccdBlockRec M X y lam α β₀ β_anchor idx k).1 ⟨k, hk⟩ := by
  ext j
  rw [eccdBlockRec_snd_eq M X y lam α β₀ β_anchor idx k hk.le j, blockIterate_apply]
  rfl

/-- Additive decomposition of `eccdBlockVector` in terms of `β_anchor` and `eccdBlockDeltas`. -/
theorem eccdBlockVector_eq_add_sum {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (j : Fin p) :
    eccdBlockVector M X y lam α β₀ β_anchor idx j =
      β_anchor j +
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ idx i = j),
          eccdBlockDeltas M X y lam α β₀ β_anchor idx i := by
  rw [eccdBlockVector_def, eccdBlockDeltas_def,
    eccdBlockRec_snd_eq M X y lam α β₀ β_anchor idx s le_rfl j]
  have hfilter :
      Finset.univ.filter (fun i : Fin s ↦ i.val < s ∧ idx i = j) =
        Finset.univ.filter (fun i : Fin s ↦ idx i = j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun _ ↦ i.isLt
  rw [hfilter]

/-- Once coordinate `i` is updated at step `i.val + 1`, its incremental change in `eccdBlockRec`
remains fixed for all subsequent steps `k ≥ i.val + 1`. -/
theorem eccdBlockRec_fst_stable {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) {k : ℕ} {i : Fin s} (hik : i.val < k) :
    (eccdBlockRec M X y lam α β₀ β_anchor idx k).1 i =
      (eccdBlockRec M X y lam α β₀ β_anchor idx (i.val + 1)).1 i := by
  induction k with
  | zero => exact absurd hik (Nat.not_lt_zero i.val)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
    · by_cases hks : k < s
      · rw [eccdBlockRec_succ_of_lt M X y lam α β₀ β_anchor idx hks]
        dsimp only
        have hne : i ≠ ⟨k, hks⟩ := fun h ↦ by
          have hv : i.val = k := congrArg Fin.val h; omega
        rw [Function.update_of_ne hne]; exact ih hlt
      · rw [eccdBlockRec_succ, dite_eq_right hks]; exact ih hlt
    · rw [heq]

private lemma eccdCoordUpdate_congr_lt {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ₁ Δβ₂ : Fin s → ℝ) (ℓ : Fin s)
    (h : ∀ i : Fin s, i < ℓ → Δβ₁ i = Δβ₂ i) :
    eccdCoordUpdate M X y lam α β₀ β_anchor idx Δβ₁ ℓ =
      eccdCoordUpdate M X y lam α β₀ β_anchor idx Δβ₂ ℓ := by
  rw [eccdCoordUpdate_def, eccdCoordUpdate_def, eccdNum_def, eccdNum_def]
  have ht : taylorMeanApprox M X β₀ β_anchor idx Δβ₁ ℓ =
      taylorMeanApprox M X β₀ β_anchor idx Δβ₂ ℓ := by
    ext r; rw [taylorMeanApprox_apply, taylorMeanApprox_apply]
    refine congrArg (M.meanFn (linearPredictor X β₀ β_anchor r) + ·)
      (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [h i (Finset.mem_filter.mp hi).2]
  rw [ht]

/-- Fixed-point relation satisfied by the terminal block increments `eccdBlockDeltas`. -/
theorem eccdBlockDeltas_eq_sub_blockIterate {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (ℓ : Fin s) :
    eccdBlockDeltas M X y lam α β₀ β_anchor idx ℓ =
      eccdCoordUpdate M X y lam α β₀ β_anchor idx
        (eccdBlockDeltas M X y lam α β₀ β_anchor idx) ℓ -
        blockIterate β_anchor idx (eccdBlockDeltas M X y lam α β₀ β_anchor idx) ℓ (idx ℓ) := by
  have h1 : eccdBlockDeltas M X y lam α β₀ β_anchor idx ℓ =
      (eccdBlockRec M X y lam α β₀ β_anchor idx (ℓ.val + 1)).1 ℓ := by
    rw [eccdBlockDeltas_def]; exact eccdBlockRec_fst_stable M X y lam α β₀ β_anchor idx ℓ.isLt
  have h2 :
      (eccdBlockRec M X y lam α β₀ β_anchor idx (ℓ.val + 1)).1 ℓ =
        eccdCoordUpdate M X y lam α β₀ β_anchor idx
          (eccdBlockRec M X y lam α β₀ β_anchor idx ℓ.val).1 ℓ -
          (eccdBlockRec M X y lam α β₀ β_anchor idx ℓ.val).2 (idx ℓ) := by
    rw [eccdBlockRec_succ_of_lt M X y lam α β₀ β_anchor idx ℓ.isLt]
    dsimp only; rw [Function.update_self]
  have hlt_congr : ∀ i : Fin s, i < ℓ →
      (eccdBlockRec M X y lam α β₀ β_anchor idx ℓ.val).1 i =
        eccdBlockDeltas M X y lam α β₀ β_anchor idx i := fun i hi ↦ by
    have hival : i.val < ℓ.val := hi
    rw [eccdBlockRec_fst_stable M X y lam α β₀ β_anchor idx hival, eccdBlockDeltas_def,
      eccdBlockRec_fst_stable M X y lam α β₀ β_anchor idx i.isLt]
  have hupd_eq := eccdCoordUpdate_congr_lt M X y lam α β₀ β_anchor idx
    (eccdBlockRec M X y lam α β₀ β_anchor idx ℓ.val).1
    (eccdBlockDeltas M X y lam α β₀ β_anchor idx) ℓ hlt_congr
  have hiter_eq :
      (eccdBlockRec M X y lam α β₀ β_anchor idx ℓ.val).2 (idx ℓ) =
        blockIterate β_anchor idx (eccdBlockDeltas M X y lam α β₀ β_anchor idx) ℓ (idx ℓ) := by
    rw [eccdBlockRec_snd_eq_blockIterate M X y lam α β₀ β_anchor idx ℓ.isLt,
      blockIterate_apply, blockIterate_apply]
    refine congrArg (β_anchor (idx ℓ) + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    exact hlt_congr i (Finset.mem_filter.mp hi).2.1
  rw [h1, h2, hupd_eq, hiter_eq]

/-- When `idx : Fin s → Fin p` is injective, `eccdBlockDeltas ... ℓ` equals
`eccdCoordUpdate ... ℓ - β_anchor (idx ℓ)` and `eccdBlockVector ... (idx ℓ)` equals
`eccdCoordUpdate ... ℓ`. -/
theorem eccdBlock_of_injective {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (hidx : Function.Injective idx) :
    (∀ ℓ : Fin s,
      eccdBlockDeltas M X y lam α β₀ β_anchor idx ℓ =
        eccdCoordUpdate M X y lam α β₀ β_anchor idx
          (eccdBlockDeltas M X y lam α β₀ β_anchor idx) ℓ - β_anchor (idx ℓ)) ∧
    (∀ ℓ : Fin s,
      eccdBlockVector M X y lam α β₀ β_anchor idx (idx ℓ) =
        eccdCoordUpdate M X y lam α β₀ β_anchor idx
          (eccdBlockDeltas M X y lam α β₀ β_anchor idx) ℓ) ∧
    (∀ j : Fin p, (∀ ℓ : Fin s, idx ℓ ≠ j) →
      eccdBlockVector M X y lam α β₀ β_anchor idx j = β_anchor j) := by
  have hdelta : ∀ ℓ : Fin s,
      eccdBlockDeltas M X y lam α β₀ β_anchor idx ℓ =
        eccdCoordUpdate M X y lam α β₀ β_anchor idx
          (eccdBlockDeltas M X y lam α β₀ β_anchor idx) ℓ - β_anchor (idx ℓ) := fun ℓ ↦ by
    rw [eccdBlockDeltas_eq_sub_blockIterate,
      blockIterate_apply_self_of_injective β_anchor idx _ ℓ hidx]
  refine ⟨hdelta, fun ℓ ↦ ?_, fun j hj ↦ ?_⟩
  · rw [eccdBlockVector_eq_add_sum]
    have hsingle : Finset.univ.filter (fun i : Fin s ↦ idx i = idx ℓ) = {ℓ} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hidx h, fun h ↦ h ▸ rfl⟩
    rw [hsingle, Finset.sum_singleton, hdelta ℓ]; ring
  · rw [eccdBlockVector_eq_add_sum]
    have hempty : Finset.univ.filter (fun i : Fin s ↦ idx i = j) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact hj i
    rw [hempty, Finset.sum_empty, add_zero]

end ECCDVectorForm

/-! ### ECCD Matrix Form Representation and Equivalence -/

section ECCDMatrixForm

/-- Column-selection matrix `𝕀_s ∈ ℝ^{p × s}` (`(𝕀_s)_{j, m} = 1` if `idx m = j`, else `0`). -/
def selectionMatrix {p s : ℕ} (idx : Fin s → Fin p) : Matrix (Fin p) (Fin s) ℝ :=
  fun j m ↦ if idx m = j then 1 else 0

/-- Definitional unfolding of `selectionMatrix`. -/
theorem selectionMatrix_def {p s : ℕ} (idx : Fin s → Fin p) :
    selectionMatrix idx = fun j m ↦ if idx m = j then 1 else 0 := rfl

/-- Entry evaluation of `selectionMatrix`. -/
@[simp]
theorem selectionMatrix_apply {p s : ℕ} (idx : Fin s → Fin p) (j : Fin p) (m : Fin s) :
    selectionMatrix idx j m = if idx m = j then 1 else 0 := rfl

/-- Active-block design submatrix `X * 𝕀_s ∈ ℝ^{n × s}` formed by selecting columns `idx`. -/
noncomputable def blockSubmatrix {n p s : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (idx : Fin s → Fin p) : Matrix (Fin n) (Fin s) ℝ :=
  X * selectionMatrix idx

/-- Definitional unfolding of `blockSubmatrix`. -/
theorem blockSubmatrix_def {n p s : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (idx : Fin s → Fin p) :
    blockSubmatrix X idx = X * selectionMatrix idx := rfl

/-- Entry evaluation of `blockSubmatrix`: `(X * 𝕀_s)_{r, m} = X_{r, idx m}`. -/
@[simp]
theorem blockSubmatrix_apply {n p s : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (idx : Fin s → Fin p) (r : Fin n) (m : Fin s) :
    blockSubmatrix X idx r m = X r (idx m) := by
  rw [blockSubmatrix_def, Matrix.mul_apply]
  simp only [selectionMatrix_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Block first-order mean projection vector `A = (X * 𝕀_s)ᵀ *ᵥ ∇F ∈ ℝ^s`. -/
noncomputable def eccdMatA {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) : Fin s → ℝ :=
  (blockSubmatrix X idx)ᵀ *ᵥ (fun r ↦ M.meanFn (linearPredictor X β₀ β_anchor r))

/-- Definitional unfolding of `eccdMatA`. -/
theorem eccdMatA_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) :
    eccdMatA M X β₀ β_anchor idx =
      (blockSubmatrix X idx)ᵀ *ᵥ (fun r ↦ M.meanFn (linearPredictor X β₀ β_anchor r)) := rfl

/-- Coordinate evaluation of `eccdMatA`. -/
@[simp]
theorem eccdMatA_apply {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (m : Fin s) :
    eccdMatA M X β₀ β_anchor idx m =
      ∑ r : Fin n, X r (idx m) * M.meanFn (linearPredictor X β₀ β_anchor r) := by
  rw [eccdMatA_def, Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_apply, blockSubmatrix_apply]

/-- Block weighted Gram matrix `B = (X * 𝕀_s)ᵀ * diag(∇²F) * (X * 𝕀_s) ∈ ℝ^{s × s}`. -/
noncomputable def eccdMatB {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) : Matrix (Fin s) (Fin s) ℝ :=
  (blockSubmatrix X idx)ᵀ *
    Matrix.diagonal (fun r ↦ M.varFn (linearPredictor X β₀ β_anchor r)) *
    blockSubmatrix X idx

/-- Definitional unfolding of `eccdMatB`. -/
theorem eccdMatB_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) :
    eccdMatB M X β₀ β_anchor idx =
      (blockSubmatrix X idx)ᵀ *
        Matrix.diagonal (fun r ↦ M.varFn (linearPredictor X β₀ β_anchor r)) *
        blockSubmatrix X idx := rfl

/-- Entry evaluation of `eccdMatB`. -/
@[simp]
theorem eccdMatB_apply {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (m i : Fin s) :
    eccdMatB M X β₀ β_anchor idx m i =
      ∑ r : Fin n, X r (idx m) * M.varFn (linearPredictor X β₀ β_anchor r) * X r (idx i) := by
  rw [eccdMatB_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Matrix.transpose_apply, blockSubmatrix_apply, blockSubmatrix_apply,
      Matrix.diagonal_apply_eq]
  · intro r' _ hr'; rw [Matrix.diagonal_apply_ne _ hr', mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Symmetry of the block weighted Gram matrix `eccdMatB`. -/
theorem eccdMatB_transpose {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) :
    (eccdMatB M X β₀ β_anchor idx)ᵀ = eccdMatB M X β₀ β_anchor idx := by
  rw [eccdMatB_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Positive semidefiniteness of `eccdMatB` whenever `M.varFn` is nonnegative. -/
theorem eccdMatB_posSemidef {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (hvar : ∀ r : Fin n, 0 ≤ M.varFn (linearPredictor X β₀ β_anchor r)) :
    ∀ v : Fin s → ℝ, 0 ≤ dotProduct v (eccdMatB M X β₀ β_anchor idx *ᵥ v) := by
  intro v
  have hquad :
      dotProduct v (eccdMatB M X β₀ β_anchor idx *ᵥ v) =
        ∑ r : Fin n,
          M.varFn (linearPredictor X β₀ β_anchor r) * (∑ m : Fin s, X r (idx m) * v m) ^ 2 := by
    rw [dotProduct]
    have hstep1 :
        (∑ m : Fin s, v m * (eccdMatB M X β₀ β_anchor idx *ᵥ v) m) =
          ∑ m : Fin s, ∑ i : Fin s, ∑ r : Fin n,
            M.varFn (linearPredictor X β₀ β_anchor r) *
              (X r (idx m) * v m) * (X r (idx i) * v i) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eccdMatB_apply, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    have hinner :
        (∑ m : Fin s, ∑ i : Fin s, ∑ r : Fin n,
            M.varFn (linearPredictor X β₀ β_anchor r) *
              (X r (idx m) * v m) * (X r (idx i) * v i)) =
          ∑ m : Fin s, ∑ r : Fin n, ∑ i : Fin s,
            M.varFn (linearPredictor X β₀ β_anchor r) *
              (X r (idx m) * v m) * (X r (idx i) * v i) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hstep1, hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hquad]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hvar r) (sq_nonneg _)

/-- Matrix-form ECCD numerator at block step `ℓ`. -/
noncomputable def eccdMatNum {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) : ℝ :=
  (1 / ((n : ℝ) * M.dispersion)) *
    (((blockSubmatrix X idx)ᵀ *ᵥ y) ℓ - eccdMatA M X β₀ β_anchor idx ℓ -
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
        eccdMatB M X β₀ β_anchor idx ℓ i * Δβ i) -
    lam * (1 - α) * β_anchor (idx ℓ)

/-- Definitional unfolding of `eccdMatNum`. -/
theorem eccdMatNum_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdMatNum M X y lam α β₀ β_anchor idx Δβ ℓ =
      (1 / ((n : ℝ) * M.dispersion)) *
        (((blockSubmatrix X idx)ᵀ *ᵥ y) ℓ - eccdMatA M X β₀ β_anchor idx ℓ -
          ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
            eccdMatB M X β₀ β_anchor idx ℓ i * Δβ i) -
        lam * (1 - α) * β_anchor (idx ℓ) := rfl

/-- Matrix-form ECCD denominator `(1 / (n * d(τ))) * B_{ℓ, ℓ} + λ * (1 - α)` at block step `ℓ`. -/
noncomputable def eccdMatDen {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (ℓ : Fin s) : ℝ :=
  (1 / ((n : ℝ) * M.dispersion)) * eccdMatB M X β₀ β_anchor idx ℓ ℓ + lam * (1 - α)

/-- Definitional unfolding of `eccdMatDen`. -/
theorem eccdMatDen_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (ℓ : Fin s) :
    eccdMatDen M X lam α β₀ β_anchor idx ℓ =
      (1 / ((n : ℝ) * M.dispersion)) * eccdMatB M X β₀ β_anchor idx ℓ ℓ + lam * (1 - α) := rfl

/-- Matrix-form ECCD soft-thresholded coordinate update at block step `ℓ`. -/
noncomputable def eccdMatCoordUpdate {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) : ℝ :=
  Real.softThreshold (lam * α / eccdMatDen M X lam α β₀ β_anchor idx ℓ)
    (β_anchor (idx ℓ) +
      eccdMatNum M X y lam α β₀ β_anchor idx Δβ ℓ / eccdMatDen M X lam α β₀ β_anchor idx ℓ)

/-- Definitional unfolding of `eccdMatCoordUpdate`. -/
theorem eccdMatCoordUpdate_def {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdMatCoordUpdate M X y lam α β₀ β_anchor idx Δβ ℓ =
      Real.softThreshold (lam * α / eccdMatDen M X lam α β₀ β_anchor idx ℓ)
        (β_anchor (idx ℓ) +
          eccdMatNum M X y lam α β₀ β_anchor idx Δβ ℓ /
            eccdMatDen M X lam α β₀ β_anchor idx ℓ) := rfl

/-- Division-form identity for `eccdMatCoordUpdate` when `0 < eccdMatDen`. -/
theorem eccdMatCoordUpdate_eq_div_softThreshold {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    (hden : 0 < eccdMatDen M X lam α β₀ β_anchor idx ℓ) :
    eccdMatCoordUpdate M X y lam α β₀ β_anchor idx Δβ ℓ =
      Real.softThreshold (lam * α)
        (eccdMatNum M X y lam α β₀ β_anchor idx Δβ ℓ +
          eccdMatDen M X lam α β₀ β_anchor idx ℓ * β_anchor (idx ℓ)) /
        eccdMatDen M X lam α β₀ β_anchor idx ℓ := by
  rw [eccdMatCoordUpdate_def, softThreshold_div_of_pos hden]
  congr 1
  have hden0 : eccdMatDen M X lam α β₀ β_anchor idx ℓ ≠ 0 := hden.ne'
  rw [add_div, mul_div_cancel_left₀ _ hden0, add_comm]

/-- Exact equivalence between `eccdMatNum` and `eccdNum`. -/
theorem eccdMatNum_eq_eccdNum {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdMatNum M X y lam α β₀ β_anchor idx Δβ ℓ =
      eccdNum M X y lam α β₀ β_anchor idx Δβ ℓ := by
  rw [eccdMatNum_def, eccdNum_def]
  have hy_eq : ((blockSubmatrix X idx)ᵀ *ᵥ y) ℓ = ∑ r : Fin n, y r * X r (idx ℓ) := by
    rw [Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, blockSubmatrix_apply, mul_comm]
  have hB_swap :
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
          eccdMatB M X β₀ β_anchor idx ℓ i * Δβ i) =
        ∑ r : Fin n, X r (idx ℓ) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
            M.varFn (linearPredictor X β₀ β_anchor r) * X r (idx i) * Δβ i) := by
    have hinner :
        (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
            eccdMatB M X β₀ β_anchor idx ℓ i * Δβ i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
            ∑ r : Fin n,
              X r (idx ℓ) * (M.varFn (linearPredictor X β₀ β_anchor r) * X r (idx i) * Δβ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eccdMatB_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
  have hAB :
      eccdMatA M X β₀ β_anchor idx ℓ +
          ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i < ℓ),
            eccdMatB M X β₀ β_anchor idx ℓ i * Δβ i =
        ∑ r : Fin n, X r (idx ℓ) * taylorMeanApprox M X β₀ β_anchor idx Δβ ℓ r := by
    rw [eccdMatA_apply, hB_swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [taylorMeanApprox_apply, mul_add]
  rw [hy_eq, sub_sub, hAB]

/-- Exact equivalence between `eccdMatDen` and `eccdDen`. -/
theorem eccdMatDen_eq_eccdDen {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (ℓ : Fin s) :
    eccdMatDen M X lam α β₀ β_anchor idx ℓ = eccdDen M X lam α β₀ β_anchor idx ℓ := by
  rw [eccdMatDen_def, eccdDen_def, eccdMatB_apply]
  refine congrArg (fun z ↦ (1 / ((n : ℝ) * M.dispersion)) * z + lam * (1 - α))
    (Finset.sum_congr rfl fun r _ ↦ ?_)
  ring

/-- Exact equivalence between `eccdMatCoordUpdate` and `eccdCoordUpdate`. -/
theorem eccdMatCoordUpdate_eq_eccdCoordUpdate {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s) :
    eccdMatCoordUpdate M X y lam α β₀ β_anchor idx Δβ ℓ =
      eccdCoordUpdate M X y lam α β₀ β_anchor idx Δβ ℓ := by
  rw [eccdMatCoordUpdate_def, eccdCoordUpdate_def, eccdMatNum_eq_eccdNum, eccdMatDen_eq_eccdDen]

/-- Matrix-form sequential ECCD block recurrence over `k : ℕ` steps. -/
noncomputable def eccdMatBlockRec {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) :
    ℕ → (Fin s → ℝ) × (Fin p → ℝ)
  | 0 => (0, β_anchor)
  | k + 1 =>
    let prev := eccdMatBlockRec M X y lam α β₀ β_anchor idx k
    if hk : k < s then
      let ℓ : Fin s := ⟨k, hk⟩
      let u := eccdMatCoordUpdate M X y lam α β₀ β_anchor idx prev.1 ℓ
      (Function.update prev.1 ℓ (u - prev.2 (idx ℓ)), Function.update prev.2 (idx ℓ) u)
    else
      prev

/-- Matrix-form updated coefficient vector after `s` sequential ECCD steps. -/
noncomputable def eccdMatBlockVector {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) : Fin p → ℝ :=
  (eccdMatBlockRec M X y lam α β₀ β_anchor idx s).2

/-- Definitional unfolding of `eccdMatBlockVector`. -/
theorem eccdMatBlockVector_def {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) :
    eccdMatBlockVector M X y lam α β₀ β_anchor idx =
      (eccdMatBlockRec M X y lam α β₀ β_anchor idx s).2 := rfl

/-- Exact equivalence between `eccdMatBlockRec` and `eccdBlockRec`. -/
theorem eccdMatBlockRec_eq_eccdBlockRec {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (k : ℕ) :
    eccdMatBlockRec M X y lam α β₀ β_anchor idx k =
      eccdBlockRec M X y lam α β₀ β_anchor idx k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (let prev := eccdMatBlockRec M X y lam α β₀ β_anchor idx k
      if hk : k < s then
        let ℓ : Fin s := ⟨k, hk⟩
        let u := eccdMatCoordUpdate M X y lam α β₀ β_anchor idx prev.1 ℓ
        (Function.update prev.1 ℓ (u - prev.2 (idx ℓ)), Function.update prev.2 (idx ℓ) u)
      else
        prev) = _
    rw [eccdBlockRec_succ, ih]
    dsimp only
    split_ifs with hk
    · rw [eccdMatCoordUpdate_eq_eccdCoordUpdate]
    · rfl

/-- Exact equivalence between `eccdMatBlockVector` and `eccdBlockVector`. -/
theorem eccdMatBlockVector_eq_eccdBlockVector {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) :
    eccdMatBlockVector M X y lam α β₀ β_anchor idx =
      eccdBlockVector M X y lam α β₀ β_anchor idx := by
  rw [eccdMatBlockVector_def, eccdBlockVector_def, eccdMatBlockRec_eq_eccdBlockRec]

end ECCDMatrixForm

/-! ### Specializations: Single-Coordinate Reduction (`s = 1`) and Gaussian Exactness -/

section Specializations

/-- For `s = 1`, `eccdNum` reduces to `(1 / n) * coordGrad ... - λ * (1 - α) * β_anchor (idx 0)`. -/
theorem eccdNum_one_eq {n p : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ)
    (idx : Fin 1 → Fin p) (Δβ : Fin 1 → ℝ) :
    eccdNum M X y lam α β₀ β_anchor idx Δβ 0 =
      (1 / (n : ℝ)) * coordGrad M X y β₀ β_anchor (idx 0) -
        lam * (1 - α) * β_anchor (idx 0) := by
  rw [eccdNum_eq_sum_residual, coordGrad_def, Finset.mul_sum, Finset.mul_sum]
  have hempty : Finset.univ.filter (fun i : Fin 1 ↦ i < (0 : Fin 1)) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact Fin.not_lt_zero i
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [taylorMeanApprox_apply, hempty, Finset.sum_empty, add_zero]; ring

/-- For `s = 1`, `eccdCoordUpdate` equals the standard coordinate descent update
`cdCoordUpdate M X y lam α β₀ β_anchor (idx 0)`. -/
theorem eccdCoordUpdate_one_eq_cdCoordUpdate {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin 1 → Fin p) (Δβ : Fin 1 → ℝ)
    (hden : 0 < eccdDen M X lam α β₀ β_anchor idx 0) :
    eccdCoordUpdate M X y lam α β₀ β_anchor idx Δβ 0 =
      cdCoordUpdate M X y lam α β₀ β_anchor (idx 0) := by
  have hcd_den :
      0 < -(1 / (n : ℝ)) * coordHess M X β₀ β_anchor (idx 0) + lam * (1 - α) := by
    rwa [← eccdDen_eq_cdCoordDenom M X lam α β₀ β_anchor idx 0]
  rw [cdCoordUpdate_eq_softThreshold_shift M X y lam α β₀ β_anchor (idx 0) hcd_den,
    eccdCoordUpdate_def, ← eccdDen_eq_cdCoordDenom M X lam α β₀ β_anchor idx 0,
    ← eccdNum_one_eq M X y lam α β₀ β_anchor idx Δβ]

/-- For `s = 1`, `eccdBlockVector` equals a single standard coordinate descent update
`Function.update β_anchor (idx 0) (cdCoordUpdate M X y lam α β₀ β_anchor (idx 0))`. -/
theorem eccdBlockVector_one_eq_cd {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin 1 → Fin p)
    (hden : 0 < eccdDen M X lam α β₀ β_anchor idx 0) :
    eccdBlockVector M X y lam α β₀ β_anchor idx =
      Function.update β_anchor (idx 0) (cdCoordUpdate M X y lam α β₀ β_anchor (idx 0)) := by
  rw [eccdBlockVector_def, eccdBlockRec_succ_of_lt M X y lam α β₀ β_anchor idx Nat.zero_lt_one,
    eccdBlockRec_zero]
  dsimp only
  have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
  rw [h0, eccdCoordUpdate_one_eq_cdCoordUpdate M X y lam α β₀ β_anchor idx 0 hden]

/-- For `gaussianGLM σ`, `taylorMeanApprox` equals the exact mean function
`(gaussianGLM σ).meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r)`. -/
theorem taylorMeanApprox_gaussian_eq {n p s : ℕ} (σ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ)
    (ℓ : Fin s) (r : Fin n) :
    taylorMeanApprox (gaussianGLM σ) X β₀ β_anchor idx Δβ ℓ r =
      (gaussianGLM σ).meanFn (linearPredictor X β₀ (blockIterate β_anchor idx Δβ ℓ) r) := by
  rw [taylorMeanApprox_eq_firstOrder]
  simp only [gaussianGLM_meanFn, gaussianGLM_varFn]
  ring

/-- For `gaussianGLM σ`, when `idx ℓ` has not appeared earlier in the block
(`∀ i < ℓ, idx i ≠ idx ℓ`) and `0 < eccdDen ...`, `eccdCoordUpdate` at step `ℓ` equals
`cdCoordUpdate` evaluated at the intermediate iterate `blockIterate β_anchor idx Δβ ℓ`. -/
theorem eccdCoordUpdate_gaussian_eq_cd {n p s : ℕ} (σ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (Δβ : Fin s → ℝ) (ℓ : Fin s)
    (hfresh : ∀ i : Fin s, i < ℓ → idx i ≠ idx ℓ)
    (hden : 0 < eccdDen (gaussianGLM σ) X lam α β₀ β_anchor idx ℓ) :
    eccdCoordUpdate (gaussianGLM σ) X y lam α β₀ β_anchor idx Δβ ℓ =
      cdCoordUpdate (gaussianGLM σ) X y lam α β₀
        (blockIterate β_anchor idx Δβ ℓ) (idx ℓ) := by
  let β_cur := blockIterate β_anchor idx Δβ ℓ
  have hβ_eq : β_cur (idx ℓ) = β_anchor (idx ℓ) :=
    blockIterate_apply_self_of_fresh β_anchor idx Δβ ℓ hfresh
  have hden_cur :
      eccdDen (gaussianGLM σ) X lam α β₀ β_anchor idx ℓ =
        -(1 / (n : ℝ)) * coordHess (gaussianGLM σ) X β₀ β_cur (idx ℓ) + lam * (1 - α) := by
    rw [eccdDen_def, coordHess_def, neg_mul_neg, Finset.mul_sum, Finset.mul_sum]
    refine congrArg (· + lam * (1 - α)) (Finset.sum_congr rfl fun r _ ↦ ?_)
    simp only [gaussianGLM_varFn, gaussianGLM_dispersion]; ring
  have hnum_cur :
      eccdNum (gaussianGLM σ) X y lam α β₀ β_anchor idx Δβ ℓ =
        (1 / (n : ℝ)) * coordGrad (gaussianGLM σ) X y β₀ β_cur (idx ℓ) -
          lam * (1 - α) * β_cur (idx ℓ) := by
    rw [eccdNum_eq_sum_residual, coordGrad_def, hβ_eq, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [taylorMeanApprox_gaussian_eq σ X β₀ β_anchor idx Δβ ℓ r]
    simp only [gaussianGLM_meanFn, gaussianGLM_dispersion]; ring
  have hcd_den :
      0 < -(1 / (n : ℝ)) * coordHess (gaussianGLM σ) X β₀ β_cur (idx ℓ) + lam * (1 - α) :=
    hden_cur ▸ hden
  rw [cdCoordUpdate_eq_softThreshold_shift (gaussianGLM σ) X y lam α β₀ β_cur (idx ℓ) hcd_den,
    eccdCoordUpdate_def, ← hden_cur, ← hnum_cur, hβ_eq]

/-- Corollary of `eccdCoordUpdate_gaussian_eq_cd` for injective block index maps `idx`. -/
theorem eccdCoordUpdate_gaussian_eq_cd_of_injective {n p s : ℕ} (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p) (Δβ : Fin s → ℝ) (ℓ : Fin s)
    (hidx : Function.Injective idx)
    (hden : 0 < eccdDen (gaussianGLM σ) X lam α β₀ β_anchor idx ℓ) :
    eccdCoordUpdate (gaussianGLM σ) X y lam α β₀ β_anchor idx Δβ ℓ =
      cdCoordUpdate (gaussianGLM σ) X y lam α β₀
        (blockIterate β_anchor idx Δβ ℓ) (idx ℓ) :=
  eccdCoordUpdate_gaussian_eq_cd σ X y lam α β₀ β_anchor idx Δβ ℓ
    (fun _ hilt heq ↦ hilt.ne (hidx heq)) hden

private lemma foldl_ofFn_eq {α β : Type*} {s : ℕ} (f : Fin s → α) (g : β → α → β) (init : β) :
    (List.ofFn f).foldl g init = Fin.foldl s (fun acc i ↦ g acc (f i)) init := by
  induction s with
  | zero => simp only [List.ofFn_zero, List.foldl_nil, Fin.foldl_zero]
  | succ s ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, Fin.foldl_succ_last]

/-- For `gaussianGLM σ` and injective `idx : Fin s → Fin p`, the full `s`-step ECCD block
update `eccdBlockVector` equals `s` sequential standard coordinate descent updates along
`List.ofFn idx`. -/
theorem eccdBlockVector_gaussian_eq_foldl_cd {n p s : ℕ} (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (hidx : Function.Injective idx)
    (hden : ∀ ℓ : Fin s, 0 < eccdDen (gaussianGLM σ) X lam α β₀ β_anchor idx ℓ) :
    eccdBlockVector (gaussianGLM σ) X y lam α β₀ β_anchor idx =
      (List.ofFn idx).foldl (cdStepVector (gaussianGLM σ) X y lam α β₀) β_anchor := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ s),
      (eccdBlockRec (gaussianGLM σ) X y lam α β₀ β_anchor idx k).2 =
        ((List.ofFn idx).take k).foldl (cdStepVector (gaussianGLM σ) X y lam α β₀) β_anchor := by
    intro k
    induction k with
    | zero => intro _; rw [eccdBlockRec_zero, List.take_zero, List.foldl_nil]
    | succ k ih =>
      intro hk
      have hklt : k < s := Nat.lt_of_succ_le hk
      rw [eccdBlockRec_succ_of_lt (gaussianGLM σ) X y lam α β₀ β_anchor idx hklt]
      dsimp only
      let prev := eccdBlockRec (gaussianGLM σ) X y lam α β₀ β_anchor idx k
      let ℓ : Fin s := ⟨k, hklt⟩
      have htake : (List.ofFn idx).take (k + 1) = (List.ofFn idx).take k ++ [idx ℓ] := by
        rw [List.take_add_one, List.getElem?_ofFn]
        simp only [hklt, ↓reduceDIte, Option.toList_some]; rfl
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih hklt.le,
        cdStepVector_def, eccdBlockRec_snd_eq_blockIterate (gaussianGLM σ) X y lam α β₀
          β_anchor idx hklt,
        eccdCoordUpdate_gaussian_eq_cd_of_injective σ X y lam α β₀ β_anchor idx prev.1 ℓ
          hidx (hden ℓ)]
  have hfull := hprefix s le_rfl
  rwa [List.take_of_length_le (by simp only [List.length_ofFn, le_refl]),
    ← eccdBlockVector_def] at hfull

/-- Equivalent `Fin.foldl` formulation of `eccdBlockVector_gaussian_eq_foldl_cd`. -/
theorem eccdBlockVector_gaussian_eq_fin_foldl_cd {n p s : ℕ} (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β_anchor : Fin p → ℝ) (idx : Fin s → Fin p)
    (hidx : Function.Injective idx)
    (hden : ∀ ℓ : Fin s, 0 < eccdDen (gaussianGLM σ) X lam α β₀ β_anchor idx ℓ) :
    eccdBlockVector (gaussianGLM σ) X y lam α β₀ β_anchor idx =
      Fin.foldl s (fun β ℓ ↦ cdStepVector (gaussianGLM σ) X y lam α β₀ β (idx ℓ)) β_anchor := by
  rw [eccdBlockVector_gaussian_eq_foldl_cd σ X y lam α β₀ β_anchor idx hidx hden,
    foldl_ofFn_eq]

end Specializations

end Papers.arxiv_2510_19999
