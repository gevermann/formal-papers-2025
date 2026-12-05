module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliran Sherzer, Yehezkel Resheff, Miklos
   Telek, "An Unconstrained Optimization Approach to Moment Fitting with Phase Type
   Distributions", arXiv:2505.20379, https://arxiv.org/abs/2505.20379. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20379.PhaseType

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Phase-Type Transformations: Unit-Mean Scaling, Order Embedding, and Moment Loss

This module develops time-rate scaling (unit-mean normalization), the canonical phase-order
embedding $\mathrm{PH}(n) \hookrightarrow \mathrm{PH}(n + 1)$, the constrained weighted
regression moment-fitting objective, and concrete exponential distribution benchmarks in Lean with
standard axioms.

## Main declarations

- **Unit-mean scaling**:
  `IsSubgenerator.smul`, `IsMarkovianPH.smul`, `phMatrixMoment_smul`, `unitMeanScalePH`,
  `unitMeanScalePH_def`, `IsMarkovianPH.unitMeanScalePH`,
  `IsMarkovianPH.phMatrixMoment_one_unitMeanScalePH`.
- **Phase-order embedding $\mathrm{PH}(n) \hookrightarrow \mathrm{PH}(n + 1)$**:
  `padAlpha`, `padSubgenerator` (with `_def` and simp coordinate lemmas), `IsProbVec.pad`,
  `IsSubgenerator.pad`, `IsMarkovianPH.pad`, `IsMarkovianPH.phMatrixMoment_pad`, `phCDF_pad`,
  `phDensity_pad`, `phMeasure_pad`.
- **Constrained weighted moment-fitting loss**:
  `momentFitLoss`, `relativeSqWeights`, `momentFitLoss_nonneg`, `relativeSqWeights_pos`,
  `momentFitLoss_eq_zero_iff`.
- **Exponential benchmark on `Fin 1` and `Fin 2`**:
  `isInteriorMarkovianPH_exponential_fin_one`, `isMarkovianPH_exponential_fin_one`,
  `phMatrixMoment_exponential_fin_one`.

## Source correspondence

- `arxiv.tex` (`arXiv:2505.20379v1`):
  - Section 4 (`\label{sec:opt_approach}`, lines 344–360, `\label{eq:opt-naive}`, and Section 4.1):
    weighted regression moment-fitting objective and relative squared-error weights
    $w_i = m_i^{-2}$.
  - Section 5 (`\label{sec:framework}`, line 704): phase-order embedding
    $\mathrm{PH}(n) \hookrightarrow \mathrm{PH}(n + 1)$.
  - Section 6.1.1 (`\label{sec:sampling}`, line 757): unit-mean scaling so the first raw moment
    equals $1$.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2505_20379

/-! ### 1. Unit-Mean Time-Rate Scaling -/

section Scaling

/-- Positive scalar multiples `c • T` (`0 < c`) of a subgenerator `T` are subgenerators. -/
theorem IsSubgenerator.smul {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSubgenerator T) {c : ℝ} (hc : 0 < c) :
    IsSubgenerator (c • T) := by
  refine ⟨h.isMetzler.smul hc.le, fun i ↦ ?_, ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (h.row_sum_nonpos i)
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc.ne') h.det_ne_zero

/-- Positive time-rate scaling of a Markovian PH representation preserves `IsMarkovianPH`. -/
theorem IsMarkovianPH.smul {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMarkovianPH α T) {c : ℝ} (hc : 0 < c) :
    IsMarkovianPH α (c • T) :=
  ⟨h.isProbVec, h.isSubgenerator.smul hc⟩

/-- **Moment scaling law**: for `IsUnit T` and `0 < c`, scaling `T` by `c` scales the $i$-th raw
moment by `c⁻¹ ^ i`. -/
theorem phMatrixMoment_smul {n : ℕ} (α : Fin n → ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) {c : ℝ} (hc : 0 < c) (i : ℕ) :
    phMatrixMoment α (c • T) i = c⁻¹ ^ i * phMatrixMoment α T i := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hinv : (c • T)⁻¹ = c⁻¹ • T⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv T hdet]
  rw [phMatrixMoment_def, phMatrixMoment_def, hinv, smul_pow, Matrix.vecMul_smul, smul_dotProduct,
    smul_eq_mul]
  ring

/-- **Unit-mean scaled subgenerator**: rescaling `T` by `c = phMatrixMoment α T 1` normalizes the
first raw moment to `1`. -/
noncomputable def unitMeanScalePH {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  phMatrixMoment α T 1 • T

/-- Definitional expansion of `unitMeanScalePH`. -/
theorem unitMeanScalePH_def {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    unitMeanScalePH α T = phMatrixMoment α T 1 • T :=
  rfl

/-- Unit-mean scaling preserves `IsMarkovianPH`. -/
theorem IsMarkovianPH.unitMeanScalePH {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMarkovianPH α T) :
    IsMarkovianPH α (Papers.arxiv_2505_20379.unitMeanScalePH α T) :=
  h.smul (h.phMatrixMoment_pos 1)

/-- The unit-mean scaled representation `(α, unitMeanScalePH α T)` has first raw moment `1`. -/
theorem IsMarkovianPH.phMatrixMoment_one_unitMeanScalePH {n : ℕ} {α : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (h : IsMarkovianPH α T) :
    phMatrixMoment α (Papers.arxiv_2505_20379.unitMeanScalePH α T) 1 = 1 := by
  have hm1 : 0 < phMatrixMoment α T 1 := h.phMatrixMoment_pos 1
  rw [unitMeanScalePH_def, phMatrixMoment_smul α h.isSubgenerator.isUnit hm1 1, pow_one,
    inv_mul_cancel₀ hm1.ne']

end Scaling

/-! ### 2. Phase-Order Embedding $\mathrm{PH}(n) \hookrightarrow \mathrm{PH}(n + 1)$ -/

section PaddingEmbedding

/-- **Padded initial probability vector** `padAlpha α : Fin (n + 1) → ℝ` appending `0` on the silent
$(n + 1)$-st phase. -/
def padAlpha {n : ℕ} (α : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc α 0

/-- Definitional expansion of `padAlpha`. -/
theorem padAlpha_def {n : ℕ} (α : Fin n → ℝ) : padAlpha α = Fin.snoc α 0 :=
  rfl

/-- Evaluation of `padAlpha` on `Fin.castSucc i`. -/
@[simp, grind =]
theorem padAlpha_castSucc {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    padAlpha α i.castSucc = α i :=
  Fin.snoc_castSucc (α := fun _ : Fin (n + 1) ↦ ℝ) 0 α i

/-- Evaluation of `padAlpha` on `Fin.last n`. -/
@[simp, grind =]
theorem padAlpha_last {n : ℕ} (α : Fin n → ℝ) :
    padAlpha α (Fin.last n) = 0 :=
  Fin.snoc_last (α := fun _ : Fin (n + 1) ↦ ℝ) 0 α

/-- **Padded subgenerator matrix** `padSubgenerator T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` with
top-left `n × n` block `T`, bottom-right `(n, n)` entry `-1`, and `0` elsewhere in the last row and
column. -/
def padSubgenerator {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of <| Fin.lastCases
    (Fin.lastCases (-1) (fun _ ↦ 0))
    (fun i ↦ Fin.lastCases 0 (fun j ↦ T i j))

/-- Definitional expansion of `padSubgenerator`. -/
theorem padSubgenerator_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    padSubgenerator T =
      Matrix.of (Fin.lastCases
        (Fin.lastCases (-1) (fun _ ↦ 0))
        (fun i ↦ Fin.lastCases 0 (fun j ↦ T i j))) :=
  rfl

/-- Top-left `n × n` block entry of `padSubgenerator T`. -/
@[simp, grind =]
theorem padSubgenerator_castSucc_castSucc {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    padSubgenerator T i.castSucc j.castSucc = T i j := by
  simp [padSubgenerator]

/-- Last-column off-diagonal entry of `padSubgenerator T`. -/
@[simp, grind =]
theorem padSubgenerator_castSucc_last {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    padSubgenerator T i.castSucc (Fin.last n) = 0 := by
  simp [padSubgenerator]

/-- Last-row off-diagonal entry of `padSubgenerator T`. -/
@[simp, grind =]
theorem padSubgenerator_last_castSucc {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    padSubgenerator T (Fin.last n) j.castSucc = 0 := by
  simp [padSubgenerator]

/-- Bottom-right corner entry of `padSubgenerator T`. -/
@[simp, grind =]
theorem padSubgenerator_last_last {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    padSubgenerator T (Fin.last n) (Fin.last n) = -1 := by
  simp [padSubgenerator]

private def padBlockDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of <| Fin.lastCases
    (Fin.lastCases d (fun _ ↦ 0))
    (fun i ↦ Fin.lastCases 0 (fun j ↦ A i j))

private lemma padSubgenerator_eq_padBlockDiag {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    padSubgenerator T = padBlockDiag T (-1) :=
  rfl

private lemma padBlockDiag_one {n : ℕ} :
    padBlockDiag (1 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
  ext i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => simp [padBlockDiag]
    | cast j => simp [padBlockDiag, (Fin.castSucc_ne_last j).symm]
  | cast i =>
    cases j using Fin.lastCases with
    | last => simp [padBlockDiag, Fin.castSucc_ne_last i]
    | cast j =>
      simp only [padBlockDiag, Matrix.of_apply, Fin.lastCases_castSucc]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
        simp [hij, hij']

private lemma padBlockDiag_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    c • padBlockDiag A d = padBlockDiag (c • A) (c * d) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [padBlockDiag]

private lemma padBlockDiag_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (c d : ℝ) :
    padBlockDiag A c * padBlockDiag B d = padBlockDiag (A * B) (c * d) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [padBlockDiag, Matrix.mul_apply]

private lemma padBlockDiag_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    ∀ k : ℕ, padBlockDiag A d ^ k = padBlockDiag (A ^ k) (d ^ k)
  | 0 => by simp [padBlockDiag_one]
  | k + 1 => by rw [pow_succ, pow_succ, pow_succ, padBlockDiag_pow A d k, padBlockDiag_mul]

private lemma vecMul_padAlpha_padBlockDiag {n : ℕ} (α : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    padAlpha α ᵥ* padBlockDiag A d = Fin.snoc (α ᵥ* A) 0 := by
  ext j
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc]
  cases j using Fin.lastCases <;> simp [padBlockDiag, Matrix.vecMul, dotProduct]

private lemma exp_smul_padSubgenerator {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    NormedSpace.exp (x • padSubgenerator T) =
      padBlockDiag (NormedSpace.exp (x • T)) (Real.exp (-x)) := by
  rw [padSubgenerator_eq_padBlockDiag, padBlockDiag_smul, mul_neg, mul_one]
  let A : Matrix (Fin n) (Fin n) ℝ := x • T
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := padBlockDiag A (-x)
  ext i j
  rw [exp_apply_eq_tsum B i j]
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last =>
      simp only [padBlockDiag, Matrix.of_apply, Fin.lastCases_last]
      have hterm : ∀ k : ℕ,
          ((k.factorial : ℝ)⁻¹) * (B ^ k) (Fin.last n) (Fin.last n) =
            ((k.factorial : ℝ)⁻¹) * (-x) ^ k := fun k ↦ by
        dsimp [B]
        rw [padBlockDiag_pow]
        simp [padBlockDiag]
      simp_rw [hterm]
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      simp [smul_eq_mul]
    | cast j =>
      have hzero : ∀ k : ℕ, (B ^ k) (Fin.last n) j.castSucc = 0 := fun k ↦ by
        dsimp [B]
        rw [padBlockDiag_pow]
        simp [padBlockDiag]
      simp [padBlockDiag, hzero]
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      have hzero : ∀ k : ℕ, (B ^ k) i.castSucc (Fin.last n) = 0 := fun k ↦ by
        dsimp [B]
        rw [padBlockDiag_pow]
        simp [padBlockDiag]
      simp [padBlockDiag, hzero]
    | cast j =>
      simp only [padBlockDiag, Matrix.of_apply, Fin.lastCases_castSucc]
      have hentry : ∀ k : ℕ, (B ^ k) i.castSucc j.castSucc = (A ^ k) i j := fun k ↦ by
        dsimp [B]
        rw [padBlockDiag_pow]
        simp [padBlockDiag]
      simp_rw [hentry]
      exact (exp_apply_eq_tsum A i j).symm

/-- Padding a probability vector `α` with `0` preserves `IsProbVec`. -/
theorem IsProbVec.pad {n : ℕ} {α : Fin n → ℝ} (h : IsProbVec α) :
    IsProbVec (padAlpha α) := by
  refine ⟨?_, ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simpa using h.nonneg i
  · rw [Fin.sum_univ_castSucc]
    simp [h.sum_eq_one]

/-- Padding a subgenerator `T` into `Fin (n + 1)` preserves `IsSubgenerator`. -/
theorem IsSubgenerator.pad {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (h : IsSubgenerator T) :
    IsSubgenerator (padSubgenerator T) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.isMetzler_iff]
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simp
    | cast i =>
      cases j using Fin.lastCases with
      | last => simp
      | cast j =>
        simp only [padSubgenerator_castSucc_castSucc]
        exact h.isMetzler.offDiag fun heq ↦ hij (congrArg Fin.castSucc heq)
  · intro i
    rw [Fin.sum_univ_castSucc]
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simpa using h.row_sum_nonpos i
  · have hmul : padSubgenerator T * padBlockDiag T⁻¹ (-1) = 1 := by
      have hdet : IsUnit T.det := IsUnit.mk0 T.det h.det_ne_zero
      rw [padSubgenerator_eq_padBlockDiag, padBlockDiag_mul, Matrix.mul_nonsing_inv T hdet]
      norm_num
      exact padBlockDiag_one
    exact Matrix.det_ne_zero_of_right_inverse hmul

/-- **Phase-order embedding $\mathrm{PH}(n) \hookrightarrow \mathrm{PH}(n + 1)$**: padding `(α, T)`
yields a valid Markovian PH representation of order `n + 1`. -/
theorem IsMarkovianPH.pad {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMarkovianPH α T) :
    IsMarkovianPH (padAlpha α) (padSubgenerator T) :=
  ⟨h.isProbVec.pad, h.isSubgenerator.pad⟩

/-- **Moment invariance under phase-order padding**: all raw moments of
`(padAlpha α, padSubgenerator T)` match those of `(α, T)`. -/
theorem IsMarkovianPH.phMatrixMoment_pad {n : ℕ} {α : Fin n → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMarkovianPH α T) (i : ℕ) :
    phMatrixMoment (padAlpha α) (padSubgenerator T) i = phMatrixMoment α T i := by
  have hdet : IsUnit T.det := IsUnit.mk0 T.det h.isSubgenerator.det_ne_zero
  have hinv : (padSubgenerator T)⁻¹ = padBlockDiag T⁻¹ (-1) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [padSubgenerator_eq_padBlockDiag, padBlockDiag_mul, Matrix.mul_nonsing_inv T hdet]
    norm_num
    exact padBlockDiag_one
  rw [phMatrixMoment_def, phMatrixMoment_def, hinv, padBlockDiag_pow, vecMul_padAlpha_padBlockDiag]
  congr 1
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp [dotProduct]

/-- **CDF invariance under phase-order padding**. -/
theorem phCDF_pad {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    phCDF (padAlpha α) (padSubgenerator T) x = phCDF α T x := by
  by_cases hx : 0 ≤ x
  · rw [phCDF_of_nonneg _ _ hx, phCDF_of_nonneg _ _ hx, exp_smul_padSubgenerator,
      vecMul_padAlpha_padBlockDiag]
    congr 1
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp [dotProduct]
  · rw [phCDF_of_neg _ _ (not_le.mp hx), phCDF_of_neg _ _ (not_le.mp hx)]

/-- **Density invariance under phase-order padding**. -/
theorem phDensity_pad {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    phDensity (padAlpha α) (padSubgenerator T) x = phDensity α T x := by
  by_cases hx : 0 < x
  · rw [phDensity_of_pos _ _ hx, phDensity_of_pos _ _ hx, exp_smul_padSubgenerator,
      vecMul_padAlpha_padBlockDiag, dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
    rw [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp [phExitRates_apply, Fin.sum_univ_castSucc]
  · rw [phDensity_of_nonpos _ _ (not_lt.mp hx), phDensity_of_nonpos _ _ (not_lt.mp hx)]

/-- **Probability law invariance under phase-order padding**: `phMeasure` is unchanged under
`PH(n) ↪ PH(n + 1)`. -/
theorem phMeasure_pad {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    phMeasure (padAlpha α) (padSubgenerator T) = phMeasure α T := by
  simp_rw [phMeasure_def, phDensity_pad]

end PaddingEmbedding

/-! ### 3. Constrained Weighted Regression Moment-Fitting Loss and Benchmarks -/

section MomentLossAndBenchmark

/-- **Constrained weighted regression moment-fitting objective**
$\sum_{k=0}^{l-1} w_k (m_{k+1}(\bm{\alpha}, \bm{T}) - m_k)^2$. -/
noncomputable def momentFitLoss {n l : ℕ} (w m : Fin l → ℝ) (α : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin l, w k * (phMatrixMoment α T (k.val + 1) - m k) ^ 2

/-- Definitional expansion of `momentFitLoss`. -/
theorem momentFitLoss_def {n l : ℕ} (w m : Fin l → ℝ) (α : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    momentFitLoss w m α T =
      ∑ k : Fin l, w k * (phMatrixMoment α T (k.val + 1) - m k) ^ 2 :=
  rfl

/-- At `l = 0` moments, `momentFitLoss` vanishes identically. -/
@[simp, grind =]
theorem momentFitLoss_zero_moments {n : ℕ} (w m : Fin 0 → ℝ) (α : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    momentFitLoss w m α T = 0 := by
  simp [momentFitLoss]

/-- **Relative squared-error weight schedule** $w_k = m_k^{-2}$. -/
noncomputable def relativeSqWeights {l : ℕ} (m : Fin l → ℝ) : Fin l → ℝ :=
  fun k ↦ (m k)⁻¹ ^ 2

/-- Definitional expansion of `relativeSqWeights`. -/
theorem relativeSqWeights_def {l : ℕ} (m : Fin l → ℝ) :
    relativeSqWeights m = fun k ↦ (m k)⁻¹ ^ 2 :=
  rfl

/-- Coordinatewise evaluation of `relativeSqWeights`. -/
@[simp, grind =]
theorem relativeSqWeights_apply {l : ℕ} (m : Fin l → ℝ) (k : Fin l) :
    relativeSqWeights m k = (m k)⁻¹ ^ 2 :=
  rfl

/-- Every relative squared-error weight `relativeSqWeights m k` is strictly positive whenever
`m k ≠ 0`. -/
theorem relativeSqWeights_pos {l : ℕ} {m : Fin l → ℝ} {k : Fin l} (hm : m k ≠ 0) :
    0 < relativeSqWeights m k := by
  rw [relativeSqWeights_apply]
  exact sq_pos_of_ne_zero (inv_ne_zero hm)

/-- Nonnegativity of `momentFitLoss w m α T` whenever all weights `w k` are nonnegative. -/
theorem momentFitLoss_nonneg {n l : ℕ} {w m : Fin l → ℝ} (hw : ∀ k, 0 ≤ w k)
    (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ momentFitLoss w m α T :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)

/-- **Exact moment-matching characterization**: when all weights `w k` are strictly positive,
`momentFitLoss w m α T = 0` iff `phMatrixMoment α T (k.val + 1) = m k` for every `k : Fin l`. -/
theorem momentFitLoss_eq_zero_iff {n l : ℕ} {w m : Fin l → ℝ} (hw : ∀ k, 0 < w k)
    (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) :
    momentFitLoss w m α T = 0 ↔ ∀ k : Fin l, phMatrixMoment α T (k.val + 1) = m k := by
  rw [momentFitLoss_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_nonneg (hw k).le (sq_nonneg _))]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · have hk := h k (Finset.mem_univ k)
    have hsq : (phMatrixMoment α T (k.val + 1) - m k) ^ 2 = 0 :=
      (mul_eq_zero.mp hk).resolve_left (hw k).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rw [h k, sub_self, sq, mul_zero, mul_zero]

/-- For `0 < lam`, `![1]` and `![![-lam]]` form a strictly interior Markovian PH representation of
the exponential distribution $\mathrm{Exp}(\lambda)$ on `Fin 1`. -/
theorem isInteriorMarkovianPH_exponential_fin_one {lam : ℝ} (hlam : 0 < lam) :
    IsInteriorMarkovianPH (![(1 : ℝ)] : Fin 1 → ℝ) (Matrix.of ![![-lam]]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; norm_num
  · simp
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro i; fin_cases i; simpa using neg_lt_zero.mpr hlam

/-- For `0 < lam`, `![1]` and `![![-lam]]` form a valid Markovian PH representation on `Fin 1`. -/
theorem isMarkovianPH_exponential_fin_one {lam : ℝ} (hlam : 0 < lam) :
    IsMarkovianPH (![(1 : ℝ)] : Fin 1 → ℝ) (Matrix.of ![![-lam]]) :=
  (isInteriorMarkovianPH_exponential_fin_one hlam).isMarkovianPH

/-- **Benchmark check ($\mathrm{Exp}(\lambda)$ on `Fin 1` and its `Fin 2` embedding)**: for
`0 < lam` and every `i : ℕ`, `phMatrixMoment ![1] (Matrix.of ![![-lam]]) i = i.factorial / lam ^ i`,
and its padded `Fin 2` embedding has the exact same moments. -/
theorem phMatrixMoment_exponential_fin_one {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    phMatrixMoment (![(1 : ℝ)] : Fin 1 → ℝ) (Matrix.of ![![-lam]]) i =
      (i.factorial : ℝ) / lam ^ i ∧
    phMatrixMoment (padAlpha (![(1 : ℝ)] : Fin 1 → ℝ))
      (padSubgenerator (Matrix.of ![![-lam]])) i = (i.factorial : ℝ) / lam ^ i := by
  have hph := isMarkovianPH_exponential_fin_one hlam
  suffices h1 : phMatrixMoment (![(1 : ℝ)] : Fin 1 → ℝ) (Matrix.of ![![-lam]]) i =
      (i.factorial : ℝ) / lam ^ i by
    exact ⟨h1, (hph.phMatrixMoment_pad i).trans h1⟩
  rw [phMatrixMoment_eq_neg_inv_pow]
  have hneg : -(Matrix.of ![![-lam]] : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.diagonal (fun _ : Fin 1 ↦ lam) := by
    ext p q; fin_cases p; fin_cases q; simp
  have hinv : (-(Matrix.of ![![-lam]] : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ lam⁻¹) := by
    rw [hneg]
    refine Matrix.inv_eq_right_inv ?_
    ext p q; fin_cases p; fin_cases q; simp [mul_inv_cancel₀ hlam.ne']
  rw [hinv, Matrix.diagonal_pow]
  simp [dotProduct, Matrix.vecMul, inv_pow, div_eq_mul_inv]

end MomentLossAndBenchmark

end Papers.arxiv_2505_20379
