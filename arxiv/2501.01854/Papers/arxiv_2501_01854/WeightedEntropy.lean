module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan, "On extending the class of
   convex functions", arXiv:2501.01854v1, https://arxiv.org/abs/2501.01854v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01854.HessianConvexity
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Convexity of Weighted Entropy-Like Functions `pᵀ W log(p)` and `pᵀ log(W p)`

This module formalizes Section 3, Theorem 1 and Corollary 2 of `arXiv:2501.01854`:

1. **Weighted entropy-like function `pᵀ W log(p)`**: `Papers.«arxiv-2501.01854».weightedLog`,
   its continuity on `Optimization.positiveOrthant ι`, and its specialization at `W = 1` to the
   negative Shannon entropy `∑ i, p i * Real.log (p i)`.
2. **Exact Hessian and Sylvester congruence**: `Papers.«arxiv-2501.01854».weightedLogHessian` and
   `Papers.«arxiv-2501.01854».weightedLogMiddle`, their diagonal congruence factorization on
   `Optimization.positiveOrthant ι`, the symmetric form `D_p W + W D_p - D_{W p}`, and the
   exact first and second directional derivatives along lines in `Optimization.positiveOrthant ι`.
3. **Theorem 1, converse necessity, and `Fin 2` witnesses**: the exact quadratic-form expansion
   of `weightedLogMiddle W p` for symmetric `W`, positive semidefiniteness of the Hessian and
   convexity of `weightedLog W` on `Optimization.positiveOrthant ι` for symmetric row diagonally
   dominant M-matrices (`convexOn_weightedLog` and `convexOn_weightedLog_of_posDef`), the
   nonsymmetric extension `convexOn_weightedLog_of_isMMatrix_of_isRowDiagDominant`, converse
   necessity of the Z-matrix and row diagonal-dominance conditions via the boundary limit
   `p = Pi.single i 1 + ε • 1` as `ε → 0+`, and `Fin 2` boundary witnesses.
4. **Corollary 2 (`pᵀ log(W p)`)**: `Papers.«arxiv-2501.01854».weightedArgLog`, specialization at
   `W = 1`, invariance of `Optimization.positiveOrthant ι` under `A⁻¹` for a nonsingular
   M-matrix `A`, the change-of-variables identity `weightedArgLog A⁻¹ p = weightedLog A (A⁻¹ *ᵥ p)`,
   and convexity on `Optimization.positiveOrthant ι` (`convexOn_weightedArgLog` and
   `convexOn_weightedArgLog_of_posDef`).

## Source correspondence

Corresponds to `conference_101719.tex`, Section 1 (line 42) and
Section 3, Theorem 1 and Corollary 2 (lines 91–165).
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped Matrix

namespace Papers.arxiv_2501_01854

/-! ### 1. Weighted Entropy-Like Function `pᵀ W log(p)` -/

section WeightedLogDef

variable {ι : Type*} [Fintype ι]

/-- The weighted entropy-like function `f(p) = pᵀ W log(p) = ∑ i, ∑ j, W i j * p i * log (p j)`
studied in Section 3 of `arXiv:2501.01854`. -/
noncomputable def weightedLog (W : Matrix ι ι ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, W i j * p i * Real.log (p j)

/-- Definitional expansion of `weightedLog`. -/
theorem weightedLog_def (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedLog W p = ∑ i : ι, ∑ j : ι, W i j * p i * Real.log (p j) := rfl

/-- Evaluation lemma for `weightedLog`. -/
@[simp, grind =]
theorem weightedLog_apply (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedLog W p = ∑ i : ι, ∑ j : ι, W i j * p i * Real.log (p j) := rfl

/-- Matrix-vector form `weightedLog W p = p ⬝ᵥ (W *ᵥ Optimization.coordLog p)`. -/
theorem weightedLog_eq_dotProduct_mulVec_coordLog (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedLog W p = p ⬝ᵥ (W *ᵥ Optimization.coordLog p) := by
  simp only [weightedLog_def, dotProduct, mulVec, Optimization.coordLog_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The open positive orthant `Optimization.positiveOrthant ι` is a convex set. -/
theorem convex_positiveOrthant (ι : Type*) : Convex ℝ (Optimization.positiveOrthant ι) := by
  have heq : Optimization.positiveOrthant ι = Set.pi Set.univ fun _ : ι ↦ Ioi (0 : ℝ) := by
    ext x
    simp [Optimization.positiveOrthant_def]
  rw [heq]
  exact convex_pi fun _ _ ↦ convex_Ioi (0 : ℝ)

/-- `weightedLog W` is continuous on `Optimization.positiveOrthant ι`. -/
theorem continuousOn_weightedLog (W : Matrix ι ι ℝ) :
    ContinuousOn (weightedLog W) (Optimization.positiveOrthant ι) := by
  have hsum : ∀ (s : Finset ι) (g : ι → (ι → ℝ) → ℝ),
      (∀ a ∈ s, ContinuousOn (g a) (Optimization.positiveOrthant ι)) →
      ContinuousOn (fun p ↦ ∑ a ∈ s, g a p) (Optimization.positiveOrthant ι) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      have heq : (fun p ↦ ∑ b ∈ insert a s, g b p) = fun p ↦ g a p + ∑ b ∈ s, g b p := by
        ext p; exact Finset.sum_insert ha
      rw [heq]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
  change ContinuousOn (fun p : ι → ℝ ↦ ∑ i : ι, ∑ j : ι, W i j * p i * Real.log (p j))
    (Optimization.positiveOrthant ι)
  refine hsum Finset.univ (fun i p ↦ ∑ j : ι, W i j * p i * Real.log (p j)) fun i _ ↦ ?_
  refine hsum Finset.univ (fun j p ↦ W i j * p i * Real.log (p j)) fun j _ ↦ ?_
  have hpi : ContinuousOn (fun p : ι → ℝ ↦ W i j * p i) (Optimization.positiveOrthant ι) :=
    (continuous_const.mul (continuous_apply i)).continuousOn
  have hlog : ContinuousOn (fun p : ι → ℝ ↦ Real.log (p j)) (Optimization.positiveOrthant ι) :=
    Real.continuousOn_log.comp (continuous_apply j).continuousOn fun p hp ↦ (hp j).ne'
  exact hpi.mul hlog

/-- Specialization `weightedLog 1 p = ∑ i, p i * Real.log (p i)` to negative Shannon entropy. -/
theorem weightedLog_one [DecidableEq ι] (p : ι → ℝ) :
    weightedLog (1 : Matrix ι ι ℝ) p = ∑ i : ι, p i * Real.log (p i) := by
  rw [weightedLog_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.one_apply_ne hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end WeightedLogDef

/-! ### 2. Exact Hessian Matrix, Sylvester Congruence, and Directional Derivatives -/

section WeightedLogHessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The middle congruence factor `D_p W + Wᵀ D_p - D_{Wᵀ p}` of the Hessian of `weightedLog W`. -/
def weightedLogMiddle (W : Matrix ι ι ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal p * W + Wᵀ * diagonal p - diagonal (Wᵀ *ᵥ p)

/-- Definitional expansion of `weightedLogMiddle`. -/
theorem weightedLogMiddle_def (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedLogMiddle W p = diagonal p * W + Wᵀ * diagonal p - diagonal (Wᵀ *ᵥ p) := rfl

/-- Entrywise evaluation of `weightedLogMiddle`. -/
@[simp, grind =]
theorem weightedLogMiddle_apply (W : Matrix ι ι ℝ) (p : ι → ℝ) (i j : ι) :
    weightedLogMiddle W p i j =
      p i * W i j + W j i * p j - if i = j then (Wᵀ *ᵥ p) i else 0 := by
  by_cases hij : i = j <;>
    simp [weightedLogMiddle_def, diagonal_mul, mul_diagonal, hij]

/-- For symmetric `W`,
`weightedLogMiddle W p = diagonal p * W + W * diagonal p - diagonal (W *ᵥ p)`,
matching Eq. (10) of `arXiv:2501.01854`. -/
theorem weightedLogMiddle_eq_of_isSymm {W : Matrix ι ι ℝ} (hW : W.IsSymm) (p : ι → ℝ) :
    weightedLogMiddle W p = diagonal p * W + W * diagonal p - diagonal (W *ᵥ p) := by
  rw [weightedLogMiddle_def, hW]

/-- `weightedLogMiddle W p` is always Hermitian (symmetric) over `ℝ`, even when `W` is not
symmetric. -/
theorem weightedLogMiddle_isHermitian (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    (weightedLogMiddle W p).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [transpose_apply, weightedLogMiddle_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    ring

/-- The exact Hessian matrix `W D_{1/p} + D_{1/p} Wᵀ - D_{1/p} D_{Wᵀ p} D_{1/p}` of
`weightedLog W` on `Optimization.positiveOrthant ι`. -/
noncomputable def weightedLogHessian (W : Matrix ι ι ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  W * diagonal (fun i ↦ (p i)⁻¹) + diagonal (fun i ↦ (p i)⁻¹) * Wᵀ -
    diagonal (fun i ↦ (p i)⁻¹) * diagonal (Wᵀ *ᵥ p) * diagonal (fun i ↦ (p i)⁻¹)

/-- Definitional expansion of `weightedLogHessian`. -/
theorem weightedLogHessian_def (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedLogHessian W p =
      W * diagonal (fun i ↦ (p i)⁻¹) + diagonal (fun i ↦ (p i)⁻¹) * Wᵀ -
        diagonal (fun i ↦ (p i)⁻¹) * diagonal (Wᵀ *ᵥ p) * diagonal (fun i ↦ (p i)⁻¹) := rfl

/-- Entrywise evaluation of `weightedLogHessian`. -/
@[simp, grind =]
theorem weightedLogHessian_apply (W : Matrix ι ι ℝ) (p : ι → ℝ) (i j : ι) :
    weightedLogHessian W p i j =
      W i j * (p j)⁻¹ + (p i)⁻¹ * W j i -
        if i = j then (p i)⁻¹ * (Wᵀ *ᵥ p) i * (p i)⁻¹ else 0 := by
  by_cases hij : i = j <;>
    simp [weightedLogHessian_def, mul_diagonal, diagonal_mul, hij]

/-- Sylvester congruence factorization
`weightedLogHessian W p = D_{1/p} * weightedLogMiddle W p * D_{1/p}` on
`Optimization.positiveOrthant ι`. -/
theorem weightedLogHessian_eq_diagonal_mul_weightedLogMiddle (W : Matrix ι ι ℝ) {p : ι → ℝ}
    (hp : p ∈ Optimization.positiveOrthant ι) :
    weightedLogHessian W p =
      diagonal (fun i ↦ (p i)⁻¹) * weightedLogMiddle W p * diagonal (fun i ↦ (p i)⁻¹) := by
  ext i j
  simp only [weightedLogHessian_apply, diagonal_mul, mul_diagonal, weightedLogMiddle_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hpi : (p i)⁻¹ * p i = 1 := inv_mul_cancel₀ (hp i).ne'
    have hpj : p i * (p i)⁻¹ = 1 := mul_inv_cancel₀ (hp i).ne'
    calc W i i * (p i)⁻¹ + (p i)⁻¹ * W i i - (p i)⁻¹ * (Wᵀ *ᵥ p) i * (p i)⁻¹
        = ((p i)⁻¹ * p i) * W i i * (p i)⁻¹ + (p i)⁻¹ * W i i * (p i * (p i)⁻¹) -
            (p i)⁻¹ * (Wᵀ *ᵥ p) i * (p i)⁻¹ := by rw [hpi, hpj]; ring
      _ = (p i)⁻¹ * (p i * W i i + W i i * p i - (Wᵀ *ᵥ p) i) * (p i)⁻¹ := by ring
  · simp only [hij, ↓reduceIte]
    have hpi : (p i)⁻¹ * p i = 1 := inv_mul_cancel₀ (hp i).ne'
    have hpj : p j * (p j)⁻¹ = 1 := mul_inv_cancel₀ (hp j).ne'
    calc W i j * (p j)⁻¹ + (p i)⁻¹ * W j i - 0
        = ((p i)⁻¹ * p i) * W i j * (p j)⁻¹ + (p i)⁻¹ * W j i * (p j * (p j)⁻¹) := by
            rw [hpi, hpj]; ring
      _ = (p i)⁻¹ * (p i * W i j + W j i * p j - 0) * (p j)⁻¹ := by ring

end WeightedLogHessian

section WeightedLogDerivs

variable {ι : Type*} [Fintype ι]

private theorem hasDerivAt_linear_coord {ι : Type*} (p v : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p i + s * v i) (v i) t := by
  have h := (hasDerivAt_const t (p i)).fun_add
    ((hasDerivAt_id t).fun_mul (hasDerivAt_const t (v i)))
  simpa only [id_eq, zero_add, one_mul, mul_zero, add_zero] using h

/-- Directional first derivative of `s ↦ weightedLog W (p + s • v)` at `t` when
`p + t • v ∈ Optimization.positiveOrthant ι`. -/
theorem hasDerivAt_weightedLog_line (W : Matrix ι ι ℝ) (p v : ι → ℝ) {t : ℝ}
    (ht : p + t • v ∈ Optimization.positiveOrthant ι) :
    HasDerivAt (fun s ↦ weightedLog W (p + s • v))
      (∑ i : ι, ∑ j : ι,
        W i j * (v i * Real.log ((p + t • v) j) + (p + t • v) i * (((p + t • v) j)⁻¹ * v j)))
      t := by
  simp_rw [weightedLog_def]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  have hqj_ne : (p + t • v) j ≠ 0 := (ht j).ne'
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (p j + s * v j)) (((p + t • v) j)⁻¹ * v j) t := by
    have h := (Real.hasDerivAt_log hqj_ne).comp t (hasDerivAt_linear_coord p v j t)
    simpa only [Function.comp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have hprod := (hasDerivAt_linear_coord p v i t).fun_mul hlog
  simpa only [mul_assoc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hprod.const_mul (W i j)

/-- Directional second derivative of `s ↦ weightedLog W (p + s • v)` at `t` when
`p + t • v ∈ Optimization.positiveOrthant ι`. -/
theorem hasDerivAt_weightedLog_line_deriv (W : Matrix ι ι ℝ) (p v : ι → ℝ) {t : ℝ}
    (ht : p + t • v ∈ Optimization.positiveOrthant ι) :
    HasDerivAt
      (fun s : ℝ ↦ ∑ i : ι, ∑ j : ι,
        W i j * (v i * Real.log ((p + s • v) j) + (p + s • v) i * (((p + s • v) j)⁻¹ * v j)))
      (∑ i : ι, ∑ j : ι,
        W i j * (2 * v i * v j * ((p + t • v) j)⁻¹ -
          (p + t • v) i * v j ^ 2 * (((p + t • v) j) ^ 2)⁻¹))
      t := by
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  have hlj := hasDerivAt_linear_coord p v j t
  have hqj_ne : (p + t • v) j ≠ 0 := (ht j).ne'
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (p j + s * v j)) (((p + t • v) j)⁻¹ * v j) t := by
    have h := (Real.hasDerivAt_log hqj_ne).comp t hlj
    simpa only [Function.comp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have hinv : HasDerivAt (fun s : ℝ ↦ (p j + s * v j)⁻¹)
      (-(((p + t • v) j) ^ 2)⁻¹ * v j) t := by
    have h := (hasDerivAt_inv hqj_ne).comp t hlj
    simpa only [Function.comp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have hterm1 : HasDerivAt (fun s : ℝ ↦ v i * Real.log (p j + s * v j))
      (v i * (((p + t • v) j)⁻¹ * v j)) t :=
    hlog.const_mul (v i)
  have hterm2 : HasDerivAt (fun s : ℝ ↦ (p i + s * v i) * ((p j + s * v j)⁻¹ * v j))
      (v i * (((p + t • v) j)⁻¹ * v j) +
        (p + t • v) i * (-(((p + t • v) j) ^ 2)⁻¹ * v j * v j)) t := by
    have h := (hasDerivAt_linear_coord p v i t).fun_mul (hinv.mul_const (v j))
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  refine ((hterm1.fun_add hterm2).const_mul (W i j)).congr_deriv ?_
  ring

/-- Identification of the directional second derivative expression with the Hessian quadratic form
`v ⬝ᵥ (weightedLogHessian W q *ᵥ v)`. -/
theorem dotProduct_mulVec_weightedLogHessian_eq [DecidableEq ι] (W : Matrix ι ι ℝ) (q v : ι → ℝ) :
    (∑ i : ι, ∑ j : ι,
      W i j * (2 * v i * v j * (q j)⁻¹ - q i * v j ^ 2 * ((q j) ^ 2)⁻¹)) =
      v ⬝ᵥ (weightedLogHessian W q *ᵥ v) := by
  have hlhs : (∑ i : ι, ∑ j : ι,
      W i j * (2 * v i * v j * (q j)⁻¹ - q i * v j ^ 2 * ((q j) ^ 2)⁻¹)) =
      (∑ i : ι, ∑ j : ι, W i j * (2 * v i * v j * (q j)⁻¹)) -
        ∑ i : ι, ∑ j : ι, W i j * (q i * v j ^ 2 * ((q j) ^ 2)⁻¹) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hrhs : v ⬝ᵥ (weightedLogHessian W q *ᵥ v) =
      ((∑ i : ι, ∑ j : ι, v i * (W i j * (q j)⁻¹ * v j)) +
        ∑ i : ι, ∑ j : ι, v i * ((q i)⁻¹ * W j i * v j)) -
        ∑ i : ι, ∑ j : ι, v i * ((if i = j then (q i)⁻¹ * (Wᵀ *ᵥ q) i * (q i)⁻¹ else 0) * v j) := by
    simp only [dotProduct, mulVec, weightedLogHessian_apply, Finset.mul_sum, sub_mul, add_mul,
      mul_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : ι, ∑ j : ι, W i j * (2 * v i * v j * (q j)⁻¹)) =
      (∑ i : ι, ∑ j : ι, v i * (W i j * (q j)⁻¹ * v j)) +
        ∑ i : ι, ∑ j : ι, v i * ((q i)⁻¹ * W j i * v j) := by
    have hswap : (∑ i : ι, ∑ j : ι, v i * ((q i)⁻¹ * W j i * v j)) =
        ∑ i : ι, ∑ j : ι, v j * ((q j)⁻¹ * W i j * v i) := by
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : (∑ i : ι, ∑ j : ι, W i j * (q i * v j ^ 2 * ((q j) ^ 2)⁻¹)) =
      ∑ i : ι, ∑ j : ι, v i * ((if i = j then (q i)⁻¹ * (Wᵀ *ᵥ q) i * (q i)⁻¹ else 0) * v j) := by
    have hdiag : (∑ i : ι, ∑ j : ι,
        v i * ((if i = j then (q i)⁻¹ * (Wᵀ *ᵥ q) i * (q i)⁻¹ else 0) * v j)) =
        ∑ i : ι, ∑ j : ι, W j i * q j * v i ^ 2 * ((q i) ^ 2)⁻¹ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mulVec, dotProduct, transpose_apply,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsq : v i * ((q i)⁻¹ * (W j i * q j) * (q i)⁻¹ * v i) =
            W j i * q j * v i ^ 2 * ((q i)⁻¹) ^ 2 := by ring
        rw [hsq, inv_pow]
      · intro j _ hji
        simp [hji.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hdiag, Finset.sum_comm]
    simp only [mul_assoc]
  rw [hlhs, hrhs, h1, h2]

end WeightedLogDerivs

/-! ### 3. Theorem 1 (`convexOn_weightedLog`), Converse Necessity, and `Fin 2` Witnesses -/

section TheoremOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact quadratic-form identity for `weightedLogMiddle W p` (symmetric `W`)**:
`yᵀ (D_p W + W D_p - D_{W p}) y = ∑ i, y_i^2 p_i (W_{ii} - ∑_{j ≠ i} (-W_{ij}))`
`+ (1/2) ∑_{i ≠ j} (-W_{ij}) (p_i + p_j) (y_i - y_j)^2`. -/
theorem dotProduct_mulVec_weightedLogMiddle_eq_sum {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (p y : ι → ℝ) :
    y ⬝ᵥ (weightedLogMiddle W p *ᵥ y) =
      ∑ i : ι, y i ^ 2 * p i * (W i i - ∑ j ∈ Finset.univ.erase i, (-W i j)) +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          (-W i j) * (p i + p j) * (y i - y j) ^ 2 := by
  have hsymm : ∀ a b : ι, W b a = W a b := fun a b ↦ congr_fun₂ hW a b
  have hswap : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (-W i j) * (p i + p j) * y j ^ 2) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (-W i j) * (p i + p j) * y i ^ 2 := by
    have hite : ∀ g : ι → ι → ℝ,
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i, g i j) =
          ∑ i : ι, ∑ j : ι, if j = i then (0 : ℝ) else g i j := fun g ↦
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then (0 : ℝ) else g i j)
          (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦
          (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)).symm
    rw [hite fun i j ↦ (-W i j) * (p i + p j) * y j ^ 2]
    rw [hite fun i j ↦ (-W i j) * (p i + p j) * y i ^ 2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, hsymm j i]
      ring
  have hsq : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (-W i j) * (p i + p j) * (y i - y j) ^ 2) =
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (-W i j) * (p i + p j) * y i ^ 2) +
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (-W i j) * (p i + p j) * y j ^ 2) -
          2 * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (-W i j) * (p i + p j) * y i * y j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsq, hswap]
  simp only [dotProduct, mulVec, weightedLogMiddle_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ y i * ((p i * W i j + W j i * p j - if i = j then ∑ x, Wᵀ i x * p x else 0) * y j))
    (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Wᵀ i j * p j) (Finset.mem_univ i)]
  simp only [↓reduceIte, transpose_apply, hsymm _ i, mul_sub, sub_mul,
    Finset.mul_sum, Finset.sum_sub_distrib]
  have hdiag_i : y i * ((p i * W i i + W i i * p i) * y i) -
      y i * ((W i i * p i + ∑ x ∈ Finset.univ.erase i, W x i * p x) * y i) =
      y i ^ 2 * p i * W i i - ∑ j ∈ Finset.univ.erase i, y i ^ 2 * W j i * p j := by
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    have hsum_eq : (∑ x ∈ Finset.univ.erase i, y i * (W x i * p x * y i)) =
        ∑ j ∈ Finset.univ.erase i, y i ^ 2 * W j i * p j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    ring
  rw [hdiag_i]
  simp only [sub_eq_add_neg, add_assoc]
  refine congrArg (y i ^ 2 * p i * W i i + ·) ?_
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp only [hij, ↓reduceIte]
  ring

/-- Positive semidefiniteness of `weightedLogMiddle W p` for any row diagonally dominant M-matrix
`W` (even without symmetry of `W`) at `p ∈ Optimization.positiveOrthant ι`. -/
theorem weightedLogMiddle_posSemidef_of_isMMatrix {W : Matrix ι ι ℝ} (hM : W.IsMMatrix)
    (hdom : W.IsRowDiagDominant) {p : ι → ℝ} (hp : p ∈ Optimization.positiveOrthant ι) :
    (weightedLogMiddle W p).PosSemidef := by
  have hZ : W.IsZMatrix := hM.isZMatrix
  have hWii : ∀ i, 0 ≤ W i i := fun i ↦ by
    simpa [Matrix.principalMinor_singleton] using hM.principalMinor_nonneg {i}
  have hdiag : ∀ i, 0 ≤ RCLike.re (weightedLogMiddle W p i i) := by
    intro i
    simp only [RCLike.re_to_real, weightedLogMiddle_apply, ↓reduceIte, mulVec, dotProduct,
      transpose_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ W j i * p j) (Finset.mem_univ i)]
    have hoff_nonpos : ∑ j ∈ Finset.univ.erase i, W j i * p j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦
        mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hj)) (hp j).le
    have hpi : 0 ≤ p i * W i i := mul_nonneg (hp i).le (hWii i)
    linarith
  have hdomM : (weightedLogMiddle W p).IsRowDiagDominant := by
    intro i
    have hMii : 0 ≤ weightedLogMiddle W p i i := by simpa using hdiag i
    rw [Real.norm_eq_abs, abs_of_nonneg hMii, offDiagRowSum_def]
    have hoff_eq : (∑ j ∈ Finset.univ.erase i, ‖weightedLogMiddle W p i j‖) =
        -(∑ j ∈ Finset.univ.erase i, (p i * W i j + W j i * p j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [weightedLogMiddle_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, sub_zero,
        Real.norm_eq_abs, abs_of_nonpos]
      have h1 : p i * W i j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp i).le (hZ.offDiag_nonpos hij)
      have h2 : W j i * p j ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hij.symm) (hp j).le
      linarith
    rw [hoff_eq]
    simp only [weightedLogMiddle_apply, ↓reduceIte, mulVec, dotProduct, transpose_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ W j i * p j) (Finset.mem_univ i)]
    have hdom_i : ∑ j ∈ Finset.univ.erase i, (-W i j) ≤ W i i := by
      have h1 := hdom i
      rw [Real.norm_eq_abs, abs_of_nonneg (hWii i), offDiagRowSum_def] at h1
      have h2 : (∑ j ∈ Finset.univ.erase i, ‖W i j‖) = ∑ j ∈ Finset.univ.erase i, (-W i j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Real.norm_eq_abs, abs_of_nonpos (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm)]
      linarith
    have hmul : 0 ≤ p i * (W i i - ∑ j ∈ Finset.univ.erase i, (-W i j)) :=
      mul_nonneg (hp i).le (sub_nonneg.mpr hdom_i)
    have hrew : p i * (W i i - ∑ j ∈ Finset.univ.erase i, (-W i j)) =
        p i * W i i + ∑ j ∈ Finset.univ.erase i, p i * W i j := by
      simp [Finset.mul_sum]
    rw [hrew] at hmul
    simp only [Finset.sum_add_distrib, neg_add, sub_eq_add_neg]
    linarith
  exact (weightedLogMiddle_isHermitian W p).posSemidef_of_isRowDiagDominant hdiag hdomM

/-- Positive semidefiniteness of `weightedLogMiddle W p` for symmetric row diagonally dominant
M-matrices via the explicit quadratic-form decomposition
`dotProduct_mulVec_weightedLogMiddle_eq_sum`. -/
theorem weightedLogMiddle_posSemidef {W : Matrix ι ι ℝ} (hW : W.IsSymm) (hM : W.IsMMatrix)
    (hdom : W.IsRowDiagDominant) {p : ι → ℝ} (hp : p ∈ Optimization.positiveOrthant ι) :
    (weightedLogMiddle W p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (weightedLogMiddle_isHermitian W p) fun y ↦ ?_
  rw [star_trivial, dotProduct_mulVec_weightedLogMiddle_eq_sum hW]
  have hZ : W.IsZMatrix := hM.isZMatrix
  have hWii : ∀ i, 0 ≤ W i i := fun i ↦ by
    simpa [Matrix.principalMinor_singleton] using hM.principalMinor_nonneg {i}
  have hsum1 : 0 ≤ ∑ i : ι, y i ^ 2 * p i * (W i i - ∑ j ∈ Finset.univ.erase i, (-W i j)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hdom_i : ∑ j ∈ Finset.univ.erase i, (-W i j) ≤ W i i := by
      have h1 := hdom i
      rw [Real.norm_eq_abs, abs_of_nonneg (hWii i), offDiagRowSum_def] at h1
      have h2 : (∑ j ∈ Finset.univ.erase i, ‖W i j‖) = ∑ j ∈ Finset.univ.erase i, (-W i j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Real.norm_eq_abs, abs_of_nonpos (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm)]
      linarith
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hp i).le) (sub_nonneg.mpr hdom_i)
  have hsum2 : 0 ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      (-W i j) * (p i + p j) * (y i - y j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hw : 0 ≤ -W i j :=
      neg_nonneg.mpr (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm)
    exact mul_nonneg (mul_nonneg hw (add_pos (hp i) (hp j)).le) (sq_nonneg _)
  linarith

/-- Positive semidefiniteness of the Hessian `weightedLogHessian W p` on
`Optimization.positiveOrthant ι` for any row diagonally dominant M-matrix `W`. -/
theorem weightedLogHessian_posSemidef_of_isMMatrix {W : Matrix ι ι ℝ} (hM : W.IsMMatrix)
    (hdom : W.IsRowDiagDominant) {p : ι → ℝ} (hp : p ∈ Optimization.positiveOrthant ι) :
    (weightedLogHessian W p).PosSemidef := by
  rw [weightedLogHessian_eq_diagonal_mul_weightedLogMiddle W hp]
  exact (posSemidef_diagonal_mul_mul_diagonal_iff fun i ↦ inv_pos.mpr (hp i)).mpr
    (weightedLogMiddle_posSemidef_of_isMMatrix hM hdom hp)

/-- Generalization of **Theorem 1** (`arXiv:2501.01854`): `p ↦ pᵀ W log(p)` is convex on
`Optimization.positiveOrthant ι` for every row diagonally dominant M-matrix `W`. -/
theorem convexOn_weightedLog_of_isMMatrix_of_isRowDiagDominant {W : Matrix ι ι ℝ}
    (hM : W.IsMMatrix) (hdom : W.IsRowDiagDominant) :
    ConvexOn ℝ (Optimization.positiveOrthant ι) (weightedLog W) := by
  refine convexOn_of_hessianQuadForm_nonneg (convex_positiveOrthant ι)
    (continuousOn_weightedLog W) (weightedLogHessian W) (fun p _ v ↦ ?_)
    (fun p hp ↦ weightedLogHessian_posSemidef_of_isMMatrix hM hdom hp)
  refine ⟨fun t ↦ ∑ i : ι, ∑ j : ι,
      W i j * (v i * Real.log ((p + t • v) j) + (p + t • v) i * (((p + t • v) j)⁻¹ * v j)),
    fun t ht ↦ hasDerivAt_weightedLog_line W p v ht,
    fun t ht ↦ ?_⟩
  rw [← dotProduct_mulVec_weightedLogHessian_eq]
  exact hasDerivAt_weightedLog_line_deriv W p v ht

/-- **Theorem 1** (`arXiv:2501.01854`, Section 3): if `W` is a symmetric, row diagonally dominant
M-matrix, then `weightedLog W` (`p ↦ pᵀ W log(p)`) is convex on `Optimization.positiveOrthant ι`. -/
theorem convexOn_weightedLog {W : Matrix ι ι ℝ} (_hW : W.IsSymm) (hM : W.IsMMatrix)
    (hdom : W.IsRowDiagDominant) :
    ConvexOn ℝ (Optimization.positiveOrthant ι) (weightedLog W) :=
  convexOn_weightedLog_of_isMMatrix_of_isRowDiagDominant hM hdom

/-- **Theorem 1 (positive-definite statement)** (`arXiv:2501.01854`, line 91): if `W` is a
symmetric, row diagonally dominant, positive definite M-matrix, then `weightedLog W` is convex on
`Optimization.positiveOrthant ι`. -/
theorem convexOn_weightedLog_of_posDef {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (hdom : W.IsRowDiagDominant) (_hpd : W.PosDef) (hM : W.IsMMatrix) :
    ConvexOn ℝ (Optimization.positiveOrthant ι) (weightedLog W) :=
  convexOn_weightedLog hW hM hdom

/-- **Converse necessity for Theorem 1** (`arXiv:2501.01854`, lines 128–146): if `W` is symmetric
and `weightedLogMiddle W p` is positive semidefinite for all `p ∈ Optimization.positiveOrthant ι`,
then `W` must be a Z-matrix and weakly row diagonally dominant (proved by evaluating along
`p_ε = Pi.single i 1 + ε • 1` as `ε → 0+`). -/
theorem isZMatrix_and_isRowDiagDominant_of_weightedLogMiddle_posSemidef {W : Matrix ι ι ℝ}
    (hW : W.IsSymm)
    (hpsd : ∀ p ∈ Optimization.positiveOrthant ι, (weightedLogMiddle W p).PosSemidef) :
    W.IsZMatrix ∧ W.IsRowDiagDominant := by
  have hsymm : ∀ a b : ι, W b a = W a b := fun a b ↦ congr_fun₂ hW a b
  have hlim_nonneg : ∀ (i : ι) (y : ι → ℝ),
      0 ≤ y ⬝ᵥ (weightedLogMiddle W (Pi.single i 1) *ᵥ y) := by
    intro i y
    let f : ℝ → ℝ := fun ε ↦ y ⬝ᵥ (weightedLogMiddle W (Pi.single i 1 + ε • 1) *ᵥ y)
    have hf_aff : f = fun ε : ℝ ↦
        y ⬝ᵥ (weightedLogMiddle W (Pi.single i 1) *ᵥ y) +
          (y ⬝ᵥ (weightedLogMiddle W 1 *ᵥ y)) * ε := by
      ext ε
      simp only [f, dotProduct, mulVec, weightedLogMiddle_apply, Pi.add_apply, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hrc : r = c
      · subst hrc
        simp only [↓reduceIte]
        have hsum_rc :
            (∑ x : ι, W x r * ((Pi.single i (1 : ℝ) : ι → ℝ) x + ε * 1)) =
              (∑ x : ι, W x r * (Pi.single i (1 : ℝ) : ι → ℝ) x) +
                (∑ x : ι, W x r * 1) * ε := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hsum_rc]
        ring
      · simp only [hrc, ↓reduceIte, sub_zero]
        ring
    have hcont : Continuous f := by
      rw [hf_aff]
      exact continuous_const.add (continuous_const.mul continuous_id)
    have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hf0 : f 0 = y ⬝ᵥ (weightedLogMiddle W (Pi.single i 1) *ᵥ y) := by simp [f]
    rw [← hf0]
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpε : Pi.single i (1 : ℝ) + ε • 1 ∈ Optimization.positiveOrthant ι := by
      intro k
      by_cases hki : k = i
      · subst hki; simp; linarith
      · simp [hki, hε]
    simpa [f] using (hpsd _ hpε).dotProduct_mulVec_nonneg y
  have hdiag_eval : ∀ a b : ι,
      (Pi.single b (1 : ℝ)) ⬝ᵥ (weightedLogMiddle W (Pi.single a 1) *ᵥ Pi.single b 1) =
        2 * (Pi.single a (1 : ℝ) : ι → ℝ) b * W b b - W a b := by
    intro a b
    simp only [dotProduct, mulVec, weightedLogMiddle_apply, transpose_apply]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single b]
    · simp only [Pi.single_eq_same, ↓reduceIte, one_mul, mul_one]
      rw [Finset.sum_eq_single a]
      · simp only [Pi.single_eq_same, mul_one, hsymm b a]
        ring
      · intro k _ hka; simp [hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro k _ hkb; simp [hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro k _ hkb; simp [hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hZ : W.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    have hquad := hlim_nonneg i (Pi.single j 1)
    rw [hdiag_eval, Pi.single_eq_of_ne hij.symm] at hquad
    linarith
  refine ⟨hZ, fun i ↦ ?_⟩
  have hWii : 0 ≤ W i i := by
    have hquad := hlim_nonneg i (Pi.single i 1)
    rw [hdiag_eval, Pi.single_eq_same] at hquad
    linarith
  have hrow : 0 ≤ W i i + ∑ j ∈ Finset.univ.erase i, W i j := by
    let oneVec : ι → ℝ := fun _ ↦ 1
    let ei : ι → ℝ := Pi.single i 1
    have hquad := hlim_nonneg i oneVec
    have heval : oneVec ⬝ᵥ (weightedLogMiddle W ei *ᵥ oneVec) =
        W i i + ∑ j ∈ Finset.univ.erase i, W i j := by
      simp only [oneVec, dotProduct, mulVec, weightedLogMiddle_apply, one_mul, mul_one,
        transpose_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : (∑ r : ι, ∑ c : ι, ei r * W r c) =
          W i i + ∑ j ∈ Finset.univ.erase i, W i j := by
        rw [Finset.sum_eq_single i]
        · dsimp only [ei]
          rw [Pi.single_eq_same, ← Finset.mul_sum, one_mul,
            ← Finset.add_sum_erase Finset.univ (fun j ↦ W i j) (Finset.mem_univ i)]
        · intro r _ hri
          dsimp only [ei]
          rw [Pi.single_eq_of_ne hri, ← Finset.mul_sum, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hs2 : (∑ r : ι, ∑ c : ι, W c r * ei c) =
          W i i + ∑ j ∈ Finset.univ.erase i, W i j := by
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single i]
        · dsimp only [ei]
          rw [Pi.single_eq_same, ← Finset.sum_mul, mul_one,
            ← Finset.add_sum_erase Finset.univ (fun j ↦ W i j) (Finset.mem_univ i)]
        · intro c _ hci
          dsimp only [ei]
          rw [Pi.single_eq_of_ne hci, ← Finset.sum_mul, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hs3 : (∑ r : ι, ∑ c : ι, if r = c then ∑ k : ι, W k r * ei k else 0) =
          W i i + ∑ j ∈ Finset.univ.erase i, W i j := by
        have hinner : ∀ r : ι,
            (∑ c : ι, if r = c then ∑ k : ι, W k r * ei k else 0) = W i r := by
          intro r
          rw [Finset.sum_eq_single r]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single i]
            · dsimp only [ei]
              rw [Pi.single_eq_same, mul_one]
            · intro k _ hki
              dsimp only [ei]
              rw [Pi.single_eq_of_ne hki, mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro c _ hcr
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hcr.symm
          · intro hr; exact absurd (Finset.mem_univ r) hr
        simp_rw [hinner]
        exact (Finset.add_sum_erase Finset.univ (fun j ↦ W i j) (Finset.mem_univ i)).symm
      rw [sub_eq_add_neg] at *
      linarith
    rw [heval] at hquad
    exact hquad
  rw [Real.norm_eq_abs, abs_of_nonneg hWii, offDiagRowSum_def]
  have hoff : (∑ j ∈ Finset.univ.erase i, ‖W i j‖) = -(∑ j ∈ Finset.univ.erase i, W i j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Real.norm_eq_abs, abs_of_nonpos (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm)]
  linarith

/-- **Non-symmetric `Fin 2` witness**: `W = ![![1, -0.9], ![-1.9, 2]]` is not symmetric, is a
row diagonally dominant nonsingular M-matrix with `(W + Wᵀ).PosDef`, and `weightedLog W` is still
convex on `Optimization.positiveOrthant (Fin 2)` because `weightedLogMiddle W p` uses `Wᵀ`. -/
theorem convexOn_weightedLog_nonsymm_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(9 / 10)], ![-(19 / 10), 2]]
    ¬ W.IsSymm ∧ W.IsNonsingularMMatrix ∧ W.IsRowDiagDominant ∧ (W + Wᵀ).PosDef ∧
      ConvexOn ℝ (Optimization.positiveOrthant (Fin 2)) (weightedLog W) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(9 / 10)], ![-(19 / 10), 2]]
  have hnotSymm : ¬ W.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    norm_num [W] at h01
  have hZ : W.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [W]
  have hdom : W.IsRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [W, offDiagRowSum_def, Fin.sum_univ_two] <;> norm_num
  have hP : W.IsPMatrix := by
    rw [isPMatrix_iff]
    intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu
      rw [principalMinor_univ, det_fin_two]
      norm_num [W]
    · have hlt : s.card < 2 :=
        Nat.lt_of_lt_of_eq (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hsu))
          (Finset.card_fin 2)
      have hpos : 0 < s.card := Finset.card_pos.mpr hs
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
      fin_cases a <;> simp [principalMinor_singleton, W]
  have hns : W.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩
  have hsymm_sum : (W + Wᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply]
    ring
  have hpd_sum : (W + Wᵀ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm_sum fun x hx ↦ ?_
    rw [star_trivial]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.add_apply, transpose_apply, W,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
    rcases hx_ne with h0 | h1
    · nlinarith [sq_nonneg (x 0 - (7 / 5 : ℝ) * x 1), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (x 0 - (7 / 5 : ℝ) * x 1), sq_pos_of_ne_zero h1]
  exact ⟨hnotSymm, hns, hdom, hpd_sum,
    convexOn_weightedLog_of_isMMatrix_of_isRowDiagDominant hns.isMMatrix hdom⟩

/-- **Sharpness counterexample without the M-matrix condition**: `W = ![![2, 1], ![1, 2]]` is
symmetric, strictly row diagonally dominant, and positive definite, yet not an M-matrix, and
`weightedLog W` fails to be convex on `Optimization.positiveOrthant (Fin 2)`. -/
theorem not_convexOn_weightedLog_nonMMatrix_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    W.IsSymm ∧ W.IsStrictlyRowDiagDominant ∧ W.PosDef ∧ ¬ W.IsMMatrix ∧
      ¬ ConvexOn ℝ (Optimization.positiveOrthant (Fin 2)) (weightedLog W) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hsymm : W.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsdom : W.IsStrictlyRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [W, offDiagRowSum_def, Fin.sum_univ_two]
  have hpd : W.PosDef :=
    (show W.IsHermitian from hsymm).posDef_of_isStrictlyRowDiagDominant
      (fun i ↦ by fin_cases i <;> simp [W]) hsdom
  have hnotM : ¬ W.IsMMatrix := fun hM ↦ by
    have h01 := hM.isZMatrix.offDiag_nonpos (show (0 : Fin 2) ≠ 1 by decide)
    norm_num [W] at h01
  have hnotConv : ¬ ConvexOn ℝ (Optimization.positiveOrthant (Fin 2)) (weightedLog W) := by
    have hopen : IsOpen (Optimization.positiveOrthant (Fin 2)) := by
      have heq : Optimization.positiveOrthant (Fin 2) =
          Set.pi Set.univ fun _ : Fin 2 ↦ Ioi (0 : ℝ) := by
        ext x; simp [Optimization.positiveOrthant_def]
      rw [heq]
      exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
    let p : Fin 2 → ℝ := ![1, 10]
    let v : Fin 2 → ℝ := ![1, 0]
    have hp : p ∈ Optimization.positiveOrthant (Fin 2) := fun i ↦ by
      fin_cases i <;> norm_num [p]
    have hline_open : IsOpen {t : ℝ | p + t • v ∈ Optimization.positiveOrthant (Fin 2)} :=
      hopen.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have h0_mem : (0 : ℝ) ∈ {t : ℝ | p + t • v ∈ Optimization.positiveOrthant (Fin 2)} := by
      simpa using hp
    let g' : ℝ → ℝ := fun t ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      W i j * (v i * Real.log ((p + t • v) j) + (p + t • v) i * (((p + t • v) j)⁻¹ * v j))
    have hg'_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s ↦ weightedLog W (p + s • v)) (g' t) t := by
      filter_upwards [hline_open.mem_nhds h0_mem] with t ht
      exact hasDerivAt_weightedLog_line W p v ht
    have hg'' : HasDerivAt g' (v ⬝ᵥ (weightedLogHessian W p *ᵥ v)) 0 := by
      have hp0 : p + (0 : ℝ) • v ∈ Optimization.positiveOrthant (Fin 2) := by simpa using hp
      have h0 := hasDerivAt_weightedLog_line_deriv W p v hp0
      rw [dotProduct_mulVec_weightedLogHessian_eq] at h0
      simpa [g'] using h0
    have hneg : v ⬝ᵥ (weightedLogHessian W p *ᵥ v) < 0 := by
      simp only [dotProduct, mulVec, weightedLogHessian_apply, Fin.sum_univ_two, W, p, v,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        transpose_apply]
      norm_num
    exact not_convexOn_of_hessianQuadForm_neg hopen (weightedLogHessian W) hp v hg'_nhds hg'' hneg
  exact ⟨hsymm, hsdom, hpd, hnotM, hnotConv⟩

end TheoremOne

/-! ### 4. Corollary 2 (`convexOn_weightedArgLog`) -/

section CorollaryTwo

variable {ι : Type*} [Fintype ι]

/-- The dual entropy-like function `p ↦ pᵀ log(W p) = ∑ i, p i * Real.log ((W *ᵥ p) i)`
considered in Corollary 2 of `arXiv:2501.01854`. -/
noncomputable def weightedArgLog (W : Matrix ι ι ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log ((W *ᵥ p) i)

/-- Definitional expansion of `weightedArgLog`. -/
theorem weightedArgLog_def (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedArgLog W p = ∑ i : ι, p i * Real.log ((W *ᵥ p) i) := rfl

/-- Evaluation lemma for `weightedArgLog`. -/
@[simp, grind =]
theorem weightedArgLog_apply (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedArgLog W p = ∑ i : ι, p i * Real.log ((W *ᵥ p) i) := rfl

/-- Matrix-vector form `weightedArgLog W p = p ⬝ᵥ Optimization.coordLog (W *ᵥ p)`. -/
theorem weightedArgLog_eq_dotProduct_coordLog_mulVec (W : Matrix ι ι ℝ) (p : ι → ℝ) :
    weightedArgLog W p = p ⬝ᵥ Optimization.coordLog (W *ᵥ p) := rfl

/-- Specialization `weightedArgLog 1 p = ∑ i, p i * Real.log (p i)` to negative Shannon entropy. -/
theorem weightedArgLog_one [DecidableEq ι] (p : ι → ℝ) :
    weightedArgLog (1 : Matrix ι ι ℝ) p = ∑ i : ι, p i * Real.log (p i) := by
  simp [one_mulVec]

/-- For a nonsingular M-matrix `A`, `W := A⁻¹` is entrywise nonnegative and maps
`Optimization.positiveOrthant ι` into itself. -/
theorem inv_mapsTo_positiveOrthant_of_isNonsingularMMatrix [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) :
    A⁻¹.IsEntrywiseNonneg ∧
      MapsTo (fun p ↦ A⁻¹ *ᵥ p)
        (Optimization.positiveOrthant ι) (Optimization.positiveOrthant ι) := by
  refine ⟨hA.inv_isEntrywiseNonneg, fun p hp i ↦ ?_⟩
  have h1_pos : 0 < (A⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) i := hA.inv_mulVec_one_pos i
  simp only [mulVec, dotProduct, mul_one] at h1_pos ⊢
  have hex : ∃ j₀ : ι, 0 < A⁻¹ i j₀ := by
    by_contra hno
    push Not at hno
    exact h1_pos.not_ge (Finset.sum_nonpos fun j _ ↦ hno j)
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hA.inv_isEntrywiseNonneg i j) (hp j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hp j₀)⟩

/-- Change-of-variables identity `weightedArgLog A⁻¹ p = weightedLog A (A⁻¹ *ᵥ p)` for a
symmetric nonsingular M-matrix `A`. -/
theorem weightedArgLog_inv_eq_weightedLog [DecidableEq ι] {A : Matrix ι ι ℝ} (hA_symm : A.IsSymm)
    (hA : A.IsNonsingularMMatrix) (p : ι → ℝ) :
    weightedArgLog A⁻¹ p = weightedLog A (A⁻¹ *ᵥ p) := by
  have hmul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hAq : A *ᵥ (A⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, hmul, one_mulVec]
  rw [weightedArgLog_def, weightedLog_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrow : (∑ i : ι, A i j * (A⁻¹ *ᵥ p) i) = p j := by
    have hsymm_j : (∑ i : ι, A i j * (A⁻¹ *ᵥ p) i) = (A *ᵥ (A⁻¹ *ᵥ p)) j := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have hij : A i j = A j i := hA_symm.apply j i
        rw [hij]
    rw [hsymm_j, hAq]
  rw [← hrow, Finset.sum_mul]

/-- **Corollary 2** (`arXiv:2501.01854`, Section 3): if `A` is a symmetric, row diagonally
dominant nonsingular M-matrix and `W := A⁻¹`, then `weightedArgLog W` (`p ↦ pᵀ log(W p)`) is
convex on `Optimization.positiveOrthant ι`. -/
theorem convexOn_weightedArgLog [DecidableEq ι] {A : Matrix ι ι ℝ} (hA_symm : A.IsSymm)
    (hA : A.IsNonsingularMMatrix) (hA_dom : A.IsRowDiagDominant) :
    ConvexOn ℝ (Optimization.positiveOrthant ι) (weightedArgLog A⁻¹) := by
  have hmap := (inv_mapsTo_positiveOrthant_of_isNonsingularMMatrix hA).2
  have hconvA : ConvexOn ℝ (Optimization.positiveOrthant ι) (weightedLog A) :=
    convexOn_weightedLog hA_symm hA.isMMatrix hA_dom
  have hcomp : ConvexOn ℝ (Optimization.positiveOrthant ι) (fun p ↦ weightedLog A (A⁻¹ *ᵥ p)) :=
    convexOn_comp_mulVec_of_mapsTo (convex_positiveOrthant ι) hmap hconvA
  refine ⟨hcomp.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [weightedArgLog_inv_eq_weightedLog hA_symm hA x,
    weightedArgLog_inv_eq_weightedLog hA_symm hA y,
    weightedArgLog_inv_eq_weightedLog hA_symm hA (a • x + b • y)]
  exact hcomp.2 hx hy ha hb hab

/-- **Corollary 2 (positive-definite statement)** (`arXiv:2501.01854`, line 148): if `A` is a
symmetric, row diagonally dominant, positive definite M-matrix and `W := A⁻¹`, then
`weightedArgLog W` is convex on `Optimization.positiveOrthant ι`. -/
theorem convexOn_weightedArgLog_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ} (hA_symm : A.IsSymm)
    (hA_M : A.IsMMatrix) (hA_dom : A.IsRowDiagDominant) (hA_pd : A.PosDef) :
    ConvexOn ℝ (Optimization.positiveOrthant ι) (weightedArgLog A⁻¹) := by
  have hP : A.IsPMatrix := by
    rw [isPMatrix_iff]
    intro s _
    rw [principalMinor_def]
    exact (hA_pd.submatrix
      (Subtype.val_injective : Function.Injective (Subtype.val : s → ι))).det_pos
  have hns : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hA_M.isZMatrix, hP⟩
  exact convexOn_weightedArgLog hA_symm hns hA_dom

end CorollaryTwo

end Papers.arxiv_2501_01854
