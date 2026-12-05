module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wan, Robert Rosenbaum,
   "High-dimensional dynamics in low-dimensional networks", arXiv:2504.13727,
   https://arxiv.org/abs/2504.13727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2504_13727.LinearDynamics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Concrete Network Examples and Structural Applications (`arXiv:2504.13727`)

Formalization of Sections 3.4 and 4 of Yue Wan and Robert Rosenbaum, *"High-dimensional
dynamics in low-dimensional networks"* (`arXiv:2504.13727`):
1. Nonlinear `tanh` recurrent network (`Eq. EdzdtNonLin`, L642–644).
2. Rank-2 alignment family and non-normality vs. EP (`Fig. 3`, L647–706).
3. Biased weights, `n`-population modular networks, and Dale's Law (`Sec. 4`, L739–790).

(Sections 5–6 — periodic spatial circulant networks and the epidemiological SIS quenched
mean-field ODE — live in `Papers/arxiv_2504_13727/SpatialAndSIS.lean`.)

## Main declarations

* `tanhVector`, `tanhField`, `tanhField_zero`,
  `hasFDerivAt_mulVec_tanhVector_zero`, `hasFDerivAt_tanhField_zero`.
* `fin2Matrix`, `fin2Cols`, `rankTwoMatrix`, `rankTwoU`,
  `rankTwo_symmetricNormal`, `rankTwo_rotatedNormal_comm_iff`,
  `rankTwo_rotatedNormal_distinct`, `rankTwo_rotatedNormal_pi_half`,
  `rankTwo_nonNormalEP`, `rankTwo_nonEP_case1`, `rankTwo_nonEP_case2`,
  `rankTwo_partialOverlap_literal_not_isOrthonormalCols`,
  `rankTwo_partialOverlap_repaired`.
* `biasedMeanMatrix`, `isEP_biasedMeanMatrix`, `rank_biasedMeanMatrix`,
  `singularValues_zero_biasedMeanMatrix`, `popIndicator`, `popSize`,
  `popBasisMatrix`, `popScaleDiag`, `modularMeanMatrix`,
  `modularMeanMatrix_eq_mul`, `rank_modularMeanMatrix`,
  `isEP_modularMeanMatrix_iff`, `range_modularMeanMatrix_eq_span_iff`,
  `modularMeanMatrix_isEP_of_isUnit`, `exists_not_isEP_modularMeanMatrix`,
  `IsDalesLaw`, `daleExcitatoryPart`, `daleInhibitoryPart`,
  `exists_stable_dale_not_isEP_modularMeanMatrix`, `daleBalance_steadyState_dotProduct`.

## Source correspondence

* Section 3.4 (L642–706): `tanhVector`, `tanhField`, `rankTwoMatrix` and cases.
* Section 4 (L739–790): `biasedMeanMatrix`, `modularMeanMatrix`, `IsDalesLaw`.

## Formalization Notes

* **Section 3.4, L699–704 (partial-overlap matrix `V`)**: Compiled text writes
  `V = √(1 - c) [-u₁, v_perp] + √c [-u₁, -u₂]`, whose first column has squared norm
  `1 + 2 √(c (1 - c)) > 1` (`rankTwo_partialOverlap_literal_not_isOrthonormalCols`).
  Keeping `-u₁` gives orthonormal `V = [-u₁, √(1 - c) v_perp - √c u₂]` with `P = diag(-1, -√c)`
  and singular values `1, √c` (`rankTwo_partialOverlap_repaired`).
* **Section 4, L764–767 (modular network EP claim)**: Claiming `col(U) = col(V) = span{1ₐ}`
  and `W₀.IsEP` tacitly assumes `IsUnit M`. Exact criteria are
  `W₀.IsEP ↔ (D * M * D).IsEP` (`isEP_modularMeanMatrix_iff`) and
  `(range W₀ = span{1ₐ} ∧ range W₀ᵀ = span{1ₐ}) ↔ IsUnit M`
  (`range_modularMeanMatrix_eq_span_iff`), with Hurwitz-stable Dale-compliant non-EP
  witnesses `exists_not_isEP_modularMeanMatrix` and
  `exists_stable_dale_not_isEP_modularMeanMatrix`.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2504_13727

/-! ### 1. Nonlinear `tanh` Recurrent Network (`Eq. EdzdtNonLin`, L642–644) -/

section TanhNetwork

/-- Entrywise hyperbolic tangent activation on `Fin N → ℝ`. -/
noncomputable def tanhVector {N : ℕ} (z : Fin N → ℝ) : Fin N → ℝ := fun i ↦ Real.tanh (z i)
/-- Definitional expansion of `tanhVector`. -/
theorem tanhVector_def {N : ℕ} (z : Fin N → ℝ) : tanhVector z = fun i ↦ Real.tanh (z i) := rfl
/-- Coordinatewise evaluation of `tanhVector`. -/
@[simp, grind =] theorem tanhVector_apply {N : ℕ} (z : Fin N → ℝ) (i : Fin N) :
    tanhVector z i = Real.tanh (z i) := rfl
/-- `tanhVector` vanishes at `0`. -/
@[simp, grind =] theorem tanhVector_zero {N : ℕ} : tanhVector (0 : Fin N → ℝ) = 0 := by
  ext i; simp [Real.tanh_zero]

/-- Vector field `-z + W *ᵥ tanhVector z + x` of the nonlinear `tanh` recurrent network. -/
noncomputable def tanhField {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (z x : Fin N → ℝ) :
    Fin N → ℝ := -z + W *ᵥ tanhVector z + x
/-- Definitional expansion of `tanhField`. -/
theorem tanhField_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (z x : Fin N → ℝ) :
    tanhField W z x = -z + W *ᵥ tanhVector z + x := rfl
/-- Coordinatewise evaluation of `tanhField`. -/
@[simp, grind =] theorem tanhField_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (z x : Fin N → ℝ) (i : Fin N) : tanhField W z x i = -z i + (W *ᵥ tanhVector z) i + x i := rfl
/-- The origin `z = 0` is an equilibrium of `tanhField W` under zero input `x = 0`. -/
@[simp, grind =] theorem tanhField_zero {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    tanhField W 0 0 = 0 := by ext i; simp

/-- Fréchet derivative of `tanhVector` at `0` is the identity map. -/
theorem hasFDerivAt_tanhVector_zero {N : ℕ} :
    HasFDerivAt (tanhVector (N := N)) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) 0 := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have h0 : HasDerivAt Real.tanh 1 0 := by simpa [Real.cosh_zero] using Real.hasDerivAt_tanh 0
  have h1 : HasFDerivAt Real.tanh (ContinuousLinearMap.id ℝ ℝ) 0 := by
    convert h0.hasFDerivAt using 1
    ext1; simp
  have hpi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt (x := 0)
  simpa [tanhVector_def, Function.comp_def] using h1.comp (0 : Fin N → ℝ) hpi

/-- Fréchet derivative of `z ↦ W *ᵥ tanhVector z` at `0` is `W.mulVecLin`. -/
theorem hasFDerivAt_mulVec_tanhVector_zero {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    HasFDerivAt (fun z ↦ W *ᵥ tanhVector z) (LinearMap.toContinuousLinearMap W.mulVecLin) 0 := by
  simpa [Function.comp_def, ContinuousLinearMap.comp_id] using
    (LinearMap.toContinuousLinearMap W.mulVecLin).hasFDerivAt.comp (0 : Fin N → ℝ)
      (hasFDerivAt_tanhVector_zero (N := N))

/-- Fréchet derivative of `z ↦ tanhField W z 0` at `0` is `(W - 1).mulVecLin`. -/
theorem hasFDerivAt_tanhField_zero {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    HasFDerivAt (fun z ↦ tanhField W z 0)
      (LinearMap.toContinuousLinearMap (W - 1).mulVecLin) 0 := by
  have hclm : -(ContinuousLinearMap.id ℝ (Fin N → ℝ)) +
      LinearMap.toContinuousLinearMap W.mulVecLin =
      LinearMap.toContinuousLinearMap (W - 1).mulVecLin := by
    ext v i; simp [sub_eq_add_neg, add_comm]
  have hsub := ((hasFDerivAt_id (𝕜 := ℝ) (0 : Fin N → ℝ)).neg.add
    (hasFDerivAt_mulVec_tanhVector_zero W)).add_const (0 : Fin N → ℝ)
  have hfn : (fun z : Fin N → ℝ ↦ tanhField W z 0) =
      (-id + fun z ↦ W *ᵥ tanhVector z) + fun _ ↦ (0 : Fin N → ℝ) := rfl
  rw [hfn, ← hclm]
  exact hsub

/-- Fréchet derivative of `x ↦ tanhField W z x` at `x₀` is the identity map. -/
theorem hasFDerivAt_tanhField_input {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (z x₀ : Fin N → ℝ) :
    HasFDerivAt (fun x ↦ tanhField W z x) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) x₀ := by
  simpa [tanhField_def] using
    (hasFDerivAt_const (𝕜 := ℝ) (-z + W *ᵥ tanhVector z) x₀).add (hasFDerivAt_id (𝕜 := ℝ) x₀)

end TanhNetwork

/-! ### 2. Rank-2 Alignment Family and Non-Normality vs. EP (`L647–706`) -/

section RankTwoHelpers

/-- Explicit `2 × 2` real matrix constructed from its four entries via `Matrix.of`. -/
def fin2Matrix (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
/-- Definitional expansion of `fin2Matrix`. -/
theorem fin2Matrix_def (a b c d : ℝ) : fin2Matrix a b c d =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := rfl
/-- Entrywise evaluation of `fin2Matrix`. -/
@[simp, grind =] theorem fin2Matrix_apply (a b c d : ℝ) (i j : Fin 2) : fin2Matrix a b c d i j =
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := rfl

/-- Construct an `N × 2` real matrix from two column vectors `v₀` and `v₁`. -/
def fin2Cols {N : ℕ} (v₀ v₁ : Fin N → ℝ) : Matrix (Fin N) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then v₀ i else v₁ i
/-- Definitional expansion of `fin2Cols`. -/
theorem fin2Cols_def {N : ℕ} (v₀ v₁ : Fin N → ℝ) :
    fin2Cols v₀ v₁ = Matrix.of fun i j ↦ if j = 0 then v₀ i else v₁ i := rfl
/-- Entrywise evaluation of `fin2Cols`. -/
@[simp, grind =] theorem fin2Cols_apply {N : ℕ} (v₀ v₁ : Fin N → ℝ) (i : Fin N) (j : Fin 2) :
    fin2Cols v₀ v₁ i j = if j = 0 then v₀ i else v₁ i := rfl

/-- Column-orthonormality of `fin2Cols v₀ v₁` in terms of dot products. -/
theorem fin2Cols_isOrthonormalCols_iff {N : ℕ} (v₀ v₁ : Fin N → ℝ) :
    (fin2Cols v₀ v₁).IsOrthonormalCols ↔ v₀ ⬝ᵥ v₀ = 1 ∧ v₀ ⬝ᵥ v₁ = 0 ∧ v₁ ⬝ᵥ v₁ = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Matrix.isOrthonormalCols_iff]; constructor
  · intro h; refine ⟨?_, ?_, ?_⟩
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, h10] using
        congrFun (congrFun h 0) 0
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, h10] using
        congrFun (congrFun h 0) 1
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, h10] using
        congrFun (congrFun h 1) 1
  · rintro ⟨h00, h01, h11⟩; dsimp only [dotProduct] at h00 h01 h11
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, h10, h00, h01, h11, mul_comm]

/-- Gram matrix `(fin2Cols v₀ v₁)ᵀ * fin2Cols u₀ u₁` expressed via `fin2Matrix`. -/
theorem fin2Cols_transpose_mul {N : ℕ} (v₀ v₁ u₀ u₁ : Fin N → ℝ) :
    (fin2Cols v₀ v₁)ᵀ * fin2Cols u₀ u₁ =
      fin2Matrix (v₀ ⬝ᵥ u₀) (v₀ ⬝ᵥ u₁) (v₁ ⬝ᵥ u₀) (v₁ ⬝ᵥ u₁) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, h10]

/-- Rank-2 low-rank connectivity matrix `U * diagonal (σ₁, σ₂) * Vᵀ`. -/
def rankTwoMatrix {N : ℕ} (U V : Matrix (Fin N) (Fin 2) ℝ) (σ₁ σ₂ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  U * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁ else σ₂) * Vᵀ
/-- Definitional expansion of `rankTwoMatrix`. -/
theorem rankTwoMatrix_def {N : ℕ} (U V : Matrix (Fin N) (Fin 2) ℝ) (σ₁ σ₂ : ℝ) :
    rankTwoMatrix U V σ₁ σ₂ =
      U * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁ else σ₂) * Vᵀ := rfl
/-- Entrywise evaluation of `rankTwoMatrix`. -/
@[simp, grind =] theorem rankTwoMatrix_apply {N : ℕ} (U V : Matrix (Fin N) (Fin 2) ℝ)
    (σ₁ σ₂ : ℝ) (i j : Fin N) :
    rankTwoMatrix U V σ₁ σ₂ i j = U i 0 * σ₁ * V j 0 + U i 1 * σ₂ * V j 1 := by
  rw [rankTwoMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp [Matrix.mul_diagonal, Matrix.transpose_apply]
/-- Transposing `rankTwoMatrix U V σ₁ σ₂` swaps `U` and `V`. -/
@[simp] theorem transpose_rankTwoMatrix {N : ℕ} (U V : Matrix (Fin N) (Fin 2) ℝ) (σ₁ σ₂ : ℝ) :
    (rankTwoMatrix U V σ₁ σ₂)ᵀ = rankTwoMatrix V U σ₁ σ₂ := by
  rw [rankTwoMatrix_def, rankTwoMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
/-- Action of `rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols v₁ v₂) σ₁ σ₂` on a vector `x`. -/
theorem rankTwoMatrix_fin2Cols_mulVec {N : ℕ} (u₁ u₂ v₁ v₂ : Fin N → ℝ) (σ₁ σ₂ : ℝ)
    (x : Fin N → ℝ) :
    rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols v₁ v₂) σ₁ σ₂ *ᵥ x =
      (σ₁ * (v₁ ⬝ᵥ x)) • u₁ + (σ₂ * (v₂ ⬝ᵥ x)) • u₂ := by
  ext i; have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.mulVec, dotProduct, rankTwoMatrix_apply, fin2Cols_apply, h10, ite_true,
    ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [add_mul]; rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    (rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring)

/-- The first two columns of a `3`-column orthonormal basis `B : Matrix (Fin N) (Fin 3) ℝ`. -/
def rankTwoU {N : ℕ} (B : Matrix (Fin N) (Fin 3) ℝ) : Matrix (Fin N) (Fin 2) ℝ :=
  fin2Cols (fun i ↦ B i 0) (fun i ↦ B i 1)
/-- Definitional expansion of `rankTwoU`. -/
theorem rankTwoU_def {N : ℕ} (B : Matrix (Fin N) (Fin 3) ℝ) :
    rankTwoU B = fin2Cols (fun i ↦ B i 0) (fun i ↦ B i 1) := rfl
/-- Entrywise evaluation of `rankTwoU`. -/
@[simp, grind =] theorem rankTwoU_apply {N : ℕ} (B : Matrix (Fin N) (Fin 3) ℝ)
    (i : Fin N) (j : Fin 2) : rankTwoU B i j = if j = 0 then B i 0 else B i 1 := rfl

private lemma dotCols3 {N : ℕ} {B : Matrix (Fin N) (Fin 3) ℝ} (hB : B.IsOrthonormalCols)
    (a b : Fin 3) : (fun i ↦ B i a) ⬝ᵥ (fun i ↦ B i b) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using
    congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hB) a) b

private lemma dotCols2 {N : ℕ} {U : Matrix (Fin N) (Fin 2) ℝ} (hU : U.IsOrthonormalCols)
    (a b : Fin 2) : (fun i ↦ U i a) ⬝ᵥ (fun i ↦ U i b) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using
    congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU) a) b

/-- `rankTwoU B` inherits orthonormal columns from `B : Matrix (Fin N) (Fin 3) ℝ`. -/
theorem rankTwoU_isOrthonormalCols {N : ℕ} {B : Matrix (Fin N) (Fin 3) ℝ}
    (hB : B.IsOrthonormalCols) : (rankTwoU B).IsOrthonormalCols :=
  (fin2Cols_isOrthonormalCols_iff _ _).mpr ⟨by simpa using dotCols3 hB 0 0,
    by simpa using dotCols3 hB 0 1, by simpa using dotCols3 hB 1 1⟩

private lemma rankTwoMatrix_mul_transpose {N : ℕ} {U V : Matrix (Fin N) (Fin 2) ℝ}
    {σ₁ σ₂ : ℝ} (hV : V.IsOrthonormalCols) :
    rankTwoMatrix U V σ₁ σ₂ * (rankTwoMatrix U V σ₁ σ₂)ᵀ =
      U * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁ ^ 2 else σ₂ ^ 2) * Uᵀ := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁ else σ₂)
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  rw [transpose_rankTwoMatrix, rankTwoMatrix_def, rankTwoMatrix_def]
  calc U * D * Vᵀ * (V * D * Uᵀ) = U * D * (Vᵀ * V) * D * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᵀ := by rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by
      dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]
      congr 3; ext k; fin_cases k <;> simp [sq]

private lemma rankTwoMatrix_transpose_mul {N : ℕ} {U V : Matrix (Fin N) (Fin 2) ℝ}
    {σ₁ σ₂ : ℝ} (hU : U.IsOrthonormalCols) :
    (rankTwoMatrix U V σ₁ σ₂)ᵀ * rankTwoMatrix U V σ₁ σ₂ =
      V * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁ ^ 2 else σ₂ ^ 2) * Vᵀ := by
  simpa only [transpose_rankTwoMatrix, Matrix.transpose_transpose] using
    rankTwoMatrix_mul_transpose (U := V) (V := U) (σ₁ := σ₁) (σ₂ := σ₂) hU

private lemma range_rankTwoMatrix_eq_range {N : ℕ} {U V : Matrix (Fin N) (Fin 2) ℝ}
    {σ₁ σ₂ : ℝ} (hV : V.IsOrthonormalCols) (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) :
    LinearMap.range (rankTwoMatrix U V σ₁ σ₂).mulVecLin = LinearMap.range U.mulVecLin := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁ else σ₂)
  let Dinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁⁻¹ else σ₂⁻¹)
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b; fin_cases a <;> fin_cases b <;> simp [hσ₁, hσ₂]
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; rw [Matrix.mulVecLin_apply, rankTwoMatrix_def]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; exact ⟨D *ᵥ Vᵀ *ᵥ x, rfl⟩
  · rintro _ ⟨y, rfl⟩; refine ⟨(V * Dinv) *ᵥ y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, rankTwoMatrix_def, Matrix.mulVec_mulVec]
    have hmul : U * D * Vᵀ * (V * Dinv) = U := by
      calc U * D * Vᵀ * (V * Dinv) = U * (D * ((Vᵀ * V) * Dinv)) := by simp only [Matrix.mul_assoc]
        _ = U := by rw [hVtV, Matrix.one_mul, hDDinv, Matrix.mul_one]
    rw [hmul]

private lemma isEP_rankTwoMatrix_iff_range {N : ℕ} {U V : Matrix (Fin N) (Fin 2) ℝ}
    {σ₁ σ₂ : ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) :
    (rankTwoMatrix U V σ₁ σ₂).IsEP ↔ LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin := by
  rw [Matrix.isEP_iff_range_eq_range_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_rankTwoMatrix, range_rankTwoMatrix_eq_range hV hσ₁ hσ₂,
    range_rankTwoMatrix_eq_range hU hσ₁ hσ₂]

private lemma not_isEP_of_col1_not_ortho_vPerp {N : ℕ} {B : Matrix (Fin N) (Fin 3) ℝ}
    (hB : B.IsOrthonormalCols) {v₁ v₂ : Fin N → ℝ} {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hV : (fin2Cols v₁ v₂).IsOrthonormalCols)
    (hv2 : (fun i ↦ B i 2) ⬝ᵥ v₂ ≠ 0) :
    ¬ (rankTwoMatrix (rankTwoU B) (fin2Cols v₁ v₂) σ₁ σ₂).IsEP := by
  let u₁ : Fin N → ℝ := fun i ↦ B i 0; let u₂ : Fin N → ℝ := fun i ↦ B i 1
  let vPerp : Fin N → ℝ := fun i ↦ B i 2
  rw [isEP_rankTwoMatrix_iff_range (rankTwoU_isOrthonormalCols hB) hV hσ₁.ne' hσ₂.ne']
  intro hrange
  have hvmem : v₂ ∈ LinearMap.range (rankTwoU B).mulVecLin := by
    rw [hrange]; refine ⟨Pi.single 1 1, ?_⟩
    ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases hvmem with ⟨y, hy⟩
  have hdot : vPerp ⬝ᵥ (rankTwoU B *ᵥ y) = vPerp ⬝ᵥ v₂ := congrArg (vPerp ⬝ᵥ ·) hy
  have hlhs : vPerp ⬝ᵥ (rankTwoU B *ᵥ y) = 0 := by
    have hmul : rankTwoU B *ᵥ y = y 0 • u₁ + y 1 • u₂ := by
      ext i; simp [u₁, u₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hmul, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_comm vPerp u₁, dotProduct_comm vPerp u₂]
    have h02 : u₁ ⬝ᵥ vPerp = 0 := dotCols3 hB 0 2
    have h12 : u₂ ⬝ᵥ vPerp = 0 := dotCols3 hB 1 2
    rw [h02, h12]; simp
  exact hv2 (by simpa [vPerp] using hdot.symm.trans hlhs)

private lemma singularValues_fin2_of_factor {P U₂ V₂ : Matrix (Fin 2) (Fin 2) ℝ}
    {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₀)
    (hU₂ : U₂.IsOrthonormalCols) (hV₂ : V₂.IsOrthonormalCols)
    (hP : P = U₂ * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then s₀ else s₁) * V₂ᵀ) :
    (toEuclideanLin P).singularValues 0 = s₀ ∧ (toEuclideanLin P).singularValues 1 = s₁ := by
  let s : Fin 2 → ℝ := fun k ↦ if k = 0 then s₀ else s₁
  let D : CompactSVD 2 2 (min 2 2) := ⟨U₂, s, V₂⟩
  have hanti : Antitone s := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [s]
  have hPeval : P = D.eval := by
    rw [hP, CompactSVD.eval_def]
    rfl
  have hD : D.IsOrderedThinSVD P := ⟨⟨hU₂, hV₂, fun k ↦ by
    fin_cases k <;> simp [D, s, hs₀, hs₁], hPeval⟩, hanti⟩
  simpa [D, s] using And.intro (hD.singularValues_eq ⟨0, by decide⟩).symm
    (hD.singularValues_eq ⟨1, by decide⟩).symm

private lemma aeval_charpoly_eq_zero_iff_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℂ) : Polynomial.aeval lam A.charpoly = 0 ↔
      ∃ v : Fin N → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
  have haeval : Polynomial.aeval lam A.charpoly = (A.map (algebraMap ℝ ℂ)).charpoly.eval lam := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

private lemma im_eq_zero_of_hermitian_mulVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : Aᵀ = A) {lam : ℂ} (hlam : Polynomial.aeval lam A.charpoly = 0) : lam.im = 0 := by
  obtain ⟨v, hv, hAv⟩ := (aeval_charpoly_eq_zero_iff_mulVec A lam).mp hlam
  have hHerm : (A.map (algebraMap ℝ ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp [Matrix.conjTranspose_apply, Matrix.map_apply, (congrFun (congrFun hA i) j).symm]
  have hpos : 0 < (star v ⬝ᵥ v).re := by
    rw [dotProduct, Complex.re_sum]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_neg_eq_add]
      have hne0 : (v i₀).re ≠ 0 ∨ (v i₀).im ≠ 0 := by
        by_contra h
        push Not at h
        exact hi₀ (Complex.ext h.1 h.2)
      rcases hne0 with hr | hi
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hi)
  have hdot_lam : star v ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) = lam * (star v ⬝ᵥ v) := by
    rw [hAv, dotProduct_smul, smul_eq_mul]
  have him_zero : (lam * (star v ⬝ᵥ v)).im = 0 := by
    rw [← hdot_lam]
    exact hHerm.im_star_dotProduct_mulVec_self v
  have hstar_im : (star v ⬝ᵥ v).im = 0 := by
    simp [dotProduct, Complex.conj_im, Complex.conj_re, mul_comm]
  rw [Complex.mul_im, hstar_im, mul_zero, zero_add] at him_zero
  exact (mul_eq_zero.mp him_zero).resolve_right hpos.ne'

private lemma rankTwo_fin2Cols_map_mulVec {N : ℕ} (u₁ u₂ v₁ v₂ : Fin N → ℝ) (σ₁ σ₂ : ℝ)
    (w : Fin N → ℂ) :
    ((rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols v₁ v₂) σ₁ σ₂).map (algebraMap ℝ ℂ)) *ᵥ w =
      ((σ₁ : ℂ) * ((fun i ↦ (v₁ i : ℂ)) ⬝ᵥ w)) • (fun i ↦ (u₁ i : ℂ)) +
        ((σ₂ : ℂ) * ((fun i ↦ (v₂ i : ℂ)) ⬝ᵥ w)) • (fun i ↦ (u₂ i : ℂ)) := by
  ext i; have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
    rankTwoMatrix_apply, fin2Cols_apply, h10, ite_true, ite_false, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  calc ∑ j : Fin N, ((u₁ i * σ₁ * v₁ j + u₂ i * σ₂ * v₂ j : ℝ) : ℂ) * w j
      = ∑ j : Fin N, ((u₁ i : ℂ) * (σ₁ : ℂ) * ((v₁ j : ℂ) * w j) +
          (u₂ i : ℂ) * (σ₂ : ℂ) * ((v₂ j : ℂ) * w j)) :=
        Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

end RankTwoHelpers

section RankTwoCases

/-- **Symmetric normal rank-2 case**: for `V = [-u₁, -u₂]`, `V` has orthonormal
columns, `P = -1` has singular values `(1, 1)`, `W₀` is symmetric and EP, and `u₁, u₂` have
eigenvalues `-σ₁, -σ₂`. -/
theorem rankTwo_symmetricNormal {N : ℕ} {U : Matrix (Fin N) (Fin 2) ℝ}
    (hU : U.IsOrthonormalCols) {σ₁ σ₂ : ℝ} :
    let u₁ : Fin N → ℝ := fun i ↦ U i 0; let u₂ : Fin N → ℝ := fun i ↦ U i 1
    let V : Matrix (Fin N) (Fin 2) ℝ := fin2Cols (-u₁) (-u₂)
    let W₀ : Matrix (Fin N) (Fin N) ℝ := rankTwoMatrix U V σ₁ σ₂
    let P : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * U
    V.IsOrthonormalCols ∧ P = -1 ∧
      (toEuclideanLin P).singularValues 0 = 1 ∧ (toEuclideanLin P).singularValues 1 = 1 ∧
      W₀.IsEP ∧ W₀ᵀ = W₀ ∧ W₀ *ᵥ u₁ = (-σ₁) • u₁ ∧ W₀ *ᵥ u₂ = (-σ₂) • u₂ := by
  intro u₁ u₂ V W₀ P
  have h00 : u₁ ⬝ᵥ u₁ = 1 := by simpa using dotCols2 hU 0 0
  have h01 : u₁ ⬝ᵥ u₂ = 0 := by simpa using dotCols2 hU 0 1
  have h10 : u₂ ⬝ᵥ u₁ = 0 := by simpa using dotCols2 hU 1 0
  have h11 : u₂ ⬝ᵥ u₂ = 1 := by simpa using dotCols2 hU 1 1
  have hUeq : U = fin2Cols u₁ u₂ := by ext i j; fin_cases j <;> rfl
  have hV : V.IsOrthonormalCols :=
    (fin2Cols_isOrthonormalCols_iff _ _).mpr ⟨by simp [h00], by simp [h01], by simp [h11]⟩
  have hP : P = -1 := by
    change Vᵀ * U = -1; rw [hUeq, fin2Cols_transpose_mul]
    ext a b; fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11]
  have hU₂ : (fin2Matrix (-1) 0 0 (-1)).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hPfac : P = fin2Matrix (-1) 0 0 (-1) *
      Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else 1) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [hP]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
  have hsv := singularValues_fin2_of_factor zero_le_one zero_le_one le_rfl hU₂
    Matrix.isOrthonormalCols_one hPfac
  have hsym : W₀ᵀ = W₀ := by ext i j; simp [W₀, V, u₁, u₂]; ring
  have heig1 : W₀ *ᵥ u₁ = (-σ₁) • u₁ := by
    rw [show W₀ = rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols (-u₁) (-u₂)) σ₁ σ₂ by rw [← hUeq],
      rankTwoMatrix_fin2Cols_mulVec]; simp [h00, h10]
  have heig2 : W₀ *ᵥ u₂ = (-σ₂) • u₂ := by
    rw [show W₀ = rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols (-u₁) (-u₂)) σ₁ σ₂ by rw [← hUeq],
      rankTwoMatrix_fin2Cols_mulVec]; simp [h01, h11]
  exact ⟨hV, hP, hsv.1, hsv.2, (show W₀.IsHermitian from hsym).isEP, hsym, heig1, heig2⟩

/-- **Rotated normal criterion**: for `V = U * Q` with `Q ∈ orthogonalGroup (Fin 2) ℝ`,
`V` has orthonormal columns, `Vᵀ * U = Qᵀ`, and `W₀` is normal iff `Q * diag(σ₁², σ₂²) * Qᵀ =
diag(σ₁², σ₂²)`. -/
theorem rankTwo_rotatedNormal_comm_iff {N : ℕ} {U : Matrix (Fin N) (Fin 2) ℝ}
    (hU : U.IsOrthonormalCols) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (σ₁ σ₂ : ℝ) :
    let V : Matrix (Fin N) (Fin 2) ℝ := U * Q
    let W₀ : Matrix (Fin N) (Fin N) ℝ := rankTwoMatrix U V σ₁ σ₂
    let Dsq : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁ ^ 2 else σ₂ ^ 2)
    V.IsOrthonormalCols ∧ Vᵀ * U = Qᵀ ∧ (W₀ * W₀ᵀ = W₀ᵀ * W₀ ↔ Q * Dsq * Qᵀ = Dsq) := by
  intro V W₀ Dsq
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hQ
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hV : V.IsOrthonormalCols := hU.mul (Matrix.isOrthonormalCols_iff.mpr hQtQ)
  have hP : Vᵀ * U = Qᵀ := by
    dsimp only [V]; rw [Matrix.transpose_mul, Matrix.mul_assoc, hUtU, Matrix.mul_one]
  refine ⟨hV, hP, ?_⟩
  rw [rankTwoMatrix_mul_transpose hV, rankTwoMatrix_transpose_mul hU]
  have h2 : V * Dsq * Vᵀ = U * (Q * Dsq * Qᵀ) * Uᵀ := by
    dsimp only [V]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [h2]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg (fun M ↦ Uᵀ * M * U) h
  simpa only [Matrix.mul_assoc, hUtU, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U,
    Matrix.one_mul] using h'.symm

/-- **Distinct singular values force diagonal normal rotations**: for `V = U * Q` with
`Q` orthogonal, `0 < σ₁, σ₂`, and `σ₁ ≠ σ₂`, normality forces `Q` diagonal, `|(Vᵀ * U) k k| = 1`,
`W₀ᵀ = W₀`, and all eigenvalues real. -/
theorem rankTwo_rotatedNormal_distinct {N : ℕ} {U : Matrix (Fin N) (Fin 2) ℝ}
    (hU : U.IsOrthonormalCols) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hne : σ₁ ≠ σ₂) :
    let V : Matrix (Fin N) (Fin 2) ℝ := U * Q
    let W₀ : Matrix (Fin N) (Fin N) ℝ := rankTwoMatrix U V σ₁ σ₂
    let P : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * U
    W₀ * W₀ᵀ = W₀ᵀ * W₀ → Q 0 1 = 0 ∧ Q 1 0 = 0 ∧ |P 0 0| = 1 ∧ |P 1 1| = 1 ∧
      W₀ᵀ = W₀ ∧ ∀ lam : ℂ, Polynomial.aeval lam W₀.charpoly = 0 → lam.im = 0 := by
  intro V W₀ P hnorm
  obtain ⟨_, hPeq, hiff⟩ := rankTwo_rotatedNormal_comm_iff hU hQ σ₁ σ₂
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hQ
  let Dsq : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁ ^ 2 else σ₂ ^ 2)
  have hQcomm : Q * Dsq = Dsq * Q := by
    calc Q * Dsq = Q * Dsq * (Qᵀ * Q) := by rw [hQtQ, Matrix.mul_one]
      _ = (Q * Dsq * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
      _ = Dsq * Q := by rw [hiff.mp hnorm]
  have hsq_ne : σ₁ ^ 2 ≠ σ₂ ^ 2 := fun h ↦ hne ((sq_eq_sq₀ hσ₁.le hσ₂.le).mp h)
  have h01_eq := congrFun (congrFun hQcomm 0) 1; have h10_eq := congrFun (congrFun hQcomm 1) 0
  simp only [Dsq, Matrix.mul_diagonal, Matrix.diagonal_mul, one_ne_zero, ite_true, ite_false]
    at h01_eq h10_eq
  have hQ01 : Q 0 1 = 0 := by_contra fun h ↦ hsq_ne (mul_left_cancel₀ h (by linarith [h01_eq]))
  have hQ10 : Q 1 0 = 0 := by_contra fun h ↦ hsq_ne (mul_left_cancel₀ h (by linarith [h10_eq]))
  have hQ00_sq : Q 0 0 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hQ10, ← sq] using
      congrFun (congrFun hQtQ 0) 0
  have hQ11_sq : Q 1 1 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hQ01, ← sq] using
      congrFun (congrFun hQtQ 1) 1
  have hQt_eq : Qᵀ = Q := by ext a b; fin_cases a <;> fin_cases b <;> simp [hQ01, hQ10]
  have hsym : W₀ᵀ = W₀ := by
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁ else σ₂)
    have hdiag : D * Qᵀ = Q * D := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [D, Matrix.diagonal_mul, Matrix.mul_diagonal, hQ01, hQ10, mul_comm]
    dsimp only [W₀]; rw [transpose_rankTwoMatrix, rankTwoMatrix_def, rankTwoMatrix_def]
    dsimp only [V]
    rw [Matrix.transpose_mul]
    calc U * Q * D * Uᵀ = U * (Q * D) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (D * Qᵀ) * Uᵀ := by rw [← hdiag]
      _ = U * D * (Qᵀ * Uᵀ) := by simp only [Matrix.mul_assoc]
  exact ⟨hQ01, hQ10,
    by dsimp only [P]; rw [hPeq, Matrix.transpose_apply, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one,
      sq_abs, one_pow, hQ00_sq],
    by dsimp only [P]; rw [hPeq, Matrix.transpose_apply, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one,
      sq_abs, one_pow, hQ11_sq],
    hsym, fun lam hlam ↦ im_eq_zero_of_hermitian_mulVec hsym hlam⟩

/-- **Equal-singular-value `π/2` normal asymmetric case**: when `σ₁ = σ₂ > 0` and
`Q = fin2Matrix 0 (-1) 1 0` (`V = [u₂, -u₁]`), `W₀` is normal and skew-symmetric (`W₀ᵀ = -W₀`,
hence asymmetric), `P 0 0 = P 1 1 = 0`, and `± i σ₁` are purely imaginary eigenvalues. -/
theorem rankTwo_rotatedNormal_pi_half {N : ℕ} {U : Matrix (Fin N) (Fin 2) ℝ}
    (hU : U.IsOrthonormalCols) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) :
    let u₁ : Fin N → ℝ := fun i ↦ U i 0; let u₂ : Fin N → ℝ := fun i ↦ U i 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := fin2Matrix 0 (-1) 1 0
    let V : Matrix (Fin N) (Fin 2) ℝ := U * Q
    let W₀ : Matrix (Fin N) (Fin N) ℝ := rankTwoMatrix U V σ₁ σ₁
    let P : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * U
    let vPlus : Fin N → ℂ := fun i ↦ (u₁ i : ℂ) + Complex.I * (u₂ i : ℂ)
    let vMinus : Fin N → ℂ := fun i ↦ (u₁ i : ℂ) - Complex.I * (u₂ i : ℂ)
    Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ V = fin2Cols u₂ (-u₁) ∧
      W₀ * W₀ᵀ = W₀ᵀ * W₀ ∧ W₀ᵀ = -W₀ ∧ W₀ᵀ ≠ W₀ ∧ P 0 0 = 0 ∧ P 1 1 = 0 ∧
      vPlus ≠ 0 ∧ vMinus ≠ 0 ∧
      (W₀.map (algebraMap ℝ ℂ)) *ᵥ vPlus = (Complex.I * σ₁) • vPlus ∧
      (W₀.map (algebraMap ℝ ℂ)) *ᵥ vMinus = (-(Complex.I * σ₁)) • vMinus := by
  intro u₁ u₂ Q V W₀ P vPlus vMinus
  have h00 : u₁ ⬝ᵥ u₁ = 1 := by simpa using dotCols2 hU 0 0
  have h01 : u₁ ⬝ᵥ u₂ = 0 := by simpa using dotCols2 hU 0 1
  have h10 : u₂ ⬝ᵥ u₁ = 0 := by simpa using dotCols2 hU 1 0
  have h11 : u₂ ⬝ᵥ u₂ = 1 := by simpa using dotCols2 hU 1 1
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hVeq : V = fin2Cols u₂ (-u₁) := by
    ext i j; fin_cases j <;> simp [V, Q, Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂]
  have hnorm : W₀ * W₀ᵀ = W₀ᵀ * W₀ := (rankTwo_rotatedNormal_comm_iff hU hQ σ₁ σ₁).2.2.mpr (by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two])
  have hskew : W₀ᵀ = -W₀ := by ext i j; simp [W₀, hVeq, u₁, u₂]; ring
  have hne_sym : W₀ᵀ ≠ W₀ := fun h ↦ by
    have hW0 : W₀ = 0 := by
      ext i j; have hij := congrFun (congrFun h i) j
      rw [hskew, Matrix.neg_apply] at hij; simp only [Matrix.zero_apply]; linarith
    have hUeq : U = fin2Cols u₁ u₂ := by ext r c; fin_cases c <;> rfl
    have hmul : W₀ *ᵥ u₂ = σ₁ • u₁ := by
      rw [show W₀ = rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols u₂ (-u₁)) σ₁ σ₁ by
        rw [← hUeq, ← hVeq], rankTwoMatrix_fin2Cols_mulVec]; simp [h01, h11]
    have hdot := congrArg (· ⬝ᵥ u₁) (congrArg (· *ᵥ u₂) hW0)
    rw [hmul, Matrix.zero_mulVec, smul_dotProduct, h00, smul_eq_mul, mul_one,
      zero_dotProduct] at hdot
    exact hσ₁.ne' hdot
  have hPeq : P = Qᵀ := (rankTwo_rotatedNormal_comm_iff hU hQ σ₁ σ₁).2.1
  have hdotC : ∀ a b : Fin N → ℝ, (fun i ↦ (a i : ℂ)) ⬝ᵥ (fun i ↦ (b i : ℂ)) = ((a ⬝ᵥ b : ℝ) : ℂ) :=
    fun a b ↦ by simp [dotProduct]
  have hne_of : ∀ w : Fin N → ℂ, (fun i ↦ (u₁ i : ℂ)) ⬝ᵥ w = 1 → w ≠ 0 := fun w hw h0 ↦ by
    rw [h0, dotProduct_zero] at hw; exact one_ne_zero hw.symm
  have hvPlus_ne : vPlus ≠ 0 := hne_of vPlus (by
    have h' : vPlus = (fun i ↦ (u₁ i : ℂ)) + Complex.I • (fun i ↦ (u₂ i : ℂ)) := rfl
    rw [h', dotProduct_add, dotProduct_smul, smul_eq_mul, hdotC, hdotC, h00, h01]; simp)
  have hvMinus_ne : vMinus ≠ 0 := hne_of vMinus (by
    have h' : vMinus = (fun i ↦ (u₁ i : ℂ)) - Complex.I • (fun i ↦ (u₂ i : ℂ)) := rfl
    rw [h', dotProduct_sub, dotProduct_smul, smul_eq_mul, hdotC, hdotC, h00, h01]; simp)
  have hW_mul : ∀ w : Fin N → ℂ, (W₀.map (algebraMap ℝ ℂ)) *ᵥ w =
      ((σ₁ : ℂ) * ((fun i ↦ (u₂ i : ℂ)) ⬝ᵥ w)) • (fun i ↦ (u₁ i : ℂ)) +
        ((σ₁ : ℂ) * ((fun i ↦ (-u₁ i : ℂ)) ⬝ᵥ w)) • (fun i ↦ (u₂ i : ℂ)) := fun w ↦ by
    have hUeq : U = fin2Cols u₁ u₂ := by ext r c; fin_cases c <;> rfl
    rw [show W₀ = rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols u₂ (-u₁)) σ₁ σ₁ by
      rw [← hUeq, ← hVeq], rankTwo_fin2Cols_map_mulVec]; simp
  have heigPlus : (W₀.map (algebraMap ℝ ℂ)) *ᵥ vPlus = (Complex.I * σ₁) • vPlus := by
    rw [hW_mul vPlus]
    have h' : vPlus = (fun i ↦ (u₁ i : ℂ)) + Complex.I • (fun i ↦ (u₂ i : ℂ)) := rfl
    have h1 : (fun i ↦ (u₂ i : ℂ)) ⬝ᵥ vPlus = Complex.I := by
      rw [h', dotProduct_add, dotProduct_smul, smul_eq_mul, hdotC, hdotC, h10, h11]; simp
    have h2 : (fun i ↦ (-u₁ i : ℂ)) ⬝ᵥ vPlus = -1 := by
      have hn : (fun i ↦ (-u₁ i : ℂ)) = -(fun i ↦ (u₁ i : ℂ)) := rfl
      rw [h', hn, neg_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
        hdotC, hdotC, h00, h01]; simp
    rw [h1, h2]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vPlus]
    calc (σ₁ : ℂ) * Complex.I * (u₁ i : ℂ) + (σ₁ : ℂ) * -1 * (u₂ i : ℂ)
        = Complex.I * (σ₁ : ℂ) * (u₁ i : ℂ) + (-1 : ℂ) * (σ₁ : ℂ) * (u₂ i : ℂ) := by ring
      _ = Complex.I * (σ₁ : ℂ) * ((u₁ i : ℂ) + Complex.I * (u₂ i : ℂ)) := by
          rw [← Complex.I_sq]; ring
  have heigMinus : (W₀.map (algebraMap ℝ ℂ)) *ᵥ vMinus = (-(Complex.I * σ₁)) • vMinus := by
    rw [hW_mul vMinus]
    have h' : vMinus = (fun i ↦ (u₁ i : ℂ)) - Complex.I • (fun i ↦ (u₂ i : ℂ)) := rfl
    have h1 : (fun i ↦ (u₂ i : ℂ)) ⬝ᵥ vMinus = -Complex.I := by
      rw [h', dotProduct_sub, dotProduct_smul, smul_eq_mul, hdotC, hdotC, h10, h11]; simp
    have h2 : (fun i ↦ (-u₁ i : ℂ)) ⬝ᵥ vMinus = -1 := by
      have hn : (fun i ↦ (-u₁ i : ℂ)) = -(fun i ↦ (u₁ i : ℂ)) := rfl
      rw [h', hn, neg_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hdotC, hdotC, h00, h01]; simp
    rw [h1, h2]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vMinus]
    calc (σ₁ : ℂ) * -Complex.I * (u₁ i : ℂ) + (σ₁ : ℂ) * -1 * (u₂ i : ℂ)
        = -(Complex.I * (σ₁ : ℂ)) * (u₁ i : ℂ) + (-1 : ℂ) * (σ₁ : ℂ) * (u₂ i : ℂ) := by ring
      _ = -(Complex.I * (σ₁ : ℂ)) * ((u₁ i : ℂ) - Complex.I * (u₂ i : ℂ)) := by
          rw [← Complex.I_sq]; ring
  exact ⟨hQ, hVeq, hnorm, hskew, hne_sym, by simp [hPeq, Q], by simp [hPeq, Q],
    hvPlus_ne, hvMinus_ne, heigPlus, heigMinus⟩

/-- **Non-normal EP rank-2 case**: for `V = [u₂, -u₁]` with `0 < σ₁, σ₂`, `V` has
orthonormal columns, `P = fin2Matrix 0 1 (-1) 0` satisfies `Pᵀ * P = 1` with singular values
`(1, 1)`, `W₀.IsEP`, `W₀` is non-normal whenever `σ₁ ≠ σ₂`, and every complex eigenvalue `λ` has
`λ.re = 0`. -/
theorem rankTwo_nonNormalEP {N : ℕ} {U : Matrix (Fin N) (Fin 2) ℝ}
    (hU : U.IsOrthonormalCols) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let u₁ : Fin N → ℝ := fun i ↦ U i 0; let u₂ : Fin N → ℝ := fun i ↦ U i 1
    let V : Matrix (Fin N) (Fin 2) ℝ := fin2Cols u₂ (-u₁)
    let W₀ : Matrix (Fin N) (Fin N) ℝ := rankTwoMatrix U V σ₁ σ₂
    let P : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * U
    V.IsOrthonormalCols ∧ P = fin2Matrix 0 1 (-1) 0 ∧ Pᵀ * P = 1 ∧
      (toEuclideanLin P).singularValues 0 = 1 ∧ (toEuclideanLin P).singularValues 1 = 1 ∧
      W₀.IsEP ∧ (σ₁ ≠ σ₂ → W₀ * W₀ᵀ ≠ W₀ᵀ * W₀) ∧
      ∀ lam : ℂ, Polynomial.aeval lam W₀.charpoly = 0 → lam.re = 0 := by
  intro u₁ u₂ V W₀ P
  have h00 : u₁ ⬝ᵥ u₁ = 1 := by simpa using dotCols2 hU 0 0
  have h01 : u₁ ⬝ᵥ u₂ = 0 := by simpa using dotCols2 hU 0 1
  have h10 : u₂ ⬝ᵥ u₁ = 0 := by simpa using dotCols2 hU 1 0
  have h11 : u₂ ⬝ᵥ u₂ = 1 := by simpa using dotCols2 hU 1 1
  have hUeq : U = fin2Cols u₁ u₂ := by ext i j; fin_cases j <;> rfl
  let Q : Matrix (Fin 2) (Fin 2) ℝ := fin2Matrix 0 (-1) 1 0
  have hVeq : V = U * Q := by
    ext i j; fin_cases j <;> simp [V, Q, Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂]
  have hV : V.IsOrthonormalCols :=
    (fin2Cols_isOrthonormalCols_iff _ _).mpr ⟨h11, by simp [h10], by simp [h00]⟩
  have hP : P = fin2Matrix 0 1 (-1) 0 := by
    change Vᵀ * U = _; rw [hUeq, fin2Cols_transpose_mul]
    ext a b; fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11]
  have hPtP : Pᵀ * P = 1 := by
    rw [hP]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hPfac : P = P * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else 1) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
  have hsv := singularValues_fin2_of_factor zero_le_one zero_le_one le_rfl
    (Matrix.isOrthonormalCols_iff.mpr hPtP) Matrix.isOrthonormalCols_one hPfac
  have hEP : W₀.IsEP := by
    rw [isEP_rankTwoMatrix_iff_range hU hV hσ₁.ne' hσ₂.ne']
    have hQunit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr
      (by rw [Matrix.det_fin_two]; simp [Q])
    ext x; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, hVeq]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨Q⁻¹ *ᵥ y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨Q *ᵥ y, ?_⟩⟩
    · rw [← hy, Matrix.mulVec_mulVec, Matrix.mul_assoc U Q Q⁻¹,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Q).mp hQunit), Matrix.mul_one]
    · rw [← hy, Matrix.mulVec_mulVec]
  have hnonnorm : σ₁ ≠ σ₂ → W₀ * W₀ᵀ ≠ W₀ᵀ * W₀ := fun hne hcomm ↦ by
    have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
    have h1 := rankTwoMatrix_mul_transpose (U := U) (V := V) (σ₁ := σ₁) (σ₂ := σ₂) hV
    have h2 := rankTwoMatrix_transpose_mul (U := U) (V := V) (σ₁ := σ₁) (σ₂ := σ₂) hU
    dsimp only [W₀] at hcomm; rw [h1, h2, hVeq, Matrix.transpose_mul] at hcomm
    have hdiag := congrArg (fun M ↦ Uᵀ * M * U) hcomm
    simp only [Matrix.mul_assoc, hUtU, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U,
      Matrix.one_mul] at hdiag
    have h00_eq := congrFun (congrFun hdiag 0) 0
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      fin2Matrix_apply, Fin.sum_univ_two, one_ne_zero, ite_true, ite_false,
      mul_zero, zero_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one] at h00_eq
    exact hne ((sq_eq_sq₀ hσ₁.le hσ₂.le).mp (by linarith))
  have heig : ∀ lam : ℂ, Polynomial.aeval lam W₀.charpoly = 0 → lam.re = 0 := by
    intro lam hlam
    obtain ⟨v, hv, hWv⟩ := (aeval_charpoly_eq_zero_iff_mulVec W₀ lam).mp hlam
    let u₁C : Fin N → ℂ := fun i ↦ (u₁ i : ℂ); let u₂C : Fin N → ℂ := fun i ↦ (u₂ i : ℂ)
    let x₁ : ℂ := u₁C ⬝ᵥ v; let x₂ : ℂ := u₂C ⬝ᵥ v
    have hW_formula : (W₀.map (algebraMap ℝ ℂ)) *ᵥ v =
        ((σ₁ : ℂ) * x₂) • u₁C + (-(σ₂ : ℂ) * x₁) • u₂C := by
      rw [show W₀ = rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols u₂ (-u₁)) σ₁ σ₂ by rw [← hUeq],
        rankTwo_fin2Cols_map_mulVec]
      have hneg : (fun i ↦ (-u₁ i : ℂ)) = -u₁C := rfl
      simp [x₁, x₂, u₁C, u₂C, hneg, neg_dotProduct]
    have hdotC : ∀ a b : Fin N → ℝ,
        (fun i ↦ (a i : ℂ)) ⬝ᵥ (fun i ↦ (b i : ℂ)) = ((a ⬝ᵥ b : ℝ) : ℂ) := fun a b ↦ by
      simp [dotProduct]
    have hx1_eq : lam * x₁ = (σ₁ : ℂ) * x₂ := by
      have hdot := congrArg (u₁C ⬝ᵥ ·) hWv
      rw [hW_formula, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        hdotC u₁ u₁, hdotC u₁ u₂, h00, h01] at hdot
      simpa [smul_eq_mul] using hdot.symm
    have hx2_eq : lam * x₂ = -(σ₂ : ℂ) * x₁ := by
      have hdot := congrArg (u₂C ⬝ᵥ ·) hWv
      rw [hW_formula, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        hdotC u₂ u₁, hdotC u₂ u₂, h10, h11] at hdot
      simpa [smul_eq_mul] using hdot.symm
    by_cases hx0 : x₁ = 0 ∧ x₂ = 0
    · simp only [hx0.1, hx0.2, mul_zero, zero_smul, add_zero] at hW_formula
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      simp [(mul_eq_zero.mp (congrFun (hWv.symm.trans hW_formula) i₀)).resolve_right hi₀]
    · have hsq : lam ^ 2 = -((σ₁ * σ₂ : ℝ) : ℂ) := by
        rcases not_and_or.mp hx0 with hx1 | hx2
        · refine mul_right_cancel₀ hx1 ?_
          calc lam ^ 2 * x₁ = lam * (lam * x₁) := by ring
            _ = (σ₁ : ℂ) * (lam * x₂) := by rw [hx1_eq]; ring
            _ = -((σ₁ * σ₂ : ℝ) : ℂ) * x₁ := by rw [hx2_eq]; push_cast; ring
        · refine mul_right_cancel₀ hx2 ?_
          calc lam ^ 2 * x₂ = lam * (lam * x₂) := by ring
            _ = -(σ₂ : ℂ) * (lam * x₁) := by rw [hx2_eq]; ring
            _ = -((σ₁ * σ₂ : ℝ) : ℂ) * x₂ := by rw [hx1_eq]; push_cast; ring
      have hre_sq : lam.re ^ 2 - lam.im ^ 2 = -(σ₁ * σ₂) := by
        simpa [sq, Complex.mul_re] using congrArg Complex.re hsq
      have him_sq : 2 * lam.re * lam.im = 0 := by
        have h := congrArg Complex.im hsq
        simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at h; linarith
      have him_ne : lam.im ≠ 0 := fun him0 ↦ by
        rw [him0] at hre_sq; nlinarith [mul_self_nonneg lam.re, mul_pos hσ₁ hσ₂]
      exact (mul_eq_zero.mp ((mul_eq_zero.mp him_sq).resolve_right him_ne)).resolve_left
        (by norm_num)
  exact ⟨hV, hP, hPtP, hsv.1, hsv.2, hEP, hnonnorm, heig⟩

/-- **Non-EP rank-2 case 1**: for `V = [-u₁, v_perp]`, `V` has orthonormal columns,
`P = fin2Matrix (-1) 0 0 0` has singular values `(1, 0)`, `¬ W₀.IsEP`, and `W₀ *ᵥ u₁ = (-σ₁) • u₁`.
-/
theorem rankTwo_nonEP_case1 {N : ℕ} {B : Matrix (Fin N) (Fin 3) ℝ}
    (hB : B.IsOrthonormalCols) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let u₁ : Fin N → ℝ := fun i ↦ B i 0; let vPerp : Fin N → ℝ := fun i ↦ B i 2
    let U : Matrix (Fin N) (Fin 2) ℝ := rankTwoU B
    let V : Matrix (Fin N) (Fin 2) ℝ := fin2Cols (-u₁) vPerp
    let W₀ : Matrix (Fin N) (Fin N) ℝ := rankTwoMatrix U V σ₁ σ₂
    let P : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * U
    V.IsOrthonormalCols ∧ P = fin2Matrix (-1) 0 0 0 ∧
      (toEuclideanLin P).singularValues 0 = 1 ∧ (toEuclideanLin P).singularValues 1 = 0 ∧
      ¬ W₀.IsEP ∧ W₀ *ᵥ u₁ = (-σ₁) • u₁ := by
  intro u₁ vPerp U V W₀ P
  let u₂ : Fin N → ℝ := fun i ↦ B i 1
  have h00 : u₁ ⬝ᵥ u₁ = 1 := by simpa using dotCols3 hB 0 0
  have h01 : u₁ ⬝ᵥ u₂ = 0 := by simpa using dotCols3 hB 0 1
  have h02 : u₁ ⬝ᵥ vPerp = 0 := by simpa using dotCols3 hB 0 2
  have h12 : u₂ ⬝ᵥ vPerp = 0 := by simpa using dotCols3 hB 1 2
  have h22 : vPerp ⬝ᵥ vPerp = 1 := by simpa using dotCols3 hB 2 2
  have hV : V.IsOrthonormalCols :=
    (fin2Cols_isOrthonormalCols_iff _ _).mpr ⟨by simp [h00], by simp [h02], h22⟩
  have hP : P = fin2Matrix (-1) 0 0 0 := by
    change Vᵀ * U = _; rw [show U = fin2Cols u₁ u₂ from rfl, fin2Cols_transpose_mul]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [h00, h01, h02, h12, dotProduct_comm vPerp u₁, dotProduct_comm vPerp u₂]
  have hU₂ : (fin2Matrix (-1) 0 0 1).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hPfac : P = fin2Matrix (-1) 0 0 1 *
      Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else 0) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [hP]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
  have hsv := singularValues_fin2_of_factor zero_le_one le_rfl zero_le_one hU₂
    Matrix.isOrthonormalCols_one hPfac
  have hnotEP := not_isEP_of_col1_not_ortho_vPerp hB hσ₁ hσ₂ hV
    (by simp [vPerp, h22])
  have heig : W₀ *ᵥ u₁ = (-σ₁) • u₁ := by
    rw [show W₀ = rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols (-u₁) vPerp) σ₁ σ₂ from rfl,
      rankTwoMatrix_fin2Cols_mulVec]; simp [h00, dotProduct_comm vPerp u₁, h02]
  exact ⟨hV, hP, hsv.1, hsv.2, hnotEP, heig⟩

/-- **Non-EP rank-2 case 2**: for `V = [-u₂, v_perp]`, `V` has orthonormal columns,
`P = fin2Matrix 0 (-1) 0 0` has singular values `(1, 0)`, `¬ W₀.IsEP`, `P * P = 0`, `W₀ ^ 3 = 0`
(`W₀ * W₀ ≠ 0`), and every complex eigenvalue of `W₀` equals `0`. -/
theorem rankTwo_nonEP_case2 {N : ℕ} {B : Matrix (Fin N) (Fin 3) ℝ}
    (hB : B.IsOrthonormalCols) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let u₂ : Fin N → ℝ := fun i ↦ B i 1; let vPerp : Fin N → ℝ := fun i ↦ B i 2
    let U : Matrix (Fin N) (Fin 2) ℝ := rankTwoU B
    let V : Matrix (Fin N) (Fin 2) ℝ := fin2Cols (-u₂) vPerp
    let W₀ : Matrix (Fin N) (Fin N) ℝ := rankTwoMatrix U V σ₁ σ₂
    let P : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * U
    V.IsOrthonormalCols ∧ P = fin2Matrix 0 (-1) 0 0 ∧
      (toEuclideanLin P).singularValues 0 = 1 ∧ (toEuclideanLin P).singularValues 1 = 0 ∧
      ¬ W₀.IsEP ∧ P * P = 0 ∧ W₀ ^ 3 = 0 ∧ W₀ * W₀ ≠ 0 ∧
      ∀ lam : ℂ, Polynomial.aeval lam W₀.charpoly = 0 → lam = 0 := by
  intro u₂ vPerp U V W₀ P
  let u₁ : Fin N → ℝ := fun i ↦ B i 0
  have h00 : u₁ ⬝ᵥ u₁ = 1 := by simpa using dotCols3 hB 0 0
  have h01 : u₁ ⬝ᵥ u₂ = 0 := by simpa using dotCols3 hB 0 1
  have h02 : u₁ ⬝ᵥ vPerp = 0 := by simpa using dotCols3 hB 0 2
  have h11 : u₂ ⬝ᵥ u₂ = 1 := by simpa using dotCols3 hB 1 1
  have h12 : u₂ ⬝ᵥ vPerp = 0 := by simpa using dotCols3 hB 1 2
  have h21 : vPerp ⬝ᵥ u₂ = 0 := by rw [dotProduct_comm, h12]
  have h22 : vPerp ⬝ᵥ vPerp = 1 := by simpa using dotCols3 hB 2 2
  have hV : V.IsOrthonormalCols :=
    (fin2Cols_isOrthonormalCols_iff _ _).mpr ⟨by simp [h11], by simp [h12], h22⟩
  have hP : P = fin2Matrix 0 (-1) 0 0 := by
    change Vᵀ * U = _; rw [show U = fin2Cols u₁ u₂ from rfl, fin2Cols_transpose_mul]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [h01, h11, h02, h21, dotProduct_comm u₂ u₁, dotProduct_comm vPerp u₁]
  let V₂ : Matrix (Fin 2) (Fin 2) ℝ := fin2Matrix 0 1 (-1) 0
  have hV₂ : V₂.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [V₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hPfac : P = 1 * Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else 0) * V₂ᵀ := by
    rw [hP]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [V₂, Matrix.mul_apply, Matrix.transpose_apply]
  have hsv := singularValues_fin2_of_factor zero_le_one le_rfl zero_le_one
    Matrix.isOrthonormalCols_one hV₂ hPfac
  have hnotEP := not_isEP_of_col1_not_ortho_vPerp hB hσ₁ hσ₂ hV (by simp [vPerp, h22])
  have hPP : P * P = 0 := by
    rw [hP]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
  have hW3 : W₀ ^ 3 = 0 := by
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then σ₁ else σ₂)
    have hPDP : P * D * P = 0 := by
      rw [hP]; ext a b; fin_cases a <;> fin_cases b <;> simp [D, Matrix.mul_apply]
    calc W₀ ^ 3 = W₀ * W₀ * W₀ := by rw [pow_succ, pow_two]
      _ = U * D * (P * D * P) * D * Vᵀ := by
        change (U * D * Vᵀ) * (U * D * Vᵀ) * (U * D * Vᵀ) =
          U * D * ((Vᵀ * U) * D * (Vᵀ * U)) * D * Vᵀ
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPDP, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hW2_ne : W₀ * W₀ ≠ 0 := fun h0 ↦ by
    have hmul1 : W₀ *ᵥ vPerp = σ₂ • u₂ := by
      rw [show W₀ = rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols (-u₂) vPerp) σ₁ σ₂ from rfl,
        rankTwoMatrix_fin2Cols_mulVec]; simp [neg_dotProduct, h12, h22]
    have hmul2 : (W₀ * W₀) *ᵥ vPerp = (-(σ₁ * σ₂)) • u₁ := by
      rw [← Matrix.mulVec_mulVec, hmul1, Matrix.mulVec_smul,
        show W₀ = rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols (-u₂) vPerp) σ₁ σ₂ from rfl,
        rankTwoMatrix_fin2Cols_mulVec]; simp [neg_dotProduct, h11, h21, smul_smul]; ring_nf
    have hdot := congrArg (u₁ ⬝ᵥ ·) (congrArg (· *ᵥ vPerp) h0)
    rw [Matrix.zero_mulVec, dotProduct_zero, hmul2, dotProduct_smul, h00, smul_eq_mul,
      mul_one] at hdot
    exact (neg_ne_zero.mpr (mul_pos hσ₁ hσ₂).ne') hdot
  have heig : ∀ lam : ℂ, Polynomial.aeval lam W₀.charpoly = 0 → lam = 0 := fun lam hlam ↦ by
    obtain ⟨v, hv, hWv⟩ := (aeval_charpoly_eq_zero_iff_mulVec W₀ lam).mp hlam
    have hW3_map : (W₀.map (algebraMap ℝ ℂ)) ^ 3 = 0 := by
      rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, hW3]; ext i j; simp
    have hpow : (W₀.map (algebraMap ℝ ℂ) ^ 3) *ᵥ v = (lam ^ 3) • v := by
      calc (W₀.map (algebraMap ℝ ℂ) ^ 3) *ᵥ v
          = ((W₀.map (algebraMap ℝ ℂ) * W₀.map (algebraMap ℝ ℂ)) *
              W₀.map (algebraMap ℝ ℂ)) *ᵥ v := by
            rw [pow_succ, pow_two]
        _ = (W₀.map (algebraMap ℝ ℂ) * W₀.map (algebraMap ℝ ℂ)) *ᵥ
              (W₀.map (algebraMap ℝ ℂ) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec]
        _ = (W₀.map (algebraMap ℝ ℂ) * W₀.map (algebraMap ℝ ℂ)) *ᵥ (lam • v) := by rw [hWv]
        _ = lam • (W₀.map (algebraMap ℝ ℂ) *ᵥ (W₀.map (algebraMap ℝ ℂ) *ᵥ v)) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = (lam ^ 3) • v := by
            rw [hWv, Matrix.mulVec_smul, hWv, smul_smul, smul_smul]; ring_nf
    rw [hW3_map, Matrix.zero_mulVec] at hpow
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (congrFun hpow.symm i₀)).resolve_right hi₀)
  exact ⟨hV, hP, hsv.1, hsv.2, hnotEP, hPP, hW3, hW2_ne, heig⟩

/-- **Literal partial-overlap matrix sum is not orthonormal**: for `0 < c < 1`, the literal sum
`√(1 - c) • [-u₁, v_perp] + √c • [-u₁, -u₂]` fails column orthonormality. -/
theorem rankTwo_partialOverlap_literal_not_isOrthonormalCols {N : ℕ}
    {B : Matrix (Fin N) (Fin 3) ℝ} (hB : B.IsOrthonormalCols) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    let u₁ : Fin N → ℝ := fun i ↦ B i 0; let u₂ : Fin N → ℝ := fun i ↦ B i 1
    let vPerp : Fin N → ℝ := fun i ↦ B i 2
    ¬ (Real.sqrt (1 - c) • fin2Cols (-u₁) vPerp +
        Real.sqrt c • fin2Cols (-u₁) (-u₂)).IsOrthonormalCols := by
  intro u₁ u₂ vPerp hV
  have h00 : u₁ ⬝ᵥ u₁ = 1 := by simpa using dotCols3 hB 0 0
  let Vlit := Real.sqrt (1 - c) • fin2Cols (-u₁) vPerp + Real.sqrt c • fin2Cols (-u₁) (-u₂)
  have hcol0 : (fun i ↦ Vlit i 0) = (-(Real.sqrt (1 - c) + Real.sqrt c)) • u₁ := by
    ext i; simp [Vlit]; ring
  have hgram := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hV) 0) 0
  have hdot : (fun i ↦ Vlit i 0) ⬝ᵥ (fun i ↦ Vlit i 0) = 1 := by
    simpa [Vlit, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hgram
  rw [hcol0, dotProduct_smul, smul_dotProduct, h00, smul_eq_mul, smul_eq_mul, mul_one] at hdot
  have hsq : (Real.sqrt (1 - c) + Real.sqrt c) ^ 2 = 1 + 2 * (Real.sqrt (1 - c) * Real.sqrt c) := by
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hc1.le), Real.sq_sqrt hc0.le]
  have hpos := mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hc1)) (Real.sqrt_pos.mpr hc0)
  nlinarith

/-- **Repaired partial-overlap rank-2 family**: for `0 < c < 1` and
`V = [-u₁, √(1 - c) • v_perp - √c • u₂]`, `V` has orthonormal columns, `P = diag(-1, -√c)` has
singular values `(1, √c)`, `¬ W₀.IsEP`, and `u₁, u₂` have eigenvalues `-σ₁, -√c * σ₂`. -/
theorem rankTwo_partialOverlap_repaired {N : ℕ} {B : Matrix (Fin N) (Fin 3) ℝ}
    (hB : B.IsOrthonormalCols) {σ₁ σ₂ c : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hc0 : 0 < c) (hc1 : c < 1) :
    let u₁ : Fin N → ℝ := fun i ↦ B i 0; let u₂ : Fin N → ℝ := fun i ↦ B i 1
    let vPerp : Fin N → ℝ := fun i ↦ B i 2
    let U : Matrix (Fin N) (Fin 2) ℝ := rankTwoU B
    let v₂ : Fin N → ℝ := Real.sqrt (1 - c) • vPerp - Real.sqrt c • u₂
    let V : Matrix (Fin N) (Fin 2) ℝ := fin2Cols (-u₁) v₂
    let W₀ : Matrix (Fin N) (Fin N) ℝ := rankTwoMatrix U V σ₁ σ₂
    let P : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * U
    V.IsOrthonormalCols ∧ P = fin2Matrix (-1) 0 0 (-Real.sqrt c) ∧
      (toEuclideanLin P).singularValues 0 = 1 ∧
      (toEuclideanLin P).singularValues 1 = Real.sqrt c ∧
      ¬ W₀.IsEP ∧ W₀ *ᵥ u₁ = (-σ₁) • u₁ ∧ W₀ *ᵥ u₂ = (-(Real.sqrt c * σ₂)) • u₂ := by
  intro u₁ u₂ vPerp U v₂ V W₀ P
  have h00 : u₁ ⬝ᵥ u₁ = 1 := by simpa using dotCols3 hB 0 0
  have h01 : u₁ ⬝ᵥ u₂ = 0 := by simpa using dotCols3 hB 0 1
  have h10 : u₂ ⬝ᵥ u₁ = 0 := by simpa using dotCols3 hB 1 0
  have h02 : u₁ ⬝ᵥ vPerp = 0 := by simpa using dotCols3 hB 0 2
  have h11 : u₂ ⬝ᵥ u₂ = 1 := by simpa using dotCols3 hB 1 1
  have h12 : u₂ ⬝ᵥ vPerp = 0 := by simpa using dotCols3 hB 1 2
  have h21 : vPerp ⬝ᵥ u₂ = 0 := by simpa using dotCols3 hB 2 1
  have h22 : vPerp ⬝ᵥ vPerp = 1 := by simpa using dotCols3 hB 2 2
  have hv2_u1 : v₂ ⬝ᵥ u₁ = 0 := by
    simp [v₂, sub_dotProduct, smul_dotProduct, dotProduct_comm vPerp u₁, h02, h10]
  have hv2_u2 : v₂ ⬝ᵥ u₂ = -Real.sqrt c := by simp [v₂, sub_dotProduct, smul_dotProduct, h21, h11]
  have hv2_v2 : v₂ ⬝ᵥ v₂ = 1 := by
    simp only [v₂, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, h22, h21, h12, h11, mul_zero, mul_one, sub_zero, zero_sub]
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hc1.le), Real.sq_sqrt hc0.le]
  have hV : V.IsOrthonormalCols := (fin2Cols_isOrthonormalCols_iff _ _).mpr
    ⟨by simp [h00], by simp [dotProduct_comm u₁ v₂, hv2_u1], hv2_v2⟩
  have hP : P = fin2Matrix (-1) 0 0 (-Real.sqrt c) := by
    change Vᵀ * U = _; rw [show U = fin2Cols u₁ u₂ from rfl, fin2Cols_transpose_mul]
    ext a b; fin_cases a <;> fin_cases b <;> simp [h00, h01, hv2_u1, hv2_u2]
  have hU₂ : (fin2Matrix (-1) 0 0 (-1)).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hPfac : P = fin2Matrix (-1) 0 0 (-1) *
      Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else Real.sqrt c) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [hP]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
  have hsv := singularValues_fin2_of_factor zero_le_one (Real.sqrt_nonneg c)
    (by simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hc1.le) hU₂ Matrix.isOrthonormalCols_one hPfac
  have hnotEP := not_isEP_of_col1_not_ortho_vPerp hB hσ₁ hσ₂ hV (by
    have hrhs : vPerp ⬝ᵥ v₂ = Real.sqrt (1 - c) := by
      simp [v₂, dotProduct_sub, dotProduct_smul, h22, h21]
    rw [show (fun i ↦ B i 2) = vPerp from rfl, hrhs]
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hc1)).ne')
  have heig1 : W₀ *ᵥ u₁ = (-σ₁) • u₁ := by
    rw [show W₀ = rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols (-u₁) v₂) σ₁ σ₂ from rfl,
      rankTwoMatrix_fin2Cols_mulVec]; simp [h00, hv2_u1]
  have heig2 : W₀ *ᵥ u₂ = (-(Real.sqrt c * σ₂)) • u₂ := by
    rw [show W₀ = rankTwoMatrix (fin2Cols u₁ u₂) (fin2Cols (-u₁) v₂) σ₁ σ₂ from rfl,
      rankTwoMatrix_fin2Cols_mulVec]
    simp only [neg_dotProduct, h01, neg_zero, mul_zero, zero_smul, hv2_u2, zero_add]
    congr 1; ring
  exact ⟨hV, hP, hsv.1, hsv.2, hnotEP, heig1, heig2⟩

end RankTwoCases

/-! ### 3. Biased Weights, `n`-Population Modular Networks, and Dale's Law (`L739–790`) -/

section BiasedAndModular

/-- Constant rank-1 biased connectivity matrix with every entry equal to `m`. -/
def biasedMeanMatrix (N : ℕ) (m : ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ ↦ m
/-- Definitional expansion of `biasedMeanMatrix`. -/
theorem biasedMeanMatrix_def (N : ℕ) (m : ℝ) : biasedMeanMatrix N m = Matrix.of fun _ _ ↦ m := rfl
/-- Entrywise evaluation of `biasedMeanMatrix`. -/
@[simp, grind =] theorem biasedMeanMatrix_apply (N : ℕ) (m : ℝ) (i j : Fin N) :
    biasedMeanMatrix N m i j = m := rfl
/-- `biasedMeanMatrix N m` is symmetric. -/
@[simp] theorem transpose_biasedMeanMatrix (N : ℕ) (m : ℝ) :
    (biasedMeanMatrix N m)ᵀ = biasedMeanMatrix N m := rfl
/-- Every biased rank-1 mean matrix is an EP matrix. -/
theorem isEP_biasedMeanMatrix (N : ℕ) (m : ℝ) : (biasedMeanMatrix N m).IsEP :=
  (show (biasedMeanMatrix N m).IsHermitian from transpose_biasedMeanMatrix N m).isEP

/-- A nonzero biased mean matrix on `N > 0` nodes has rank `1`. -/
theorem rank_biasedMeanMatrix {N : ℕ} {m : ℝ} (hm : m ≠ 0) (hN : 0 < N) :
    (biasedMeanMatrix N m).rank = 1 := by
  have hle : (biasedMeanMatrix N m).rank ≤ 1 := by
    have heq : biasedMeanMatrix N m = Matrix.vecMulVec (fun _ ↦ m) (fun _ ↦ 1) := by
      ext i j; simp [Matrix.vecMulVec_apply]
    rw [heq]; exact Matrix.rank_vecMulVec_le _ _
  have hge : 1 ≤ (biasedMeanMatrix N m).rank := by
    let x : Fin N → ℝ := Pi.single ⟨0, hN⟩ 1
    have hmul : biasedMeanMatrix N m *ᵥ x = fun _ ↦ m := by
      ext i; simp [x, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hne : LinearMap.range (biasedMeanMatrix N m).mulVecLin ≠ ⊥ := fun hbot ↦ by
      have hmem : (fun _ : Fin N ↦ m) ∈ LinearMap.range (biasedMeanMatrix N m).mulVecLin :=
        ⟨x, hmul⟩
      rw [hbot, Submodule.mem_bot] at hmem; exact hm (congrFun hmem ⟨0, hN⟩)
    exact Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
  exact le_antisymm hle hge

/-- The leading singular value of `biasedMeanMatrix N m` (`0 < N`) is `|m| * N`. -/
theorem singularValues_zero_biasedMeanMatrix {N : ℕ} (hN : 0 < N) (m : ℝ) :
    (toEuclideanLin (biasedMeanMatrix N m)).singularValues 0 = |m| * (N : ℝ) := by
  let A := biasedMeanMatrix N m; have h0 : 0 < min N N := by simpa using hN
  let D := canonicalThinSVD A; have hD := isOrderedThinSVD_canonicalThinSVD A
  have hnorm_eq : ‖A.toEuclideanLin.toContinuousLinearMap‖ = |m| * (N : ℝ) := by
    refine le_antisymm ?_ ?_
    · have hle := l2_opNorm_le_sqrt_sum_sq_entries A
      have hsum : ∑ _i : Fin N, ∑ _j : Fin N, A _i _j ^ 2 = (|m| * (N : ℝ)) ^ 2 := by
        simp only [A, biasedMeanMatrix_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; rw [mul_pow, sq_abs]; ring
      rwa [hsum, Real.sqrt_sq (by positivity)] at hle
    · let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ ↦ (Real.sqrt (N : ℝ))⁻¹)
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hu_norm : ‖u‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
        simp [u, inv_pow, Real.sq_sqrt hNpos.le, mul_inv_cancel₀ hNpos.ne']
      have hAu : A.toEuclideanLin u = (m * (N : ℝ)) • u := by
        ext i; have hsqrt_ne := (Real.sqrt_pos.mpr hNpos).ne'
        simp only [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, u, Matrix.mulVec, dotProduct,
          biasedMeanMatrix_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
        field_simp [hsqrt_ne]
      have hle_op := (A.toEuclideanLin.toContinuousLinearMap).le_opNorm u
      rw [hu_norm, mul_one] at hle_op; change ‖A.toEuclideanLin u‖ ≤ _ at hle_op
      rwa [hAu, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hNpos.le] at hle_op
  have hsv0 := hD.singularValues_zero_eq_l2_opNorm h0
  rw [hD.singularValues_eq ⟨0, h0⟩] at hsv0; simpa [hnorm_eq] using hsv0

/-- All singular values after the leading one of `biasedMeanMatrix N m` vanish. -/
theorem singularValues_pos_biasedMeanMatrix {N : ℕ} (m : ℝ)
    (k : Fin (min (Fintype.card (Fin N)) (Fintype.card (Fin N)))) (hk : 0 < (k : ℕ)) :
    (toEuclideanLin (biasedMeanMatrix N m)).singularValues k = 0 := by
  let A := biasedMeanMatrix N m; let k' : Fin (min N N) := Fin.cast (by simp) k
  let D := canonicalThinSVD A; have hD := isOrderedThinSVD_canonicalThinSVD A
  have hrank : A.rank ≤ 1 := by
    have heq : A = Matrix.vecMulVec (fun _ ↦ m) (fun _ ↦ 1) := by
      ext i j; simp [A, Matrix.vecMulVec_apply]
    rw [heq]; exact Matrix.rank_vecMulVec_le _ _
  have hnot_lt : ¬ (k' : ℕ) < A.rank := by change ¬ (k : ℕ) < A.rank; omega
  have hnot_pos : ¬ 0 < D.s k' := by rwa [hD.singularValues_pos_iff_lt_rank k']
  have hzero : D.s k' = 0 := le_antisymm (not_lt.mp hnot_pos) (hD.1.2.2.1 k')
  have hsv := hD.singularValues_eq k'
  change D.s k' = (toEuclideanLin A).singularValues k at hsv; rw [← hsv, hzero]

/-- Indicator vector `1ₐ` of population `a : Fin n` under assignment `pop : Fin N → Fin n`. -/
def popIndicator {N n : ℕ} (pop : Fin N → Fin n) (a : Fin n) : Fin N → ℝ :=
  fun i ↦ if pop i = a then 1 else 0
/-- Definitional expansion of `popIndicator`. -/
theorem popIndicator_def {N n : ℕ} (pop : Fin N → Fin n) (a : Fin n) :
    popIndicator pop a = fun i ↦ if pop i = a then 1 else 0 := rfl
/-- Coordinatewise evaluation of `popIndicator`. -/
@[simp, grind =] theorem popIndicator_apply {N n : ℕ} (pop : Fin N → Fin n) (a : Fin n)
    (i : Fin N) : popIndicator pop a i = if pop i = a then 1 else 0 := rfl

/-- Cardinality `Nₐ` of population `a` under `pop : Fin N → Fin n`. -/
def popSize {N n : ℕ} (pop : Fin N → Fin n) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ pop i = a).card
/-- Definitional expansion of `popSize`. -/
theorem popSize_def {N n : ℕ} (pop : Fin N → Fin n) (a : Fin n) :
    popSize pop a = (Finset.univ.filter fun i : Fin N ↦ pop i = a).card := rfl
/-- Nonemptiness of `pop ⁻¹' {a}` implies `0 < popSize pop a`. -/
theorem popSize_pos {N n : ℕ} {pop : Fin N → Fin n} {a : Fin n}
    (hpop : (pop ⁻¹' {a}).Nonempty) : 0 < popSize pop a :=
  Finset.card_pos.mpr ⟨hpop.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpop.choose_spec⟩⟩

/-- Orthonormal population-indicator column matrix `Q` with columns `Nₐ^{-1/2} • 1ₐ`. -/
noncomputable def popBasisMatrix {N n : ℕ} (pop : Fin N → Fin n) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i a ↦ if pop i = a then (Real.sqrt (popSize pop a : ℝ))⁻¹ else 0
/-- Definitional expansion of `popBasisMatrix`. -/
theorem popBasisMatrix_def {N n : ℕ} (pop : Fin N → Fin n) : popBasisMatrix pop =
    Matrix.of fun i a ↦ if pop i = a then (Real.sqrt (popSize pop a : ℝ))⁻¹ else 0 := rfl
/-- Entrywise evaluation of `popBasisMatrix`. -/
@[simp, grind =] theorem popBasisMatrix_apply {N n : ℕ} (pop : Fin N → Fin n) (i : Fin N)
    (a : Fin n) : popBasisMatrix pop i a =
      if pop i = a then (Real.sqrt (popSize pop a : ℝ))⁻¹ else 0 := rfl

/-- Diagonal population-size scaling matrix `D = diagonal (√Nₐ)`. -/
noncomputable def popScaleDiag {N n : ℕ} (pop : Fin N → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun a ↦ Real.sqrt (popSize pop a : ℝ)
/-- Definitional expansion of `popScaleDiag`. -/
theorem popScaleDiag_def {N n : ℕ} (pop : Fin N → Fin n) :
    popScaleDiag pop = Matrix.diagonal fun a ↦ Real.sqrt (popSize pop a : ℝ) := rfl
/-- Entrywise evaluation of `popScaleDiag`. -/
@[simp, grind =] theorem popScaleDiag_apply {N n : ℕ} (pop : Fin N → Fin n) (a b : Fin n) :
    popScaleDiag pop a b = if a = b then Real.sqrt (popSize pop a : ℝ) else 0 := rfl

/-- Modular block-constant mean matrix `(modularMeanMatrix pop M) i j = M (pop i) (pop j)`. -/
def modularMeanMatrix {N n : ℕ} (pop : Fin N → Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ M (pop i) (pop j)
/-- Definitional expansion of `modularMeanMatrix`. -/
theorem modularMeanMatrix_def {N n : ℕ} (pop : Fin N → Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    modularMeanMatrix pop M = Matrix.of fun i j ↦ M (pop i) (pop j) := rfl
/-- Entrywise evaluation of `modularMeanMatrix`. -/
@[simp, grind =] theorem modularMeanMatrix_apply {N n : ℕ} (pop : Fin N → Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin N) :
    modularMeanMatrix pop M i j = M (pop i) (pop j) := rfl
/-- Transposing `modularMeanMatrix pop M` transposes `M`. -/
@[simp] theorem transpose_modularMeanMatrix {N n : ℕ} (pop : Fin N → Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) : (modularMeanMatrix pop M)ᵀ = modularMeanMatrix pop Mᵀ := rfl

/-- When all `n` populations are nonempty, `popBasisMatrix pop` has orthonormal columns. -/
theorem isOrthonormalCols_popBasisMatrix {N n : ℕ} {pop : Fin N → Fin n}
    (hpop : ∀ a, (pop ⁻¹' {a}).Nonempty) : (popBasisMatrix pop).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; have hpos : (0 : ℝ) < popSize pop a := Nat.cast_pos.mpr (popSize_pos (hpop a))
    simp only [Matrix.transpose_apply, popBasisMatrix_apply, ↓reduceIte]
    have hsum : ∑ i : Fin N, (if pop i = a then (Real.sqrt (popSize pop a : ℝ))⁻¹ else 0) *
          (if pop i = a then (Real.sqrt (popSize pop a : ℝ))⁻¹ else 0) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ pop i = a), ((popSize pop a : ℝ))⁻¹ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · rw [← mul_inv, Real.mul_self_sqrt hpos.le]
      · simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul, ← popSize_def, mul_inv_cancel₀ hpos.ne']
  · simp only [hab, ↓reduceIte, Matrix.transpose_apply, popBasisMatrix_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hab
      all_goals simp

/-- When all `n` populations are nonempty, `popScaleDiag pop` is invertible. -/
theorem isUnit_popScaleDiag {N n : ℕ} {pop : Fin N → Fin n}
    (hpop : ∀ a, (pop ⁻¹' {a}).Nonempty) : IsUnit (popScaleDiag pop) := by
  rw [Matrix.isUnit_iff_isUnit_det, popScaleDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun a _ ↦
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (popSize_pos (hpop a)))).ne'

/-- When all `n` populations are nonempty, `popIndicator pop` is linearly independent. -/
theorem linearIndependent_popIndicator {N n : ℕ} {pop : Fin N → Fin n}
    (hpop : ∀ a, (pop ⁻¹' {a}).Nonempty) : LinearIndependent ℝ (popIndicator pop) := by
  rw [Fintype.linearIndependent_iff]; intro c hc a
  obtain ⟨i, hi⟩ := hpop a; have hci := congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, popIndicator_apply, smul_eq_mul, Pi.zero_apply] at hci
  rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [show pop i ≠ b from hi.symm ▸ hba.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)] at hci
  simpa [show pop i = a from hi] using hci

/-- Orthonormal indicator factorization: `modularMeanMatrix pop M = Q * (D * M * D) * Qᵀ`. -/
theorem modularMeanMatrix_eq_mul {N n : ℕ} {pop : Fin N → Fin n}
    (hpop : ∀ a, (pop ⁻¹' {a}).Nonempty) (M : Matrix (Fin n) (Fin n) ℝ) :
    modularMeanMatrix pop M =
      popBasisMatrix pop * (popScaleDiag pop * M * popScaleDiag pop) * (popBasisMatrix pop)ᵀ := by
  have hQD : popBasisMatrix pop * popScaleDiag pop =
      Matrix.of (fun (i : Fin N) (a : Fin n) ↦ popIndicator pop a i) := by
    ext i a; rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp only [popBasisMatrix_apply, popScaleDiag_apply, ↓reduceIte, Matrix.of_apply,
        popIndicator_apply]
      split_ifs
      · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (popSize_pos (hpop a)))).ne'
      · simp
    · intro b _ hba; simp [popScaleDiag_apply, hba]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  calc modularMeanMatrix pop M
      = Matrix.of (fun i a ↦ popIndicator pop a i) * M *
          (Matrix.of (fun j b ↦ popIndicator pop b j))ᵀ := by
        ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (pop j)]
        · simp only [modularMeanMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.of_apply, popIndicator_apply, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (pop i)]
          · simp
          · intro a _ ha; simp [ha.symm]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · intro b _ hb; simp [hb.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    _ = (popBasisMatrix pop * popScaleDiag pop) * M * (popBasisMatrix pop * popScaleDiag pop)ᵀ := by
        rw [hQD]
    _ = _ := by rw [Matrix.transpose_mul]; simp only [popScaleDiag_def, Matrix.diagonal_transpose,
        Matrix.mul_assoc]

/-- Rank preservation for modular block-constant matrices: `rank (modularMeanMatrix pop M) =
rank M ≤ n`. -/
theorem rank_modularMeanMatrix {N n : ℕ} {pop : Fin N → Fin n}
    (hpop : ∀ a, (pop ⁻¹' {a}).Nonempty) (M : Matrix (Fin n) (Fin n) ℝ) :
    (modularMeanMatrix pop M).rank = M.rank ∧ (modularMeanMatrix pop M).rank ≤ n := by
  let Q := popBasisMatrix pop; let D := popScaleDiag pop
  have hQtQ : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_popBasisMatrix hpop)
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp (isUnit_popScaleDiag hpop)
  have hfac := modularMeanMatrix_eq_mul hpop M
  have hrank_DMD : (D * M * D).rank = M.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det D _ hDdet,
      Matrix.rank_mul_eq_right_of_isUnit_det D M hDdet]
  have hle : (modularMeanMatrix pop M).rank ≤ M.rank := by
    rw [hfac, ← hrank_DMD]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hge : M.rank ≤ (modularMeanMatrix pop M).rank := by
    have hrec : Qᵀ * modularMeanMatrix pop M * Q = D * M * D := by
      rw [hfac]; calc Qᵀ * (Q * (D * M * D) * Qᵀ) * Q
          = (Qᵀ * Q) * (D * M * D) * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
        _ = D * M * D := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
    rw [← hrank_DMD, ← hrec]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have heq := le_antisymm hle hge; exact ⟨heq, heq.symm ▸ M.rank_le_width⟩

/-- The column space of `modularMeanMatrix pop M` is always contained in `span {1ₐ}`. -/
theorem range_modularMeanMatrix_le_span {N n : ℕ} (pop : Fin N → Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.range (modularMeanMatrix pop M).mulVecLin ≤
      Submodule.span ℝ (Set.range (popIndicator pop)) := by
  rintro _ ⟨v, rfl⟩
  have hmul : (modularMeanMatrix pop M).mulVecLin v =
      ∑ a : Fin n, (∑ j : Fin N, M a (pop j) * v j) • popIndicator pop a := by
    ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, modularMeanMatrix_apply,
      Finset.sum_apply, Pi.smul_apply, popIndicator_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (pop i)]
    · simp
    · intro a _ ha; simp [ha.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hmul]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma conj_Q_mul {N n : ℕ} {Q : Matrix (Fin N) (Fin n) ℝ} (hQtQ : Qᵀ * Q = 1)
    (X Y : Matrix (Fin n) (Fin n) ℝ) : (Q * X * Qᵀ) * (Q * Y * Qᵀ) = Q * (X * Y) * Qᵀ := by
  calc (Q * X * Qᵀ) * (Q * Y * Qᵀ) = Q * X * (Qᵀ * Q) * Y * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (X * Y) * Qᵀ := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma conj_Q_cancel {N n : ℕ} {Q : Matrix (Fin N) (Fin n) ℝ} (hQtQ : Qᵀ * Q = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) : Qᵀ * (Q * X * Qᵀ) * Q = X := by
  calc Qᵀ * (Q * X * Qᵀ) * Q = (Qᵀ * Q) * X * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]

/-- Exact Moore–Penrose pseudoinverse formula for `modularMeanMatrix pop M`. -/
theorem pinv_modularMeanMatrix {N n : ℕ} {pop : Fin N → Fin n}
    (hpop : ∀ a, (pop ⁻¹' {a}).Nonempty) (M : Matrix (Fin n) (Fin n) ℝ) :
    (modularMeanMatrix pop M).pinv =
      popBasisMatrix pop * (popScaleDiag pop * M * popScaleDiag pop).pinv *
        (popBasisMatrix pop)ᵀ := by
  let Q := popBasisMatrix pop; let A := popScaleDiag pop * M * popScaleDiag pop
  have hQtQ : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_popBasisMatrix hpop)
  rw [modularMeanMatrix_eq_mul hpop M, Matrix.pinv_eq_iff_isMoorePenroseInverse,
    Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [conj_Q_mul hQtQ, conj_Q_mul hQtQ, Matrix.mul_pinv_mul_self]
  · rw [conj_Q_mul hQtQ, conj_Q_mul hQtQ, Matrix.pinv_mul_self_mul_pinv]
  · rw [conj_Q_mul hQtQ, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hs := (Matrix.isHermitian_mul_pinv A).eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    change Q * ((A * A.pinv)ᵀ * Qᵀ) = Q * (A * A.pinv) * Qᵀ
    rw [hs, ← Matrix.mul_assoc]
  · rw [conj_Q_mul hQtQ, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hs := (Matrix.isHermitian_pinv_mul A).eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    change Q * ((A.pinv * A)ᵀ * Qᵀ) = Q * (A.pinv * A) * Qᵀ
    rw [hs, ← Matrix.mul_assoc]

/-- **Exact EP criterion for modular block-constant matrices**: `modularMeanMatrix pop M` is EP if
and only if `D * M * D` is EP. -/
theorem isEP_modularMeanMatrix_iff {N n : ℕ} {pop : Fin N → Fin n}
    (hpop : ∀ a, (pop ⁻¹' {a}).Nonempty) (M : Matrix (Fin n) (Fin n) ℝ) :
    (modularMeanMatrix pop M).IsEP ↔ (popScaleDiag pop * M * popScaleDiag pop).IsEP := by
  let Q := popBasisMatrix pop; let A := popScaleDiag pop * M * popScaleDiag pop
  have hQtQ : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_popBasisMatrix hpop)
  have hfac := modularMeanMatrix_eq_mul hpop M; have hpinv := pinv_modularMeanMatrix hpop M
  have hLR : modularMeanMatrix pop M * (modularMeanMatrix pop M).pinv = Q * (A * A.pinv) * Qᵀ := by
    nth_rw 1 [hfac]; rw [hpinv]; exact conj_Q_mul hQtQ A A.pinv
  have hRL : (modularMeanMatrix pop M).pinv * modularMeanMatrix pop M = Q * (A.pinv * A) * Qᵀ := by
    nth_rw 1 [hpinv]; rw [hfac]; exact conj_Q_mul hQtQ A.pinv A
  rw [Matrix.isEP_iff, Matrix.isEP_iff, hLR, hRL]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg (fun X ↦ Qᵀ * X * Q) h
  rwa [conj_Q_cancel hQtQ, conj_Q_cancel hQtQ] at h'

/-- **Exact range criterion for modular block-constant matrices**: `range W₀ = span {1ₐ}` and
`range W₀ᵀ = span {1ₐ}` if and only if `M` is invertible (`IsUnit M`). -/
theorem range_modularMeanMatrix_eq_span_iff {N n : ℕ} {pop : Fin N → Fin n}
    (hpop : ∀ a, (pop ⁻¹' {a}).Nonempty) (M : Matrix (Fin n) (Fin n) ℝ) :
    (LinearMap.range (modularMeanMatrix pop M).mulVecLin =
        Submodule.span ℝ (Set.range (popIndicator pop)) ∧
      LinearMap.range (modularMeanMatrix pop M)ᵀ.mulVecLin =
        Submodule.span ℝ (Set.range (popIndicator pop))) ↔ IsUnit M := by
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (popIndicator pop))) = n := by
    rw [finrank_span_eq_card (linearIndependent_popIndicator hpop), Fintype.card_fin]
  constructor
  · rintro ⟨hL, _⟩
    have hrank : M.rank = n := by
      have h1 := congrArg (fun S : Submodule ℝ (Fin N → ℝ) ↦ Module.finrank ℝ S) hL
      change (modularMeanMatrix pop M).rank = _ at h1
      rwa [hfin, (rank_modularMeanMatrix hpop M).1] at h1
    have hker := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
    change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = n at hker
    have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
    exact Matrix.linearIndependent_col_iff_isUnit.mp (Matrix.mulVec_injective_iff.mp
      (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)))
  · intro hM
    have hrankW : (modularMeanMatrix pop M).rank = n := by
      rw [(rank_modularMeanMatrix hpop M).1, Matrix.rank_of_isUnit M hM, Fintype.card_fin]
    have hrankWt : (modularMeanMatrix pop M)ᵀ.rank = n := by rw [Matrix.rank_transpose, hrankW]
    refine ⟨Submodule.eq_of_le_of_finrank_eq (range_modularMeanMatrix_le_span pop M) ?_,
      Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
    · change (modularMeanMatrix pop M).rank = _; rw [hrankW, hfin]
    · rw [transpose_modularMeanMatrix]; exact range_modularMeanMatrix_le_span pop Mᵀ
    · change (modularMeanMatrix pop M)ᵀ.rank = _; rw [hrankWt, hfin]

/-- Every modular block-constant matrix with invertible block-mean matrix `M` is EP. -/
theorem modularMeanMatrix_isEP_of_isUnit {N n : ℕ} {pop : Fin N → Fin n}
    (hpop : ∀ a, (pop ⁻¹' {a}).Nonempty) {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    (modularMeanMatrix pop M).IsEP := by
  rw [isEP_modularMeanMatrix_iff hpop]
  exact (((isUnit_popScaleDiag hpop).mul hM).mul (isUnit_popScaleDiag hpop)).isEP

private lemma fin2_modular_nonEP_props :
    let M : Matrix (Fin 2) (Fin 2) ℝ := fin2Matrix 1 (-1) 1 (-1)
    modularMeanMatrix id M ≠ 0 ∧ HasSpectralStabilityMargin (modularMeanMatrix id M) 1 ∧
      ¬ (modularMeanMatrix id M).IsEP := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := fin2Matrix 1 (-1) 1 (-1)
  have hW_eq : modularMeanMatrix id M = M := by ext i j; rfl
  have hne0 : modularMeanMatrix id M ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [M, modularMeanMatrix_apply, fin2Matrix_apply] at h00
  have hM2 : M * M = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hmargin : HasSpectralStabilityMargin (modularMeanMatrix id M) 1 := by
    rw [hW_eq, hasSpectralStabilityMargin_iff]
    refine ⟨one_pos, fun μ hμ ↦ ?_⟩
    obtain ⟨v, hv, hMv⟩ := (aeval_charpoly_eq_zero_iff_mulVec M μ).mp hμ
    have hM2C : (M.map (algebraMap ℝ ℂ)) * (M.map (algebraMap ℝ ℂ)) = 0 := by
      rw [← RingHom.mapMatrix_apply, ← map_mul, RingHom.mapMatrix_apply, hM2]
      ext i j; simp
    have hmu2 : (μ ^ 2) • v = 0 := by
      have h1 := congrArg (M.map (algebraMap ℝ ℂ) *ᵥ ·) hMv
      rw [Matrix.mulVec_mulVec, hM2C, Matrix.zero_mulVec, Matrix.mulVec_smul, hMv, smul_smul,
        ← sq] at h1
      exact h1.symm
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hμ0 : μ = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (congrFun hmu2 i₀)).resolve_right hi₀)
    rw [hμ0]; norm_num
  refine ⟨hne0, hmargin, fun hEP ↦ ?_⟩
  rw [hW_eq, Matrix.isEP_iff_range_eq_range_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hEP
  have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ LinearMap.range M.mulVecLin := by
    refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_⟩
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]
  rw [hEP] at hmem
  rcases hmem with ⟨v, hv⟩
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
  linarith

/-- Hurwitz-stable singular `M` counterexample: `M = fin2Matrix 1 (-1) 1 (-1)` is nonzero with
`M ^ 2 = 0`, `HasSpectralStabilityMargin W₀ 1`, `(W₀ - 1).IsHurwitzStable`, and `¬ W₀.IsEP`. -/
theorem exists_not_isEP_modularMeanMatrix :
    ∃ (N n : ℕ) (pop : Fin N → Fin n) (M : Matrix (Fin n) (Fin n) ℝ),
      (∀ a, (pop ⁻¹' {a}).Nonempty) ∧ modularMeanMatrix pop M ≠ 0 ∧
        HasSpectralStabilityMargin (modularMeanMatrix pop M) 1 ∧
        (modularMeanMatrix pop M - 1).IsHurwitzStable ∧ ¬ (modularMeanMatrix pop M).IsEP :=
  let ⟨hne0, hmargin, hnep⟩ := fin2_modular_nonEP_props
  ⟨2, 2, id, fin2Matrix 1 (-1) 1 (-1), fun a ↦ ⟨a, rfl⟩,
    hne0, hmargin, hmargin.isHurwitzStable_sub_one, hnep⟩

/-- **Dale's Law** for a 2-population excitatory (`0`) / inhibitory (`1`) assignment. -/
def IsDalesLaw {N : ℕ} (pop : Fin N → Fin 2) (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, (pop j = 0 → 0 ≤ W i j) ∧ (pop j = 1 → W i j ≤ 0)
/-- Definitional expansion of `IsDalesLaw`. -/
theorem isDalesLaw_def {N : ℕ} (pop : Fin N → Fin 2) (W : Matrix (Fin N) (Fin N) ℝ) :
    IsDalesLaw pop W ↔ ∀ i j : Fin N, (pop j = 0 → 0 ≤ W i j) ∧ (pop j = 1 → W i j ≤ 0) :=
  Iff.rfl
/-- Characterization of `IsDalesLaw`. -/
@[simp, grind =] theorem isDalesLaw_iff {N : ℕ} {pop : Fin N → Fin 2}
    {W : Matrix (Fin N) (Fin N) ℝ} :
    IsDalesLaw pop W ↔ ∀ i j : Fin N, (pop j = 0 → 0 ≤ W i j) ∧ (pop j = 1 → W i j ≤ 0) :=
  Iff.rfl

/-- Excitatory submatrix `W_E` retaining columns with `pop j = 0`. -/
def daleExcitatoryPart {N : ℕ} (pop : Fin N → Fin 2) (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ if pop j = 0 then W i j else 0
/-- Definitional expansion of `daleExcitatoryPart`. -/
theorem daleExcitatoryPart_def {N : ℕ} (pop : Fin N → Fin 2) (W : Matrix (Fin N) (Fin N) ℝ) :
    daleExcitatoryPart pop W = Matrix.of fun i j ↦ if pop j = 0 then W i j else 0 := rfl
/-- Entrywise evaluation of `daleExcitatoryPart`. -/
@[simp, grind =] theorem daleExcitatoryPart_apply {N : ℕ} (pop : Fin N → Fin 2)
    (W : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    daleExcitatoryPart pop W i j = if pop j = 0 then W i j else 0 := rfl

/-- Inhibitory submatrix `W_I` retaining columns with `pop j = 1`. -/
def daleInhibitoryPart {N : ℕ} (pop : Fin N → Fin 2) (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ if pop j = 1 then W i j else 0
/-- Definitional expansion of `daleInhibitoryPart`. -/
theorem daleInhibitoryPart_def {N : ℕ} (pop : Fin N → Fin 2) (W : Matrix (Fin N) (Fin N) ℝ) :
    daleInhibitoryPart pop W = Matrix.of fun i j ↦ if pop j = 1 then W i j else 0 := rfl
/-- Entrywise evaluation of `daleInhibitoryPart`. -/
@[simp, grind =] theorem daleInhibitoryPart_apply {N : ℕ} (pop : Fin N → Fin 2)
    (W : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    daleInhibitoryPart pop W i j = if pop j = 1 then W i j else 0 := rfl

/-- Exact decomposition `W_E + W_I = W` for any 2-population assignment `pop : Fin N → Fin 2`. -/
@[simp] theorem daleExcitatoryPart_add_daleInhibitoryPart {N : ℕ} (pop : Fin N → Fin 2)
    (W : Matrix (Fin N) (Fin N) ℝ) : daleExcitatoryPart pop W + daleInhibitoryPart pop W = W := by
  ext i j; simp only [Matrix.add_apply, daleExcitatoryPart_apply, daleInhibitoryPart_apply]
  rcases (by omega : (pop j : ℕ) = 0 ∨ (pop j : ℕ) = 1) with h | h
  · have hj0 : pop j = 0 := Fin.ext (by simpa using h)
    simp [hj0]
  · have hj1 : pop j = 1 := Fin.ext (by simpa using h)
    simp [hj1]

/-- Under Dale's Law, every entry of `daleExcitatoryPart pop W` is nonnegative. -/
theorem IsDalesLaw.excitatory_nonneg {N : ℕ} {pop : Fin N → Fin 2}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsDalesLaw pop W) (i j : Fin N) :
    0 ≤ daleExcitatoryPart pop W i j := by
  simp only [daleExcitatoryPart_apply]; split_ifs with h
  · exact (hW i j).1 h
  · exact le_rfl

/-- Under Dale's Law, every entry of `daleInhibitoryPart pop W` is nonpositive. -/
theorem IsDalesLaw.inhibitory_nonpos {N : ℕ} {pop : Fin N → Fin 2}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsDalesLaw pop W) (i j : Fin N) :
    daleInhibitoryPart pop W i j ≤ 0 := by
  simp only [daleInhibitoryPart_apply]; split_ifs with h
  · exact (hW i j).2 h
  · exact le_rfl

/-- A 2-population modular mean matrix satisfies Dale's Law when `M a 0 ≥ 0` and `M a 1 ≤ 0`. -/
theorem isDalesLaw_modularMeanMatrix {N : ℕ} (pop : Fin N → Fin 2)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hE : ∀ a, 0 ≤ M a 0) (hI : ∀ a, M a 1 ≤ 0) :
    IsDalesLaw pop (modularMeanMatrix pop M) := fun i j ↦
  ⟨fun h0 ↦ by simp [h0, hE], fun h1 ↦ by simp [h1, hI]⟩

/-- Hurwitz-stable, Dale-compliant modular non-EP witness with `M = fin2Matrix 1 (-1) 1 (-1)`. -/
theorem exists_stable_dale_not_isEP_modularMeanMatrix :
    ∃ (N : ℕ) (pop : Fin N → Fin 2) (M : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ a, (pop ⁻¹' {a}).Nonempty) ∧ modularMeanMatrix pop M ≠ 0 ∧
        IsDalesLaw pop (modularMeanMatrix pop M) ∧
        HasSpectralStabilityMargin (modularMeanMatrix pop M) 1 ∧
        (modularMeanMatrix pop M - 1).IsHurwitzStable ∧
        ¬ (modularMeanMatrix pop M).IsEP :=
  let ⟨hne0, hmargin, hnep⟩ := fin2_modular_nonEP_props
  ⟨2, id, fin2Matrix 1 (-1) 1 (-1), fun a ↦ ⟨a, rfl⟩, hne0,
    isDalesLaw_modularMeanMatrix id (fun a ↦ by fin_cases a <;> simp)
      (fun a ↦ by fin_cases a <;> simp),
    hmargin, hmargin.isHurwitzStable_sub_one, hnep⟩

/-- Ordered 2-population assignment: first `N_e` indices in `0`, remaining `N_i` in `1`. -/
def orderedPop (N_e N_i : ℕ) : Fin (N_e + N_i) → Fin 2 :=
  fun i ↦ if (i : ℕ) < N_e then 0 else 1
/-- Definitional expansion of `orderedPop`. -/
theorem orderedPop_def (N_e N_i : ℕ) :
    orderedPop N_e N_i = fun i : Fin (N_e + N_i) ↦ if (i : ℕ) < N_e then 0 else 1 := rfl
/-- Evaluation of `orderedPop`. -/
@[simp, grind =] theorem orderedPop_apply (N_e N_i : ℕ) (i : Fin (N_e + N_i)) :
    orderedPop N_e N_i i = if (i : ℕ) < N_e then 0 else 1 := rfl
/-- When `0 < N_e` and `0 < N_i`, both populations of `orderedPop N_e N_i` are nonempty. -/
theorem orderedPop_nonempty {N_e N_i : ℕ} (he : 0 < N_e) (hi : 0 < N_i) :
    ∀ a : Fin 2, (orderedPop N_e N_i ⁻¹' {a}).Nonempty := fun a ↦ by
  fin_cases a
  · exact ⟨⟨0, by omega⟩, by simp [orderedPop_apply, he]⟩
  · exact ⟨⟨N_e, by omega⟩, by simp [orderedPop_apply]⟩

/-- **Steady-state E/I and external cancellation**: projecting `W_E z + W_I z + x = z`
onto each indicator `1ₐ` gives exact E/I/external cancellation, with signed E/I projections when
`0 ≤ z` and `W` obeys Dale's Law. -/
theorem daleBalance_steadyState_dotProduct {N : ℕ} (pop : Fin N → Fin 2)
    {W : Matrix (Fin N) (Fin N) ℝ} (z x : Fin N → ℝ) (hss : z = W *ᵥ z + x) (a : Fin 2) :
    (popIndicator pop a ⬝ᵥ (daleExcitatoryPart pop W *ᵥ z) +
        popIndicator pop a ⬝ᵥ (daleInhibitoryPart pop W *ᵥ z) +
        popIndicator pop a ⬝ᵥ x = popIndicator pop a ⬝ᵥ z) ∧
      (IsDalesLaw pop W → (∀ i, 0 ≤ z i) →
        0 ≤ popIndicator pop a ⬝ᵥ (daleExcitatoryPart pop W *ᵥ z) ∧
        popIndicator pop a ⬝ᵥ (daleInhibitoryPart pop W *ᵥ z) ≤ 0) := by
  have hdecomp : daleExcitatoryPart pop W *ᵥ z + daleInhibitoryPart pop W *ᵥ z + x = z := by
    rw [← Matrix.add_mulVec, daleExcitatoryPart_add_daleInhibitoryPart]; exact hss.symm
  refine ⟨by rw [← dotProduct_add, ← dotProduct_add, hdecomp], fun hDale hz ↦ ⟨?_, ?_⟩⟩
  · refine Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by simp only [popIndicator_apply]; split_ifs <;> norm_num) ?_
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hDale.excitatory_nonneg i j) (hz j)
  · refine Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos
        (by simp only [popIndicator_apply]; split_ifs <;> norm_num) ?_
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonpos_of_nonneg (hDale.inhibitory_nonpos i j) (hz j)

end BiasedAndModular
end Papers.arxiv_2504_13727
