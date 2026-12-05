module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES

import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Optimization.Convex.WeightedInverse

/-!
# Weighted Metrics, Linear Preconditioning, and Practical SGD Preconditioners

Formalizes weighted inner-product bridges, linear-system preconditioning and condition-number
preliminaries (`\label{appendix:preconditioning}`), and structural positivity properties of
practical SGD preconditioners (`\label{sec:precond}`, `\label{appendix:preconditioner}`) for
`Papers.«arxiv-2511.19716»` on canonical `PaperLib` matrix carriers:

1. **Weighted inner-product and norm bridges**: `weightedInner_comm`,
   `weightedInner_self_eq_weightedNorm_sq`, `weightedInner_nonneg`,
   `abs_weightedInner_le_weightedNorm_mul`, `weightedInner_toEuclideanLin_inv_right`, and
   `weightedInner_toEuclideanLin_inv_self` (via `Matrix.weightedNorm_toEuclideanLin_inv_eq`).
2. **Preconditioning and condition number (`\label{appendix:preconditioning}`)**:
   `l2CondNumber_eq_maxEigenvalue_div_minEigenvalue`, conjugate-gradient contraction factor
   bounds `cg_contraction_factor_nonneg`, `cg_contraction_factor_lt_one`,
   `cg_contraction_factor_le_of_le`, `tendsto_cg_contraction_factor_atTop`, left/right/split
   preconditioning equivalences, and `isSymm_split_precond`.
3. **Practical preconditioners (`\label{sec:precond}`, `\label{appendix:preconditioner}`)**:
   `diagAdaPrecond` (`posDef_diagAdaPrecond`), `empiricalFIM` (`isSymm_empiricalFIM`,
   `posSemidef_empiricalFIM`, `trace_empiricalFIM`), and `gaussNewtonMatrix`
   (`isSymm_gaussNewtonMatrix`, `posSemidef_gaussNewtonMatrix`,
   `posDef_gaussNewtonMatrix_of_exists`).

All declarations are proved in Lean with standard Lean axioms.

## Main declarations

- `weightedInner_comm`, `weightedInner_self_eq_weightedNorm_sq`, `weightedInner_nonneg`,
  `abs_weightedInner_le_weightedNorm_mul`, `weightedInner_toEuclideanLin_inv_right`,
  `weightedInner_toEuclideanLin_inv_self`.
- `l2CondNumber_eq_maxEigenvalue_div_minEigenvalue`, `cg_contraction_factor_nonneg`,
  `cg_contraction_factor_lt_one`, `cg_contraction_factor_le_of_le`,
  `tendsto_cg_contraction_factor_atTop`, `toEuclideanLin_eq_iff_left_precond`,
  `toEuclideanLin_eq_iff_right_precond`, `toEuclideanLin_eq_iff_split_precond`,
  `isSymm_split_precond`.
- `diagAdaPrecond`, `posDef_diagAdaPrecond`, `empiricalFIM`, `posSemidef_empiricalFIM`,
  `trace_empiricalFIM`, `gaussNewtonMatrix`, `posSemidef_gaussNewtonMatrix`,
  `posDef_gaussNewtonMatrix_of_exists`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{appendix:preconditioning}` (lines 1023–1058):
  `l2CondNumber_eq_maxEigenvalue_div_minEigenvalue`, `cg_contraction_factor_lt_one`,
  `tendsto_cg_contraction_factor_atTop`, `toEuclideanLin_eq_iff_left_precond`,
  `toEuclideanLin_eq_iff_right_precond`, `toEuclideanLin_eq_iff_split_precond`,
  `isSymm_split_precond`.
- `\label{sec:precond}`, `\label{appendix:preconditioner}` (lines 637–669, 1063–1097):
  `diagAdaPrecond`, `posDef_diagAdaPrecond`, `empiricalFIM`, `posSemidef_empiricalFIM`,
  `gaussNewtonMatrix`, `posSemidef_gaussNewtonMatrix`, `posDef_gaussNewtonMatrix_of_exists`.

-/

public section

namespace Papers.arxiv_2511_19716

open Filter InnerProductSpace
open scoped Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Weighted Inner-Product and Norm Bridges -/

section WeightedInnerBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry of `Matrix.weightedInner` when the weight matrix `M` is symmetric. -/
theorem weightedInner_comm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : EuclideanSpace ℝ ι) :
    M.weightedInner x y = M.weightedInner y x := by
  simpa only [star_trivial] using
    Matrix.weightedInner_conj_symm (Matrix.isHermitian_iff_isSymm.mpr hM) x y

/-- For positive-semidefinite `M`, `M.weightedInner x x = Matrix.weightedNorm M x ^ 2`. -/
theorem weightedInner_self_eq_weightedNorm_sq {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    M.weightedInner x x = Matrix.weightedNorm M x ^ 2 := by
  rw [Matrix.weightedInner_def, Matrix.weightedNorm_sq_of_posSemidef hM]

/-- Nonnegativity of `M.weightedInner x x` for positive-semidefinite `M`. -/
theorem weightedInner_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ M.weightedInner x x := by
  rw [weightedInner_self_eq_weightedNorm_sq hM]; exact sq_nonneg _

/-- Cauchy–Schwarz inequality for `Matrix.weightedInner` and `Matrix.weightedNorm` when
`M.PosSemidef`. -/
theorem abs_weightedInner_le_weightedNorm_mul {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x y : EuclideanSpace ℝ ι) :
    |M.weightedInner x y| ≤ Matrix.weightedNorm M x * Matrix.weightedNorm M y := by
  have hS : (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self M hM.nonneg]
  have hinner : M.weightedInner x y =
      ⟪(CFC.sqrt M).toEuclideanLin x, (CFC.sqrt M).toEuclideanLin y⟫_ℝ :=
    Matrix.weightedInner_eq_inner_conjTranspose_mul_self hS.symm x y
  rw [hinner, Matrix.weightedNorm_eq_norm_sqrt hM, Matrix.weightedNorm_eq_norm_sqrt hM]
  exact abs_real_inner_le_norm _ _

private lemma toEuclideanLin_inv_cancel {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (y : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin y) = y := by
  rw [← Matrix.mul_toEuclideanLin_apply,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Cancellation `M.weightedInner x (M⁻¹.toEuclideanLin y) = ⟪x, y⟫_ℝ` for invertible `M`. -/
theorem weightedInner_toEuclideanLin_inv_right {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (x y : EuclideanSpace ℝ ι) :
    M.weightedInner x (M⁻¹.toEuclideanLin y) = ⟪x, y⟫_ℝ := by
  rw [Matrix.weightedInner_def, toEuclideanLin_inv_cancel hM]

/-- Dual-metric weighted inner-product identity for the preconditioned direction `M⁻¹ g`. -/
theorem weightedInner_toEuclideanLin_inv_self {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (g : EuclideanSpace ℝ ι) :
    M.weightedInner (M⁻¹.toEuclideanLin g) (M⁻¹.toEuclideanLin g) =
      Matrix.weightedNorm M⁻¹ g ^ 2 := by
  rw [weightedInner_self_eq_weightedNorm_sq hM.posSemidef,
    Matrix.weightedNorm_toEuclideanLin_inv_eq hM]

end WeightedInnerBridges

/-! ### 2. Condition Number, CG Contraction Rate, and Linear Preconditioning -/

section PreconditioningAndConditionNumber

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a positive-definite real matrix `A` on a nonempty index type,
`A.l2CondNumber = λ_max(A) / λ_min(A)`. -/
theorem l2CondNumber_eq_maxEigenvalue_div_minEigenvalue [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) :
    A.l2CondNumber = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  rw [Matrix.l2CondNumber_def]; exact hA.l2_opNorm_mul_l2_opNorm_inv

/-- Nonnegativity of the conjugate-gradient contraction factor `(√κ - 1) / (√κ + 1)` when
`1 ≤ κ`. -/
theorem cg_contraction_factor_nonneg {κ : ℝ} (hκ : 1 ≤ κ) :
    0 ≤ (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by
  have hsqrt : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr hκ
  exact div_nonneg (sub_nonneg.mpr hsqrt) (by linarith)

/-- Strict contraction `(√κ - 1) / (√κ + 1) < 1` for every condition number `1 ≤ κ`. -/
theorem cg_contraction_factor_lt_one {κ : ℝ} (hκ : 1 ≤ κ) :
    (Real.sqrt κ - 1) / (Real.sqrt κ + 1) < 1 := by
  have hsqrt : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr hκ
  have hpos : 0 < Real.sqrt κ + 1 := by linarith
  exact (div_lt_one hpos).mpr (by linarith)

/-- Monotonicity of the conjugate-gradient contraction factor `(√κ - 1) / (√κ + 1)` on
`[1, ∞)`. -/
theorem cg_contraction_factor_le_of_le {κ₁ κ₂ : ℝ} (hκ₁ : 1 ≤ κ₁) (hle : κ₁ ≤ κ₂) :
    (Real.sqrt κ₁ - 1) / (Real.sqrt κ₁ + 1) ≤ (Real.sqrt κ₂ - 1) / (Real.sqrt κ₂ + 1) := by
  have hs1 : 0 < Real.sqrt κ₁ + 1 := by linarith [Real.one_le_sqrt.mpr hκ₁]
  have hs2 : 0 < Real.sqrt κ₂ + 1 := by linarith [Real.one_le_sqrt.mpr (hκ₁.trans hle)]
  have hsqrt : Real.sqrt κ₁ ≤ Real.sqrt κ₂ := Real.sqrt_le_sqrt hle
  rw [div_le_div_iff₀ hs1 hs2]
  nlinarith

/-- Slowdown limit: as the condition number `κ → ∞`, the conjugate-gradient contraction factor
`(√κ - 1) / (√κ + 1)` tends to `1`. -/
theorem tendsto_cg_contraction_factor_atTop :
    Tendsto (fun κ : ℝ ↦ (Real.sqrt κ - 1) / (Real.sqrt κ + 1)) atTop (nhds 1) := by
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
      (Real.le_sqrt_of_sq_le hx).trans' (le_max_left b 0)⟩
  have hinv : Tendsto (fun κ : ℝ ↦ 2 / (Real.sqrt κ + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hsqrt.atTop_add tendsto_const_nhds)
  have heq : (fun κ : ℝ ↦ (Real.sqrt κ - 1) / (Real.sqrt κ + 1)) =ᶠ[atTop]
      fun κ : ℝ ↦ 1 - 2 / (Real.sqrt κ + 1) := by
    refine Filter.eventually_atTop.mpr ⟨0, fun κ _ ↦ ?_⟩
    have hpos : Real.sqrt κ + 1 ≠ 0 := by linarith [Real.sqrt_nonneg κ]
    field_simp [hpos]
    ring
  refine Tendsto.congr' heq.symm ?_
  simpa only [sub_zero] using tendsto_const_nhds.sub hinv

/-- Equivalence between `A x = b` and the left-preconditioned system `M⁻¹ (A x - b) = 0`. -/
theorem toEuclideanLin_eq_iff_left_precond {M A : Matrix ι ι ℝ} (hM : IsUnit M)
    {x b : EuclideanSpace ℝ ι} :
    A.toEuclideanLin x = b ↔ M⁻¹.toEuclideanLin (A.toEuclideanLin x - b) = 0 := by
  refine ⟨fun h ↦ by rw [h, sub_self, map_zero], fun h ↦ sub_eq_zero.mp ?_⟩
  have hmul : M.toEuclideanLin (M⁻¹.toEuclideanLin (A.toEuclideanLin x - b)) = 0 := by
    rw [h, map_zero]
  rwa [toEuclideanLin_inv_cancel hM] at hmul

/-- Equivalence between `A x = b` and the right-preconditioned system `(A * M⁻¹) (M x) = b`. -/
theorem toEuclideanLin_eq_iff_right_precond {M A : Matrix ι ι ℝ} (hM : IsUnit M)
    {x b : EuclideanSpace ℝ ι} :
    A.toEuclideanLin x = b ↔ (A * M⁻¹).toEuclideanLin (M.toEuclideanLin x) = b := by
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.mul_one]

/-- Equivalence between `A x = b` and the split-preconditioned system
`(N * A * M⁻¹) (M x) = N b`. -/
theorem toEuclideanLin_eq_iff_split_precond {M N A : Matrix ι ι ℝ} (hM : IsUnit M)
    (hN : IsUnit N) {x b : EuclideanSpace ℝ ι} :
    A.toEuclideanLin x = b ↔
      (N * A * M⁻¹).toEuclideanLin (M.toEuclideanLin x) = N.toEuclideanLin b := by
  have hR : (A * M⁻¹).toEuclideanLin (M.toEuclideanLin x) = A.toEuclideanLin x := by
    rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.mul_one]
  rw [Matrix.mul_assoc N A M⁻¹, Matrix.mul_toEuclideanLin_apply N (A * M⁻¹), hR]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hcancel : ∀ v : EuclideanSpace ℝ ι, N⁻¹.toEuclideanLin (N.toEuclideanLin v) = v := by
    intro v
    rw [← Matrix.mul_toEuclideanLin_apply,
      Matrix.nonsing_inv_mul N ((Matrix.isUnit_iff_isUnit_det N).mp hN),
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  simpa only [hcancel] using congr_arg N⁻¹.toEuclideanLin h

/-- Symmetry preservation under split preconditioning: if `A.IsSymm` and `Nᵀ = M⁻¹`, then
`(N * A * M⁻¹).IsSymm`. -/
theorem isSymm_split_precond {A M N : Matrix ι ι ℝ} (hA : A.IsSymm) (hNM : Nᵀ = M⁻¹) :
    (N * A * M⁻¹).IsSymm := by
  have hMinv : (M⁻¹)ᵀ = N := by rw [← hNM, Matrix.transpose_transpose]
  change (N * A * M⁻¹)ᵀ = N * A * M⁻¹
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hMinv, hA.eq, hNM, Matrix.mul_assoc]

end PreconditioningAndConditionNumber

/-! ### 3. Practical Preconditioners for SGD -/

section PracticalPreconditioners

/-- Diagonal adaptive preconditioner `diag(√s + eps)` modeling AdaGrad, RMSProp, and Adam
preconditioners. -/
noncomputable def diagAdaPrecond {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (eps : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (s i) + eps

/-- Definitional expansion of `diagAdaPrecond`. -/
theorem diagAdaPrecond_def {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (eps : ℝ) :
    diagAdaPrecond s eps = Matrix.diagonal fun i ↦ Real.sqrt (s i) + eps := by rfl

/-- Entrywise evaluation of `diagAdaPrecond`. -/
@[simp, grind =] theorem diagAdaPrecond_apply {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (eps : ℝ)
    (i j : ι) :
    diagAdaPrecond s eps i j = if i = j then Real.sqrt (s i) + eps else 0 := by
  simp [diagAdaPrecond_def, Matrix.diagonal_apply]

/-- Every diagonal adaptive preconditioner `diagAdaPrecond s eps` is symmetric. -/
theorem isSymm_diagAdaPrecond {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (eps : ℝ) :
    (diagAdaPrecond s eps).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Positive definiteness of `diagAdaPrecond s eps` when `∀ i, 0 ≤ s i` and `0 < eps`. -/
theorem posDef_diagAdaPrecond {ι : Type*} [DecidableEq ι] {s : ι → ℝ} {eps : ℝ}
    (hs : ∀ i, 0 ≤ s i) (heps : 0 < eps) :
    (diagAdaPrecond s eps).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  have hnonneg : 0 ≤ Real.sqrt (s i) := Real.sqrt_zero ▸ Real.sqrt_le_sqrt (hs i)
  linarith

/-- Empirical Fisher Information Matrix `(B.card : ℝ)⁻¹ • ∑ x ∈ B, g(x) g(x)ᵀ` over a finite
mini-batch `B : Finset α`. -/
noncomputable def empiricalFIM {α ι : Type*} (B : Finset α) (g : α → EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  ((B.card : ℝ)⁻¹) • ∑ x ∈ B, Matrix.vecMulVec (g x).ofLp (g x).ofLp

/-- Definitional expansion of `empiricalFIM`. -/
theorem empiricalFIM_def {α ι : Type*} (B : Finset α) (g : α → EuclideanSpace ℝ ι) :
    empiricalFIM B g = ((B.card : ℝ)⁻¹) • ∑ x ∈ B, Matrix.vecMulVec (g x).ofLp (g x).ofLp := by
  rfl

/-- Entrywise evaluation of `empiricalFIM`. -/
@[simp, grind =] theorem empiricalFIM_apply {α ι : Type*} (B : Finset α)
    (g : α → EuclideanSpace ℝ ι) (i j : ι) :
    empiricalFIM B g i j = (B.card : ℝ)⁻¹ * ∑ x ∈ B, (g x).ofLp i * (g x).ofLp j := by
  simp [empiricalFIM_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- On an empty mini-batch `∅`, `empiricalFIM ∅ g` vanishes. -/
@[simp, grind =] theorem empiricalFIM_empty {α ι : Type*} (g : α → EuclideanSpace ℝ ι) :
    empiricalFIM (∅ : Finset α) g = 0 := by
  simp [empiricalFIM_def]

/-- Symmetry of the empirical Fisher Information Matrix `empiricalFIM B g`. -/
theorem isSymm_empiricalFIM {α ι : Type*} (B : Finset α) (g : α → EuclideanSpace ℝ ι) :
    (empiricalFIM B g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, empiricalFIM_apply, mul_comm]

/-- Positive semidefiniteness of `empiricalFIM B g` for every finite mini-batch `B`. -/
theorem posSemidef_empiricalFIM {α ι : Type*} [Finite ι] (B : Finset α)
    (g : α → EuclideanSpace ℝ ι) :
    (empiricalFIM B g).PosSemidef := by
  rw [empiricalFIM_def]
  refine (Matrix.posSemidef_sum B fun x _ ↦ ?_).smul (by positivity)
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (g x).ofLp

/-- Trace identity `tr(empiricalFIM B g) = (B.card : ℝ)⁻¹ * ∑ x ∈ B, ‖g x‖ ^ 2`. -/
theorem trace_empiricalFIM {α ι : Type*} [Fintype ι] (B : Finset α)
    (g : α → EuclideanSpace ℝ ι) :
    (empiricalFIM B g).trace = (B.card : ℝ)⁻¹ * ∑ x ∈ B, ‖g x‖ ^ 2 := by
  rw [empiricalFIM_def, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.trace_vecMulVec, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- Generalized Gauss–Newton matrix `∑ j, (J j)ᵀ * H j * J j` for a composite loss with inner
Jacobians `J j` and outer Hessians `H j`. -/
def gaussNewtonMatrix {κ ι m : Type*} [Fintype κ] [Fintype m]
    (J : κ → Matrix m ι ℝ) (H : κ → Matrix m m ℝ) : Matrix ι ι ℝ :=
  ∑ j : κ, (J j)ᵀ * H j * J j

/-- Definitional expansion of `gaussNewtonMatrix`. -/
theorem gaussNewtonMatrix_def {κ ι m : Type*} [Fintype κ] [Fintype m]
    (J : κ → Matrix m ι ℝ) (H : κ → Matrix m m ℝ) :
    gaussNewtonMatrix J H = ∑ j : κ, (J j)ᵀ * H j * J j := by rfl

/-- Entrywise evaluation of `gaussNewtonMatrix`. -/
@[simp, grind =] theorem gaussNewtonMatrix_apply {κ ι m : Type*} [Fintype κ] [Fintype m]
    (J : κ → Matrix m ι ℝ) (H : κ → Matrix m m ℝ) (i l : ι) :
    gaussNewtonMatrix J H i l = ∑ j : κ, ((J j)ᵀ * H j * J j) i l := by
  simp [gaussNewtonMatrix_def, Matrix.sum_apply]

/-- Symmetry of `gaussNewtonMatrix J H` when every outer Hessian `H j` is symmetric. -/
theorem isSymm_gaussNewtonMatrix {κ ι m : Type*} [Fintype κ] [Fintype m]
    {J : κ → Matrix m ι ℝ} {H : κ → Matrix m m ℝ} (hH : ∀ j, (H j).IsSymm) :
    (gaussNewtonMatrix J H).IsSymm := by
  change (gaussNewtonMatrix J H)ᵀ = gaussNewtonMatrix J H
  rw [gaussNewtonMatrix_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (hH j).eq, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- Positive semidefiniteness of `gaussNewtonMatrix J H` when every outer Hessian `H j` is
positive semidefinite. -/
theorem posSemidef_gaussNewtonMatrix {κ ι m : Type*} [Fintype κ] [Fintype m] [Finite ι]
    {J : κ → Matrix m ι ℝ} {H : κ → Matrix m m ℝ} (hH : ∀ j, (H j).PosSemidef) :
    (gaussNewtonMatrix J H).PosSemidef := by
  rw [gaussNewtonMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hH j).conjTranspose_mul_mul_same (J j)

/-- Positive definiteness of `gaussNewtonMatrix J H` when every outer Hessian `H j` is positive
semidefinite and at least one term `j₀` has `(H j₀).PosDef` with injective `(J j₀).mulVec`. -/
theorem posDef_gaussNewtonMatrix_of_exists {κ ι m : Type*} [Fintype κ] [Fintype m] [Fintype ι]
    {J : κ → Matrix m ι ℝ} {H : κ → Matrix m m ℝ}
    (hH : ∀ j, (H j).PosSemidef)
    (hpd : ∃ j₀ : κ, (H j₀).PosDef ∧ Function.Injective (J j₀).mulVec) :
    (gaussNewtonMatrix J H).PosDef := by
  classical
  obtain ⟨j₀, hHj₀, hJj₀⟩ := hpd
  rw [gaussNewtonMatrix_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hterm : ((J j₀)ᵀ * H j₀ * J j₀).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hHj₀.conjTranspose_mul_mul_same hJj₀
  have hrest : (∑ j ∈ Finset.univ.erase j₀, (J j)ᵀ * H j * J j).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hH j).conjTranspose_mul_mul_same (J j)
  exact hterm.add_posSemidef hrest

end PracticalPreconditioners

end Papers.arxiv_2511_19716
