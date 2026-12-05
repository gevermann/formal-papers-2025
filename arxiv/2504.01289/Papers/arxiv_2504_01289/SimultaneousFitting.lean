module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailong Guo, Haibo Li, "Derivative
   estimation by RKHS regularization for learning dynamics from time-series data",
   arXiv:2504.01289, https://arxiv.org/abs/2504.01289v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hailong Guo and Haibo Li,
"Derivative estimation by RKHS regularization for learning dynamics from time-series data",
arXiv:2504.01289 (v1), https://arxiv.org/abs/2504.01289v1. Original paper copyright (c) 2025
Hailong Guo and Haibo Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2504_01289/README.md.
-/

public import Papers.arxiv_2504_01289.IntegralRepresenter
public import Papers.arxiv_2504_01289.Kernels
public import Papers.arxiv_2504_01289.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Simultaneous Derivative and Trajectory Fitting and L-Curve Spectral Formulas

Formalization of the separable closed-form derivative/trajectory estimators (`\label{vec_v}`,
Eqs. (4.5)–(4.7)) and the L-curve spectral
decomposition and curvature formulas (`\label{estim_lamb}`, Section 4.2, lines 533–585) of
Hailong Guo and Haibo Li, *Derivative
estimation by RKHS regularization for learning dynamics from time-series data*
(`rkhs4dd.tex`, `arXiv:2504.01289v1`).

## Main declarations

* **Separable derivative-estimation coefficient matrix & uniqueness** (`namespace RKHS`):
  `RKHS.derivObsMatrix`, `RKHS.vecCols_derivObsMatrix`, `RKHS.integralBlockGram_eq_kronecker_one`,
  `RKHS.posSemidef_scalarIntegralGram_of_isScalarIdKernel`, `RKHS.derivCoeffMatrix`,
  `RKHS.vecCols_derivCoeffMatrix_eq_kronecker_mulVec`,
  `RKHS.isMinOn_finiteDimRegLoss_vecCols_derivCoeffMatrix`,
  `RKHS.isMinOn_finiteDimRegLoss_integralBlockGram_iff`,
  `RKHS.existsUnique_isMinOn_finiteDimRegLoss_integralBlockGram`,
  `RKHS.derivEstMinimizer_eq_sum_integratedKerFun_of_isScalarIdKernel`,
  `RKHS.derivEstMinimizer_apply_of_isScalarIdKernel`.
* **Simultaneous derivative & trajectory matrix formulas** (`namespace RKHS`):
  `RKHS.derivBasisMatrix`, `RKHS.fittedDerivMatrix`, `RKHS.fittedDerivMatrix_eq_mul`,
  `RKHS.fittedTrajMatrix`, `RKHS.fittedTrajMatrix_eq_add_mul`.
* **L-curve spectral decomposition, Frobenius/trace identities & curvature** (`namespace RKHS`):
  `RKHS.inv_add_smul_one_eq_of_eigendecomp`, `RKHS.derivCoeffMatrix_eq_of_eigendecomp`,
  `RKHS.norm_toLp_integralBlockGram_mulVec_sub_eq_frobenius`,
  `RKHS.dotProduct_integralBlockGram_mulVec_eq_trace`,
  `RKHS.lCurveSignedCurvature`, `RKHS.lCurveSignedCurvature_eq_of_hasDerivAt`.

## Source correspondence

From `rkhs4dd.tex` (Section 4, lines 434–585):
* Eq. (4.5): `RKHS.derivObsMatrix`, `RKHS.derivCoeffMatrix`,
  `RKHS.vecCols_derivCoeffMatrix_eq_kronecker_mulVec`,
  `RKHS.existsUnique_isMinOn_finiteDimRegLoss_integralBlockGram`.
* Eq. (4.6):
  `RKHS.derivEstMinimizer_apply_of_isScalarIdKernel`, `RKHS.derivBasisMatrix`,
  `RKHS.fittedDerivMatrix`, `RKHS.fittedDerivMatrix_eq_mul`.
* Eq. (4.7): `RKHS.fittedTrajMatrix`,
  `RKHS.fittedTrajMatrix_eq_add_mul`.
* Eqs. (4.10)–(4.12) & Algorithm 1 (`\label{estim_lamb}`,
  lines 533–585): `RKHS.inv_add_smul_one_eq_of_eigendecomp`,
  `RKHS.derivCoeffMatrix_eq_of_eigendecomp`,
  `RKHS.norm_toLp_integralBlockGram_mulVec_sub_eq_frobenius`,
  `RKHS.dotProduct_integralBlockGram_mulVec_eq_trace`,
  `RKHS.lCurveSignedCurvature`, `RKHS.lCurveSignedCurvature_eq_of_hasDerivAt`.

## Formalization Notes

None (uses `scalarIntegralGram k hT t` directly and records exact symmetric positive-definiteness
where strict finite-dimensional uniqueness is asserted; see `README.md#formalization-notes` §1 for
Theorem 4.2).
-/

@[expose] public section

noncomputable section

open _root_.RKHS
open scoped _root_.Matrix Kronecker

namespace Papers.arxiv_2504_01289

namespace RKHS

/-! ### 1. Separable Derivative-Estimation Coefficient Matrix -/

section SeparableDerivCoeff

/-- Shifted observation matrix `B = (y₁ - x₀, ..., yₙ - x₀) ∈ ℝ^{d × n}`. -/
def derivObsMatrix {d n : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r i ↦ (y i - x₀).ofLp r

/-- Definitional formula for `RKHS.derivObsMatrix`. -/
theorem derivObsMatrix_def {d n : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    derivObsMatrix x₀ y = Matrix.of fun r i ↦ (y i - x₀).ofLp r := rfl

@[simp, grind =]
theorem derivObsMatrix_apply {d n : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin d) (i : Fin n) :
    derivObsMatrix x₀ y r i = (y i - x₀).ofLp r := rfl

/-- Column-stacking vectorization of `RKHS.derivObsMatrix x₀ y` equals `RKHS.shiftedObsVec x₀ y`. -/
theorem vecCols_derivObsMatrix {d n : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix.vecCols (derivObsMatrix x₀ y) = shiftedObsVec x₀ y := by
  ext ⟨i, r⟩
  simp [Matrix.vecCols_apply, derivObsMatrix_apply, shiftedObsVec_apply]

/-- Closed-form `d × n` derivative-estimation coefficient matrix
`V_λ = B (G₁ + λ I_n)⁻¹ = derivObsMatrix x₀ y * (scalarIntegralGram k hT t + lam • 1)⁻¹`. -/
def derivCoeffMatrix {T : ℝ} (hT : 0 ≤ T)
    (k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ) {d n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (x₀ : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  derivObsMatrix x₀ y * (scalarIntegralGram k hT t + lam • 1)⁻¹

/-- Definitional formula for `RKHS.derivCoeffMatrix`. -/
theorem derivCoeffMatrix_def {T : ℝ} (hT : 0 ≤ T)
    (k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ) {d n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (x₀ : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    derivCoeffMatrix hT k t x₀ y lam =
      derivObsMatrix x₀ y * (scalarIntegralGram k hT t + lam • 1)⁻¹ := rfl

private lemma posDef_add_smul_one {n : ℕ} {G₁ : Matrix (Fin n) (Fin n) ℝ}
    (hG₁ : G₁.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (G₁ + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hG₁ (Matrix.PosDef.one.smul hlam)

private lemma isSymm_inv_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]

/-- Vectorized Kronecker representation (`\label{vec_v}`, Eq. (4.5)): whenever
`scalarIntegralGram k hT t` is symmetric,
`vecCols (derivCoeffMatrix hT k t x₀ y lam) =
  ((scalarIntegralGram k hT t + lam • 1)⁻¹ ⊗ₖ 1) *ᵥ shiftedObsVec x₀ y`. -/
theorem vecCols_derivCoeffMatrix_eq_kronecker_mulVec {T : ℝ} (hT : 0 ≤ T)
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} {d n : ℕ}
    {t : Fin n → Set.Icc (0 : ℝ) T} (hSymm : (scalarIntegralGram k hT t).IsSymm)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam) =
      ((scalarIntegralGram k hT t + lam • 1)⁻¹ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        shiftedObsVec x₀ y := by
  have hA : (scalarIntegralGram k hT t + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.IsSymm :=
    isSymm_inv_of_isSymm (hSymm.add (Matrix.isSymm_one.smul lam))
  rw [← vecCols_derivObsMatrix x₀ y, Matrix.kronecker_one_mulVec_vecCols hA,
    derivCoeffMatrix_def]

private lemma finiteDimRegLoss_eq_add_of_normal_eq {m : Type*} [Fintype m]
    {G : Matrix m m ℝ} (hSymm : G.IsSymm) {b : m → ℝ} {lam : ℝ} {v₀ : m → ℝ}
    (hnorm : G *ᵥ v₀ + lam • v₀ = b) (v : m → ℝ) :
    finiteDimRegLoss G b lam v =
      finiteDimRegLoss G b lam v₀ + ‖WithLp.toLp 2 (G *ᵥ (v - v₀))‖ ^ 2 +
        lam * ((v - v₀) ⬝ᵥ (G *ᵥ (v - v₀))) := by
  set w : m → ℝ := v - v₀
  have hv : v = v₀ + w := (add_sub_cancel v₀ v).symm
  have hres₀ : G *ᵥ v₀ - b = -(lam • v₀) := by
    ext i
    have hi := congrFun hnorm i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply] at hi ⊢
    linarith
  have hres : G *ᵥ v - b = (G *ᵥ v₀ - b) + G *ᵥ w := by rw [hv, Matrix.mulVec_add]; abel
  have hsym_dot : w ⬝ᵥ (G *ᵥ v₀) = v₀ ⬝ᵥ (G *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]
  have hnorm_sq : ∀ x : m → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
  have hcross : (G *ᵥ v₀ - b) ⬝ᵥ (G *ᵥ w) = -(lam * (v₀ ⬝ᵥ (G *ᵥ w))) := by
    rw [hres₀, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  have hquad : (v₀ + w) ⬝ᵥ (G *ᵥ v₀ + G *ᵥ w) =
      v₀ ⬝ᵥ (G *ᵥ v₀) + 2 * (v₀ ⬝ᵥ (G *ᵥ w)) + w ⬝ᵥ (G *ᵥ w) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hsym_dot]; ring
  rw [finiteDimRegLoss_def, finiteDimRegLoss_def, hnorm_sq, hnorm_sq, hnorm_sq, hres, hv,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (G *ᵥ w) (G *ᵥ v₀ - b), hcross, hquad]
  ring

end SeparableDerivCoeff

section SeparableIntegralBlock

variable {d n : ℕ} {T : ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))]

/-- When `H` has separable kernel `K(s, u) = k(s, u) • id`, `integralBlockGram H hT t` factors as
`scalarIntegralGram k hT t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)`. -/
theorem integralBlockGram_eq_kronecker_one
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hT : 0 ≤ T) (t : Fin n → Set.Icc (0 : ℝ) T) :
    integralBlockGram H hT t =
      scalarIntegralGram k hT t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [integralBlockGram_apply, _root_.Matrix.kroneckerMap_apply, scalarIntegralGram_apply,
    _root_.Matrix.one_apply]
  have hker : ∀ u v : ℝ,
      (kernel H (Set.projIcc 0 T hT u) (Set.projIcc 0 T hT v)
        (EuclideanSpace.single s 1)).ofLp r =
      k (Set.projIcc 0 T hT u) (Set.projIcc 0 T hT v) * (if r = s then 1 else 0) := by
    intro u v
    rw [(isScalarIdKernel_iff H k).mp hk]
    simp [PiLp.single_apply]
  simp_rw [hker, intervalIntegral.integral_mul_const]

/-- For a separable `ℝ^d`-valued RKHS with continuous kernel and `0 < d`,
`scalarIntegralGram k hT t` is positive semidefinite. -/
theorem posSemidef_scalarIntegralGram_of_isScalarIdKernel
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hd : 0 < d) (hT : 0 ≤ T) (t : Fin n → Set.Icc (0 : ℝ) T) :
    (scalarIntegralGram k hT t).PosSemidef := by
  rw [← posSemidef_kronecker_one_iff hd, ← integralBlockGram_eq_kronecker_one hk hT t]
  exact posSemidef_integralBlockGram hK hT t

private lemma integralBlockGram_normal_eq_vecCols
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hT : 0 ≤ T) {t : Fin n → Set.Icc (0 : ℝ) T}
    (hG₁ : (scalarIntegralGram k hT t).PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    integralBlockGram H hT t *ᵥ Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam) +
        lam • Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam) =
      shiftedObsVec x₀ y := by
  set G₁ := scalarIntegralGram k hT t
  set A := G₁ + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hInv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp (posDef_add_smul_one hG₁ hlam).isUnit)
  rw [integralBlockGram_eq_kronecker_one hk hT t,
    Matrix.kronecker_one_mulVec_vecCols hG₁.isHermitian.isSymm, derivCoeffMatrix_def,
    ← vecCols_derivObsMatrix x₀ y, ← Matrix.vecColsLinearEquiv_apply,
    ← Matrix.vecColsLinearEquiv_apply, ← Matrix.vecColsLinearEquiv_apply, ← map_smul, ← map_add]
  congr 1
  calc
    derivObsMatrix x₀ y * A⁻¹ * G₁ + lam • (derivObsMatrix x₀ y * A⁻¹)
      = derivObsMatrix x₀ y * A⁻¹ * (G₁ + lam • 1) := by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    _ = derivObsMatrix x₀ y * (A⁻¹ * A) := Matrix.mul_assoc _ _ _
    _ = derivObsMatrix x₀ y := by rw [hInv, Matrix.mul_one]

/-- When `kernel H` is continuous, `IsScalarIdKernel H k`, `(scalarIntegralGram k hT t).PosSemidef`,
and `0 < lam`, `vecCols (derivCoeffMatrix hT k t x₀ y lam)` minimizes
`finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam` on `Set.univ`. -/
theorem isMinOn_finiteDimRegLoss_vecCols_derivCoeffMatrix
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hT : 0 ≤ T) {t : Fin n → Set.Icc (0 : ℝ) T}
    (hG₁ : (scalarIntegralGram k hT t).PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam) Set.univ
      (Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam)) := by
  set G := integralBlockGram H hT t
  set v₀ := Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam)
  have hG_psd : G.PosSemidef := posSemidef_integralBlockGram hK hT t
  have hnorm := integralBlockGram_normal_eq_vecCols hk hT hG₁ x₀ y hlam
  rw [isMinOn_univ_iff]
  intro v
  rw [finiteDimRegLoss_eq_add_of_normal_eq hG_psd.isHermitian.isSymm hnorm v]
  have h1 : 0 ≤ ‖WithLp.toLp 2 (G *ᵥ (v - v₀))‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * ((v - v₀) ⬝ᵥ (G *ᵥ (v - v₀))) :=
    mul_nonneg hlam.le (by simpa using hG_psd.dotProduct_mulVec_nonneg (v - v₀))
  linarith

/-- Uniqueness characterization of the finite-dimensional derivative-estimation minimizer: when
`kernel H` is continuous, `IsScalarIdKernel H k`, `(scalarIntegralGram k hT t).PosDef`, `0 < d`,
and `0 < lam`, `v` minimizes `finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam`
on `Set.univ` if and only if `v = Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam)`. -/
theorem isMinOn_finiteDimRegLoss_integralBlockGram_iff
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hT : 0 ≤ T) {t : Fin n → Set.Icc (0 : ℝ) T}
    (hG₁ : (scalarIntegralGram k hT t).PosDef) (hd : 0 < d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (v : Fin n × Fin d → ℝ) :
    IsMinOn (finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam) Set.univ v ↔
      v = Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam) := by
  set G := integralBlockGram H hT t
  set v₀ := Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam)
  have hG_pd : G.PosDef := by
    dsimp only [G]
    rw [integralBlockGram_eq_kronecker_one hk hT t, posDef_kronecker_one_iff hd]
    exact hG₁
  have hnorm := integralBlockGram_normal_eq_vecCols hk hT hG₁.posSemidef x₀ y hlam
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸
    isMinOn_finiteDimRegLoss_vecCols_derivCoeffMatrix hK hk hT hG₁.posSemidef x₀ y hlam⟩
  by_contra hne
  have hpos : 0 < (v - v₀) ⬝ᵥ (G *ᵥ (v - v₀)) := by
    simpa using hG_pd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hsq : 0 ≤ ‖WithLp.toLp 2 (G *ᵥ (v - v₀))‖ ^ 2 := sq_nonneg _
  have hle : finiteDimRegLoss G (shiftedObsVec x₀ y) lam v ≤
      finiteDimRegLoss G (shiftedObsVec x₀ y) lam v₀ := hv (Set.mem_univ v₀)
  rw [finiteDimRegLoss_eq_add_of_normal_eq hG_pd.isHermitian.isSymm hnorm v] at hle
  nlinarith [mul_pos hlam hpos]

/-- When `kernel H` is continuous, `IsScalarIdKernel H k`, `(scalarIntegralGram k hT t).PosDef`,
`0 < d`, and `0 < lam`, `finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam`
admits a unique global minimizer on `Set.univ`. -/
theorem existsUnique_isMinOn_finiteDimRegLoss_integralBlockGram
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hT : 0 ≤ T) {t : Fin n → Set.Icc (0 : ℝ) T}
    (hG₁ : (scalarIntegralGram k hT t).PosDef) (hd : 0 < d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! v : Fin n × Fin d → ℝ,
      IsMinOn (finiteDimRegLoss (integralBlockGram H hT t) (shiftedObsVec x₀ y) lam) Set.univ v :=
  ⟨Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam),
    (isMinOn_finiteDimRegLoss_integralBlockGram_iff hK hk hT hG₁ hd x₀ y hlam _).mpr rfl,
    fun v hv ↦
      (isMinOn_finiteDimRegLoss_integralBlockGram_iff hK hk hT hG₁ hd x₀ y hlam v).mp hv⟩

/-- Closed-form synthesis of `RKHS.derivEstMinimizer` in terms of the columns of
`RKHS.derivCoeffMatrix` when `IsScalarIdKernel H k` and `0 < d`. -/
theorem derivEstMinimizer_eq_sum_integratedKerFun_of_isScalarIdKernel
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hd : 0 < d) (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    derivEstMinimizer H hT x₀ t y hlam =
      ∑ j : Fin n, integratedKerFun H hT (t j)
        (WithLp.toLp 2 (fun r : Fin d ↦ derivCoeffMatrix hT k t x₀ y lam r j)) := by
  have hG₁ : (scalarIntegralGram k hT t).PosSemidef :=
    posSemidef_scalarIntegralGram_of_isScalarIdKernel hK hk hd hT t
  have hmin := isMinOn_finiteDimRegLoss_vecCols_derivCoeffMatrix hK hk hT hG₁ x₀ y hlam
  have hsynth := (existsUnique_derivEstObjective_and_eq_of_finiteDimRegLoss hK hT x₀ t y hlam).2.2
    (Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam)) hmin
  refine hsynth.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  ext r
  rw [blockSlice_apply, Matrix.vecCols_apply]

/-- Pointwise evaluation formula (`\label{est_deriv}`, Eq. (4.6)):
`derivEstMinimizer H hT x₀ t y hlam s =
  ∑ j, (∫ u in 0..(t j : ℝ), k (Set.projIcc 0 T hT u) s) •
    WithLp.toLp 2 (fun r : Fin d ↦ derivCoeffMatrix hT k t x₀ y lam r j)`. -/
theorem derivEstMinimizer_apply_of_isScalarIdKernel
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hd : 0 < d) (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (s : Set.Icc (0 : ℝ) T) :
    derivEstMinimizer H hT x₀ t y hlam s =
      ∑ j : Fin n, (∫ u in (0 : ℝ)..(t j : ℝ), k (Set.projIcc 0 T hT u) s) •
        WithLp.toLp 2 (fun r : Fin d ↦ derivCoeffMatrix hT k t x₀ y lam r j) := by
  rw [derivEstMinimizer_eq_sum_integratedKerFun_of_isScalarIdKernel hK hk hd hT x₀ t y hlam]
  have heval_sum : (∑ j : Fin n, integratedKerFun H hT (t j)
      (WithLp.toLp 2 (fun r : Fin d ↦ derivCoeffMatrix hT k t x₀ y lam r j))) s =
      ∑ j : Fin n, integratedKerFun H hT (t j)
        (WithLp.toLp 2 (fun r : Fin d ↦ derivCoeffMatrix hT k t x₀ y lam r j)) s := by
    rw [← eval_apply, map_sum]
    simp_rw [eval_apply]
  rw [heval_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integratedKerFun_apply_eval hK hT (t j)]
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h0 ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⟨0, hd⟩) h0
      simp at this⟩
  have hintegrand : ∀ u : ℝ,
      kernel H s (Set.projIcc 0 T hT u)
        (WithLp.toLp 2 (fun r : Fin d ↦ derivCoeffMatrix hT k t x₀ y lam r j)) =
      k (Set.projIcc 0 T hT u) s •
        WithLp.toLp 2 (fun r : Fin d ↦ derivCoeffMatrix hT k t x₀ y lam r j) := by
    intro u
    rw [(isScalarIdKernel_iff H k).mp hk, hk.symm s (Set.projIcc 0 T hT u)]
    simp only [smul_apply, ContinuousLinearMap.id_apply]
  rw [← intervalIntegral.integral_smul_const]
  exact intervalIntegral.integral_congr fun u _ ↦ hintegrand u

end SeparableIntegralBlock

/-! ### 2. Simultaneous Derivative and Trajectory Matrix Identities -/

section SimultaneousMatrices

/-- Derivative basis matrix `Ψ ∈ ℝ^{n × n}` with `(j, i)` entry
`ψ_j(t_i) = ∫ u in 0..(t j : ℝ), k (Set.projIcc 0 T hT u) (t i)`. -/
def derivBasisMatrix {T : ℝ} (hT : 0 ≤ T)
    (k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i ↦ ∫ u in (0 : ℝ)..(t j : ℝ), k (Set.projIcc 0 T hT u) (t i)

/-- Definitional formula for `RKHS.derivBasisMatrix`. -/
theorem derivBasisMatrix_def {T : ℝ} (hT : 0 ≤ T)
    (k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) :
    derivBasisMatrix hT k t =
      Matrix.of fun j i ↦ ∫ u in (0 : ℝ)..(t j : ℝ), k (Set.projIcc 0 T hT u) (t i) := rfl

@[simp, grind =]
theorem derivBasisMatrix_apply {T : ℝ} (hT : 0 ≤ T)
    (k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (j i : Fin n) :
    derivBasisMatrix hT k t j i =
      ∫ u in (0 : ℝ)..(t j : ℝ), k (Set.projIcc 0 T hT u) (t i) := rfl

variable {d n : ℕ} {T : ℝ} (H : Type*)
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))]

/-- Fitted derivative matrix `(φ*(t₁), ..., φ*(tₙ)) ∈ ℝ^{d × n}` at sample times `t`. -/
def fittedDerivMatrix (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r i ↦ (derivEstMinimizer H hT x₀ t y hlam (t i)).ofLp r

/-- Definitional formula for `RKHS.fittedDerivMatrix`. -/
theorem fittedDerivMatrix_def (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    fittedDerivMatrix H hT x₀ t y hlam =
      Matrix.of fun r i ↦ (derivEstMinimizer H hT x₀ t y hlam (t i)).ofLp r := rfl

@[simp, grind =]
theorem fittedDerivMatrix_apply (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (r : Fin d) (i : Fin n) :
    fittedDerivMatrix H hT x₀ t y hlam r i =
      (derivEstMinimizer H hT x₀ t y hlam (t i)).ofLp r := rfl

/-- Fitted trajectory matrix `(x₀ + ∫₀^{t₁} φ*(s) ds, ..., x₀ + ∫₀^{tₙ} φ*(s) ds) ∈ ℝ^{d × n}`
at sample times `t`. -/
def fittedTrajMatrix (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r i ↦
    (x₀ + integralEvalCLM H hT (t i) (derivEstMinimizer H hT x₀ t y hlam)).ofLp r

/-- Definitional formula for `RKHS.fittedTrajMatrix`. -/
theorem fittedTrajMatrix_def (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    fittedTrajMatrix H hT x₀ t y hlam =
      Matrix.of fun r i ↦
        (x₀ + integralEvalCLM H hT (t i) (derivEstMinimizer H hT x₀ t y hlam)).ofLp r := rfl

@[simp, grind =]
theorem fittedTrajMatrix_apply (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (r : Fin d) (i : Fin n) :
    fittedTrajMatrix H hT x₀ t y hlam r i =
      (x₀ + integralEvalCLM H hT (t i) (derivEstMinimizer H hT x₀ t y hlam)).ofLp r := rfl

variable {H}

/-- Simultaneous derivative matrix identity (`\label{deriv_approx}`, Eq. (4.6)):
`fittedDerivMatrix H hT x₀ t y hlam =
  derivCoeffMatrix hT k t x₀ y lam * derivBasisMatrix hT k t`. -/
theorem fittedDerivMatrix_eq_mul
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hd : 0 < d) (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    fittedDerivMatrix H hT x₀ t y hlam =
      derivCoeffMatrix hT k t x₀ y lam * derivBasisMatrix hT k t := by
  ext r i
  rw [fittedDerivMatrix_apply,
    derivEstMinimizer_apply_of_isScalarIdKernel hK hk hd hT x₀ t y hlam (t i),
    Matrix.mul_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm, derivBasisMatrix_apply]

/-- Simultaneous trajectory matrix identity (`\label{traj_approx}`, Eq. (4.7)):
`fittedTrajMatrix H hT x₀ t y hlam =
  Matrix.of (fun r _ ↦ x₀.ofLp r) +
    derivCoeffMatrix hT k t x₀ y lam * scalarIntegralGram k hT t`. -/
theorem fittedTrajMatrix_eq_add_mul
    (hK : Continuous (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ kernel H p.1 p.2))
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hd : 0 < d) (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : Fin n → Set.Icc (0 : ℝ) T) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    fittedTrajMatrix H hT x₀ t y hlam =
      Matrix.of (fun r _ ↦ x₀.ofLp r) +
        derivCoeffMatrix hT k t x₀ y lam * scalarIntegralGram k hT t := by
  ext r i
  have hG₁ : (scalarIntegralGram k hT t).PosSemidef :=
    posSemidef_scalarIntegralGram_of_isScalarIdKernel hK hk hd hT t
  have hmin := isMinOn_finiteDimRegLoss_vecCols_derivCoeffMatrix hK hk hT hG₁ x₀ y hlam
  have hsynth := (existsUnique_derivEstObjective_and_eq_of_finiteDimRegLoss hK hT x₀ t y hlam).2.2
    (Matrix.vecCols (derivCoeffMatrix hT k t x₀ y lam)) hmin
  rw [fittedTrajMatrix_apply, Matrix.add_apply, Matrix.of_apply]
  change x₀.ofLp r +
      (integralEvalCLM H hT (t i) (derivEstMinimizer H hT x₀ t y hlam)).ofLp r =
    x₀.ofLp r + (derivCoeffMatrix hT k t x₀ y lam * scalarIntegralGram k hT t) r i
  rw [← hsynth, integralEvalCLM_sum_integratedKerFun_ofLp hK hT t _ i r,
    integralBlockGram_eq_kronecker_one hk hT t,
    Matrix.kronecker_one_mulVec_vecCols hG₁.isHermitian.isSymm,
    Matrix.vecCols_apply, Matrix.mul_apply]

end SimultaneousMatrices

/-! ### 3. Spectral Eigendecomposition, Frobenius/Trace Norms, and L-Curve Curvature -/

section LCurveSpectral

/-- Spectral inverse identity (`\label{V_lamb}`, Eq. (4.11)): if `G₁ = U * diagonal eigVals * Uᵀ`
with orthogonal `U` (`U * Uᵀ = 1`, `Uᵀ * U = 1`), nonnegative eigenvalues `∀ i, 0 ≤ eigVals i`,
and `0 < lam`, then `(G₁ + lam • 1)⁻¹ = U * diagonal (fun i ↦ (eigVals i + lam)⁻¹) * Uᵀ`. -/
theorem inv_add_smul_one_eq_of_eigendecomp {n : ℕ}
    {G₁ U : Matrix (Fin n) (Fin n) ℝ} {eigVals : Fin n → ℝ}
    (hG₁ : G₁ = U * Matrix.diagonal eigVals * Uᵀ)
    (hUU : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1)
    (heig : ∀ i : Fin n, 0 ≤ eigVals i) {lam : ℝ} (hlam : 0 < lam) :
    (G₁ + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      U * Matrix.diagonal (fun i ↦ (eigVals i + lam)⁻¹) * Uᵀ := by
  let invD := Matrix.diagonal (fun i ↦ (eigVals i + lam)⁻¹)
  have hProd : (U * invD * Uᵀ) * (G₁ + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
    have hdiag : invD * (Matrix.diagonal eigVals + lam • 1) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos : eigVals i + lam ≠ 0 := by linarith [heig i]
        simp [invD, inv_mul_cancel₀ hpos]
      · simp [invD, hij]
    calc
      (U * invD * Uᵀ) * (G₁ + lam • 1)
        = (U * invD * Uᵀ) * (U * (Matrix.diagonal eigVals + lam • 1) * Uᵀ) := by
            congr 1
            rw [hG₁, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, ← hUU]
      _ = U * (invD * (Uᵀ * U) * (Matrix.diagonal eigVals + lam • 1)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (invD * (Matrix.diagonal eigVals + lam • 1)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
      _ = U * 1 * Uᵀ := by rw [hdiag]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  exact Matrix.inv_eq_left_inv hProd

/-- Spectral eigendecomposition formula for `RKHS.derivCoeffMatrix` (`\label{V_lamb}`, Eq. (4.11)):
`derivCoeffMatrix hT k t x₀ y lam =
  derivObsMatrix x₀ y * U * Matrix.diagonal (fun i ↦ (eigVals i + lam)⁻¹) * Uᵀ`. -/
theorem derivCoeffMatrix_eq_of_eigendecomp {T : ℝ} (hT : 0 ≤ T)
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} {d n : ℕ}
    {t : Fin n → Set.Icc (0 : ℝ) T} {U : Matrix (Fin n) (Fin n) ℝ} {eigVals : Fin n → ℝ}
    (hG₁ : scalarIntegralGram k hT t = U * Matrix.diagonal eigVals * Uᵀ)
    (hUU : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1)
    (heig : ∀ i : Fin n, 0 ≤ eigVals i)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    derivCoeffMatrix hT k t x₀ y lam =
      derivObsMatrix x₀ y * U * Matrix.diagonal (fun i ↦ (eigVals i + lam)⁻¹) * Uᵀ := by
  rw [derivCoeffMatrix_def, inv_add_smul_one_eq_of_eigendecomp hG₁ hUU hUtU heig hlam]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius residual identity (Section 4.2, line 553): for a separable kernel
`IsScalarIdKernel H k` with symmetric `scalarIntegralGram k hT t`,
`‖WithLp.toLp 2 (integralBlockGram H hT t *ᵥ Matrix.vecCols V - shiftedObsVec x₀ y)‖ =
  ‖V * scalarIntegralGram k hT t - derivObsMatrix x₀ y‖`. -/
theorem norm_toLp_integralBlockGram_mulVec_sub_eq_frobenius {d n : ℕ} {T : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))]
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hT : 0 ≤ T) {t : Fin n → Set.Icc (0 : ℝ) T}
    (hSymm : (scalarIntegralGram k hT t).IsSymm)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin n) ℝ) :
    ‖WithLp.toLp 2 (integralBlockGram H hT t *ᵥ Matrix.vecCols V - shiftedObsVec x₀ y)‖ =
      ‖V * scalarIntegralGram k hT t - derivObsMatrix x₀ y‖ := by
  rw [integralBlockGram_eq_kronecker_one hk hT t,
    Matrix.kronecker_one_mulVec_vecCols hSymm, ← vecCols_derivObsMatrix x₀ y,
    ← Matrix.vecColsLinearEquiv_apply, ← Matrix.vecColsLinearEquiv_apply, ← map_sub,
    Matrix.vecColsLinearEquiv_apply, Matrix.norm_toLp_vecCols]

/-- Trace regularization identity (Section 4.2, line 562): for a separable kernel
`IsScalarIdKernel H k` with symmetric `scalarIntegralGram k hT t`,
`Matrix.vecCols V ⬝ᵥ (integralBlockGram H hT t *ᵥ Matrix.vecCols V) =
  (V * scalarIntegralGram k hT t * Vᵀ).trace`. -/
theorem dotProduct_integralBlockGram_mulVec_eq_trace {d n : ℕ} {T : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))]
    {k : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ} (hk : IsScalarIdKernel H k)
    (hT : 0 ≤ T) {t : Fin n → Set.Icc (0 : ℝ) T}
    (hSymm : (scalarIntegralGram k hT t).IsSymm)
    (V : Matrix (Fin d) (Fin n) ℝ) :
    Matrix.vecCols V ⬝ᵥ (integralBlockGram H hT t *ᵥ Matrix.vecCols V) =
      (V * scalarIntegralGram k hT t * Vᵀ).trace := by
  rw [integralBlockGram_eq_kronecker_one hk hT t,
    Matrix.vecCols_dotProduct_kronecker_one_mulVec_of_isSymm hSymm,
    ← _root_.Matrix.trace_mul_comm Vᵀ (V * scalarIntegralGram k hT t), _root_.Matrix.mul_assoc]

/-- Signed curvature `κ(λ) = (x'(λ) y''(λ) - y'(λ) x''(λ)) / (x'(λ)² + y'(λ)²)^{3/2}` of a planar
parametric L-curve `λ ↦ (x(λ), y(λ))` (`\label{estim_lamb}`, Eq. (4.10)). -/
noncomputable def lCurveSignedCurvature (x y : ℝ → ℝ) (lam : ℝ) : ℝ :=
  (deriv x lam * deriv (deriv y) lam - deriv y lam * deriv (deriv x) lam) /
    ((deriv x lam) ^ 2 + (deriv y lam) ^ 2) ^ ((3 : ℝ) / 2)

/-- Definitional formula for `RKHS.lCurveSignedCurvature`. -/
theorem lCurveSignedCurvature_def (x y : ℝ → ℝ) (lam : ℝ) :
    lCurveSignedCurvature x y lam =
      (deriv x lam * deriv (deriv y) lam - deriv y lam * deriv (deriv x) lam) /
        ((deriv x lam) ^ 2 + (deriv y lam) ^ 2) ^ ((3 : ℝ) / 2) := rfl

/-- Evaluation of `RKHS.lCurveSignedCurvature` from explicit first and second derivative
witnesses. -/
theorem lCurveSignedCurvature_eq_of_hasDerivAt {x y : ℝ → ℝ} {lam x' y' x'' y'' : ℝ}
    (hx' : HasDerivAt x x' lam) (hy' : HasDerivAt y y' lam)
    (hx'' : HasDerivAt (deriv x) x'' lam) (hy'' : HasDerivAt (deriv y) y'' lam) :
    lCurveSignedCurvature x y lam =
      (x' * y'' - y' * x'') / (x' ^ 2 + y' ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [lCurveSignedCurvature_def, hx'.deriv, hy'.deriv, hx''.deriv, hy''.deriv]

end LCurveSpectral

end RKHS

end Papers.arxiv_2504_01289
