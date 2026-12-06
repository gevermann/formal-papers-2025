module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Correlation
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# The Spherically Lifted Spin Model and Log-Determinant Regularized SDP

This module defines the core mathematical objects of the finite-temperature $n$-vector spherical
spin model over $k$ sites with pairwise interaction matrix $A \in \mathbb{R}^{k \times k}$,
together with the log-determinant regularized Goemans-Williamson semidefinite program (SDP) over
`Matrix.elliptope` and strictly lower-triangular coordinates via `TauCeti.correlationMatrix`.

## Main declarations

- **Spin configurations & measures**: `colsToMatrix`, `uniformSpinProdMeasure`,
  `boltzmannWeight`, `partitionFunction`, `normalizedFreeEnergy`, `boltzmannMeasure`,
  `correlationMatrix`, `correlationMatrix_mem_elliptope`,
  `isProbabilityMeasure_boltzmannMeasure`, `boltzmannMeasure_zero`,
  `map_orthogonal_mul_boltzmannMeasure`.
- **Regularized SDP**: `gwRegularizedObj`, `gwOptimalValue`, `gwMaxCutValue`.
- **Strictly lower-triangular support & Wishart constants**: `strictLowerSupport`,
  `strictLowerSupport_eq_closure`, `isCompact_strictLowerSupport`,
  `ae_posDef_of_mem_strictLowerSupport`, `wishartNormConst`, `wishartNormConst_eq_paper_formula`,
  `strictLowerDensity`.

## Source correspondence

- `main.tex` (Equation (1), lines 49-51): `boltzmannWeight`,
  `boltzmannWeight_colsToMatrix`, `boltzmannMeasure`.
- `main.tex` (Equation (2), lines 59-65):
  `Matrix.elliptope`, `gwRegularizedObj`, `gwOptimalValue`, `gwMaxCutValue`.
- `main.tex` (Theorem 2, lines 94-106):
  `partitionFunction`, `normalizedFreeEnergy`.
- `main.tex` (Theorem 3, lines 110-125): `correlationMatrix`.
- `main.tex` (Theorem 4, footnote, lines 142-164):
  `TauCeti.strictLowerTriangle`, `TauCeti.correlationMatrix`, `strictLowerSupport`,
  `wishartNormConst`, `wishartNormConst_eq_paper_formula`, `strictLowerDensity`.

## Formalization notes

- **Radial-shell Dirac-delta normalization**:
  `partitionFunction` adopts the unit-radial-shell normalization $\delta(1 - \|x_i\|)$ used in
  Proposition 2.2 (`main.tex:192`) and the proofs of Theorems 4–5 (`main.tex:219, 627, 646`),
  matching the $2^k C_{n,k}$ prefactor in `strictLowerDensity` and `strictUpperDensity` rather
  than $\delta(1 - \|x_i\|^2) = \frac{1}{2}\delta(1 - \|x_i\|)$ printed in Equation (1) and
  Theorem 2. This constant factor cancels identically in `normalizedFreeEnergy` and
  `boltzmannMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2506_02220

/-! ### Spherical Spin Configurations and Boltzmann Distribution -/

/-- Concatenate `k` unit spin vectors in `EuclideanSpace ℝ (Fin n)` column-wise into an `n × k`
real matrix `X = [x₁, …, xₖ]`. -/
def colsToMatrix {n k : ℕ}
    (x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun a i ↦ (x i : EuclideanSpace ℝ (Fin n)).ofLp a

/-- Unfolding lemma for `colsToMatrix`. -/
theorem colsToMatrix_def {n k : ℕ}
    (x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    colsToMatrix x = Matrix.of fun a i ↦ (x i : EuclideanSpace ℝ (Fin n)).ofLp a := by
  rw [colsToMatrix]

/-- Entrywise evaluation of `colsToMatrix`. -/
@[simp]
theorem colsToMatrix_apply {n k : ℕ}
    (x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (a : Fin n) (i : Fin k) :
    colsToMatrix x a i = (x i : EuclideanSpace ℝ (Fin n)).ofLp a := by
  rw [colsToMatrix_def]
  rfl

/-- `colsToMatrix` is continuous. -/
@[fun_prop]
theorem continuous_colsToMatrix {n k : ℕ} :
    Continuous (@colsToMatrix n k) := by
  refine continuous_pi fun a ↦ continuous_pi fun i ↦ ?_
  have h : (fun x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      colsToMatrix x a i) =
      fun x ↦ (x i : EuclideanSpace ℝ (Fin n)).ofLp a := by
    funext x
    exact colsToMatrix_apply x a i
  rw [h]
  exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) a).comp
    (continuous_subtype_val.comp (continuous_apply i))

/-- `colsToMatrix` is measurable. -/
@[fun_prop]
theorem measurable_colsToMatrix {n k : ℕ} :
    Measurable (@colsToMatrix n k) :=
  continuous_colsToMatrix.measurable

/-- The Gram matrix `(colsToMatrix x)ᵀ * colsToMatrix x` has entries equal to the inner products
`⟪(x i : EuclideanSpace ℝ (Fin n)), (x j : EuclideanSpace ℝ (Fin n))⟫_ℝ`. -/
@[simp]
theorem transpose_colsToMatrix_mul_colsToMatrix_apply {n k : ℕ}
    (x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i j : Fin k) :
    ((colsToMatrix x)ᵀ * colsToMatrix x) i j =
      ⟪(x i : EuclideanSpace ℝ (Fin n)), (x j : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- Every column of `colsToMatrix x` has Euclidean norm squared equal to `1`. -/
theorem transpose_colsToMatrix_mul_colsToMatrix_diag {n k : ℕ}
    (x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin k) :
    ((colsToMatrix x)ᵀ * colsToMatrix x) i i = 1 := by
  rw [transpose_colsToMatrix_mul_colsToMatrix_apply, real_inner_self_eq_norm_sq]
  have hx : ‖(x i : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    simp
  simp [hx]

/-- Trace identity matching the Hamiltonian `∑ i j, ⟪xᵢ, xⱼ⟫ * Aᵢⱼ` in Equation (1)
(`main.tex:50`). -/
theorem trace_mul_transpose_colsToMatrix_mul_self {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (A * ((colsToMatrix x)ᵀ * colsToMatrix x)).trace =
      ∑ i : Fin k, ∑ j : Fin k,
        ⟪(x i : EuclideanSpace ℝ (Fin n)), (x j : EuclideanSpace ℝ (Fin n))⟫_ℝ * A i j := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transpose_colsToMatrix_mul_colsToMatrix_apply, real_inner_comm, mul_comm]

/-- The uniform product distribution on `(𝕊^{n-1})^k` pushed forward to `n × k` real matrices. -/
def uniformSpinProdMeasure (n k : ℕ) : Measure (Matrix (Fin n) (Fin k) ℝ) :=
  (Measure.pi fun _ : Fin k ↦
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map colsToMatrix

/-- Unfolding lemma for `uniformSpinProdMeasure`. -/
theorem uniformSpinProdMeasure_def (n k : ℕ) :
    uniformSpinProdMeasure n k =
      (Measure.pi fun _ : Fin k ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map colsToMatrix := by
  rw [uniformSpinProdMeasure]

/-- For `n ≥ 1`, `uniformSpinProdMeasure n k` is a probability measure. -/
instance isProbabilityMeasure_uniformSpinProdMeasure (n k : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformSpinProdMeasure n k) where
  measure_univ := by
    rw [uniformSpinProdMeasure_def, Measure.map_apply measurable_colsToMatrix MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- The unnormalized Boltzmann weight `exp(β * n * tr(A * (Xᵀ * X)))` of the `n`-vector spin
model with inverse temperature `β` and interaction matrix `A`. -/
def boltzmannWeight (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  Real.exp (β * (n : ℝ) * (A * (Xᵀ * X)).trace)

/-- Unfolding lemma for `boltzmannWeight`. -/
theorem boltzmannWeight_def (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    boltzmannWeight n k β A X = Real.exp (β * (n : ℝ) * (A * (Xᵀ * X)).trace) := by
  rw [boltzmannWeight]

/-- Expansion of `boltzmannWeight` on column vectors `colsToMatrix x`, matching Equation (1)
(`main.tex:50`). -/
theorem boltzmannWeight_colsToMatrix {n k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    boltzmannWeight n k β A (colsToMatrix x) =
      Real.exp (β * (n : ℝ) * ∑ i : Fin k, ∑ j : Fin k,
        ⟪(x i : EuclideanSpace ℝ (Fin n)), (x j : EuclideanSpace ℝ (Fin n))⟫_ℝ * A i j) := by
  rw [boltzmannWeight_def, trace_mul_transpose_colsToMatrix_mul_self]

/-- `boltzmannWeight` is strictly positive everywhere. -/
theorem boltzmannWeight_pos (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    0 < boltzmannWeight n k β A X := by
  rw [boltzmannWeight_def]
  exact Real.exp_pos _

/-- `boltzmannWeight` is continuous in `X`. -/
@[fun_prop]
theorem continuous_boltzmannWeight (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (boltzmannWeight n k β A) := by
  have h : boltzmannWeight n k β A =
      fun X ↦ Real.exp (β * (n : ℝ) * (A * (Xᵀ * X)).trace) := by
    funext X
    exact boltzmannWeight_def n k β A X
  rw [h]
  fun_prop

/-- `boltzmannWeight` is measurable in `X`. -/
@[fun_prop]
theorem measurable_boltzmannWeight (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (boltzmannWeight n k β A) :=
  (continuous_boltzmannWeight n k β A).measurable

/-- `boltzmannWeight` is left-`O(n)`-invariant: multiplying `X` on the left by an orthogonal
matrix `Γ` leaves `Xᵀ * X` and hence `boltzmannWeight` unchanged. -/
@[simp]
theorem boltzmannWeight_orthogonal_mul (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (Γ : Matrix.orthogonalGroup (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) :
    boltzmannWeight n k β A ((Γ : Matrix (Fin n) (Fin n) ℝ) * X) =
      boltzmannWeight n k β A X := by
  have hΓ : (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Γ : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Γ.2
  have hgram : ((Γ : Matrix (Fin n) (Fin n) ℝ) * X)ᵀ *
      ((Γ : Matrix (Fin n) (Fin n) ℝ) * X) = Xᵀ * X := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ, hΓ, Matrix.mul_one]
  simp only [boltzmannWeight_def, hgram]

/-- `boltzmannWeight` at `β = 0` is identically `1`. -/
@[simp]
theorem boltzmannWeight_zero (n k : ℕ) (A : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    boltzmannWeight n k 0 A X = 1 := by
  simp [boltzmannWeight_def]

/-- The partition function `Zₙ(β)` of the `n`-vector spherical spin model, defined as the
integral of `boltzmannWeight n k β A` against the `k`-fold product of the unnormalized spherical
surface measure on `𝕊^{n-1}` (with unit-sphere area `MvPolynomial.sphereSurfaceArea n`). -/
def partitionFunction (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (MvPolynomial.sphereSurfaceArea n) ^ k *
    ∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k

/-- Unfolding lemma for `partitionFunction`. -/
theorem partitionFunction_def (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    partitionFunction n k β A =
      (MvPolynomial.sphereSurfaceArea n) ^ k *
        ∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k := by
  rw [partitionFunction]

/-- `boltzmannWeight` is integrable under `uniformSpinProdMeasure n k` (since `(𝕊^{n-1})^k` is
compact). -/
theorem integrable_boltzmannWeight (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Integrable (boltzmannWeight n k β A) (uniformSpinProdMeasure n k) := by
  have hcomp : IsCompact (Set.univ : Set (Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isCompact_univ
  have hcont : Continuous fun x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      boltzmannWeight n k β A (colsToMatrix x) :=
    (continuous_boltzmannWeight n k β A).comp continuous_colsToMatrix
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  rw [uniformSpinProdMeasure_def, integrable_map_measure
    (measurable_boltzmannWeight n k β A).aestronglyMeasurable measurable_colsToMatrix.aemeasurable]
  refine Integrable.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ ?_)
  exact hC x (Set.mem_univ x)

/-- For `n ≥ 1`, the partition function `Zₙ(β)` is strictly positive. -/
theorem partitionFunction_pos (n k : ℕ) [NeZero n] (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    0 < partitionFunction n k β A := by
  rw [partitionFunction_def]
  have h1 : 0 < (MvPolynomial.sphereSurfaceArea n) ^ k :=
    pow_pos (MvPolynomial.sphereSurfaceArea_pos (NeZero.pos n)) k
  have h2 : 0 < ∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k := by
    rw [integral_pos_iff_support_of_nonneg
      (fun X ↦ (boltzmannWeight_pos n k β A X).le) (integrable_boltzmannWeight n k β A)]
    have hsupp : Function.support (boltzmannWeight n k β A) = Set.univ := by
      ext X
      simp [(boltzmannWeight_pos n k β A X).ne']
    rw [hsupp]
    simp
  exact mul_pos h1 h2

/-- Partition function at `β = 0`: `Zₙ(0) = (MvPolynomial.sphereSurfaceArea n) ^ k`. -/
@[simp]
theorem partitionFunction_zero (n k : ℕ) [NeZero n] (A : Matrix (Fin k) (Fin k) ℝ) :
    partitionFunction n k 0 A = (MvPolynomial.sphereSurfaceArea n) ^ k := by
  simp [partitionFunction_def]

/-- The normalized free energy `Qₙ(β) = ln(Zₙ(β) / Zₙ(0))`. -/
def normalizedFreeEnergy (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  Real.log (partitionFunction n k β A / partitionFunction n k 0 A)

/-- Unfolding lemma for `normalizedFreeEnergy`. -/
theorem normalizedFreeEnergy_def (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    normalizedFreeEnergy n k β A =
      Real.log (partitionFunction n k β A / partitionFunction n k 0 A) := by
  rw [normalizedFreeEnergy]

/-- `normalizedFreeEnergy` equals `ln(𝔼_{X ~ ℙ₀}[boltzmannWeight n k β A X])`. -/
theorem normalizedFreeEnergy_eq_log_integral (n k : ℕ) [NeZero n] (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    normalizedFreeEnergy n k β A =
      Real.log (∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k) := by
  rw [normalizedFreeEnergy_def, partitionFunction_def, partitionFunction_zero,
    mul_div_cancel_left₀ _
      (pow_pos (MvPolynomial.sphereSurfaceArea_pos (NeZero.pos n)) k).ne']

/-- The normalized Boltzmann / Gibbs probability measure `p` of the `n`-vector spherical spin
model on `Matrix (Fin n) (Fin k) ℝ`. -/
def boltzmannMeasure (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Measure (Matrix (Fin n) (Fin k) ℝ) :=
  (ENNReal.ofReal (∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k))⁻¹ •
    (uniformSpinProdMeasure n k).withDensity
      fun X ↦ ENNReal.ofReal (boltzmannWeight n k β A X)

/-- Unfolding lemma for `boltzmannMeasure`. -/
theorem boltzmannMeasure_def (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    boltzmannMeasure n k β A =
      (ENNReal.ofReal (∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k))⁻¹ •
        (uniformSpinProdMeasure n k).withDensity
          fun X ↦ ENNReal.ofReal (boltzmannWeight n k β A X) := by
  rw [boltzmannMeasure]

/-- For `n ≥ 1`, `boltzmannMeasure n k β A` is a probability measure. -/
instance isProbabilityMeasure_boltzmannMeasure (n k : ℕ) [NeZero n] (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    IsProbabilityMeasure (boltzmannMeasure n k β A) where
  measure_univ := by
    rw [boltzmannMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    have hint := integrable_boltzmannWeight n k β A
    have hpos : 0 < ∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k := by
      have hZ := partitionFunction_pos n k β A
      rw [partitionFunction_def] at hZ
      exact pos_of_mul_pos_right hZ
        (pow_pos (MvPolynomial.sphereSurfaceArea_pos (NeZero.pos n)) k).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun X ↦ (boltzmannWeight_pos n k β A X).le)]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- At `β = 0`, `boltzmannMeasure n k 0 A` reduces to `uniformSpinProdMeasure n k`. -/
@[simp]
theorem boltzmannMeasure_zero (n k : ℕ) [NeZero n] (A : Matrix (Fin k) (Fin k) ℝ) :
    boltzmannMeasure n k 0 A = uniformSpinProdMeasure n k := by
  simp [boltzmannMeasure_def]

/-- Orthogonal matrix left multiplication as a linear isometric equivalence on
`EuclideanSpace ℝ (Fin n)`. -/
private def orthogonalIsometryEquiv {n : ℕ} (Γ : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 ((Γ : Matrix (Fin n) (Fin n) ℝ).mulVec v.ofLp)
  invFun v := WithLp.toLp 2 ((Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec v.ofLp)
  left_inv v := by
    have hΓ : (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Γ : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Γ.2
    ext a
    simp [Matrix.mulVec_mulVec, hΓ]
  right_inv v := by
    have hΓ : (Γ : Matrix (Fin n) (Fin n) ℝ) * (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Γ.2
    ext a
    simp [Matrix.mulVec_mulVec, hΓ]
  map_add' u v := by
    ext a
    simp [Matrix.mulVec_add]
  map_smul' c v := by
    ext a
    simp [Matrix.mulVec_smul]
  norm_map' v := by
    have hΓ : (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Γ : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Γ.2
    have hsq : ‖WithLp.toLp 2 ((Γ : Matrix (Fin n) (Fin n) ℝ).mulVec v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
      calc
        ∑ a : Fin n, (∑ b : Fin n, (Γ : Matrix (Fin n) (Fin n) ℝ) a b * v.ofLp b) ^ 2
          = ∑ b : Fin n, ∑ c : Fin n,
              ((Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Γ : Matrix (Fin n) (Fin n) ℝ)) b c *
                (v.ofLp b * v.ofLp c) := by
              simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ b : Fin n, v.ofLp b ^ 2 := by
              simp [hΓ, Matrix.one_apply, sq]
    change ‖WithLp.toLp 2 ((Γ : Matrix (Fin n) (Fin n) ℝ).mulVec v.ofLp)‖ = ‖v‖
    nlinarith [norm_nonneg v,
      norm_nonneg (WithLp.toLp 2 ((Γ : Matrix (Fin n) (Fin n) ℝ).mulVec v.ofLp))]

/-- Left multiplication by an orthogonal matrix `Γ ∈ O(n)` preserves
`uniformSpinProdMeasure n k`. -/
theorem map_orthogonal_mul_uniformSpinProdMeasure (n k : ℕ)
    (Γ : Matrix.orthogonalGroup (Fin n) ℝ) :
    (uniformSpinProdMeasure n k).map (fun X ↦ (Γ : Matrix (Fin n) (Fin n) ℝ) * X) =
      uniformSpinProdMeasure n k := by
  let U := orthogonalIsometryEquiv Γ
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let φ : S → S := Subtype.map U fun x hx ↦ by simpa [S] using hx
  have hcomm : (fun X : Matrix (Fin n) (Fin k) ℝ ↦ (Γ : Matrix (Fin n) (Fin n) ℝ) * X) ∘
      colsToMatrix = colsToMatrix ∘ (fun x i ↦ φ (x i)) := by
    funext x
    ext a i
    simp only [Function.comp_apply, colsToMatrix_apply, Matrix.mul_apply]
    change ∑ b : Fin n,
        (Γ : Matrix (Fin n) (Fin n) ℝ) a b * (x i : EuclideanSpace ℝ (Fin n)).ofLp b =
      (U (x i : EuclideanSpace ℝ (Fin n))).ofLp a
    simp [U, orthogonalIsometryEquiv, Matrix.mulVec, dotProduct]
  have hmul_cont : Continuous (fun X : Matrix (Fin n) (Fin k) ℝ ↦
      (Γ : Matrix (Fin n) (Fin n) ℝ) * X) :=
    continuous_const.matrix_mul continuous_id
  have hphi_meas : Measurable (fun (x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) i ↦
      φ (x i)) :=
    Measurable.of_eval fun i ↦
      (U.continuous.measurable.subtype_map _).comp (measurable_pi_apply i)
  rw [uniformSpinProdMeasure_def,
    Measure.map_map hmul_cont.measurable measurable_colsToMatrix, hcomm,
    ← Measure.map_map measurable_colsToMatrix hphi_meas]
  congr 1
  rw [Measure.pi_map_pi fun _ ↦ (U.continuous.measurable.subtype_map _).aemeasurable]
  congr 1
  funext _
  exact U.map_uniformSphereMeasure

/-- `boltzmannMeasure n k β A` is left-`O(n)`-invariant. -/
theorem map_orthogonal_mul_boltzmannMeasure (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (Γ : Matrix.orthogonalGroup (Fin n) ℝ) :
    (boltzmannMeasure n k β A).map (fun X ↦ (Γ : Matrix (Fin n) (Fin n) ℝ) * X) =
      boltzmannMeasure n k β A := by
  have hΓl : (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Γ : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Γ.2
  have hΓr : (Γ : Matrix (Fin n) (Fin n) ℝ) * (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Γ.2
  let g : Matrix (Fin n) (Fin k) ℝ ≃ᵐ Matrix (Fin n) (Fin k) ℝ :=
    { toFun := fun X ↦ (Γ : Matrix (Fin n) (Fin n) ℝ) * X
      invFun := fun X ↦ (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ * X
      left_inv := fun X ↦ by
        dsimp only
        rw [← Matrix.mul_assoc, hΓl, Matrix.one_mul]
      right_inv := fun X ↦ by
        dsimp only
        rw [← Matrix.mul_assoc, hΓr, Matrix.one_mul]
      measurable_toFun := (continuous_const.matrix_mul continuous_id).measurable
      measurable_invFun := (continuous_const.matrix_mul continuous_id).measurable }
  have hg_apply : (g : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ) =
      fun X ↦ (Γ : Matrix (Fin n) (Fin n) ℝ) * X := rfl
  change (boltzmannMeasure n k β A).map g = boltzmannMeasure n k β A
  rw [boltzmannMeasure_def, Measure.map_smul, g.map_withDensity,
    hg_apply, map_orthogonal_mul_uniformSpinProdMeasure]
  · congr 2
    funext X
    have hsymm : g.symm X =
        ((Γ⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X := by
      have hinv : ((Γ⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
          (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        have hmul : (Γ : Matrix (Fin n) (Fin n) ℝ) *
            ((Γ⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
          congrArg Subtype.val (mul_inv_cancel Γ)
        calc
          ((Γ⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
            = 1 * ((Γ⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
                rw [Matrix.one_mul]
          _ = ((Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Γ : Matrix (Fin n) (Fin n) ℝ)) *
                ((Γ⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
                rw [hΓl]
          _ = (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ *
                ((Γ : Matrix (Fin n) (Fin n) ℝ) *
                  ((Γ⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
                rw [Matrix.mul_assoc]
          _ = (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rw [hmul, Matrix.mul_one]
      rw [hinv]
      rfl
    rw [hsymm, boltzmannWeight_orthogonal_mul]
  · exact g.measurable.aemeasurable

/-- Every continuous function of `(Xᵀ * X)` is integrable against `boltzmannMeasure n k β A`. -/
theorem integrable_comp_gram_boltzmannMeasure {n k : ℕ} [NeZero n] (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) {φ : Matrix (Fin k) (Fin k) ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ φ (Xᵀ * X)) (boltzmannMeasure n k β A) := by
  have hgram : Continuous (fun X : Matrix (Fin n) (Fin k) ℝ ↦ Xᵀ * X) :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  let F : Matrix (Fin n) (Fin k) ℝ → ℝ := fun X ↦ boltzmannWeight n k β A X * φ (Xᵀ * X)
  have hF_cont : Continuous F := (continuous_boltzmannWeight n k β A).mul (hφ.comp hgram)
  obtain ⟨C, hC⟩ := (isCompact_univ :
      IsCompact (Set.univ : Set (Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1)))
    |>.exists_bound_of_continuousOn (hF_cont.comp continuous_colsToMatrix).continuousOn
  have hint_prod : Integrable F (uniformSpinProdMeasure n k) := by
    rw [uniformSpinProdMeasure_def, integrable_map_measure hF_cont.aestronglyMeasurable
      measurable_colsToMatrix.aemeasurable]
    exact Integrable.of_bound (hF_cont.comp continuous_colsToMatrix).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))
  have hpos : 0 < ∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k := by
    have hZ := partitionFunction_pos n k β A
    rw [partitionFunction_def] at hZ
    exact pos_of_mul_pos_right hZ
      (pow_pos (MvPolynomial.sphereSurfaceArea_pos (NeZero.pos n)) k).le
  have hZ_inv : (ENNReal.ofReal
      (∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [boltzmannMeasure_def]
  refine Integrable.smul_measure ?_ hZ_inv
  rw [integrable_withDensity_iff (measurable_boltzmannWeight n k β A).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hint_prod.congr (Filter.Eventually.of_forall fun X ↦ ?_)
  simp [F, ENNReal.toReal_ofReal (boltzmannWeight_pos n k β A X).le, mul_comm]

/-- Almost surely under `boltzmannMeasure n k β A`, `(Xᵀ * X) i i = 1` for all `i : Fin k`. -/
theorem ae_transpose_mul_self_diag_boltzmannMeasure {n k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    ∀ᵐ X ∂boltzmannMeasure n k β A, ∀ i : Fin k, (Xᵀ * X) i i = 1 := by
  have hclosed : IsClosed {X : Matrix (Fin n) (Fin k) ℝ | ∀ i : Fin k, (Xᵀ * X) i i = 1} := by
    have heq : {X : Matrix (Fin n) (Fin k) ℝ | ∀ i : Fin k, (Xᵀ * X) i i = 1} =
        ⋂ i : Fin k, {X : Matrix (Fin n) (Fin k) ℝ | (Xᵀ * X) i i = 1} := by
      ext X; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_eq
      ((continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_elem i i)
      continuous_const
  rw [ae_iff]
  change (boltzmannMeasure n k β A)
      {X : Matrix (Fin n) (Fin k) ℝ | ∀ i : Fin k, (Xᵀ * X) i i = 1}ᶜ = 0
  have hnull : (uniformSpinProdMeasure n k)
      {X : Matrix (Fin n) (Fin k) ℝ | ∀ i : Fin k, (Xᵀ * X) i i = 1}ᶜ = 0 := by
    rw [uniformSpinProdMeasure_def,
      Measure.map_apply measurable_colsToMatrix hclosed.measurableSet.compl]
    have hemp : colsToMatrix ⁻¹'
        {X : Matrix (Fin n) (Fin k) ℝ | ∀ i : Fin k, (Xᵀ * X) i i = 1}ᶜ = ∅ := by
      ext x
      simp
    rw [hemp, measure_empty]
  have hwd : ((uniformSpinProdMeasure n k).withDensity
      fun X ↦ ENNReal.ofReal (boltzmannWeight n k β A X))
      {X | ∀ i : Fin k, (Xᵀ * X) i i = 1}ᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ hnull
  rw [boltzmannMeasure_def, smul_apply, smul_eq_mul, hwd, mul_zero]

/-- The correlation matrix `ξ(i, j) = 𝔼_{X ~ p}[(Xᵀ * X)_{ij}]` of the `n`-vector spin model. -/
def correlationMatrix (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ ∫ X, (Xᵀ * X) i j ∂boltzmannMeasure n k β A

/-- Unfolding lemma for `correlationMatrix`. -/
theorem correlationMatrix_def (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    correlationMatrix n k β A =
      Matrix.of fun i j ↦ ∫ X, (Xᵀ * X) i j ∂boltzmannMeasure n k β A := by
  rw [correlationMatrix]

/-- Entrywise evaluation of `correlationMatrix`. -/
@[simp]
theorem correlationMatrix_apply (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) :
    correlationMatrix n k β A i j = ∫ X, (Xᵀ * X) i j ∂boltzmannMeasure n k β A := by
  rw [correlationMatrix_def]
  rfl

/-- For `n ≥ 1`, the correlation matrix `correlationMatrix n k β A` lies in `Matrix.elliptope k`. -/
theorem correlationMatrix_mem_elliptope (n k : ℕ) [NeZero n] (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    correlationMatrix n k β A ∈ Matrix.elliptope k := by
  have hint : ∀ i j : Fin k,
      Integrable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ (Xᵀ * X) i j) (boltzmannMeasure n k β A) :=
    fun i j ↦ integrable_comp_gram_boltzmannMeasure
      (φ := fun M : Matrix (Fin k) (Fin k) ℝ ↦ M i j) β A
      (continuous_id.matrix_elem i j)
  have hsymm : (correlationMatrix n k β A).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, correlationMatrix_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    have hX : (Xᵀ * X).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrFun (congrFun hX i) j
  refine Matrix.mem_elliptope_iff.mpr ⟨?_, Matrix.isStandardized_iff.mpr fun i ↦ ?_⟩
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun x ↦ ?_⟩
    have hquad : star x ⬝ᵥ (correlationMatrix n k β A).mulVec x =
        ∫ X, (x ⬝ᵥ (Xᵀ * X).mulVec x) ∂boltzmannMeasure n k β A := by
      change ∑ i : Fin k, x i * ∑ j : Fin k, (correlationMatrix n k β A i j) * x j = _
      have hterm : ∀ i j : Fin k,
          x i * ((correlationMatrix n k β A i j) * x j) =
            ∫ X, x i * ((Xᵀ * X) i j * x j) ∂boltzmannMeasure n k β A := by
        intro i j
        rw [correlationMatrix_apply, ← integral_mul_const, ← integral_const_mul]
      calc
        ∑ i : Fin k, x i * ∑ j : Fin k, correlationMatrix n k β A i j * x j
          = ∑ i : Fin k, ∑ j : Fin k, x i * (correlationMatrix n k β A i j * x j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ i : Fin k, ∑ j : Fin k,
              ∫ X, x i * ((Xᵀ * X) i j * x j) ∂boltzmannMeasure n k β A := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
        _ = ∑ i : Fin k, ∫ X, (∑ j : Fin k, x i * ((Xᵀ * X) i j * x j))
              ∂boltzmannMeasure n k β A := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact (integral_finsetSum Finset.univ fun j _ ↦
                ((hint i j).mul_const _).const_mul _).symm
        _ = ∫ X, (∑ i : Fin k, ∑ j : Fin k, x i * ((Xᵀ * X) i j * x j))
              ∂boltzmannMeasure n k β A := by
              refine (integral_finsetSum Finset.univ fun i _ ↦ ?_).symm
              exact integrable_finsetSum Finset.univ fun j _ ↦
                ((hint i j).mul_const _).const_mul _
        _ = ∫ X, (x ⬝ᵥ (Xᵀ * X).mulVec x) ∂boltzmannMeasure n k β A := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hquad]
    refine integral_nonneg fun X ↦ ?_
    have hpsd : (Xᵀ * X).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_conjTranspose_mul_self X
    simpa using hpsd.dotProduct_mulVec_nonneg x
  · rw [correlationMatrix_apply]
    calc
      ∫ X, (Xᵀ * X) i i ∂boltzmannMeasure n k β A
        = ∫ _ : Matrix (Fin n) (Fin k) ℝ, (1 : ℝ) ∂boltzmannMeasure n k β A :=
            integral_congr_ae (by
              filter_upwards [ae_transpose_mul_self_diag_boltzmannMeasure β A] with X hX
              exact hX i)
      _ = 1 := by simp

/-! ### Log-Determinant Regularized Goemans-Williamson SDP -/

/-- Objective function `β * tr(A * S) + (1 / 2) * log det(S)` of the log-determinant regularized
Goemans-Williamson semidefinite program. -/
def gwRegularizedObj {k : ℕ} (β : ℝ) (A S : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  β * (A * S).trace + (1 / 2) * Real.log S.det

/-- Unfolding lemma for `gwRegularizedObj`. -/
theorem gwRegularizedObj_def {k : ℕ} (β : ℝ) (A S : Matrix (Fin k) (Fin k) ℝ) :
    gwRegularizedObj β A S = β * (A * S).trace + (1 / 2) * Real.log S.det := by
  rw [gwRegularizedObj]

/-- Optimal value `q⋆_β = sup_{S ∈ 𝒢, S ≻ 0} (β * tr(A * S) + (1 / 2) * log det(S))` of the
log-determinant regularized Goemans-Williamson SDP over `Matrix.elliptope k`. -/
def gwOptimalValue {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  sSup (gwRegularizedObj β A '' {S ∈ Matrix.elliptope k | S.PosDef})

/-- Unfolding lemma for `gwOptimalValue`. -/
theorem gwOptimalValue_def {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    gwOptimalValue β A = sSup (gwRegularizedObj β A '' {S ∈ Matrix.elliptope k | S.PosDef}) := by
  rw [gwOptimalValue]

/-- Optimal value `sup_{S ∈ 𝒢} tr(A * S)` of the unregularized Goemans-Williamson SDP over
`Matrix.elliptope k`. -/
def gwMaxCutValue {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  sSup ((fun S : Matrix (Fin k) (Fin k) ℝ ↦ (A * S).trace) '' Matrix.elliptope k)

/-- Unfolding lemma for `gwMaxCutValue`. -/
theorem gwMaxCutValue_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    gwMaxCutValue A =
      sSup ((fun S : Matrix (Fin k) (Fin k) ℝ ↦ (A * S).trace) '' Matrix.elliptope k) := by
  rw [gwMaxCutValue]

/-! ### Strictly Lower-Triangular Elliptope Support and Wishart Constants -/

/-- `(TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)` lies in `Matrix.elliptope k`
whenever it is positive semidefinite. -/
theorem coe_correlationMatrix_mem_elliptope {k : ℕ} {L : TauCeti.strictLowerTriangle k → ℝ}
    (hL : ((TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)).PosSemidef) :
    (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) ∈ Matrix.elliptope k :=
  Matrix.mem_elliptope_iff.mpr
    ⟨hL, Matrix.isStandardized_iff.mpr (TauCeti.coe_correlationMatrix_apply_self L)⟩

/-- The feasible set `ℒ = {L | (S(L)).PosSemidef}` of strictly lower-triangular coordinates
generating unit-diagonal positive semidefinite correlation matrices via `TauCeti.correlationMatrix`.
-/
def strictLowerSupport (k : ℕ) : Set (TauCeti.strictLowerTriangle k → ℝ) :=
  {L : TauCeti.strictLowerTriangle k → ℝ |
    (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).PosSemidef}

/-- Unfolding lemma for `strictLowerSupport`. -/
theorem strictLowerSupport_def (k : ℕ) :
    strictLowerSupport k =
      {L : TauCeti.strictLowerTriangle k → ℝ |
        (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).PosSemidef} := by
  rw [strictLowerSupport]

/-- Membership characterization for `strictLowerSupport`. -/
@[simp]
theorem mem_strictLowerSupport_iff {k : ℕ} {L : TauCeti.strictLowerTriangle k → ℝ} :
    L ∈ strictLowerSupport k ↔
      (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).PosSemidef := by
  rw [strictLowerSupport_def]
  rfl

/-- `strictLowerSupport k` coincides with `closure (TauCeti.posDefCorrelationRegion k)`. -/
theorem strictLowerSupport_eq_closure (k : ℕ) :
    strictLowerSupport k = closure (TauCeti.posDefCorrelationRegion k) := by
  rw [strictLowerSupport_def, TauCeti.closure_posDefCorrelationRegion]

/-- `strictLowerSupport k` is closed. -/
theorem isClosed_strictLowerSupport (k : ℕ) : IsClosed (strictLowerSupport k) := by
  rw [strictLowerSupport_eq_closure]
  exact isClosed_closure

/-- `strictLowerSupport k` is Borel measurable. -/
theorem measurableSet_strictLowerSupport (k : ℕ) : MeasurableSet (strictLowerSupport k) :=
  (isClosed_strictLowerSupport k).measurableSet

/-- `strictLowerSupport k` is compact. -/
theorem isCompact_strictLowerSupport (k : ℕ) : IsCompact (strictLowerSupport k) := by
  rw [strictLowerSupport_eq_closure]
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, (TauCeti.isBounded_posDefCorrelationRegion k).closure⟩

/-- Almost every point of `strictLowerSupport k` yields a strictly positive definite correlation
matrix. -/
theorem ae_posDef_of_mem_strictLowerSupport (k : ℕ) :
    ∀ᵐ L : TauCeti.strictLowerTriangle k → ℝ ∂volume,
      L ∈ strictLowerSupport k → L ∈ TauCeti.posDefCorrelationRegion k := by
  have hfront : volume (frontier (TauCeti.posDefCorrelationRegion k)) = 0 :=
    TauCeti.volume_frontier_posDefCorrelationRegion k
  have hmem : ∀ᵐ L ∂volume, L ∉ frontier (TauCeti.posDefCorrelationRegion k) :=
    (ae_iff.mpr (by simpa using hfront))
  filter_upwards [hmem] with L hL hsupp
  rw [strictLowerSupport_eq_closure] at hsupp
  by_contra hnot
  have hfront_mem : L ∈ frontier (TauCeti.posDefCorrelationRegion k) := by
    rw [frontier, (TauCeti.isOpen_posDefCorrelationRegion k).interior_eq]
    exact ⟨hsupp, hnot⟩
  exact hL hfront_mem

/-- The Wishart / Stiefel normalization constant
`C_{n,k} = (√(2π))^{n k} / c(n, k) = π^{n k / 2} / Γ_k(n / 2)`. -/
def wishartNormConst (n k : ℕ) : ℝ :=
  Real.pi ^ (((n : ℝ) * (k : ℝ)) / 2) / TauCeti.multivariateGamma k ((n : ℝ) / 2)

/-- Unfolding lemma for `wishartNormConst`. -/
theorem wishartNormConst_def (n k : ℕ) :
    wishartNormConst n k =
      Real.pi ^ (((n : ℝ) * (k : ℝ)) / 2) / TauCeti.multivariateGamma k ((n : ℝ) / 2) := by
  rw [wishartNormConst]

/-- For `k ≤ n`, `wishartNormConst n k` is strictly positive. -/
theorem wishartNormConst_pos {n k : ℕ} (hk : k ≤ n) :
    0 < wishartNormConst n k := by
  rw [wishartNormConst_def]
  have h1 : 0 < Real.pi ^ (((n : ℝ) * (k : ℝ)) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have ha : ((k : ℝ) - 1) / 2 < (n : ℝ) / 2 := by
    have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
    linarith
  have h2 : 0 < TauCeti.multivariateGamma k ((n : ℝ) / 2) :=
    TauCeti.multivariateGamma_pos ha
  exact div_pos h1 h2

/-- Equivalence with the paper's explicit formula in the footnote to Theorem 4 (`main.tex:157`):
`C_{n,k} = (√(2π))^{nk} / (π^{(k²-k)/4} 2^{nk/2} ∏_{j=0}^{k-1} Γ((n-j)/2))`. -/
theorem wishartNormConst_eq_paper_formula (n k : ℕ) :
    wishartNormConst n k =
      (Real.sqrt (2 * Real.pi)) ^ (n * k) /
        (Real.pi ^ (((k : ℝ) ^ 2 - (k : ℝ)) / 4) * (2 : ℝ) ^ (((n : ℝ) * (k : ℝ)) / 2) *
          ∏ j : Fin k, Real.Gamma (((n : ℝ) - (j.1 : ℝ)) / 2)) := by
  rw [wishartNormConst_def, TauCeti.multivariateGamma_def]
  have hnum : (Real.sqrt (2 * Real.pi)) ^ (n * k) =
      (2 : ℝ) ^ (((n : ℝ) * (k : ℝ)) / 2) * Real.pi ^ (((n : ℝ) * (k : ℝ)) / 2) := by
    rw [← Real.rpow_natCast (Real.sqrt (2 * Real.pi)) (n * k), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), Nat.cast_mul, Real.mul_rpow zero_le_two Real.pi_pos.le]
    congr 2 <;> ring
  have hpi : (((k : ℝ) ^ 2 - (k : ℝ)) / 4) = ((k : ℝ) * ((k : ℝ) - 1)) / 4 := by ring
  have hprod : (∏ j : Fin k, Real.Gamma (((n : ℝ) - (j.1 : ℝ)) / 2)) =
      ∏ i : Fin k, Real.Gamma ((n : ℝ) / 2 - (i.1 : ℝ) / 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  rw [hnum, hpi, hprod]
  have h2ne : (2 : ℝ) ^ (((n : ℝ) * (k : ℝ)) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos two_pos _).ne'
  calc
    Real.pi ^ (((n : ℝ) * (k : ℝ)) / 2) /
        (Real.pi ^ (((k : ℝ) * ((k : ℝ) - 1)) / 4) *
          ∏ i : Fin k, Real.Gamma ((n : ℝ) / 2 - (i.1 : ℝ) / 2))
      = ((2 : ℝ) ^ (((n : ℝ) * (k : ℝ)) / 2) * Real.pi ^ (((n : ℝ) * (k : ℝ)) / 2)) /
          ((2 : ℝ) ^ (((n : ℝ) * (k : ℝ)) / 2) *
            (Real.pi ^ (((k : ℝ) * ((k : ℝ) - 1)) / 4) *
              ∏ i : Fin k, Real.Gamma ((n : ℝ) / 2 - (i.1 : ℝ) / 2))) := by
          rw [mul_div_mul_left _ _ h2ne]
    _ = ((2 : ℝ) ^ (((n : ℝ) * (k : ℝ)) / 2) * Real.pi ^ (((n : ℝ) * (k : ℝ)) / 2)) /
          (Real.pi ^ (((k : ℝ) * ((k : ℝ) - 1)) / 4) * (2 : ℝ) ^ (((n : ℝ) * (k : ℝ)) / 2) *
            ∏ i : Fin k, Real.Gamma ((n : ℝ) / 2 - (i.1 : ℝ) / 2)) := by
          ring_nf

/-- The unnormalized density `p_L(L) = 2^k C_{n,k} exp(β n tr(S(L) A)) det(S(L))^{(n-k-1)/2}` of
the strictly lower-triangular entries `L` of `Xᵀ * X`. -/
def strictLowerDensity (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (L : TauCeti.strictLowerTriangle k → ℝ) : ℝ :=
  (2 : ℝ) ^ k * wishartNormConst n k *
    Real.exp (β * (n : ℝ) *
      ((TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) * A).trace) *
    (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).det ^
      (((n : ℝ) - (k : ℝ) - 1) / 2)

/-- Unfolding lemma for `strictLowerDensity`. -/
theorem strictLowerDensity_def (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (L : TauCeti.strictLowerTriangle k → ℝ) :
    strictLowerDensity n k β A L =
      (2 : ℝ) ^ k * wishartNormConst n k *
        Real.exp (β * (n : ℝ) *
          ((TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) * A).trace) *
        (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).det ^
          (((n : ℝ) - (k : ℝ) - 1) / 2) := by
  rw [strictLowerDensity]

end Papers.arxiv_2506_02220

end
