module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Distributions.WickComplex
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.MatrixNormal.PDF

import PaperLib.Probability.Moments.Isserlis
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Real and Complex Ginibre Matrix Ensembles

Formalization of the real (`β = 1`) and complex (`β = 2`) Ginibre ensembles from Section 1.1
(Definition 1 and `\label{rmk1}`) of Rahman, Munoz George, and Mingo (`arXiv:2510.22308`,
2025-10-25): probability measures and Lebesgue densities, realizations in terms of independent
standard real Gaussians, entry integrability, joint entry independence, and entry means and
covariances.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- **Real Ginibre ensemble (Definition 1)**: `realGinibreMeasure`, `realGinibrePDF`,
  `realGinibrePDF_eq_prod`, `realGinibrePDF_eq_matrixNormalPDFReal`,
  `realGinibreMeasure_eq_withDensity`, `hasLaw_vec_realGinibreMeasure`,
  `hasLaw_realGinibre_of_stdRealGaussianPi`, `hasLaw_stdRealGaussianPi_realGinibre`.
- **Complex Ginibre ensemble (Definition 1)**: `complexEntryCoordEquiv`,
  `complexMatrixOfRealCoords`, `realCoordsOfComplexMatrix`, `complexGinibreMeasure`,
  `complexGinibrePDF`, `complexGinibrePDF_eq_prod`, `complexGinibreMeasure_eq_withDensity`,
  `hasLaw_entry_complexGinibreMeasure`, `hasLaw_complexGinibre_of_stdRealGaussianPi`,
  `hasLaw_stdRealGaussianPi_complexGinibre`, `complexEntryCoeff`,
  `complexMatrix_entry_eq_linForm`, `complexMatrix_star_entry_eq_linForm`.
- **Entry integrability, independence & covariances**:
  `integrable_prod_realGinibre_entry`, `integrable_prod_complexGinibre_entry`,
  `map_entry_realGinibreMeasure`, `hasLaw_entry_realGinibreMeasure`,
  `iIndepFun_realGinibreMeasure`, `integral_realGinibre_entry`, `integral_realGinibre_entry_mul`,
  `iIndepFun_complexGinibreMeasure`, `integral_complexGinibre_entry`,
  `integral_complexGinibre_entry_mul`, `integral_complexGinibre_entry_mul_star`,
  `integral_star_mul_complexGinibre_entry`, `integral_norm_sq_complexGinibre_entry`.
- **Non-vacuity witnesses (`M = 2, N = 2`)**:
  `realGinibreMeasure_fin_two_univ`, `complexGinibreMeasure_fin_two_univ`,
  `integral_realGinibre_fin_two_cov_ne_zero`, `integral_complexGinibre_fin_two_cov_ne_zero`.

## Source correspondence

- `AnnularPairings.tex`, Section 1.1:
  - Definition 1 (`GOE, GUE, LOE, and LUE`, Ginibre preamble, lines 107–116).
  - Remark 1 (`\label{rmk1}`, lines 125–127).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_22308

open Finset MeasureTheory Matrix ProbabilityTheory Real
open scoped BigOperators ComplexOrder Kronecker Matrix NNReal RealInnerProductSpace

/-! ### 1. Real Ginibre Ensemble (Definition 1) -/

section RealGinibre

/-- The `M × N` **real Ginibre ensemble** probability measure on `Matrix (Fin M) (Fin N) ℝ`,
defined as the matrix normal law `matrixNormalMeasure 0 ((1 / 2 : ℝ) • 1) 1`, so that entries are
independent centered real Gaussians of variance `1 / 2`. -/
noncomputable def realGinibreMeasure (M N : ℕ) : Measure (Matrix (Fin M) (Fin N) ℝ) :=
  TauCeti.Probability.matrixNormalMeasure 0 ((1 / 2 : ℝ) • 1) 1

theorem realGinibreMeasure_def (M N : ℕ) :
    realGinibreMeasure M N = TauCeti.Probability.matrixNormalMeasure 0 ((1 / 2 : ℝ) • 1) 1 :=
  rfl

/-- `realGinibreMeasure M N` is a probability measure. -/
instance instIsProbabilityMeasureRealGinibreMeasure (M N : ℕ) :
    IsProbabilityMeasure (realGinibreMeasure M N) := by
  rw [realGinibreMeasure_def]
  infer_instance

/-- The probability density function `P(G) = π ^ (-MN / 2) * exp (-Tr (Gᵀ * G))` of the `M × N`
real Ginibre ensemble with respect to product Lebesgue measure on matrix entries. -/
noncomputable def realGinibrePDF (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  Real.pi ^ (-((M * N : ℝ) / 2)) * Real.exp (-(Gᵀ * G).trace)

theorem realGinibrePDF_def (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℝ) :
    realGinibrePDF M N G = Real.pi ^ (-((M * N : ℝ) / 2)) * Real.exp (-(Gᵀ * G).trace) :=
  rfl

/-- `realGinibrePDF M N G` is strictly positive everywhere. -/
theorem realGinibrePDF_pos (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℝ) :
    0 < realGinibrePDF M N G := by
  rw [realGinibrePDF_def]
  positivity

/-- `realGinibrePDF M N G` is nonnegative everywhere. -/
theorem realGinibrePDF_nonneg (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℝ) :
    0 ≤ realGinibrePDF M N G :=
  (realGinibrePDF_pos M N G).le

/-- Measurability of `realGinibrePDF M N`. -/
@[fun_prop]
theorem measurable_realGinibrePDF (M N : ℕ) : Measurable (realGinibrePDF M N) := by
  have heq : realGinibrePDF M N =
      fun G ↦ Real.pi ^ (-((M * N : ℝ) / 2)) * Real.exp (-(Gᵀ * G).trace) :=
    funext (realGinibrePDF_def M N)
  rw [heq]
  fun_prop

/-- Product factorization of the real Ginibre density:
`P(G) = ∏ i, ∏ j, π ^ (-1 / 2) * exp (-(G i j) ^ 2)`. -/
theorem realGinibrePDF_eq_prod (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℝ) :
    realGinibrePDF M N G =
      ∏ i : Fin M, ∏ j : Fin N, Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-(G i j) ^ 2) := by
  rw [realGinibrePDF_def]
  have htr : (Gᵀ * G).trace = ∑ i : Fin M, ∑ j : Fin N, (G i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  rw [htr]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 2
  ring

private lemma half_smul_one_posDef (M : ℕ) :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (by norm_num)

private lemma half_smul_one_inv (M : ℕ) :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ = (2 : ℝ) • 1 := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
  norm_num

/-- Identification of `realGinibrePDF` with `matrixNormalPDFReal 0 ((1 / 2 : ℝ) • 1) 1`. -/
theorem realGinibrePDF_eq_matrixNormalPDFReal (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℝ) :
    realGinibrePDF M N G =
      TauCeti.Probability.matrixNormalPDFReal 0 ((1 / 2 : ℝ) • 1) 1 G := by
  have hU := half_smul_one_posDef M
  have hV : (1 : Matrix (Fin N) (Fin N) ℝ).PosDef := Matrix.PosDef.one
  rw [TauCeti.Probability.matrixNormalPDFReal_of_posDef 0 G hU hV, realGinibrePDF_def]
  simp only [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one, inv_one,
    sub_zero, Matrix.one_mul, half_smul_one_inv, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have htr : -(2 * (Gᵀ * G).trace) / 2 = -(Gᵀ * G).trace := by ring
  rw [htr]
  congr 1
  have hpow : (((1 / 2 : ℝ) ^ M) ^ (-(N : ℝ) / 2)) = (2 : ℝ) ^ ((M * N : ℝ) / 2) := by
    rw [show (1 / 2 : ℝ) ^ M = (2 : ℝ) ^ (-(M : ℝ)) by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)],
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hpi : (2 * Real.pi) ^ (-((M : ℝ) * (N : ℝ)) / 2) =
      Real.pi ^ (-((M * N : ℝ) / 2)) * (2 : ℝ) ^ (-((M * N : ℝ) / 2)) := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, mul_comm (Real.pi ^ _)]
    congr 2 <;> ring
  rw [hpow, Real.one_rpow, mul_one, hpi, mul_assoc, ← Real.rpow_add (by norm_num)]
  simp

/-- **Lebesgue density of the real Ginibre ensemble** (Definition 1):
`realGinibreMeasure M N = volume.withDensity (fun G ↦ ENNReal.ofReal (realGinibrePDF M N G))`. -/
theorem realGinibreMeasure_eq_withDensity (M N : ℕ) :
    realGinibreMeasure M N =
      volume.withDensity (fun G ↦ ENNReal.ofReal (realGinibrePDF M N G)) := by
  rw [realGinibreMeasure_def,
    TauCeti.Probability.matrixNormalMeasure_eq_withDensity 0 (half_smul_one_posDef M)
      Matrix.PosDef.one]
  refine withDensity_congr_ae (ae_of_all _ fun G ↦ ?_)
  rw [TauCeti.Probability.matrixNormalPDF_eq_ofReal]
  dsimp only
  rw [← realGinibrePDF_eq_matrixNormalPDFReal]

/-- The real Ginibre density integrates to `1` over Lebesgue measure. -/
theorem integral_realGinibrePDF_eq_one (M N : ℕ) :
    ∫ G : Matrix (Fin M) (Fin N) ℝ, realGinibrePDF M N G = 1 := by
  simp_rw [realGinibrePDF_eq_matrixNormalPDFReal]
  exact TauCeti.Probability.integral_matrixNormalPDFReal_eq_one
    (0 : Matrix (Fin M) (Fin N) ℝ) (half_smul_one_posDef M) Matrix.PosDef.one

/-- The real Ginibre density is Lebesgue integrable. -/
theorem integrable_realGinibrePDF (M N : ℕ) :
    Integrable (realGinibrePDF M N) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_realGinibrePDF_eq_one]
  exact one_ne_zero

private noncomputable def realEntryScaleEquiv (M N : ℕ) :
    Matrix (Fin M) (Fin N) ℝ ≃ᵐ (Fin (M * N) → ℝ) where
  toFun G k := Real.sqrt 2 * G (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun g := Matrix.of fun i j ↦ (Real.sqrt 2)⁻¹ * g (finProdFinEquiv (i, j))
  left_inv G := by
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    ext i j
    simp only [Matrix.of_apply]
    rw [← mul_assoc, inv_mul_cancel₀ hs2, one_mul, Equiv.symm_apply_apply]
  right_inv g := by
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    ext k
    simp only [Matrix.of_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hs2, one_mul, Equiv.apply_symm_apply]
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    exact measurable_const.mul Matrix.measurable_apply
  measurable_invFun := by
    change Measurable fun g : Fin (M * N) → ℝ ↦
      Matrix.of fun i j ↦ (Real.sqrt 2)⁻¹ * g (finProdFinEquiv (i, j))
    fun_prop

private lemma measurable_vec_matrix {M N : ℕ} :
    Measurable (fun G : Matrix (Fin M) (Fin N) ℝ ↦
      WithLp.toLp 2 fun p : Fin M × Fin N ↦ G p.1 p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin M × Fin N ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)

/-- Vectorization of `realGinibreMeasure M N` to `EuclideanSpace ℝ (Fin M × Fin N)` has centered
multivariate Gaussian law with covariance `(1 / 2 : ℝ) • 1`. -/
theorem hasLaw_vec_realGinibreMeasure (M N : ℕ) :
    HasLaw (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        WithLp.toLp 2 fun p : Fin M × Fin N ↦ G p.1 p.2)
      (multivariateGaussian 0 ((1 / 2 : ℝ) • 1)) (realGinibreMeasure M N) := by
  let e : Fin M × Fin N ≃ Fin N × Fin M := Equiv.prodComm (Fin M) (Fin N)
  have hvec : (realGinibreMeasure M N).map (fun G : Matrix (Fin M) (Fin N) ℝ ↦
      WithLp.toLp 2 G.vec) =
      multivariateGaussian (WithLp.toLp 2 (0 : Matrix (Fin M) (Fin N) ℝ).vec)
        ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((1 / 2 : ℝ) • 1)) := by
    rw [realGinibreMeasure_def]
    exact TauCeti.Probability.map_vec_matrixNormalMeasure 0
      (half_smul_one_posDef M).posSemidef Matrix.PosSemidef.one
  have hcov : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ
      ((1 / 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ))) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ) := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  have hzero : WithLp.toLp 2 (0 : Matrix (Fin M) (Fin N) ℝ).vec = 0 := by
    ext ⟨j, i⟩; simp [Matrix.vec]
  rw [hcov, hzero] at hvec
  have hswap := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N × Fin M))
    ((Matrix.PosSemidef.one (n := Fin N × Fin M)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)) e
  have hsub : ((1 / 2 : ℝ) • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ)).submatrix e e =
      (1 / 2 : ℝ) • 1 := by
    ext p q
    simp [e, Matrix.one_apply]
  have hzero' : (WithLp.toLp 2 fun k : Fin M × Fin N ↦
      (0 : EuclideanSpace ℝ (Fin N × Fin M)) (e k)) = 0 := by
    ext p; simp
  have hm₁ : Measurable (fun x : EuclideanSpace ℝ (Fin N × Fin M) ↦
      WithLp.toLp 2 fun k : Fin M × Fin N ↦ x (e k)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin M × Fin N ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ (EuclideanSpace.proj (e k)).continuous.measurable)
  have hm₂ : Measurable (fun G : Matrix (Fin M) (Fin N) ℝ ↦ WithLp.toLp 2 G.vec) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin M ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  rw [hsub, hzero', ← hvec, Measure.map_map hm₁ hm₂] at hswap
  refine ⟨measurable_vec_matrix.aemeasurable, ?_⟩
  convert hswap using 2
  ext G p
  simp [e, Matrix.vec]

/-- Realization of `realGinibreMeasure M N` from independent standard real Gaussians
`stdRealGaussianPi (M * N)` scaled by `(Real.sqrt 2)⁻¹`. -/
theorem hasLaw_realGinibre_of_stdRealGaussianPi (M N : ℕ) :
    HasLaw (fun g : Fin (M * N) → ℝ ↦
        Matrix.of fun i j ↦ (Real.sqrt 2)⁻¹ * g (finProdFinEquiv (i, j)))
      (realGinibreMeasure M N) (stdRealGaussianPi (M * N)) := by
  let Φ : (Fin (M * N) → ℝ) → Matrix (Fin M) (Fin N) ℝ :=
    fun g ↦ Matrix.of fun i j ↦ (Real.sqrt 2)⁻¹ * g (finProdFinEquiv (i, j))
  let Ψ : Matrix (Fin M) (Fin N) ℝ → EuclideanSpace ℝ (Fin M × Fin N) :=
    fun G ↦ WithLp.toLp 2 fun p : Fin M × Fin N ↦ G p.1 p.2
  let Ψinv : EuclideanSpace ℝ (Fin M × Fin N) → Matrix (Fin M) (Fin N) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ x (i, j)
  have hΦ_meas : Measurable Φ := by fun_prop
  have hΨ_meas : Measurable Ψ := measurable_vec_matrix
  have hΨinv_meas : Measurable Ψinv := by
    refine measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ ?_
    exact (EuclideanSpace.proj _).continuous.measurable
  refine ⟨hΦ_meas.aemeasurable, ?_⟩
  suffices hpush : ((stdRealGaussianPi (M * N)).map Φ).map Ψ = (realGinibreMeasure M N).map Ψ by
    have hid : Ψinv ∘ Ψ = id := funext fun G ↦ by ext i j; rfl
    calc (stdRealGaussianPi (M * N)).map Φ
        = (((stdRealGaussianPi (M * N)).map Φ).map Ψ).map Ψinv := by
          rw [Measure.map_map hΨinv_meas hΨ_meas, hid, Measure.map_id]
      _ = ((realGinibreMeasure M N).map Ψ).map Ψinv := by rw [hpush]
      _ = realGinibreMeasure M N := by
          rw [Measure.map_map hΨinv_meas hΨ_meas, hid, Measure.map_id]
  rw [Measure.map_map hΨ_meas hΦ_meas, (hasLaw_vec_realGinibreMeasure M N).map_eq]
  let pEquiv := MeasurableEquiv.piCongrLeft (fun _ : Fin M × Fin N ↦ ℝ) finProdFinEquiv.symm
  have hcomp : Ψ ∘ Φ =
      (fun z : EuclideanSpace ℝ (Fin M × Fin N) ↦ (0 : EuclideanSpace ℝ (Fin M × Fin N)) +
        (Real.sqrt 2)⁻¹ • z) ∘ (WithLp.toLp 2) ∘ pEquiv := by
    ext g p
    simp [Ψ, Φ, pEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpi : (stdRealGaussianPi (M * N)).map pEquiv =
      Measure.pi fun _ : Fin M × Fin N ↦ gaussianReal 0 1 := by
    rw [stdRealGaussianPi_def]
    exact Measure.pi_map_piCongrLeft finProdFinEquiv.symm (μ := fun _ ↦ gaussianReal 0 1)
  have htoLp : Measurable
      (WithLp.toLp 2 : (Fin M × Fin N → ℝ) → EuclideanSpace ℝ (Fin M × Fin N)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hscale : Measurable (fun z : EuclideanSpace ℝ (Fin M × Fin N) ↦
      (0 : EuclideanSpace ℝ (Fin M × Fin N)) + (Real.sqrt 2)⁻¹ • z) :=
    (continuous_const_add _).measurable.comp (continuous_const_smul _).measurable
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  rw [hcomp, ← Measure.map_map hscale (htoLp.comp pEquiv.measurable),
    ← Measure.map_map htoLp pEquiv.measurable, hpi,
    show (Measure.pi fun _ : Fin M × Fin N ↦ gaussianReal 0 1) =
      Measure.pi fun i : Fin M × Fin N ↦
        gaussianReal ((0 : EuclideanSpace ℝ (Fin M × Fin N)) i) 1 from rfl,
    ← TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0 (Real.sqrt 2)⁻¹,
    smul_zero, add_zero, hsq]

/-- Extracting the standard real Gaussian vector `stdRealGaussianPi (M * N)` from a real Ginibre
matrix by scaling its entries by `Real.sqrt 2`. -/
theorem hasLaw_stdRealGaussianPi_realGinibre (M N : ℕ) :
    HasLaw (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        fun k : Fin (M * N) ↦ Real.sqrt 2 * G (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (stdRealGaussianPi (M * N)) (realGinibreMeasure M N) := by
  have hid : (realEntryScaleEquiv M N ∘
      fun g : Fin (M * N) → ℝ ↦
        Matrix.of fun i j ↦ (Real.sqrt 2)⁻¹ * g (finProdFinEquiv (i, j))) = id := by
    ext g k
    simpa [realEntryScaleEquiv] using congr_fun ((realEntryScaleEquiv M N).right_inv g) k
  change HasLaw (realEntryScaleEquiv M N) (stdRealGaussianPi (M * N)) (realGinibreMeasure M N)
  rw [← (hasLaw_realGinibre_of_stdRealGaussianPi M N).map_eq]
  refine ⟨(realEntryScaleEquiv M N).measurable.aemeasurable, ?_⟩
  rw [Measure.map_map (realEntryScaleEquiv M N).measurable (by fun_prop), hid, Measure.map_id]

end RealGinibre

/-! ### 2. Complex Ginibre Ensemble (Definition 1) -/

section ComplexGinibre

/-- Equivalence indexing the `2 * (M * N)` real and imaginary coordinates of an `M × N` complex
matrix: `(0, (i, j))` selects the real part and `(1, (i, j))` selects the imaginary part. -/
def complexEntryCoordEquiv (M N : ℕ) :
    Fin 2 × (Fin M × Fin N) ≃ Fin (2 * (M * N)) :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv

theorem complexEntryCoordEquiv_def (M N : ℕ) :
    complexEntryCoordEquiv M N =
      (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv :=
  rfl

/-- Assembling an `M × N` complex matrix from `2 * (M * N)` real Gaussian coordinates scaled by
`(Real.sqrt 2)⁻¹`. -/
noncomputable def complexMatrixOfRealCoords (M N : ℕ) (g : Fin (2 * (M * N)) → ℝ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    ⟨(Real.sqrt 2)⁻¹ * g (complexEntryCoordEquiv M N (0, (i, j))),
      (Real.sqrt 2)⁻¹ * g (complexEntryCoordEquiv M N (1, (i, j)))⟩

theorem complexMatrixOfRealCoords_def (M N : ℕ) (g : Fin (2 * (M * N)) → ℝ) :
    complexMatrixOfRealCoords M N g =
      Matrix.of fun i j ↦
        ⟨(Real.sqrt 2)⁻¹ * g (complexEntryCoordEquiv M N (0, (i, j))),
          (Real.sqrt 2)⁻¹ * g (complexEntryCoordEquiv M N (1, (i, j)))⟩ :=
  rfl

@[simp, grind =]
theorem complexMatrixOfRealCoords_apply (M N : ℕ) (g : Fin (2 * (M * N)) → ℝ)
    (i : Fin M) (j : Fin N) :
    complexMatrixOfRealCoords M N g i j =
      ⟨(Real.sqrt 2)⁻¹ * g (complexEntryCoordEquiv M N (0, (i, j))),
        (Real.sqrt 2)⁻¹ * g (complexEntryCoordEquiv M N (1, (i, j)))⟩ :=
  rfl

/-- Measurability of `complexMatrixOfRealCoords M N`. -/
@[fun_prop]
theorem measurable_complexMatrixOfRealCoords (M N : ℕ) :
    Measurable (complexMatrixOfRealCoords M N) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have heq : (fun g : Fin (2 * (M * N)) → ℝ ↦ complexMatrixOfRealCoords M N g i j) =
      fun g ↦ (((Real.sqrt 2)⁻¹ * g (complexEntryCoordEquiv M N (0, (i, j))) : ℝ) : ℂ) +
        (((Real.sqrt 2)⁻¹ * g (complexEntryCoordEquiv M N (1, (i, j))) : ℝ) : ℂ) * Complex.I := by
    ext g
    apply Complex.ext <;>
      simp only [complexMatrixOfRealCoords_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
        mul_one, sub_zero, add_zero, zero_add]
  rw [heq]
  exact (Complex.measurable_ofReal.comp (measurable_const.mul (measurable_pi_apply _))).add
    ((Complex.measurable_ofReal.comp (measurable_const.mul (measurable_pi_apply _))).mul
      measurable_const)

/-- Extracting the `2 * (M * N)` standardized real coordinates from an `M × N` complex matrix by
scaling real and imaginary parts by `Real.sqrt 2`. -/
noncomputable def realCoordsOfComplexMatrix (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ)
    (k : Fin (2 * (M * N))) : ℝ :=
  let p := (complexEntryCoordEquiv M N).symm k
  Real.sqrt 2 * if p.1 = 0 then (G p.2.1 p.2.2).re else (G p.2.1 p.2.2).im

theorem realCoordsOfComplexMatrix_def (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ)
    (k : Fin (2 * (M * N))) :
    realCoordsOfComplexMatrix M N G k =
      let p := (complexEntryCoordEquiv M N).symm k
      Real.sqrt 2 * if p.1 = 0 then (G p.2.1 p.2.2).re else (G p.2.1 p.2.2).im :=
  rfl

@[simp, grind =]
theorem realCoordsOfComplexMatrix_apply_zero (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    realCoordsOfComplexMatrix M N G (complexEntryCoordEquiv M N (0, (i, j))) =
      Real.sqrt 2 * (G i j).re := by
  simp [realCoordsOfComplexMatrix_def]

@[simp, grind =]
theorem realCoordsOfComplexMatrix_apply_one (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    realCoordsOfComplexMatrix M N G (complexEntryCoordEquiv M N (1, (i, j))) =
      Real.sqrt 2 * (G i j).im := by
  simp [realCoordsOfComplexMatrix_def]

/-- Measurability of `realCoordsOfComplexMatrix M N`. -/
@[fun_prop]
theorem measurable_realCoordsOfComplexMatrix (M N : ℕ) :
    Measurable (realCoordsOfComplexMatrix M N) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have heq : (fun G : Matrix (Fin M) (Fin N) ℂ ↦ realCoordsOfComplexMatrix M N G k) =
      fun G ↦
        let p := (complexEntryCoordEquiv M N).symm k
        Real.sqrt 2 * if p.1 = 0 then (G p.2.1 p.2.2).re else (G p.2.1 p.2.2).im :=
    funext fun G ↦ realCoordsOfComplexMatrix_def M N G k
  rw [heq]
  dsimp only
  split_ifs <;> fun_prop

private lemma realCoordsOfComplexMatrix_complexMatrixOfRealCoords (M N : ℕ)
    (g : Fin (2 * (M * N)) → ℝ) :
    realCoordsOfComplexMatrix M N (complexMatrixOfRealCoords M N g) = g := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext k
  rw [realCoordsOfComplexMatrix_def]
  have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b ↦ by fin_cases b <;> simp
  rcases hfin2 ((complexEntryCoordEquiv M N).symm k).1 with h0 | h1
  · simp only [h0, ↓reduceIte, complexMatrixOfRealCoords_apply, ← mul_assoc,
      mul_inv_cancel₀ hs2, one_mul]
    congr 1
    have hp : (0, ((complexEntryCoordEquiv M N).symm k).2) = (complexEntryCoordEquiv M N).symm k :=
      Prod.ext h0.symm rfl
    rw [hp, Equiv.apply_symm_apply]
  · simp only [h1, Fin.isValue, one_ne_zero, ↓reduceIte, complexMatrixOfRealCoords_apply,
      ← mul_assoc, mul_inv_cancel₀ hs2, one_mul]
    congr 1
    have hp : (1, ((complexEntryCoordEquiv M N).symm k).2) = (complexEntryCoordEquiv M N).symm k :=
      Prod.ext h1.symm rfl
    rw [hp, Equiv.apply_symm_apply]

/-- The `M × N` **complex Ginibre ensemble** probability measure on `Matrix (Fin M) (Fin N) ℂ`,
defined as the matrix pushforward of the standard proper complex Gaussian law
`properComplexGaussianMeasure 0 1` on `Fin M × Fin N → ℂ`. -/
noncomputable def complexGinibreMeasure (M N : ℕ) : Measure (Matrix (Fin M) (Fin N) ℂ) :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1).map
    (fun z ↦ Matrix.of fun i j ↦ z (i, j))

theorem complexGinibreMeasure_def (M N : ℕ) :
    complexGinibreMeasure M N =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1).map
        (fun z ↦ Matrix.of fun i j ↦ z (i, j)) :=
  rfl

/-- `complexGinibreMeasure M N` is a probability measure. -/
instance instIsProbabilityMeasureComplexGinibreMeasure (M N : ℕ) :
    IsProbabilityMeasure (complexGinibreMeasure M N) := by
  rw [complexGinibreMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun z : Fin M × Fin N → ℂ ↦
    Matrix.of fun i j ↦ z (i, j)).aemeasurable).mpr inferInstance

/-- The probability density function `P(G) = π ^ (-MN) * exp (-Re (Tr (Gᴴ * G)))` of the `M × N`
complex Ginibre ensemble with respect to product Lebesgue measure on matrix entries. -/
noncomputable def complexGinibrePDF (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  Real.pi ^ (-(M * N : ℝ)) * Real.exp (-(Gᴴ * G).trace.re)

theorem complexGinibrePDF_def (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ) :
    complexGinibrePDF M N G = Real.pi ^ (-(M * N : ℝ)) * Real.exp (-(Gᴴ * G).trace.re) :=
  rfl

/-- `complexGinibrePDF M N G` is strictly positive everywhere. -/
theorem complexGinibrePDF_pos (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ) :
    0 < complexGinibrePDF M N G := by
  rw [complexGinibrePDF_def]
  positivity

/-- `complexGinibrePDF M N G` is nonnegative everywhere. -/
theorem complexGinibrePDF_nonneg (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ) :
    0 ≤ complexGinibrePDF M N G :=
  (complexGinibrePDF_pos M N G).le

/-- Measurability of `complexGinibrePDF M N`. -/
@[fun_prop]
theorem measurable_complexGinibrePDF (M N : ℕ) : Measurable (complexGinibrePDF M N) := by
  have heq : complexGinibrePDF M N =
      fun G ↦ Real.pi ^ (-(M * N : ℝ)) * Real.exp (-(Gᴴ * G).trace.re) :=
    funext (complexGinibrePDF_def M N)
  rw [heq]
  fun_prop

/-- Product factorization of the complex Ginibre density:
`P(G) = ∏ i, ∏ j, π ^ (-1) * exp (-‖G i j‖ ^ 2)`. -/
theorem complexGinibrePDF_eq_prod (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ) :
    complexGinibrePDF M N G =
      ∏ i : Fin M, ∏ j : Fin N, Real.pi ^ (-(1 : ℝ)) * Real.exp (-‖G i j‖ ^ 2) := by
  rw [complexGinibrePDF_def]
  have htr : (Gᴴ * G).trace.re = ∑ i : Fin M, ∑ j : Fin N, ‖G i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, RCLike.star_def, Complex.conj_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 2
  ring

private noncomputable def complexVecToMatrixMeasurableEquiv (M N : ℕ) :
    (Fin M × Fin N → ℂ) ≃ᵐ Matrix (Fin M) (Fin N) ℂ where
  toFun z := Matrix.of fun i j ↦ z (i, j)
  invFun G p := G p.1 p.2
  left_inv z := by ext ⟨i, j⟩; rfl
  right_inv G := by ext i j; rfl
  measurable_toFun := by
    change Measurable fun z : Fin M × Fin N → ℂ ↦ Matrix.of fun i j ↦ z (i, j)
    fun_prop
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply

private lemma volume_preserving_complexVecToMatrix (M N : ℕ) :
    MeasurePreserving (complexVecToMatrixMeasurableEquiv M N) volume volume := by
  let e₀ := MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (Equiv.sigmaEquivProd (Fin M) (Fin N))
  have h₁ : MeasurePreserving e₀.symm (volume : Measure (Fin M × Fin N → ℂ))
      (volume : Measure ((_ : Fin M) × Fin N → ℂ)) := by
    have hp : MeasurePreserving e₀
        (Measure.pi fun _ : (_ : Fin M) × Fin N ↦ (volume : Measure ℂ))
        (Measure.pi fun _ : Fin M × Fin N ↦ (volume : Measure ℂ)) :=
      measurePreserving_piCongrLeft (fun _ : Fin M × Fin N ↦ (volume : Measure ℂ))
        (Equiv.sigmaEquivProd (Fin M) (Fin N))
    simpa only [volume_pi] using hp.symm e₀
  have h₂ : MeasurePreserving (MeasurableEquiv.piCurry (fun (_ : Fin M) (_ : Fin N) ↦ ℂ))
      volume volume := by
    simpa only [volume_pi] using
      TauCeti.measurePreserving_piCurry (fun (_ : Fin M) (_ : Fin N) ↦ (volume : Measure ℂ))
  have h₃ := Matrix.volume_preserving_ofMeasurableEquiv (Fin M) (Fin N) ℂ
  have hcomp : (Matrix.ofMeasurableEquiv (Fin M) (Fin N) ℂ).toEquiv.toFun ∘
      (MeasurableEquiv.piCurry (fun (_ : Fin M) (_ : Fin N) ↦ ℂ)) ∘ e₀.symm =
      complexVecToMatrixMeasurableEquiv M N := by
    ext z i j
    simp only [Function.comp_apply, Matrix.ofMeasurableEquiv, MeasurableEquiv.coe_mk,
      Equiv.toFun_as_coe, Matrix.of_apply, MeasurableEquiv.piCurry_apply, Sigma.curry,
      complexVecToMatrixMeasurableEquiv]
    change (e₀.symm z) ⟨i, j⟩ = z (i, j)
    rfl
  refine (h₃.comp (h₂.comp h₁)).congr (MeasurableEquiv.measurable _) (ae_of_all _ fun z ↦ ?_)
  exact congr_fun hcomp z

/-- **Lebesgue density of the complex Ginibre ensemble** (Definition 1):
`complexGinibreMeasure M N = volume.withDensity (fun G ↦ ENNReal.ofReal (complexGinibrePDF M N G))`.
-/
theorem complexGinibreMeasure_eq_withDensity (M N : ℕ) :
    complexGinibreMeasure M N =
      volume.withDensity (fun G ↦ ENNReal.ofReal (complexGinibrePDF M N G)) := by
  have h1 : (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ).PosDef := Matrix.PosDef.one
  rw [complexGinibreMeasure_def]
  change (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1).map
    (complexVecToMatrixMeasurableEquiv M N) = _
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 h1,
    MeasurableEquiv.map_withDensity, (volume_preserving_complexVecToMatrix M N).map_eq]
  refine withDensity_congr_ae (ae_of_all _ fun G ↦ ?_)
  have hsymm : (complexVecToMatrixMeasurableEquiv M N).symm G = fun p ↦ G p.1 p.2 := rfl
  rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
  dsimp only
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0
      ((complexVecToMatrixMeasurableEquiv M N).symm G) h1,
    hsymm, complexGinibrePDF_def]
  simp only [sub_zero, inv_one,
    Matrix.one_mulVec, Fintype.card_prod, Fintype.card_fin, Matrix.det_one, Complex.one_re, mul_one]
  have hdot : (star (fun p : Fin M × Fin N ↦ G p.1 p.2) ⬝ᵥ fun p ↦ G p.1 p.2).re =
      (Gᴴ * G).trace.re := by
    simp only [dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hdot, div_eq_mul_inv, mul_comm, ← Real.rpow_natCast, ← Real.rpow_neg Real.pi_pos.le]
  simp

/-- The complex Ginibre density integrates to `1` over Lebesgue measure. -/
theorem integral_complexGinibrePDF_eq_one (M N : ℕ) :
    ∫ G : Matrix (Fin M) (Fin N) ℂ, complexGinibrePDF M N G = 1 := by
  have h : complexGinibreMeasure M N Set.univ = 1 := measure_univ
  rw [complexGinibreMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  have htoReal : ∫ G, complexGinibrePDF M N G =
      (∫⁻ G, ENNReal.ofReal (complexGinibrePDF M N G)).toReal := by
    rw [← integral_toReal (measurable_complexGinibrePDF M N).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun G ↦
      (ENNReal.toReal_ofReal (complexGinibrePDF_nonneg M N G)).symm)
  rw [htoReal, h, ENNReal.toReal_one]

/-- The complex Ginibre density is Lebesgue integrable. -/
theorem integrable_complexGinibrePDF (M N : ℕ) :
    Integrable (complexGinibrePDF M N) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_complexGinibrePDF_eq_one]
  exact one_ne_zero

/-- Reading off entries of `complexGinibreMeasure M N` recovers `properComplexGaussianMeasure 0 1`.
-/
theorem hasLaw_entry_complexGinibreMeasure (M N : ℕ) :
    HasLaw (fun G : Matrix (Fin M) (Fin N) ℂ ↦ fun p : Fin M × Fin N ↦ G p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1)
      (complexGinibreMeasure M N) := by
  refine ⟨(measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply).aemeasurable, ?_⟩
  rw [complexGinibreMeasure_def, Measure.map_map (measurable_pi_iff.mpr fun _ ↦
    Matrix.measurable_apply) (by fun_prop)]
  simp [Function.comp_def]

/-- Realization of `complexGinibreMeasure M N` from `2 * (M * N)` independent standard real
Gaussians `stdRealGaussianPi (2 * (M * N))`. -/
theorem hasLaw_complexGinibre_of_stdRealGaussianPi (M N : ℕ) :
    HasLaw (complexMatrixOfRealCoords M N) (complexGinibreMeasure M N)
      (stdRealGaussianPi (2 * (M * N))) := by
  have hmeas : Measurable (complexMatrixOfRealCoords M N) :=
    measurable_complexMatrixOfRealCoords M N
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [complexGinibreMeasure_def,
    TauCeti.Probability.properComplexGaussianMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  let e : (Fin M × Fin N) ⊕ (Fin M × Fin N) ≃ Fin (2 * (M * N)) :=
    { toFun := Sum.elim (fun p ↦ complexEntryCoordEquiv M N (0, p))
        (fun p ↦ complexEntryCoordEquiv M N (1, p))
      invFun := fun k ↦
        let q := (complexEntryCoordEquiv M N).symm k
        if q.1 = 0 then Sum.inl q.2 else Sum.inr q.2
      left_inv := fun s ↦ by
        cases s with
        | inl p => simp
        | inr p => simp
      right_inv := fun k ↦ by
        dsimp only
        have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b ↦ by fin_cases b <;> simp
        rcases hfin2 ((complexEntryCoordEquiv M N).symm k).1 with h0 | h1
        · simp only [h0, ↓reduceIte, Sum.elim_inl]
          have hp : (0, ((complexEntryCoordEquiv M N).symm k).2) =
              (complexEntryCoordEquiv M N).symm k := Prod.ext h0.symm rfl
          rw [hp, Equiv.apply_symm_apply]
        · simp only [h1, Fin.isValue, one_ne_zero, ↓reduceIte, Sum.elim_inr]
          have hp : (1, ((complexEntryCoordEquiv M N).symm k).2) =
              (complexEntryCoordEquiv M N).symm k := Prod.ext h1.symm rfl
          rw [hp, Equiv.apply_symm_apply] }
  let T : (Fin (2 * (M * N)) → ℝ) → Matrix (Fin M) (Fin N) ℂ :=
    complexMatrixOfRealCoords M N
  let Ψ : Matrix (Fin M) (Fin N) ℂ → EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N)) :=
    fun G ↦ TauCeti.complexToRealEuclidean (Fin M × Fin N) fun p ↦ G p.1 p.2
  let Ψinv : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N)) → Matrix (Fin M) (Fin N) ℂ :=
    fun x ↦ Matrix.of fun i j ↦ (TauCeti.complexToRealEuclidean (Fin M × Fin N)).symm x (i, j)
  have hΨ_meas : Measurable Ψ := by fun_prop
  have hΨinv_meas : Measurable Ψinv := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact (continuous_apply (i, j)).measurable.comp
      (TauCeti.complexToRealEuclidean (Fin M × Fin N)).symm.continuous.measurable
  suffices hpush : ((stdRealGaussianPi (2 * (M * N))).map T).map Ψ =
      ((multivariateGaussian (TauCeti.complexToRealEuclidean (Fin M × Fin N) 0)
        (TauCeti.Probability.complexGaussianRealCovariance 1)).map
          ((fun z : Fin M × Fin N → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) ∘
            (TauCeti.complexToRealEuclidean (Fin M × Fin N)).symm)).map Ψ by
    have hid : Ψinv ∘ Ψ = id := funext fun G ↦ by ext i j; simp [Ψinv, Ψ]
    calc (stdRealGaussianPi (2 * (M * N))).map T
        = (((stdRealGaussianPi (2 * (M * N))).map T).map Ψ).map Ψinv := by
          rw [Measure.map_map hΨinv_meas hΨ_meas, hid, Measure.map_id]
      _ = _ := by
          rw [hpush, Measure.map_map hΨinv_meas hΨ_meas, hid, Measure.map_id]
  rw [Measure.map_map hΨ_meas hmeas, Measure.map_map hΨ_meas (by fun_prop)]
  have hrhs_id : (Ψ ∘ fun z : Fin M × Fin N → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) ∘
      (TauCeti.complexToRealEuclidean (Fin M × Fin N)).symm = id := by
    ext x s
    simp [Ψ]
  change Measure.map (Ψ ∘ T) (stdRealGaussianPi (2 * (M * N))) =
    Measure.map ((Ψ ∘ fun z : Fin M × Fin N → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) ∘
      (TauCeti.complexToRealEuclidean (Fin M × Fin N)).symm) _
  rw [hrhs_id, Measure.map_id]
  let pEquiv := MeasurableEquiv.piCongrLeft (fun _ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ↦ ℝ)
    e.symm
  have hcomp : Ψ ∘ T =
      (fun z : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N)) ↦
        (0 : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N))) + (Real.sqrt 2)⁻¹ • z) ∘
        (WithLp.toLp 2) ∘ pEquiv := by
    ext g s
    cases s with
    | inl p =>
      simp [Ψ, T, e, pEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
        TauCeti.complexToRealEuclidean_apply, complexMatrixOfRealCoords_apply]
    | inr p =>
      simp [Ψ, T, e, pEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
        TauCeti.complexToRealEuclidean_apply, complexMatrixOfRealCoords_apply]
  have hpi : (stdRealGaussianPi (2 * (M * N))).map pEquiv =
      Measure.pi fun _ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ↦ gaussianReal 0 1 := by
    rw [stdRealGaussianPi_def]
    exact Measure.pi_map_piCongrLeft e.symm (μ := fun _ ↦ gaussianReal 0 1)
  have htoLp : Measurable (WithLp.toLp 2 :
      ((Fin M × Fin N) ⊕ (Fin M × Fin N) → ℝ) →
        EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N))) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hscale : Measurable (fun z : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N)) ↦
      (0 : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N))) + (Real.sqrt 2)⁻¹ • z) :=
    (continuous_const_add _).measurable.comp (continuous_const_smul _).measurable
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hcov_eq : TauCeti.Probability.complexGaussianRealCovariance
      (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) = (1 / 2 : ℝ) • 1 := by
    ext s t
    cases s <;> cases t <;>
      simp [TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inr, Matrix.one_apply] <;>
      split_ifs <;> simp
  have hmean0 : TauCeti.complexToRealEuclidean (Fin M × Fin N) 0 = 0 := by simp
  rw [hmean0, hcov_eq, hcomp, ← Measure.map_map hscale (htoLp.comp pEquiv.measurable),
    ← Measure.map_map htoLp pEquiv.measurable, hpi,
    show (Measure.pi fun _ : (Fin M × Fin N) ⊕ (Fin M × Fin N) ↦ gaussianReal 0 1) =
      Measure.pi fun s : (Fin M × Fin N) ⊕ (Fin M × Fin N) ↦
        gaussianReal ((0 : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N))) s) 1 from rfl,
    ← TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0 (Real.sqrt 2)⁻¹,
    smul_zero, add_zero, hsq]

/-- Extracting the standard real Gaussian vector `stdRealGaussianPi (2 * (M * N))` from a complex
Ginibre matrix via `realCoordsOfComplexMatrix M N`. -/
theorem hasLaw_stdRealGaussianPi_complexGinibre (M N : ℕ) :
    HasLaw (realCoordsOfComplexMatrix M N) (stdRealGaussianPi (2 * (M * N)))
      (complexGinibreMeasure M N) := by
  have hmeas : Measurable (realCoordsOfComplexMatrix M N) :=
    measurable_realCoordsOfComplexMatrix M N
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [← (hasLaw_complexGinibre_of_stdRealGaussianPi M N).map_eq,
    Measure.map_map hmeas (measurable_complexMatrixOfRealCoords M N)]
  have hid : (realCoordsOfComplexMatrix M N ∘ complexMatrixOfRealCoords M N) = id := by
    ext g k
    exact congr_fun (realCoordsOfComplexMatrix_complexMatrixOfRealCoords M N g) k
  rw [hid, Measure.map_id]

/-- Coefficient vector in `Fin (2 * (M * N)) → ℂ` representing the `(i, j)` entry of a complex
matrix as a `linForm` over `realCoordsOfComplexMatrix M N G`. -/
noncomputable def complexEntryCoeff (M N : ℕ) (p : Fin M × Fin N)
    (k : Fin (2 * (M * N))) : ℂ :=
  if k = complexEntryCoordEquiv M N (0, p) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  else if k = complexEntryCoordEquiv M N (1, p) then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  else 0

theorem complexEntryCoeff_def (M N : ℕ) (p : Fin M × Fin N) (k : Fin (2 * (M * N))) :
    complexEntryCoeff M N p k =
      if k = complexEntryCoordEquiv M N (0, p) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else if k = complexEntryCoordEquiv M N (1, p) then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else 0 :=
  rfl

private lemma sum_complexEntryCoordEquiv_pair (M N : ℕ) (p : Fin M × Fin N)
    (f : Fin (2 * (M * N)) → ℂ)
    (hf : ∀ k, k ≠ complexEntryCoordEquiv M N (0, p) →
      k ≠ complexEntryCoordEquiv M N (1, p) → f k = 0) :
    ∑ k : Fin (2 * (M * N)), f k =
      f (complexEntryCoordEquiv M N (0, p)) + f (complexEntryCoordEquiv M N (1, p)) := by
  let k₀ := complexEntryCoordEquiv M N (0, p)
  let k₁ := complexEntryCoordEquiv M N (1, p)
  have hk_ne : k₀ ≠ k₁ := fun h ↦ by
    have := (complexEntryCoordEquiv M N).injective h
    simp at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ k₁⟩)]
  have hrem : ∑ k ∈ (Finset.univ.erase k₀).erase k₁, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 := (Finset.mem_erase.mp hk).1
    have hk0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact hf k hk0 hk1
  rw [hrem, add_zero]

/-- Every entry `G (r u) (c u)` is a `linForm` of `realCoordsOfComplexMatrix M N G`. -/
theorem complexMatrix_entry_eq_linForm (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ)
    {n : ℕ} (r : Fin n → Fin M) (c : Fin n → Fin N) (u : Fin n) :
    G (r u) (c u) =
      linForm (fun v ↦ complexEntryCoeff M N (r v, c v)) u (realCoordsOfComplexMatrix M N G) := by
  rw [linForm_apply, sum_complexEntryCoordEquiv_pair M N (r u, c u) _ fun k hk0 hk1 ↦ by
    simp [complexEntryCoeff_def, hk0, hk1]]
  have hk_ne : complexEntryCoordEquiv M N (0, (r u, c u)) ≠
      complexEntryCoordEquiv M N (1, (r u, c u)) := fun h ↦ by
    have := (complexEntryCoordEquiv M N).injective h; simp at this
  simp only [complexEntryCoeff_def, ↓reduceIte, hk_ne.symm,
    realCoordsOfComplexMatrix_apply_zero, realCoordsOfComplexMatrix_apply_one,
    Complex.ofReal_mul]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  calc G (r u) (c u)
      = ((G (r u) (c u)).re : ℂ) + ((G (r u) (c u)).im : ℂ) * Complex.I :=
        (Complex.re_add_im _).symm
    _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ) * ((G (r u) (c u)).re : ℂ)) +
          Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (((Real.sqrt 2 : ℝ) : ℂ) * ((G (r u) (c u)).im : ℂ)) := by
        field_simp [hs2]

/-- Every conjugated entry `star (G (r u) (c u))` is a `linForm` of
`realCoordsOfComplexMatrix M N G`. -/
theorem complexMatrix_star_entry_eq_linForm (M N : ℕ) (G : Matrix (Fin M) (Fin N) ℂ)
    {n : ℕ} (r : Fin n → Fin M) (c : Fin n → Fin N) (u : Fin n) :
    star (G (r u) (c u)) =
      linForm (fun v k ↦ star (complexEntryCoeff M N (r v, c v) k)) u
        (realCoordsOfComplexMatrix M N G) := by
  have h := congrArg (starRingEnd ℂ) (complexMatrix_entry_eq_linForm M N G r c u)
  simpa [linForm_apply, map_sum, map_mul, Complex.conj_ofReal] using h

/-- Orthogonality of `complexEntryCoeff` without conjugation: bilinear dot product is `0`. -/
theorem sum_complexEntryCoeff_mul (M N : ℕ) (p q : Fin M × Fin N) :
    ∑ k : Fin (2 * (M * N)), complexEntryCoeff M N p k * complexEntryCoeff M N q k = 0 := by
  rw [sum_complexEntryCoordEquiv_pair M N p _ fun k hk0 hk1 ↦ by
    simp [complexEntryCoeff_def, hk0, hk1]]
  have hk_ne : complexEntryCoordEquiv M N (0, p) ≠ complexEntryCoordEquiv M N (1, p) :=
    fun h ↦ by have := (complexEntryCoordEquiv M N).injective h; simp at this
  by_cases hpq : p = q
  · subst hpq
    simp only [complexEntryCoeff_def, ↓reduceIte, hk_ne.symm]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = (1 + Complex.I ^ 2) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; norm_num
  · have h0q0 : complexEntryCoordEquiv M N (0, p) ≠ complexEntryCoordEquiv M N (0, q) :=
      fun h ↦ hpq (by simpa using (complexEntryCoordEquiv M N).injective h)
    have h0q1 : complexEntryCoordEquiv M N (0, p) ≠ complexEntryCoordEquiv M N (1, q) :=
      fun h ↦ by have := (complexEntryCoordEquiv M N).injective h; simp at this
    have h1q0 : complexEntryCoordEquiv M N (1, p) ≠ complexEntryCoordEquiv M N (0, q) :=
      fun h ↦ by have := (complexEntryCoordEquiv M N).injective h; simp at this
    have h1q1 : complexEntryCoordEquiv M N (1, p) ≠ complexEntryCoordEquiv M N (1, q) :=
      fun h ↦ hpq (by simpa using (complexEntryCoordEquiv M N).injective h)
    simp [complexEntryCoeff_def, hk_ne.symm, h0q0, h0q1, h1q0, h1q1]

/-- Conjugated orthogonality of `complexEntryCoeff`: dot product of conjugates is `0`. -/
theorem sum_star_complexEntryCoeff_mul_star (M N : ℕ) (p q : Fin M × Fin N) :
    ∑ k : Fin (2 * (M * N)),
      star (complexEntryCoeff M N p k) * star (complexEntryCoeff M N q k) = 0 := by
  have h := congrArg (starRingEnd ℂ) (sum_complexEntryCoeff_mul M N p q)
  simpa [map_sum, map_mul] using h

/-- Hermitian orthonormality of `complexEntryCoeff`: `∑ k, star (c p k) * c q k = δ_{p, q}`. -/
theorem sum_star_complexEntryCoeff_mul (M N : ℕ) (p q : Fin M × Fin N) :
    ∑ k : Fin (2 * (M * N)),
      star (complexEntryCoeff M N p k) * complexEntryCoeff M N q k = if p = q then 1 else 0 := by
  rw [sum_complexEntryCoordEquiv_pair M N p _ fun k hk0 hk1 ↦ by
    simp [complexEntryCoeff_def, hk0, hk1]]
  have hk_ne : complexEntryCoordEquiv M N (0, p) ≠ complexEntryCoordEquiv M N (1, p) :=
    fun h ↦ by have := (complexEntryCoordEquiv M N).injective h; simp at this
  by_cases hpq : p = q
  · subst hpq
    simp only [complexEntryCoeff_def, ↓reduceIte, hk_ne.symm, map_mul,
      RCLike.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_inv]
    have hs2sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        = (1 - Complex.I ^ 2) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq, hs2sq]; norm_num
  · have h0q0 : complexEntryCoordEquiv M N (0, p) ≠ complexEntryCoordEquiv M N (0, q) :=
      fun h ↦ hpq (by simpa using (complexEntryCoordEquiv M N).injective h)
    have h0q1 : complexEntryCoordEquiv M N (0, p) ≠ complexEntryCoordEquiv M N (1, q) :=
      fun h ↦ by have := (complexEntryCoordEquiv M N).injective h; simp at this
    have h1q0 : complexEntryCoordEquiv M N (1, p) ≠ complexEntryCoordEquiv M N (0, q) :=
      fun h ↦ by have := (complexEntryCoordEquiv M N).injective h; simp at this
    have h1q1 : complexEntryCoordEquiv M N (1, p) ≠ complexEntryCoordEquiv M N (1, q) :=
      fun h ↦ hpq (by simpa using (complexEntryCoordEquiv M N).injective h)
    simp [complexEntryCoeff_def, hk_ne.symm, h0q0, h0q1, h1q0, h1q1, hpq]

end ComplexGinibre

/-! ### 3. Ginibre Integrability, Independence, and Entry Covariances -/

section GinibreMoments

/-- Every finite product of matrix entries is integrable under `realGinibreMeasure M N`. -/
theorem integrable_prod_realGinibre_entry {α : Type*} (M N : ℕ) (s : Finset α)
    (r : α → Fin M) (c : α → Fin N) :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℝ ↦ ∏ u ∈ s, G (r u) (c u))
      (realGinibreMeasure M N) := by
  simpa [Function.comp_def] using (hasLaw_vec_realGinibreMeasure M N).integrable_comp
    (integrable_prod_eval_multivariateGaussian_zero ((1 / 2 : ℝ) • 1) s fun u ↦ (r u, c u))

/-- Every entry of `realGinibreMeasure M N` is integrable. -/
theorem integrable_realGinibre_entry (M N : ℕ) (i : Fin M) (j : Fin N) :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℝ ↦ G i j) (realGinibreMeasure M N) := by
  simpa using integrable_prod_realGinibre_entry M N ({()} : Finset Unit) (fun _ ↦ i) (fun _ ↦ j)

/-- Every product of two entries of `realGinibreMeasure M N` is integrable. -/
theorem integrable_mul_realGinibre_entry (M N : ℕ) (i k : Fin M) (j l : Fin N) :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℝ ↦ G i j * G k l) (realGinibreMeasure M N) := by
  have h := integrable_prod_realGinibre_entry M N (Finset.univ : Finset Bool)
    (fun b ↦ if b then k else i) (fun b ↦ if b then l else j)
  simpa [Fintype.prod_bool, mul_comm] using h

/-- Every finite product of entries and conjugated entries is integrable under
`complexGinibreMeasure M N`. -/
theorem integrable_prod_complexGinibre_entry {α : Type*} (M N : ℕ) (s : Finset α)
    (conj : α → Bool) (r : α → Fin M) (c : α → Fin N) :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℂ ↦
        ∏ u ∈ s, (if conj u then star (G (r u) (c u)) else G (r u) (c u)))
      (complexGinibreMeasure M N) := by
  classical
  let coeff : α → Fin (2 * (M * N)) → ℂ := fun u k ↦
    if conj u then star (complexEntryCoeff M N (r u, c u) k) else complexEntryCoeff M N (r u, c u) k
  have hrew : (fun G : Matrix (Fin M) (Fin N) ℂ ↦
      ∏ u ∈ s, (if conj u then star (G (r u) (c u)) else G (r u) (c u))) =
      fun G ↦ ∏ u ∈ s, ∑ k : Fin (2 * (M * N)),
        coeff u k * (realCoordsOfComplexMatrix M N G k : ℂ) := by
    ext G
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have heq := complexMatrix_entry_eq_linForm M N G (fun _ : Fin 1 ↦ r u) (fun _ : Fin 1 ↦ c u) 0
    have hstar := complexMatrix_star_entry_eq_linForm M N G (fun _ : Fin 1 ↦ r u)
      (fun _ : Fin 1 ↦ c u) 0
    rw [linForm_apply] at heq hstar
    cases hcu : conj u
    · simp [coeff, hcu, heq]
    · simp [coeff, hcu, hstar]
  rw [hrew]
  exact (hasLaw_stdRealGaussianPi_complexGinibre M N).integrable_comp
    (integrable_prod_finset_linForm_stdRealGaussianPi s coeff)

/-- Every entry of `complexGinibreMeasure M N` is integrable. -/
theorem integrable_complexGinibre_entry (M N : ℕ) (i : Fin M) (j : Fin N) :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℂ ↦ G i j) (complexGinibreMeasure M N) := by
  simpa using integrable_prod_complexGinibre_entry M N ({()} : Finset Unit)
    (fun _ ↦ false) (fun _ ↦ i) (fun _ ↦ j)

/-- Every product of two entries of `complexGinibreMeasure M N` is integrable. -/
theorem integrable_mul_complexGinibre_entry (M N : ℕ) (i k : Fin M) (j l : Fin N) :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℂ ↦ G i j * G k l) (complexGinibreMeasure M N) := by
  have h := integrable_prod_complexGinibre_entry M N (Finset.univ : Finset Bool)
    (fun _ ↦ false) (fun b ↦ if b then k else i) (fun b ↦ if b then l else j)
  simpa [Fintype.prod_bool, mul_comm] using h

/-- Every product of an entry and a conjugated entry of `complexGinibreMeasure M N` is
integrable. -/
theorem integrable_mul_star_complexGinibre_entry (M N : ℕ) (i k : Fin M) (j l : Fin N) :
    Integrable (fun G : Matrix (Fin M) (Fin N) ℂ ↦ G i j * star (G k l))
      (complexGinibreMeasure M N) := by
  have h := integrable_prod_complexGinibre_entry M N (Finset.univ : Finset Bool)
    (fun b ↦ b) (fun b ↦ if b then k else i) (fun b ↦ if b then l else j)
  simpa [Fintype.prod_bool, mul_comm] using h

/-- Each entry `(i, j)` of a real Ginibre matrix has marginal law `gaussianReal 0 (1 / 2)`. -/
theorem map_entry_realGinibreMeasure (M N : ℕ) (i : Fin M) (j : Fin N) :
    (realGinibreMeasure M N).map (fun G ↦ G i j) = gaussianReal 0 (1 / 2) := by
  rw [realGinibreMeasure_def,
    TauCeti.Probability.map_apply_matrixNormalMeasure 0 (half_smul_one_posDef M).posSemidef
      Matrix.PosSemidef.one i j]
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
    mul_one]
  congr 1
  exact Subtype.ext (by norm_num)

/-- Each entry `(i, j)` of a real Ginibre matrix has law `gaussianReal 0 (1 / 2)`. -/
theorem hasLaw_entry_realGinibreMeasure (M N : ℕ) (i : Fin M) (j : Fin N) :
    HasLaw (fun G : Matrix (Fin M) (Fin N) ℝ ↦ G i j) (gaussianReal 0 (1 / 2))
      (realGinibreMeasure M N) :=
  ⟨Matrix.measurable_apply.aemeasurable, map_entry_realGinibreMeasure M N i j⟩

/-- **Remark 1 (Real Ginibre entry independence)**: the entries `(G i j)` of a real Ginibre
matrix are jointly independent under `realGinibreMeasure M N`. -/
theorem iIndepFun_realGinibreMeasure (M N : ℕ) :
    iIndepFun (fun (p : Fin M × Fin N) (G : Matrix (Fin M) (Fin N) ℝ) ↦ G p.1 p.2)
      (realGinibreMeasure M N) := by
  have hpi : (realGinibreMeasure M N).map (fun G p ↦ G p.1 p.2) =
      Measure.pi (fun _ : Fin M × Fin N ↦ gaussianReal 0 (1 / 2)) := by
    rw [← (hasLaw_realGinibre_of_stdRealGaussianPi M N).map_eq,
      Measure.map_map (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply) (by fun_prop)]
    have hcomp : ((fun (G : Matrix (Fin M) (Fin N) ℝ) (p : Fin M × Fin N) ↦ G p.1 p.2) ∘
        fun g : Fin (M * N) → ℝ ↦
          Matrix.of fun i j ↦ (Real.sqrt 2)⁻¹ * g (finProdFinEquiv (i, j))) =
        (fun (x : Fin M × Fin N → ℝ) (p : Fin M × Fin N) ↦ (Real.sqrt 2)⁻¹ * x p) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : Fin M × Fin N ↦ ℝ) finProdFinEquiv.symm) := by
      ext g p
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hpi2 : (Measure.pi fun _ : Fin M × Fin N ↦ gaussianReal 0 1).map
        (fun (x : Fin M × Fin N → ℝ) (p : Fin M × Fin N) ↦ (Real.sqrt 2)⁻¹ * x p) =
        Measure.pi fun _ : Fin M × Fin N ↦
          (gaussianReal 0 1).map (fun x : ℝ ↦ (Real.sqrt 2)⁻¹ * x) :=
      Measure.pi_map_pi (f := fun (_ : Fin M × Fin N) (x : ℝ) ↦ (Real.sqrt 2)⁻¹ * x)
        fun _ ↦ by fun_prop
    have hmap2 : (stdRealGaussianPi (M * N)).map
        ((fun (x : Fin M × Fin N → ℝ) (p : Fin M × Fin N) ↦ (Real.sqrt 2)⁻¹ * x p) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : Fin M × Fin N ↦ ℝ) finProdFinEquiv.symm)) =
        ((stdRealGaussianPi (M * N)).map
          (MeasurableEquiv.piCongrLeft (fun _ : Fin M × Fin N ↦ ℝ) finProdFinEquiv.symm)).map
          (fun (x : Fin M × Fin N → ℝ) (p : Fin M × Fin N) ↦ (Real.sqrt 2)⁻¹ * x p) :=
      (Measure.map_map (measurable_pi_iff.mpr fun p ↦
        measurable_const.mul (measurable_pi_apply p)) (MeasurableEquiv.measurable _)).symm
    rw [hcomp, hmap2, stdRealGaussianPi_def,
      Measure.pi_map_piCongrLeft finProdFinEquiv.symm (μ := fun _ ↦ gaussianReal 0 1), hpi2]
    congr 1
    ext p
    rw [← (hasLaw_entry_realGinibreMeasure M N p.1 p.2).map_eq]
    have hgauss : (gaussianReal 0 1).map (fun x : ℝ ↦ (Real.sqrt 2)⁻¹ * x) =
        gaussianReal 0 (1 / 2) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · apply Subtype.ext
        change (Real.sqrt 2)⁻¹ ^ 2 * (1 : ℝ) = 1 / 2
        rw [mul_one, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    rw [hgauss, map_entry_realGinibreMeasure]
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Matrix.measurable_apply.aemeasurable)).mpr ?_
  rw [hpi]
  congr 1
  ext p
  rw [map_entry_realGinibreMeasure]

/-- **Remark 1 (Real Ginibre centering)**: every entry of a real Ginibre matrix has mean `0`. -/
@[simp]
theorem integral_realGinibre_entry (M N : ℕ) (i : Fin M) (j : Fin N) :
    ∫ G : Matrix (Fin M) (Fin N) ℝ, G i j ∂(realGinibreMeasure M N) = 0 := by
  rw [realGinibreMeasure_def, TauCeti.Probability.integral_apply_matrixNormalMeasure]
  simp

/-- **Remark 1 (Real Ginibre variance & covariance)**:
`∫ G, G i j * G k l ∂(realGinibreMeasure M N) = if (i, j) = (k, l) then 1 / 2 else 0`. -/
theorem integral_realGinibre_entry_mul (M N : ℕ) (i k : Fin M) (j l : Fin N) :
    ∫ G : Matrix (Fin M) (Fin N) ℝ, G i j * G k l ∂(realGinibreMeasure M N) =
      if (i, j) = (k, l) then 1 / 2 else 0 := by
  have hcov := TauCeti.Probability.covariance_matrixNormalMeasure
    (0 : Matrix (Fin M) (Fin N) ℝ) (half_smul_one_posDef M).posSemidef
    Matrix.PosSemidef.one i k j l
  rw [← realGinibreMeasure_def, covariance,
    integral_realGinibre_entry, integral_realGinibre_entry] at hcov
  simp only [sub_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq] at hcov ⊢
  rw [hcov]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- **Remark 1 (Complex Ginibre entry independence)**: the entries `(G i j)` of a complex
Ginibre matrix are jointly independent under `complexGinibreMeasure M N`. -/
theorem iIndepFun_complexGinibreMeasure (M N : ℕ) :
    iIndepFun (fun (p : Fin M × Fin N) (G : Matrix (Fin M) (Fin N) ℂ) ↦ G p.1 p.2)
      (complexGinibreMeasure M N) := by
  let Ψ : Matrix (Fin M) (Fin N) ℂ →
      EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N)) :=
    fun G ↦ TauCeti.complexToRealEuclidean (Fin M × Fin N) fun p ↦ G p.1 p.2
  have hΨ_meas : Measurable Ψ := by fun_prop
  have hΨ_law : HasLaw Ψ (multivariateGaussian 0
      (TauCeti.Probability.complexGaussianRealCovariance 1)) (complexGinibreMeasure M N) := by
    have h0 :=
      (hasLaw_entry_complexGinibreMeasure M N).complexToRealEuclidean_properComplexGaussianMeasure
    simpa [Ψ] using h0
  let L : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N)) →L[ℝ]
      (Fin M × Fin N → Bool → ℝ) :=
    { toFun := fun x p b ↦ cond b (x (Sum.inr p)) (x (Sum.inl p))
      map_add' := fun x y ↦ by ext p b; cases b <;> simp
      map_smul' := fun c x ↦ by ext p b; cases b <;> simp
      cont := by
        refine continuous_pi fun p ↦ continuous_pi fun b ↦ ?_
        cases b
        · exact (EuclideanSpace.proj (Sum.inl p)).continuous
        · exact (EuclideanSpace.proj (Sum.inr p)).continuous }
  have hgauss : HasGaussianLaw (fun (G : Matrix (Fin M) (Fin N) ℂ) (p : Fin M × Fin N) (b : Bool) ↦
      cond b (G p.1 p.2).im (G p.1 p.2).re) (complexGinibreMeasure M N) := by
    have hL : (fun (G : Matrix (Fin M) (Fin N) ℂ) (p : Fin M × Fin N) (b : Bool) ↦
        cond b (G p.1 p.2).im (G p.1 p.2).re) = L ∘ Ψ := by
      ext G p b
      cases b <;> simp [L, Ψ, TauCeti.complexToRealEuclidean_apply]
    rw [hL]
    have _ : IsGaussian ((complexGinibreMeasure M N).map Ψ) := by
      rw [hΨ_law.map_eq]
      infer_instance
    refine ⟨(L.continuous.measurable.comp hΨ_meas).aemeasurable, ?_⟩
    rw [← Measure.map_map L.continuous.measurable hΨ_meas]
    infer_instance
  have hind_real := hgauss.iIndepFun_of_covariance_eval fun p q hpq k l ↦ by
    have hpsd : (TauCeti.Probability.complexGaussianRealCovariance
        (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)).PosSemidef :=
      (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff 1).mpr Matrix.PosSemidef.one
    let f : Bool → Fin M × Fin N → (Fin M × Fin N) ⊕ (Fin M × Fin N) :=
      fun b r ↦ cond b (Sum.inr r) (Sum.inl r)
    have hcomp1 : (fun G : Matrix (Fin M) (Fin N) ℂ ↦
        cond k (G p.1 p.2).im (G p.1 p.2).re) =
        (fun x : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N)) ↦ x (f k p)) ∘ Ψ := by
      ext G
      cases k <;> simp [Ψ, f, TauCeti.complexToRealEuclidean_apply]
    have hcomp2 : (fun G : Matrix (Fin M) (Fin N) ℂ ↦
        cond l (G q.1 q.2).im (G q.1 q.2).re) =
        (fun x : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M × Fin N)) ↦ x (f l q)) ∘ Ψ := by
      ext G
      cases l <;> simp [Ψ, f, TauCeti.complexToRealEuclidean_apply]
    rw [hcomp1, hcomp2, ← covariance_map (by fun_prop) (by fun_prop) hΨ_law.aemeasurable,
      hΨ_law.map_eq, covariance_eval_multivariateGaussian hpsd]
    cases k <;> cases l <;>
      simp [f, TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inr, hpq]
  have hcomp_c : (fun (p : Fin M × Fin N) (G : Matrix (Fin M) (Fin N) ℂ) ↦ G p.1 p.2) =
      fun p G ↦ (⟨cond false (G p.1 p.2).im (G p.1 p.2).re,
        cond true (G p.1 p.2).im (G p.1 p.2).re⟩ : ℂ) := by
    ext p G
    rfl
  rw [hcomp_c]
  refine hind_real.comp (fun _ v ↦ (⟨v false, v true⟩ : ℂ)) fun _ ↦ ?_
  have heq_c : (fun v : Bool → ℝ ↦ (⟨v false, v true⟩ : ℂ)) =
      fun v ↦ (v false : ℂ) + (v true : ℂ) * Complex.I := by
    ext v
    apply Complex.ext <;> simp
  rw [heq_c]
  exact (Complex.measurable_ofReal.comp (measurable_pi_apply false)).add
    ((Complex.measurable_ofReal.comp (measurable_pi_apply true)).mul measurable_const)

/-- **Remark 1 (Complex Ginibre centering)**: every entry of a complex Ginibre matrix has
mean `0`. -/
@[simp]
theorem integral_complexGinibre_entry (M N : ℕ) (i : Fin M) (j : Fin N) :
    ∫ G : Matrix (Fin M) (Fin N) ℂ, G i j ∂(complexGinibreMeasure M N) = 0 := by
  have hcomp : ∫ G : Matrix (Fin M) (Fin N) ℂ, G i j ∂(complexGinibreMeasure M N) =
      ∫ z : Fin M × Fin N → ℂ, z (i, j)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1) := by
    simpa [Function.comp_def] using
      (hasLaw_entry_complexGinibreMeasure M N).integral_comp
        (f := fun z : Fin M × Fin N → ℂ ↦ z (i, j)) (continuous_apply (i, j)).aestronglyMeasurable
  rw [hcomp]
  simpa using (ContinuousLinearMap.proj (i, j) : (Fin M × Fin N → ℂ) →L[ℝ] ℂ).integral_comp_id_comm
    (μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1)
    ProbabilityTheory.IsGaussian.integrable_id

/-- **Remark 1 (Complex Ginibre pseudocovariance)**:
`∫ G, G i j * G k l ∂(complexGinibreMeasure M N) = 0`. -/
theorem integral_complexGinibre_entry_mul (M N : ℕ) (i k : Fin M) (j l : Fin N) :
    ∫ G : Matrix (Fin M) (Fin N) ℂ, G i j * G k l ∂(complexGinibreMeasure M N) = 0 := by
  have h := TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure
    (0 : Fin M × Fin N → ℂ) Matrix.PosSemidef.one (i, j) (k, l)
  have hcomp : ∫ G : Matrix (Fin M) (Fin N) ℂ, G i j * G k l ∂(complexGinibreMeasure M N) =
      ∫ z : Fin M × Fin N → ℂ, z (i, j) * z (k, l)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1) := by
    simpa [Function.comp_def] using
      (hasLaw_entry_complexGinibreMeasure M N).integral_comp
        (f := fun z : Fin M × Fin N → ℂ ↦ z (i, j) * z (k, l)) (by fun_prop)
  rw [hcomp]
  simpa using h

/-- **Remark 1 (Complex Ginibre covariance)**:
`∫ G, G i j * star (G k l) ∂(complexGinibreMeasure M N) = if (i, j) = (k, l) then 1 else 0`. -/
theorem integral_complexGinibre_entry_mul_star (M N : ℕ) (i k : Fin M) (j l : Fin N) :
    ∫ G : Matrix (Fin M) (Fin N) ℂ, G i j * star (G k l) ∂(complexGinibreMeasure M N) =
      if (i, j) = (k, l) then 1 else 0 := by
  have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin M × Fin N → ℂ) Matrix.PosSemidef.one (i, j) (k, l)
  have hcomp : ∫ G : Matrix (Fin M) (Fin N) ℂ, G i j * star (G k l)
        ∂(complexGinibreMeasure M N) =
      ∫ z : Fin M × Fin N → ℂ, z (i, j) * star (z (k, l))
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1) := by
    simpa [Function.comp_def] using
      (hasLaw_entry_complexGinibreMeasure M N).integral_comp
        (f := fun z : Fin M × Fin N → ℂ ↦ z (i, j) * star (z (k, l))) (by fun_prop)
  rw [hcomp]
  simpa [Matrix.one_apply, Prod.mk.injEq] using h

/-- Conjugate-first complex Ginibre covariance:
`∫ G, star (G i j) * G k l ∂(complexGinibreMeasure M N) = if (i, j) = (k, l) then 1 else 0`. -/
theorem integral_star_mul_complexGinibre_entry (M N : ℕ) (i k : Fin M) (j l : Fin N) :
    ∫ G : Matrix (Fin M) (Fin N) ℂ, star (G i j) * G k l ∂(complexGinibreMeasure M N) =
      if (i, j) = (k, l) then 1 else 0 := by
  have hcomm : (fun G : Matrix (Fin M) (Fin N) ℂ ↦ star (G i j) * G k l) =
      fun G ↦ G k l * star (G i j) :=
    funext fun G ↦ mul_comm _ _
  rw [hcomm, integral_complexGinibre_entry_mul_star]
  simp [eq_comm]

/-- Mean squared modulus of a complex Ginibre entry equals `1`. -/
@[simp]
theorem integral_norm_sq_complexGinibre_entry (M N : ℕ) (i : Fin M) (j : Fin N) :
    ∫ G : Matrix (Fin M) (Fin N) ℂ, ‖G i j‖ ^ 2 ∂(complexGinibreMeasure M N) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hsq : (fun G : Matrix (Fin M) (Fin N) ℂ ↦ ((‖G i j‖ ^ 2 : ℝ) : ℂ)) =
      fun G ↦ G i j * star (G i j) := by
    ext G
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
  rw [hsq, integral_complexGinibre_entry_mul_star]
  simp

end GinibreMoments

/-! ### 4. Non-Vacuity Witnesses (`M = 2, N = 2`) -/

section NonVacuity

/-- Non-vacuity witness: `realGinibreMeasure 2 2` is a nontrivial probability measure (`univ = 1`).
-/
theorem realGinibreMeasure_fin_two_univ :
    realGinibreMeasure 2 2 Set.univ = 1 :=
  measure_univ

/-- Non-vacuity witness: `complexGinibreMeasure 2 2` is a nontrivial probability measure
(`univ = 1`). -/
theorem complexGinibreMeasure_fin_two_univ :
    complexGinibreMeasure 2 2 Set.univ = 1 :=
  measure_univ

/-- Non-vacuity witness: the `(0, 1)` entry of `realGinibreMeasure 2 2` has variance `1 / 2 ≠ 0`.
-/
theorem integral_realGinibre_fin_two_cov_ne_zero :
    (∫ G : Matrix (Fin 2) (Fin 2) ℝ, G 0 1 * G 0 1 ∂(realGinibreMeasure 2 2)) = 1 / 2 ∧
      (∫ G : Matrix (Fin 2) (Fin 2) ℝ, G 0 1 * G 0 1 ∂(realGinibreMeasure 2 2)) ≠ 0 := by
  rw [integral_realGinibre_entry_mul]
  norm_num

/-- Non-vacuity witness: the `(0, 1)` entry of `complexGinibreMeasure 2 2` has variance `1 ≠ 0`.
-/
theorem integral_complexGinibre_fin_two_cov_ne_zero :
    (∫ G : Matrix (Fin 2) (Fin 2) ℂ, G 0 1 * star (G 0 1) ∂(complexGinibreMeasure 2 2)) = 1 ∧
      (∫ G : Matrix (Fin 2) (Fin 2) ℂ, G 0 1 * star (G 0 1) ∂(complexGinibreMeasure 2 2)) ≠ 0 := by
  rw [integral_complexGinibre_entry_mul_star]
  norm_num

end NonVacuity

end Papers.arxiv_2510_22308
