module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Leong, Yann Traonmilin, "A Recovery
   Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm",
   arXiv:2509.20511 (v1), https://arxiv.org/abs/2509.20511. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2509_20511.Defs
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# LR-GMM Score Formula and Limiting Projections for arXiv:2509.20511

Linear-algebraic decomposition of the regularized low-rank covariance `U Uᵀ + t I` and
orthogonal projection `P_{E_k}^⊥(x) = U_k U_kᵀ x`
(`Matrix.IsOrthonormalCols.toEuclideanLin_mul_transpose_eq_starProjection`),
measure convolution of an LR-GMM with isotropic Gaussian noise, Tweedie's formula for the LR-GMM
score (`eq:expr_P_n`, `def:Pn_GMM`), and the limiting weight and projection lemmas
(`lem:limit_omega`, `lem:limit_proj_GMM`) for `arXiv:2509.20511v1`. All results are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20511

open Convexity MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace Matrix

/-! ## Linear Algebra of `U Uᵀ + t I` -/

section LRGMMLinearAlgebra

/-- Determinant formula `det (U * Uᵀ + t • 1) = (1 + t) ^ r * t ^ (d - r)` for
`U.IsOrthonormalCols`. -/
theorem det_lrgmmNoisyCovMatrix {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (t : ℝ) :
    (lrgmmNoisyCovMatrix U t).det = (1 + t) ^ r * t ^ (d - r) := by
  let E_U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range U.toEuclideanLin
  have hfin₁ : Module.finrank ℝ E_U = r :=
    (LinearMap.finrank_range_of_inj hU.toLinearIsometry.injective).trans finrank_euclideanSpace_fin
  have hr_le : r ≤ d := hU.le_of_fin
  have hfin₂ : Module.finrank ℝ E_Uᗮ = d - r := by
    have hadd := Submodule.finrank_add_finrank_orthogonal E_U
    rw [hfin₁, finrank_euclideanSpace_fin] at hadd; omega
  let b₁ : OrthonormalBasis (Fin r) ℝ E_U := (stdOrthonormalBasis ℝ E_U).reindex (finCongr hfin₁)
  let b₂ : OrthonormalBasis (Fin (d - r)) ℝ E_Uᗮ :=
    (stdOrthonormalBasis ℝ E_Uᗮ).reindex (finCongr hfin₂)
  let v : Fin r ⊕ Fin (d - r) → EuclideanSpace ℝ (Fin d) :=
    Sum.elim (fun i ↦ (b₁ i : EuclideanSpace ℝ (Fin d)))
      (fun j ↦ (b₂ j : EuclideanSpace ℝ (Fin d)))
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · simpa [v] using (orthonormal_iff_ite.mp b₁.orthonormal) i j
    · simpa [v] using Submodule.inner_right_of_mem_orthogonal (b₁ i).2 (b₂ j).2
    · simpa [v] using Submodule.inner_left_of_mem_orthogonal (b₁ j).2 (b₂ i).2
    · simpa [v] using (orthonormal_iff_ite.mp b₂.orthonormal) i j
  have hcard : Fintype.card (Fin r ⊕ Fin (d - r)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin]; omega
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv_orth.linearIndependent hcard
  have hb : ∀ i, b i = v i := fun i ↦ by simp [b]
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (lrgmmNoisyCovMatrix U t).toEuclideanLin
  let diagVal : Fin r ⊕ Fin (d - r) → ℝ := Sum.elim (fun _ ↦ 1 + t) (fun _ ↦ t)
  have hT_apply (w : EuclideanSpace ℝ (Fin d)) : T w = E_U.starProjection w + t • w := by
    simp only [T, lrgmmNoisyCovMatrix_def, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
    have hP : (U * Uᵀ).toEuclideanLin w = E_U.starProjection w :=
      DFunLike.congr_fun hU.toEuclideanLin_mul_transpose_eq_starProjection w
    rw [Matrix.toLpLin_one, LinearMap.id_apply, hP]
  have hT_eig : ∀ i, T (b i) = diagVal i • b i := by
    intro i; rw [hb i, hT_apply]
    rcases i with i | j
    · rw [Submodule.starProjection_eq_self_iff.mpr (show v (Sum.inl i) ∈ E_U from (b₁ i).2)]
      simpa [diagVal] using (add_smul (1 : ℝ) t (v (Sum.inl i))).symm
    · rw [(Submodule.starProjection_apply_eq_zero_iff (K := E_U)).mpr
        (show v (Sum.inr j) ∈ E_Uᗮ from (b₂ j).2), zero_add]
      simp [diagVal]
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal diagVal := by
    ext i j
    rw [LinearMap.toMatrix_apply, hT_eig j, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hdet_T : (lrgmmNoisyCovMatrix U t).det = LinearMap.det T :=
    (Matrix.det_toEuclideanCLM (𝕜 := ℝ) (lrgmmNoisyCovMatrix U t)).symm
  rw [hdet_T, ← LinearMap.det_toMatrix b T, hmat, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp [diagVal]

/-- Inverse action of `U Uᵀ + t I` on `EuclideanSpace ℝ (Fin d)` for `t > 0`. -/
theorem toEuclideanLin_inv_lrgmmNoisyCovMatrix {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    (lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin x =
      (1 + t)⁻¹ • (LinearMap.range U.toEuclideanLin).starProjection x +
        t⁻¹ • (x - (LinearMap.range U.toEuclideanLin).starProjection x) := by
  let A := lrgmmNoisyCovMatrix U t
  let E_U := LinearMap.range U.toEuclideanLin
  let y := (1 + t)⁻¹ • E_U.starProjection x + t⁻¹ • (x - E_U.starProjection x)
  have hAunit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (posDef_lrgmmNoisyCovMatrix U ht).det_pos.ne'
  have hAy : A.toEuclideanLin y = x := by
    have hA_apply (w : EuclideanSpace ℝ (Fin d)) :
        A.toEuclideanLin w = E_U.starProjection w + t • w := by
      simp only [A, lrgmmNoisyCovMatrix_def, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply]
      have hP : (U * Uᵀ).toEuclideanLin w = E_U.starProjection w :=
        DFunLike.congr_fun hU.toEuclideanLin_mul_transpose_eq_starProjection w
      rw [Matrix.toLpLin_one, LinearMap.id_apply, hP]
    have hPy : E_U.starProjection y = (1 + t)⁻¹ • E_U.starProjection x := by
      simp only [y, map_add, map_smul,
        Submodule.starProjection_eq_self_iff.mpr (E_U.starProjection_apply_mem x),
        (Submodule.starProjection_apply_eq_zero_iff (K := E_U)).mpr
          (Submodule.sub_starProjection_mem_orthogonal x), smul_zero, add_zero]
    rw [hA_apply, hPy]
    have h1t : 1 + t ≠ 0 := by linarith
    have ht0 : t ≠ 0 := ht.ne'
    simp only [y, smul_add, smul_smul]
    rw [← add_assoc, ← add_smul,
      show (1 + t)⁻¹ + t * (1 + t)⁻¹ = (1 + t) * (1 + t)⁻¹ by ring,
      mul_inv_cancel₀ h1t, mul_inv_cancel₀ ht0, one_smul, one_smul, add_sub_cancel]
  calc
    A⁻¹.toEuclideanLin x = A⁻¹.toEuclideanLin (A.toEuclideanLin y) := by rw [hAy]
    _ = (A⁻¹ * A).toEuclideanLin y := by rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    _ = y := by rw [Matrix.nonsing_inv_mul _ hAunit, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Quadratic form identity `⟪x, (U Uᵀ + t I)⁻¹ x⟫ = (1 + t)⁻¹ ‖P x‖² + t⁻¹ ‖x - P x‖²`. -/
theorem inner_inv_lrgmmNoisyCovMatrix {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin x⟫ =
      (1 + t)⁻¹ * ‖(LinearMap.range U.toEuclideanLin).starProjection x‖ ^ 2 +
        t⁻¹ * ‖x - (LinearMap.range U.toEuclideanLin).starProjection x‖ ^ 2 := by
  let E_U := LinearMap.range U.toEuclideanLin
  let p := E_U.starProjection x
  have hperp : ⟪p, x - p⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero x p (E_U.starProjection_apply_mem x)
  have hperp' : ⟪x - p, p⟫ = 0 := by rw [real_inner_comm, hperp]
  rw [toEuclideanLin_inv_lrgmmNoisyCovMatrix hU ht x]
  have hx : x = p + (x - p) := (add_sub_cancel p x).symm
  calc
    ⟪x, (1 + t)⁻¹ • p + t⁻¹ • (x - p)⟫
      = ⟪p + (x - p), (1 + t)⁻¹ • p + t⁻¹ • (x - p)⟫ := by nth_rw 1 [hx]
    _ = (1 + t)⁻¹ * ‖p‖ ^ 2 + t⁻¹ * ‖x - p‖ ^ 2 := by
        simp only [inner_add_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
          hperp, hperp', add_zero, zero_add]

/-- Weighted multivariate Gaussian density equals `lrgmmNu` for `t > 0`. -/
theorem mul_multivariateGaussianPDFReal_eq_lrgmmNu {κ : Type*} {d : ℕ} {r : κ → ℕ}
    (π : κ → ℝ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ) (hU : ∀ k, (U k).IsOrthonormalCols)
    (k : κ) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    π k * TauCeti.Probability.multivariateGaussianPDFReal 0 (lrgmmNoisyCovMatrix (U k) t) x =
      lrgmmNu π (fun j ↦ LinearMap.range (U j).toEuclideanLin) k x t := by
  have h1t_nonneg : 0 ≤ 1 + t := by linarith
  have ht_nonneg : 0 ≤ t := ht.le
  have hdet : (lrgmmNoisyCovMatrix (U k) t).det = (1 + t) ^ r k * t ^ (d - r k) :=
    det_lrgmmNoisyCovMatrix (hU k) t
  have hdet_rpow :
      (lrgmmNoisyCovMatrix (U k) t).det ^ (-(1 : ℝ) / 2) =
        (1 + t) ^ (-(r k : ℝ) / 2) * t ^ (-((d - r k : ℕ) : ℝ) / 2) := by
    rw [hdet, Real.mul_rpow (pow_nonneg h1t_nonneg _) (pow_nonneg ht_nonneg _),
      ← Real.rpow_natCast (1 + t) (r k), ← Real.rpow_mul h1t_nonneg,
      ← Real.rpow_natCast t (d - r k), ← Real.rpow_mul ht_nonneg]
    ring_nf
  have hfin_k : Module.finrank ℝ (LinearMap.range (U k).toEuclideanLin) = r k :=
    (LinearMap.finrank_range_of_inj (hU k).toLinearIsometry.injective).trans
      finrank_euclideanSpace_fin
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, lrgmmNu_def, hdet_rpow, hfin_k,
    finrank_euclideanSpace_fin, Fintype.card_fin]
  dsimp only
  rw [sub_zero, inner_inv_lrgmmNoisyCovMatrix (hU k) ht x]
  have hexp :
      -(((1 + t)⁻¹ * ‖(LinearMap.range (U k).toEuclideanLin).starProjection x‖ ^ 2 +
        t⁻¹ * ‖x - (LinearMap.range (U k).toEuclideanLin).starProjection x‖ ^ 2)) / 2 =
        -(1 / (2 * (1 + t)) * ‖(LinearMap.range (U k).toEuclideanLin).starProjection x‖ ^ 2 +
          1 / (2 * t) * ‖x - (LinearMap.range (U k).toEuclideanLin).starProjection x‖ ^ 2) := by
    have h1t : 1 + t ≠ 0 := by linarith
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
  rw [hexp]
  ring

end LRGMMLinearAlgebra

/-! ## Noise-Convolved LR-GMM Distribution and Tweedie's Formula -/

section LRGMMScoring

/-- The noise-convolved LR-GMM measure obtained by convolving the degenerate mixture
`∑ k, p_k N(0, U_k U_kᵀ)` with isotropic Gaussian noise `N(0, t I)`. -/
noncomputable def lrgmmConvolvedMeasure {κ : Type*} [Fintype κ] {d : ℕ} {r : κ → ℕ}
    (p : StdSimplex ℝ≥0 κ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.Probability.multivariateGaussianMixtureMeasure p 0 (fun k ↦ lrgmmCovMatrix (U k))) ∗
    (ProbabilityTheory.multivariateGaussian 0 (t • (1 : Matrix (Fin d) (Fin d) ℝ)))

/-- Definitional equation for `lrgmmConvolvedMeasure`. -/
theorem lrgmmConvolvedMeasure_def {κ : Type*} [Fintype κ] {d : ℕ} {r : κ → ℕ}
    (p : StdSimplex ℝ≥0 κ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ) (t : ℝ) :
    lrgmmConvolvedMeasure p U t =
      (TauCeti.Probability.multivariateGaussianMixtureMeasure p 0 (fun k ↦ lrgmmCovMatrix (U k))) ∗
        (ProbabilityTheory.multivariateGaussian 0 (t • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  rfl

/-- The noise-convolved LR-GMM measure is a probability measure. -/
instance isProbabilityMeasure_lrgmmConvolvedMeasure {κ : Type*} [Fintype κ] {d : ℕ} {r : κ → ℕ}
    (p : StdSimplex ℝ≥0 κ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ) (t : ℝ) :
    IsProbabilityMeasure (lrgmmConvolvedMeasure p U t) := by
  rw [lrgmmConvolvedMeasure_def]; infer_instance

/-- Convolution of a degenerate LR-GMM with `N(0, t I)` equals the mixture of
`N(0, U_k U_kᵀ + t I)`. -/
theorem lrgmmConvolvedMeasure_eq {κ : Type*} [Fintype κ] {d : ℕ} {r : κ → ℕ}
    (p : StdSimplex ℝ≥0 κ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lrgmmConvolvedMeasure p U t =
      TauCeti.Probability.multivariateGaussianMixtureMeasure p 0
        (fun k ↦ lrgmmNoisyCovMatrix (U k) t) := by
  have htI : (t • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosDef.one.posSemidef.smul ht
  have hcov : ∀ k, 0 < p.weights k → (lrgmmCovMatrix (U k)).PosSemidef := fun k _ ↦
    posSemidef_lrgmmCovMatrix (U k)
  have hnoisy : ∀ k, 0 < p.weights k → (lrgmmNoisyCovMatrix (U k) t).PosSemidef := fun k _ ↦ by
    rw [lrgmmNoisyCovMatrix_def, ← lrgmmCovMatrix_def]
    exact (posSemidef_lrgmmCovMatrix (U k)).add htI
  refine MeasureTheory.Measure.ext_of_charFun ?_
  ext z
  rw [lrgmmConvolvedMeasure_def, MeasureTheory.charFun_conv,
    TauCeti.Probability.charFun_multivariateGaussianMixtureMeasure hcov z,
    ProbabilityTheory.charFun_multivariateGaussian htI z,
    TauCeti.Probability.charFun_multivariateGaussianMixtureMeasure hnoisy z, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add]; congr 2
  have hquad :
      (z : Fin d → ℝ) ⬝ᵥ (lrgmmNoisyCovMatrix (U k) t) *ᵥ (z : Fin d → ℝ) =
        (z : Fin d → ℝ) ⬝ᵥ (lrgmmCovMatrix (U k)) *ᵥ (z : Fin d → ℝ) +
          (z : Fin d → ℝ) ⬝ᵥ (t • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ (z : Fin d → ℝ) := by
    rw [lrgmmNoisyCovMatrix_def, ← lrgmmCovMatrix_def, Matrix.add_mulVec, dotProduct_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hquad, Complex.ofReal_add]
  ring

/-- For `t > 0`, the noise-convolved LR-GMM has Lebesgue density
`TauCeti.Probability.multivariateGaussianMixturePDF p 0 (fun k ↦ lrgmmNoisyCovMatrix (U k) t)`. -/
theorem lrgmmConvolvedMeasure_eq_withDensity {κ : Type*} [Fintype κ] {d : ℕ} {r : κ → ℕ}
    (p : StdSimplex ℝ≥0 κ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ) {t : ℝ} (ht : 0 < t) :
    lrgmmConvolvedMeasure p U t =
      volume.withDensity
        (TauCeti.Probability.multivariateGaussianMixturePDF p 0
          (fun k ↦ lrgmmNoisyCovMatrix (U k) t)) := by
  rw [lrgmmConvolvedMeasure_eq p U ht.le]
  exact TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_withDensity
    fun k _ ↦ posDef_lrgmmNoisyCovMatrix (U k) ht

private theorem lrgmmNoisyCovMatrix_inv_transpose {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (t : ℝ) : (lrgmmNoisyCovMatrix U t)⁻¹ᵀ = (lrgmmNoisyCovMatrix U t)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv]; congr 1
  simp [lrgmmNoisyCovMatrix_def, Matrix.transpose_mul, Matrix.transpose_smul]

private theorem hasFDerivAt_quadratic_lrgmmNoisyCovMatrix_inv {d r : ℕ}
    {U : Matrix (Fin d) (Fin r) ℝ} {t : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦
        -⟪z, (lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin z⟫ / 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (-((lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin x))) x := by
  let AinvCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap (lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪u, AinvCLM v⟫ = ⟪AinvCLM u, v⟫ := fun u v ↦ by
    have hadj : (lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin.adjoint =
        (lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, lrgmmNoisyCovMatrix_inv_transpose] using
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (lrgmmNoisyCovMatrix U t)⁻¹).symm
    change ⟪u, (lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin v⟫ =
      ⟪(lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin u, v⟫
    rw [← LinearMap.adjoint_inner_left, hadj]
  have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, AinvCLM z⟫)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (AinvCLM x)) x := by
    have h0 := HasFDerivAt.inner ℝ (hasFDerivAt_id x) AinvCLM.hasFDerivAt
    dsimp only [id_eq] at h0
    have hder :
        (fderivInnerCLM ℝ (x, AinvCLM x)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod AinvCLM) =
        (2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (AinvCLM x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      rw [hsymm x v, real_inner_comm v (AinvCLM x)]; ring
    rwa [hder] at h0
  have hneg := hinner.neg.const_smul (2⁻¹ : ℝ)
  have hf_eq :
      ((2⁻¹ : ℝ) • -(fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, AinvCLM z⟫)) =
        fun z ↦ -⟪z, (lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin z⟫ / 2 := funext fun z ↦ by
    change (2⁻¹ : ℝ) * (-⟪z, (lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin z⟫) = _; ring
  have hder_eq :
      ((2⁻¹ : ℝ) •
        -((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (AinvCLM x))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (-((lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin x)) := by
    ext v
    simp only [smul_apply, neg_apply, InnerProductSpace.toDual_apply_apply, inner_neg_left,
      smul_eq_mul, AinvCLM]
    change (2⁻¹ : ℝ) * -(2 * ⟪(lrgmmNoisyCovMatrix U t)⁻¹.toEuclideanLin x, v⟫) = _; ring
  rwa [hf_eq, hder_eq] at hneg

/-- **Tweedie's score formula for LR-GMM** (`sec-theory.tex:127-135`): for `σ > 0` and
orthonormal-column components `U k`, the gradient of `log p_σ` at `x` equals
`σ⁻² (P^σ(x) - x)`. -/
theorem tweedie_score_lrgmm {κ : Type*} [Fintype κ] {d : ℕ} {r : κ → ℕ}
    (p : StdSimplex ℝ≥0 κ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ)
    (hU : ∀ k, (U k).IsOrthonormalCols) {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt
      (fun z ↦
        Real.log (TauCeti.Probability.multivariateGaussianMixturePDFReal p 0
          (fun k ↦ lrgmmNoisyCovMatrix (U k) (σ ^ 2)) z))
      ((σ ^ 2)⁻¹ •
        (lrgmmProjOp (fun k ↦ (p.weights k : ℝ))
          (fun k ↦ LinearMap.range (U k).toEuclideanLin) (σ ^ 2) x - x)) x := by
  let t : ℝ := σ ^ 2
  have ht : 0 < t := sq_pos_of_pos hσ
  let π : κ → ℝ := fun k ↦ (p.weights k : ℝ)
  let S : κ → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ LinearMap.range (U k).toEuclideanLin
  have hpos_weight : ∃ k, 0 < p.weights k := by
    by_contra hnone; push Not at hnone
    have hzero : p.weights = 0 := by
      ext k; exact le_antisymm (NNReal.coe_le_coe.mpr (hnone k)) (NNReal.coe_nonneg _)
    exact StdSimplex.weights_ne_zero p hzero
  obtain ⟨k₀, hk₀⟩ := hpos_weight
  have hPosDef : ∀ k, (lrgmmNoisyCovMatrix (U k) t).PosDef := fun k ↦
    posDef_lrgmmNoisyCovMatrix (U k) ht
  have hp_eq :
      (fun z ↦ TauCeti.Probability.multivariateGaussianMixturePDFReal p 0
          (fun k ↦ lrgmmNoisyCovMatrix (U k) t) z) =
        fun z ↦ ∑ k : κ, π k *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (lrgmmNoisyCovMatrix (U k) t) z :=
    funext fun z ↦
      TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
        (fun k _ ↦ hPosDef k) z
  have hp_pos :
      0 < TauCeti.Probability.multivariateGaussianMixturePDFReal p 0
        (fun k ↦ lrgmmNoisyCovMatrix (U k) t) x :=
    TauCeti.Probability.multivariateGaussianMixturePDFReal_pos ⟨k₀, hk₀, hPosDef k₀⟩ x
  let gradk : κ → EuclideanSpace ℝ (Fin d) := fun k ↦
    -((lrgmmNoisyCovMatrix (U k) t)⁻¹.toEuclideanLin x)
  have hcomp : ∀ k ∈ (Finset.univ : Finset κ),
      HasFDerivAt
        (fun z ↦ π k *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (lrgmmNoisyCovMatrix (U k) t) z)
        ((π k * TauCeti.Probability.multivariateGaussianPDFReal 0
          (lrgmmNoisyCovMatrix (U k) t) x) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradk k)) x := by
    intro k _
    let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
      (lrgmmNoisyCovMatrix (U k) t).det ^ (-(1 : ℝ) / 2)
    have hmul :=
      ((hasFDerivAt_quadratic_lrgmmNoisyCovMatrix_inv (U := U k) (t := t) x).exp.const_mul
        c).const_mul (π k)
    have hfun :
        (fun z ↦ π k * (c *
          Real.exp (-⟪z, (lrgmmNoisyCovMatrix (U k) t)⁻¹.toEuclideanLin z⟫ / 2))) =
          fun z ↦ π k * TauCeti.Probability.multivariateGaussianPDFReal 0
            (lrgmmNoisyCovMatrix (U k) t) z := by
      ext z; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp [c]
    rw [hfun] at hmul
    convert hmul using 1
    ext v
    simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero, c,
      smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, gradk]
    ring
  have hsum_deriv :
      HasFDerivAt
        (fun z ↦ TauCeti.Probability.multivariateGaussianMixturePDFReal p 0
          (fun k ↦ lrgmmNoisyCovMatrix (U k) t) z)
        (∑ k : κ, (π k * TauCeti.Probability.multivariateGaussianPDFReal 0
          (lrgmmNoisyCovMatrix (U k) t) x) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradk k)) x := by
    have hs := HasFDerivAt.sum hcomp
    have hsum_fun :
        (∑ k : κ, fun z ↦ π k * TauCeti.Probability.multivariateGaussianPDFReal 0
          (lrgmmNoisyCovMatrix (U k) t) z) =
          fun z ↦ TauCeti.Probability.multivariateGaussianMixturePDFReal p 0
            (fun k ↦ lrgmmNoisyCovMatrix (U k) t) z := by
      ext z; simp [hp_eq]
    rwa [hsum_fun] at hs
  have hlog_deriv := hsum_deriv.log hp_pos.ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hlog_deriv using 1
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hnu : ∀ k : κ, π k * TauCeti.Probability.multivariateGaussianPDFReal 0
      (lrgmmNoisyCovMatrix (U k) t) x = lrgmmNu π S k x t := fun k ↦
    mul_multivariateGaussianPDFReal_eq_lrgmmNu π U hU k x ht
  have hden_eq :
      TauCeti.Probability.multivariateGaussianMixturePDFReal p 0
        (fun k ↦ lrgmmNoisyCovMatrix (U k) t) x = ∑ l : κ, lrgmmNu π S l x t := by
    rw [congrFun hp_eq x]; exact Finset.sum_congr rfl fun k _ ↦ hnu k
  have hden_pos : 0 < ∑ l : κ, lrgmmNu π S l x t := hden_eq ▸ hp_pos
  have hinv_expr : ∀ k : κ,
      ⟪gradk k, v⟫ = t⁻¹ * ⟪(1 + t)⁻¹ • (S k).starProjection x - x, v⟫ := fun k ↦ by
    have hgrad : gradk k = t⁻¹ • ((1 + t)⁻¹ • (S k).starProjection x - x) := by
      simp only [gradk, toEuclideanLin_inv_lrgmmNoisyCovMatrix (hU k) ht x]
      dsimp only [S]
      have h1t : 1 + t ≠ 0 := by linarith
      have ht0 : t ≠ 0 := ht.ne'
      conv_rhs =>
        rw [smul_sub, smul_smul, show t⁻¹ * (1 + t)⁻¹ = t⁻¹ - (1 + t)⁻¹ by field_simp; ring,
          sub_smul]
      rw [neg_add, smul_sub]
      abel
    rw [hgrad, real_inner_smul_left]
  simp_rw [hnu, hinv_expr]
  have hnorm_sum :
      ∑ k : κ, lrgmmNu π S k x t * (t⁻¹ * ⟪(1 + t)⁻¹ • (S k).starProjection x - x, v⟫) =
        (∑ l : κ, lrgmmNu π S l x t) * (t⁻¹ * ⟪lrgmmProjOp π S t x - x, v⟫) := by
    rw [lrgmmProjOp_apply]
    simp only [inner_sub_left, real_inner_smul_left, sum_inner]
    calc
      ∑ k : κ, lrgmmNu π S k x t * (t⁻¹ * ((1 + t)⁻¹ * ⟪(S k).starProjection x, v⟫ - ⟪x, v⟫))
        = (∑ k : κ, lrgmmNu π S k x t * (t⁻¹ * (1 + t)⁻¹ * ⟪(S k).starProjection x, v⟫)) -
            (∑ k : κ, lrgmmNu π S k x t * (t⁻¹ * ⟪x, v⟫)) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ l : κ, lrgmmNu π S l x t) * (t⁻¹ * ((1 + t)⁻¹ *
            ∑ k : κ, lrgmmWeight π S k x t * ⟪(S k).starProjection x, v⟫ - ⟪x, v⟫)) := by
          rw [← Finset.sum_mul]
          have h1 :
              (∑ k : κ, lrgmmNu π S k x t * (t⁻¹ * (1 + t)⁻¹ * ⟪(S k).starProjection x, v⟫)) =
                (∑ l : κ, lrgmmNu π S l x t) * (t⁻¹ * (1 + t)⁻¹ *
                  ∑ k : κ, lrgmmWeight π S k x t * ⟪(S k).starProjection x, v⟫) := by
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [lrgmmWeight_def]; have hd := hden_pos.ne'; field_simp
          rw [h1]; ring
  change ⟪t⁻¹ • (lrgmmProjOp π S t x - x), v⟫ = _
  calc
    ⟪t⁻¹ • (lrgmmProjOp π S t x - x), v⟫
      = t⁻¹ * ⟪lrgmmProjOp π S t x - x, v⟫ := real_inner_smul_left _ _ _
    _ = (∑ l : κ, lrgmmNu π S l x t)⁻¹ *
          ((∑ l : κ, lrgmmNu π S l x t) * (t⁻¹ * ⟪lrgmmProjOp π S t x - x, v⟫)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
    _ = (TauCeti.Probability.multivariateGaussianMixturePDFReal p 0
          (fun k ↦ lrgmmNoisyCovMatrix (U k) t) x)⁻¹ *
        ∑ k : κ, lrgmmNu π S k x t * (t⁻¹ * ⟪(1 + t)⁻¹ • (S k).starProjection x - x, v⟫) := by
        rw [hden_eq, hnorm_sum]

/-- Score equation `σ² ∇ log p_σ(x) = P^σ(x) - x` (`sec-theory.tex:129-131`). -/
theorem smul_gradient_log_lrgmm_eq {κ : Type*} [Fintype κ] {d : ℕ} {r : κ → ℕ}
    (p : StdSimplex ℝ≥0 κ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ)
    (hU : ∀ k, (U k).IsOrthonormalCols) {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    σ ^ 2 • ∇ (fun z ↦
      Real.log (TauCeti.Probability.multivariateGaussianMixturePDFReal p 0
        (fun k ↦ lrgmmNoisyCovMatrix (U k) (σ ^ 2)) z)) x =
      lrgmmProjOp (fun k ↦ (p.weights k : ℝ))
        (fun k ↦ LinearMap.range (U k).toEuclideanLin) (σ ^ 2) x - x := by
  rw [(tweedie_score_lrgmm p U hU hσ x).gradient, smul_smul,
    mul_inv_cancel₀ (sq_pos_of_pos hσ).ne', one_smul]

end LRGMMScoring

/-! ## Limiting Posterior Weights (`lem:limit_omega`) -/

section LimitOmega

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem norm_starProjection_sq_add_sub' (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (x : E) : ‖U.starProjection x‖ ^ 2 + ‖x - U.starProjection x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection x U
  rwa [Submodule.starProjection_orthogonal_val, eq_comm] at h

omit [FiniteDimensional ℝ E] in
private theorem bddBelow_norm_sub (U : Submodule ℝ E) (x : E) :
    BddBelow (Set.range fun u : U ↦ ‖x - (u : E)‖) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩

private theorem tendsto_finset_sum' {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {g : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem tendsto_one_add_inv : Tendsto (fun t : ℝ ↦ (1 + t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 + t)⁻¹) (𝓝 (0 : ℝ)) (𝓝 (1 + 0)⁻¹) :=
    (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
  simpa using h1.mono_left nhdsWithin_le_nhds

private theorem tendsto_sq_nhdsGT_zero {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_lim : Tendsto σ atTop (𝓝 0)) : Tendsto (fun n ↦ σ n ^ 2) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hσ_lim.pow 2, Eventually.of_forall fun n ↦ sq_pos_of_pos (hσ_pos n)⟩

omit [Fintype κ] in
/-- General ratio formula for `lrgmmNu` across subspaces of possibly distinct dimensions. -/
theorem lrgmmNu_div_lrgmmNu_eq {π : κ → ℝ} {S : κ → Submodule ℝ E} {l k : κ} (x : E) {t : ℝ}
    (ht : 0 < t) :
    lrgmmNu π S l x t / lrgmmNu π S k x t =
      (π l / π k) *
        (1 + t) ^ (((Module.finrank ℝ (S k) : ℝ) - Module.finrank ℝ (S l)) / 2) *
        t ^ ((((Module.finrank ℝ E - Module.finrank ℝ (S k) : ℕ) : ℝ) -
          ((Module.finrank ℝ E - Module.finrank ℝ (S l) : ℕ) : ℝ)) / 2) *
        Real.exp (-(‖x - (S l).starProjection x‖ ^ 2 -
          ‖x - (S k).starProjection x‖ ^ 2) / (2 * t * (1 + t))) := by
  have h1t_pos : 0 < 1 + t := by linarith
  have hc1 : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≠ 0 := by positivity
  rw [lrgmmNu_def, lrgmmNu_def]
  set d := Module.finrank ℝ E; set rl := Module.finrank ℝ (S l); set rk := Module.finrank ℝ (S k)
  have hpow1 : (1 + t) ^ (-(rl : ℝ) / 2) / (1 + t) ^ (-(rk : ℝ) / 2) =
      (1 + t) ^ (((rk : ℝ) - rl) / 2) := by rw [← Real.rpow_sub h1t_pos]; congr 1; ring
  have hpow2 : t ^ (-((d - rl : ℕ) : ℝ) / 2) / t ^ (-((d - rk : ℕ) : ℝ) / 2) =
      t ^ ((((d - rk : ℕ) : ℝ) - ((d - rl : ℕ) : ℝ)) / 2) := by
    rw [← Real.rpow_sub ht]; congr 1; ring
  have hexp :
      Real.exp (-(1 / (2 * (1 + t)) * ‖(S l).starProjection x‖ ^ 2 +
          1 / (2 * t) * ‖x - (S l).starProjection x‖ ^ 2)) /
        Real.exp (-(1 / (2 * (1 + t)) * ‖(S k).starProjection x‖ ^ 2 +
          1 / (2 * t) * ‖x - (S k).starProjection x‖ ^ 2)) =
      Real.exp (-(‖x - (S l).starProjection x‖ ^ 2 -
        ‖x - (S k).starProjection x‖ ^ 2) / (2 * t * (1 + t))) := by
    rw [← Real.exp_sub]; congr 1
    have h1 : ‖(S l).starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ‖x - (S l).starProjection x‖ ^ 2 := by
      linarith [norm_starProjection_sq_add_sub' (S l) x]
    have h2 : ‖(S k).starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2 := by
      linarith [norm_starProjection_sq_add_sub' (S k) x]
    rw [h1, h2]; have ht0 : t ≠ 0 := ht.ne'; have h1t0 : 1 + t ≠ 0 := h1t_pos.ne'; field_simp; ring
  calc
    _ = (π l / π k) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) / (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          ((1 + t) ^ (-(rl : ℝ) / 2) / (1 + t) ^ (-(rk : ℝ) / 2)) *
          (t ^ (-((d - rl : ℕ) : ℝ) / 2) / t ^ (-((d - rk : ℕ) : ℝ) / 2)) *
          (Real.exp (-(1 / (2 * (1 + t)) * ‖(S l).starProjection x‖ ^ 2 +
            1 / (2 * t) * ‖x - (S l).starProjection x‖ ^ 2)) /
          Real.exp (-(1 / (2 * (1 + t)) * ‖(S k).starProjection x‖ ^ 2 +
            1 / (2 * t) * ‖x - (S k).starProjection x‖ ^ 2))) := by ring
    _ = _ := by rw [div_self hc1, mul_one, hpow1, hpow2, hexp]

private theorem tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (m : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t ^ m * Real.exp (-c / (2 * t * (1 + t)))) (𝓝[>] 0) (𝓝 0) := by
  have h_atTop : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ (-m) * Real.exp (-(c / 4) * t⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-m) (c / 4) (by positivity)).comp
      tendsto_inv_nhdsGT_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_atTop
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); positivity) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ⟨ht0, ht1⟩
  rw [show t ^ m = (t⁻¹) ^ (-m) by
    rw [Real.rpow_neg (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le, inv_inv]]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hdiv : c / (4 * t) ≤ c / (2 * t * (1 + t)) :=
    div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)
  linarith [show -c / (2 * t * (1 + t)) = -(c / (2 * t * (1 + t))) by ring,
    show -(c / (4 * t)) = -(c / 4) * t⁻¹ by ring]

omit [Fintype κ] in
private theorem tendsto_lrgmmNu_div_lrgmmNu_of_lt {π : κ → ℝ} {S : κ → Submodule ℝ E} {l k : κ}
    (x : E) (hlt : ‖(S l).starProjection x‖ ^ 2 < ‖(S k).starProjection x‖ ^ 2) :
    Tendsto (fun t ↦ lrgmmNu π S l x t / lrgmmNu π S k x t) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2
  have hc_pos : 0 < c := by
    linarith [norm_starProjection_sq_add_sub' (S l) x, norm_starProjection_sq_add_sub' (S k) x]
  let p1 : ℝ := ((Module.finrank ℝ (S k) : ℝ) - Module.finrank ℝ (S l)) / 2
  let p2 : ℝ := (((Module.finrank ℝ E - Module.finrank ℝ (S k) : ℕ) : ℝ) -
    ((Module.finrank ℝ E - Module.finrank ℝ (S l) : ℕ) : ℝ)) / 2
  have hp1_lim : Tendsto (fun t : ℝ ↦ (π l / π k) * (1 + t) ^ p1) (𝓝[>] 0) (𝓝 (π l / π k)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 + t) ^ p1) (𝓝 (0 : ℝ)) (𝓝 ((1 + 0) ^ p1)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_id).rpow_const (Or.inl (by norm_num))
    have h1' : Tendsto (fun t : ℝ ↦ (1 + t) ^ p1) (𝓝[>] 0) (𝓝 1) := by
      simpa using h1.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := π l / π k)).mul h1'
  have hprod : Tendsto (fun t : ℝ ↦ ((π l / π k) * (1 + t) ^ p1) *
      (t ^ p2 * Real.exp (-c / (2 * t * (1 + t))))) (𝓝[>] 0) (𝓝 ((π l / π k) * 0)) :=
    hp1_lim.mul (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero p2 hc_pos)
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [lrgmmNu_div_lrgmmNu_eq x ht]; ring

/-- Limit of `lrgmmWeight` is `0` whenever another subspace has strictly larger projection norm
(`lem:limit_omega`, first case). -/
theorem tendsto_lrgmmWeight_eq_zero_of_lt (π : κ → ℝ) (S : κ → Submodule ℝ E)
    (hπ : ∀ j, 0 < π j) (k : κ) (x : E)
    (hlt : ∃ l ≠ k, ‖(S k).starProjection x‖ ^ 2 < ‖(S l).starProjection x‖ ^ 2) :
    Tendsto (fun t ↦ lrgmmWeight π S k x t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨l, _, hl⟩ := hlt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_lrgmmNu_div_lrgmmNu_of_lt (π := π) x hl)
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact lrgmmWeight_nonneg S k x (fun j ↦ (hπ j).le) ht)
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact lrgmmWeight_le_div_lrgmmNu S k l x (fun j ↦ (hπ j).le) (hπ l) ht)

/-- Limit of `lrgmmWeight` is `1` whenever `S k` achieves the unique maximum projection norm
(`lem:limit_omega`, first case). -/
theorem tendsto_lrgmmWeight_eq_one_of_strict_max (π : κ → ℝ) (S : κ → Submodule ℝ E)
    (hπ : ∀ j, 0 < π j) (k : κ) (x : E)
    (hmax : ∀ l ≠ k, ‖(S l).starProjection x‖ ^ 2 < ‖(S k).starProjection x‖ ^ 2) :
    Tendsto (fun t ↦ lrgmmWeight π S k x t) (𝓝[>] 0) (𝓝 1) := by
  classical
  have hzero : ∀ l ∈ Finset.univ.erase k,
      Tendsto (fun t ↦ lrgmmWeight π S l x t) (𝓝[>] 0) (𝓝 0) := fun l hl ↦
    tendsto_lrgmmWeight_eq_zero_of_lt π S hπ l x
      ⟨k, (Finset.ne_of_mem_erase hl).symm, hmax l (Finset.ne_of_mem_erase hl)⟩
  have hsum_zero :
      Tendsto (fun t ↦ 1 - ∑ l ∈ Finset.univ.erase k, lrgmmWeight π S l x t) (𝓝[>] 0)
        (𝓝 (1 - ∑ _ ∈ Finset.univ.erase k, (0 : ℝ))) :=
    tendsto_const_nhds.sub (tendsto_finset_sum' _ hzero)
  simp only [Finset.sum_const_zero, sub_zero] at hsum_zero
  refine hsum_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hsum1 := sum_lrgmmWeight_eq_one S x (fun j ↦ (hπ j).le) ⟨k, hπ k⟩ ht
  rw [← Finset.add_sum_erase Finset.univ (fun l ↦ lrgmmWeight π S l x t) (Finset.mem_univ k)]
    at hsum1
  linarith

/-- Limiting weights in the equal-dimension case (`lem:limit_omega`, second case). -/
theorem tendsto_lrgmmWeight_equalDim [DecidableEq κ] (π : κ → ℝ) (S : κ → Submodule ℝ E)
    (hπ : ∀ j, 0 < π j) {r : ℕ} (hr : ∀ l, Module.finrank ℝ (S l) = r) (k : κ) (x : E)
    (L : Finset κ)
    (hL : ∀ l : κ, l ∈ L ↔
      ‖(S l).starProjection x‖ ^ 2 = sSup (Set.range fun j ↦ ‖(S j).starProjection x‖ ^ 2)) :
    Tendsto (fun t ↦ lrgmmWeight π S k x t) (𝓝[>] 0)
      (𝓝 (if k ∈ L then π k / ∑ l ∈ L, π l else 0)) := by
  classical
  let M : ℝ := sSup (Set.range fun j : κ ↦ ‖(S j).starProjection x‖ ^ 2)
  have hrange_fin : (Set.range fun j : κ ↦ ‖(S j).starProjection x‖ ^ 2).Finite :=
    Set.finite_range _
  have hrange_ne : (Set.range fun j : κ ↦ ‖(S j).starProjection x‖ ^ 2).Nonempty := ⟨_, k, rfl⟩
  obtain ⟨j₀, hj₀⟩ := hrange_ne.csSup_mem hrange_fin
  have hle_M : ∀ j : κ, ‖(S j).starProjection x‖ ^ 2 ≤ M := fun j ↦
    le_csSup hrange_fin.bddAbove ⟨j, rfl⟩
  by_cases hkL : k ∈ L
  · rw [ite_eq_left_iff.mpr (fun hk ↦ (hk hkL).elim)]
    have hk_eq : ‖(S k).starProjection x‖ ^ 2 = M := (hL k).mp hkL
    have hterm : ∀ j ∈ (Finset.univ : Finset κ),
        Tendsto (fun t ↦ lrgmmNu π S j x t / lrgmmNu π S k x t) (𝓝[>] 0)
          (𝓝 (if j ∈ L then π j / π k else 0)) := by
      intro j _
      by_cases hjL : j ∈ L
      · rw [ite_eq_left_iff.mpr (fun hj ↦ (hj hjL).elim)]
        have heq_proj : ‖(S j).starProjection x‖ ^ 2 = ‖(S k).starProjection x‖ ^ 2 :=
          ((hL j).mp hjL).trans hk_eq.symm
        have heq_res : ‖x - (S j).starProjection x‖ ^ 2 = ‖x - (S k).starProjection x‖ ^ 2 := by
          linarith [norm_starProjection_sq_add_sub' (S j) x,
            norm_starProjection_sq_add_sub' (S k) x]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [lrgmmNu_div_lrgmmNu_of_finrank_eq ((hr j).trans (hr k).symm) x ht, heq_res,
          sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
      · rw [ite_eq_right_iff.mpr (fun hj ↦ (hjL hj).elim)]
        have hj_ne : ‖(S j).starProjection x‖ ^ 2 ≠ M := fun heq ↦ hjL ((hL j).mpr heq)
        exact tendsto_lrgmmNu_div_lrgmmNu_of_lt (π := π) x
          ((lt_of_le_of_ne (hle_M j) hj_ne).trans_eq hk_eq.symm)
    have hsum_lim :
        Tendsto (fun t ↦ ∑ j : κ, lrgmmNu π S j x t / lrgmmNu π S k x t) (𝓝[>] 0)
          (𝓝 ((∑ l ∈ L, π l) / π k)) := by
      convert tendsto_finset_sum' (Finset.univ : Finset κ) hterm using 2
      rw [Finset.sum_div, ← Finset.sum_filter]
      congr 1; ext l; simp
    have hden_ne : (∑ l ∈ L, π l) / π k ≠ 0 := by
      have hsum_pos : 0 < ∑ l ∈ L, π l :=
        Finset.sum_pos' (fun l _ ↦ (hπ l).le) ⟨k, hkL, hπ k⟩
      exact (div_pos hsum_pos (hπ k)).ne'
    have hinv := hsum_lim.inv₀ hden_ne
    rw [inv_div] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [lrgmmWeight_def, ← Finset.sum_div, inv_div]
  · rw [ite_eq_right_iff.mpr (fun hk ↦ (hkL hk).elim)]
    have hk_ne : ‖(S k).starProjection x‖ ^ 2 ≠ M := fun heq ↦ hkL ((hL k).mpr heq)
    exact tendsto_lrgmmWeight_eq_zero_of_lt π S hπ k x
      ⟨j₀, fun h ↦ hk_ne (h ▸ hj₀), (lt_of_le_of_ne (hle_M k) hk_ne).trans_eq hj₀.symm⟩

end LimitOmega

/-! ## Limiting Projection for LR-GMM (`lem:limit_proj_GMM`) -/

section LimitProjGMM

variable {κ E : Type*} [Fintype κ] [Nonempty κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype κ] in
/-- Equivalence between maximizing `‖(S l).starProjection x‖²` and attaining a nearest point in
`lrgmmSubspaceUnion S`. -/
theorem setOf_mem_nearestPts_lrgmmSubspaceUnion_eq [Finite κ] (S : κ → Submodule ℝ E)
    [∀ k, (S k).HasOrthogonalProjection] (x : E) :
    {l : κ | (S l).starProjection x ∈ VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x} =
      {l : κ | ‖(S l).starProjection x‖ ^ 2 =
        sSup (Set.range fun j : κ ↦ ‖(S j).starProjection x‖ ^ 2)} := by
  have hbdd : BddAbove (Set.range fun j : κ ↦ ‖(S j).starProjection x‖ ^ 2) :=
    (Set.finite_range _).bddAbove
  ext l
  simp only [Set.mem_ofPred_eq, VariationalAnalysis.mem_nearestPts_iff, mem_lrgmmSubspaceUnion_iff,
    dist_eq_norm]
  constructor
  · rintro ⟨_, hmin⟩
    refine le_antisymm (le_csSup hbdd ⟨l, rfl⟩) (csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨j, rfl⟩
    have hsq : ‖x - (S l).starProjection x‖ ^ 2 ≤ ‖x - (S j).starProjection x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin _ ⟨j, Submodule.starProjection_apply_mem (S j) x⟩) 2
    linarith [norm_starProjection_sq_add_sub' (S l) x, norm_starProjection_sq_add_sub' (S j) x]
  · intro hl
    refine ⟨⟨l, Submodule.starProjection_apply_mem (S l) x⟩, ?_⟩
    rintro z ⟨j, hj⟩
    have hle_j : ‖(S j).starProjection x‖ ^ 2 ≤ ‖(S l).starProjection x‖ ^ 2 :=
      hl.symm ▸ le_csSup hbdd ⟨j, rfl⟩
    have hsq : ‖x - (S l).starProjection x‖ ^ 2 ≤ ‖x - (S j).starProjection x‖ ^ 2 := by
      linarith [norm_starProjection_sq_add_sub' (S l) x, norm_starProjection_sq_add_sub' (S j) x]
    have hnorm : ‖x - (S l).starProjection x‖ ≤ ‖x - (S j).starProjection x‖ := by
      nlinarith [norm_nonneg (x - (S l).starProjection x), norm_nonneg (x - (S j).starProjection x)]
    refine hnorm.trans ?_
    rw [Submodule.starProjection_minimal]
    exact ciInf_le (bddBelow_norm_sub (S j) x) ⟨z, hj⟩

omit [Nonempty κ] in
/-- **Limiting projection for LR-GMM, single-valued case** (`lem:limit_proj_GMM`, part 1,
continuous `t → 0⁺`): if `nearestPts (lrgmmSubspaceUnion S) x = {u}`, then `lrgmmProjOp π S t x → u`
even when the subspaces `S k` have unequal dimensions. -/
theorem tendsto_lrgmmProjOp_unique [FiniteDimensional ℝ E] (π : κ → ℝ) (S : κ → Submodule ℝ E)
    (hπ : ∀ j, 0 < π j) {x u : E}
    (hu : VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x = {u}) :
    Tendsto (fun t ↦ lrgmmProjOp π S t x) (𝓝[>] 0) (𝓝 u) := by
  classical
  obtain ⟨hu_sub, hk₀_min⟩ := VariationalAnalysis.mem_nearestPts_iff.mp (hu ▸ Set.mem_singleton u)
  obtain ⟨k₀, hk₀_mem⟩ := mem_lrgmmSubspaceUnion_iff.mp hu_sub
  have hk₀_proj_mem :
      (S k₀).starProjection x ∈ VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x :=
    VariationalAnalysis.mem_nearestPts_iff.mpr
      ⟨mem_lrgmmSubspaceUnion_iff.mpr ⟨k₀, Submodule.starProjection_apply_mem (S k₀) x⟩,
        fun z hz ↦ le_trans (by
          rw [dist_eq_norm, dist_eq_norm, Submodule.starProjection_minimal]
          exact ciInf_le (bddBelow_norm_sub (S k₀) x) ⟨u, hk₀_mem⟩) (hk₀_min z hz)⟩
  have hk₀_eq : (S k₀).starProjection x = u := by simpa [hu] using hk₀_proj_mem
  let L : Set κ :=
    {l : κ | (S l).starProjection x ∈ VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x}
  have hL_eq : ∀ l ∈ L, (S l).starProjection x = u := fun l hl ↦ by
    change (S l).starProjection x ∈ VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x at hl
    simpa [hu] using hl
  have hnonL_lim : ∀ j ∉ L, Tendsto (fun t ↦ lrgmmWeight π S j x t) (𝓝[>] 0) (𝓝 0) := by
    intro j hjL
    have hj_lt : ‖(S j).starProjection x‖ ^ 2 < ‖(S k₀).starProjection x‖ ^ 2 := by
      by_contra hle; push Not at hle
      have hdist_le : dist x ((S j).starProjection x) ≤ dist x u := by
        have hsq : ‖x - (S j).starProjection x‖ ^ 2 ≤ ‖x - (S k₀).starProjection x‖ ^ 2 := by
          linarith [norm_starProjection_sq_add_sub' (S j) x,
            norm_starProjection_sq_add_sub' (S k₀) x]
        rw [← hk₀_eq, dist_eq_norm, dist_eq_norm]
        nlinarith [norm_nonneg (x - (S j).starProjection x),
          norm_nonneg (x - (S k₀).starProjection x)]
      exact hjL (VariationalAnalysis.mem_nearestPts_iff.mpr
        ⟨mem_lrgmmSubspaceUnion_iff.mpr ⟨j, Submodule.starProjection_apply_mem (S j) x⟩,
          fun z hz ↦ hdist_le.trans (hk₀_min z hz)⟩)
    exact tendsto_lrgmmWeight_eq_zero_of_lt π S hπ j x ⟨k₀, fun h ↦ hjL (h ▸ hk₀_proj_mem), hj_lt⟩
  let Lfin : Finset κ := Finset.univ.filter (· ∈ L)
  have hsum_nonL : Tendsto (fun t ↦ ∑ j ∈ Lfinᶜ, lrgmmWeight π S j x t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finset_sum' Lfinᶜ fun j hj ↦ hnonL_lim j (by simpa [Lfin] using hj)
  have hsum_L : Tendsto (fun t ↦ ∑ j ∈ Lfin, lrgmmWeight π S j x t) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hsum_nonL
    rw [sub_zero] at h1; refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htot := sum_lrgmmWeight_eq_one S x (fun j ↦ (hπ j).le) ⟨k₀, hπ k₀⟩ ht
    linarith [Finset.sum_add_sum_compl Lfin (fun j ↦ lrgmmWeight π S j x t)]
  have hvec_nonL :
      Tendsto (fun t ↦ ∑ j ∈ Lfinᶜ, lrgmmWeight π S j x t • (S j).starProjection x)
        (𝓝[>] 0) (𝓝 0) := by
    have h0 : ∀ j ∈ Lfinᶜ, Tendsto (fun t ↦ lrgmmWeight π S j x t • (S j).starProjection x)
        (𝓝[>] 0) (𝓝 0) := fun j hj ↦ by
      simpa using (hnonL_lim j (by simpa [Lfin] using hj)).smul_const ((S j).starProjection x)
    simpa using tendsto_finset_sum' Lfinᶜ h0
  have hvec_L :
      Tendsto (fun t ↦ ∑ j ∈ Lfin, lrgmmWeight π S j x t • (S j).starProjection x)
        (𝓝[>] 0) (𝓝 u) := by
    have hsu := hsum_L.smul_const u; rw [one_smul] at hsu; refine hsu.congr fun t ↦ ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hL_eq j (Finset.mem_filter.mp hj).2]
  have hfull :
      Tendsto (fun t ↦ (1 + t)⁻¹ •
        ((∑ j ∈ Lfin, lrgmmWeight π S j x t • (S j).starProjection x) +
          ∑ j ∈ Lfinᶜ, lrgmmWeight π S j x t • (S j).starProjection x)) (𝓝[>] 0) (𝓝 u) := by
    simpa using tendsto_one_add_inv.smul (hvec_L.add hvec_nonL)
  exact hfull.congr fun t ↦ by rw [lrgmmProjOp_apply, Finset.sum_add_sum_compl Lfin]

omit [Nonempty κ] in
/-- Sequential version of `tendsto_lrgmmProjOp_unique` (`lem:limit_proj_GMM`, part 1). -/
theorem tendsto_lrgmmProjOp_unique_seq [FiniteDimensional ℝ E] (π : κ → ℝ) (S : κ → Submodule ℝ E)
    (hπ : ∀ j, 0 < π j) {x u : E}
    (hu : VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x = {u})
    (σ : ℕ → ℝ) (hσ_pos : ∀ n, 0 < σ n) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun n ↦ lrgmmProjOp π S (σ n ^ 2) x) atTop (𝓝 u) :=
  (tendsto_lrgmmProjOp_unique π S hπ hu).comp (tendsto_sq_nhdsGT_zero hσ_pos hσ_lim)

/-- **Limiting projection for LR-GMM, equal-dimension multi-valued case** (`lem:limit_proj_GMM`,
part 2, continuous `t → 0⁺`): the approximate projection converges to the `π`-weighted average of
the nearest subspace projections. -/
theorem tendsto_lrgmmProjOp_equalDim [FiniteDimensional ℝ E] (π : κ → ℝ) (S : κ → Submodule ℝ E)
    (hπ : ∀ j, 0 < π j) {r : ℕ} (hr : ∀ l, Module.finrank ℝ (S l) = r) (x : E) (L : Finset κ)
    (hL : ∀ l : κ, l ∈ L ↔
      (S l).starProjection x ∈ VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x) :
    Tendsto (fun t ↦ lrgmmProjOp π S t x) (𝓝[>] 0)
      (𝓝 ((∑ l ∈ L, π l)⁻¹ • ∑ l ∈ L, π l • (S l).starProjection x)) := by
  classical
  have hL_eq : ∀ l : κ, l ∈ L ↔
      ‖(S l).starProjection x‖ ^ 2 =
        sSup (Set.range fun j : κ ↦ ‖(S j).starProjection x‖ ^ 2) := fun l ↦ by
    have hset := setOf_mem_nearestPts_lrgmmSubspaceUnion_eq S x
    exact (hL l).trans (Set.ext_iff.mp hset l)
  have hwt : ∀ k ∈ (Finset.univ : Finset κ),
      Tendsto (fun t ↦ lrgmmWeight π S k x t) (𝓝[>] 0)
        (𝓝 (if k ∈ L then π k / ∑ l ∈ L, π l else 0)) := fun k _ ↦
    tendsto_lrgmmWeight_equalDim π S hπ hr k x L hL_eq
  have hproj := tendsto_one_add_inv.smul
    (tendsto_finset_sum' Finset.univ fun k hk ↦ (hwt k hk).smul_const ((S k).starProjection x))
  simp only [one_smul] at hproj
  have hlim_eq :
      (∑ k : κ, (if k ∈ L then π k / ∑ l ∈ L, π l else 0) • (S k).starProjection x) =
      (∑ l ∈ L, π l)⁻¹ • ∑ l ∈ L, π l • (S l).starProjection x := by
    simp_rw [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.smul_sum]
    have hfilt : Finset.univ.filter (· ∈ L) = L := by ext l; simp
    rw [hfilt]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, div_eq_inv_mul]
  rw [hlim_eq] at hproj
  simpa only [lrgmmProjOp_apply] using hproj

/-- Sequential version of `tendsto_lrgmmProjOp_equalDim` (`lem:limit_proj_GMM`, part 2). -/
theorem tendsto_lrgmmProjOp_equalDim_seq [FiniteDimensional ℝ E] (π : κ → ℝ)
    (S : κ → Submodule ℝ E) (hπ : ∀ j, 0 < π j) {r : ℕ} (hr : ∀ l, Module.finrank ℝ (S l) = r)
    (x : E) (L : Finset κ)
    (hL : ∀ l : κ, l ∈ L ↔
      (S l).starProjection x ∈ VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x)
    (σ : ℕ → ℝ) (hσ_pos : ∀ n, 0 < σ n) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun n ↦ lrgmmProjOp π S (σ n ^ 2) x) atTop
      (𝓝 ((∑ l ∈ L, π l)⁻¹ • ∑ l ∈ L, π l • (S l).starProjection x)) :=
  (tendsto_lrgmmProjOp_equalDim π S hπ hr x L hL).comp (tendsto_sq_nhdsGT_zero hσ_pos hσ_lim)

end LimitProjGMM

end Papers.arxiv_2509_20511
