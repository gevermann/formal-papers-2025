module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24544.GradientFlow
public import Papers.arxiv_2509_24544.InitMoments
public import Papers.arxiv_2509_24544.KernelMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Finite-Dimensional Limiting GP Law, Wide-Limit Moments, and Output Tensor-Square Bound

Finite-dimensional joint Gaussian characterization of the limiting Gaussian process $G_t$ across
arbitrary test families, wide-limit expectation and two-point covariance convergence of the
linearized shallow network as $n_1 \to \infty$, and quantitative $p$-Wasserstein normal
approximation for tensor-squared Lipschitz post-compositions of the initial network output vector
in `arXiv:2509.24544v1`, proved under standard Lean axioms.

## Main declarations

- **Finite-dimensional and two-point limiting GP characterization**:
  `gpMultiMean`, `gpMultiCov`, `isSymm_gpMultiCov`, `posSemidef_gpMultiCov`,
  `gpJointMultiInitLaw`, `gpMultiSample`, `hasDerivAt_gpMultiSample`, `map_gpMultiSample`,
  `gpPairInitLaw`, `gpPairSample`, `map_gpPairSample`, `integral_gpPairSample_fst`,
  `integral_gpPairSample_snd`, `cov_gpPairSample_eq_gpCov`.
- **Wide-limit mean and two-point covariance convergence**:
  `integral_shallowNet_eq_zero`, `integral_shallowNet_mul_eq_nngpKernel`,
  `abs_integral_linearizedNet_sub_gpMean_le`, `tendsto_integral_linearizedNet_gpMean`,
  `abs_cov_linearizedNet_sub_gpCov_le`, `tendsto_cov_linearizedNet_gpCov`.
- **Output tensor-square $p$-Wasserstein bound**:
  `outputTensorSq`, `trevisan_output_tensorSq_wasserstein_bound`.

## Source correspondence

- `versione_finale.tex` (`arXiv:2509.24544v1`):
  - Subsection 2.2 (`\eqref{characterization}`, lines 582–598) and Appendix A.1
    (`\label{ap:sub:proofGt}`, lines 1260–1287): finite-dimensional Gaussian law and off-diagonal
    two-point covariance identity (`map_gpMultiSample`, `cov_gpPairSample_eq_gpCov`), together with
    wide-limit mean and covariance convergence of $f^{\mathrm{lin}}(x; \overline{\theta}_t)$ as
    $n_1 \to \infty$ (`tendsto_integral_linearizedNet_gpMean`, `tendsto_cov_linearizedNet_gpCov`).
  - Theorem B.3 (`\label{thm:trevisanoriginal}`, display (1441), lines 1425–1443): quantitative
    $p$-Wasserstein normal approximation for $\varphi(f_0(\mathcal{X}))^{\otimes 2}$ against
    $\varphi(G_0(\mathcal{X}))^{\otimes 2}$ (`outputTensorSq`,
    `trevisan_output_tensorSq_wasserstein_bound`).

## Formalization Notes

- In Theorem B.3 (`\label{thm:trevisanoriginal}`, line 1441), the scale factor is printed with
  signed $\varphi(0)$ as $(\mathrm{Lip}\,\varphi + \varphi(0))^2$; when $\varphi(z) = |z| - 1$,
  $\mathrm{Lip}\,\varphi + \varphi(0) = 0$ even though $\varphi(f_0(\mathcal{X}))^{\otimes 2}$ and
  $\varphi(G_0(\mathcal{X}))^{\otimes 2}$ need not have equal law at finite width $n_1$. Replacing
  $\varphi(0)$ by $|\varphi(0)|$ yields the sharp scale
  $(\mathrm{Lip}\,\varphi + |\varphi(0)|)^2 / \sqrt{n_1}$ proved in
  `trevisan_output_tensorSq_wasserstein_bound`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Set Topology WithLp
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_24544

/-! ### 1. Finite-Dimensional and Two-Point Limiting GP Law -/

section MultiPointGP
variable {n₀ n m : ℕ}

private lemma inner_toEuclideanLin_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin M v⟫ = ⟪Matrix.toEuclideanLin M u, v⟫ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq] at hadj
  rw [← LinearMap.adjoint_inner_left, ← hadj]

/-- Mean vector $(\mu_t(x'_1), \dots, \mu_t(x'_m)) \in \mathbb{R}^m$ of the limiting Gaussian
process evaluated on a finite test family $\mathcal{X}'$. -/
noncomputable def gpMultiMean (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ gpMean Φ Φ' 𝒳 y t (𝒳' i)

/-- Covariance matrix $(\Sigma_t(x'_i, x'_j))_{i, j} \in \mathbb{R}^{m \times m}$ of the limiting
Gaussian process evaluated on a finite test family $\mathcal{X}'$. -/
noncomputable def gpMultiCov (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ gpCov Φ Φ' 𝒳 t (𝒳' i) (𝒳' j)

theorem gpMultiMean_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) :
    gpMultiMean Φ Φ' 𝒳 y t 𝒳' = WithLp.toLp 2 fun i ↦ gpMean Φ Φ' 𝒳 y t (𝒳' i) := by rfl

theorem gpMultiCov_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) :
    gpMultiCov Φ Φ' 𝒳 t 𝒳' = Matrix.of fun i j ↦ gpCov Φ Φ' 𝒳 t (𝒳' i) (𝒳' j) := by rfl

@[simp] theorem gpMultiMean_ofLp_apply (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) (i : Fin m) :
    (gpMultiMean Φ Φ' 𝒳 y t 𝒳').ofLp i = gpMean Φ Φ' 𝒳 y t (𝒳' i) := by rfl

@[simp] theorem gpMultiCov_apply (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) (i j : Fin m) :
    gpMultiCov Φ Φ' 𝒳 t 𝒳' i j = gpCov Φ Φ' 𝒳 t (𝒳' i) (𝒳' j) := by rfl

/-- Symmetry of the multi-point limiting covariance matrix `gpMultiCov Φ Φ' 𝒳 t 𝒳'`. -/
theorem isSymm_gpMultiCov (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) : (gpMultiCov Φ Φ' 𝒳 t 𝒳').IsSymm := by
  ext i j; exact gpCov_comm Φ Φ' 𝒳 t (𝒳' j) (𝒳' i)

private lemma append_nngp_quad_eq_gpMultiCov (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀))
    (c : Fin m → ℝ) :
    let a : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ Matrix.toEuclideanLin
      (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)) (limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳)
    let w : EuclideanSpace ℝ (Fin n) := ∑ i : Fin m, c i • a i
    let η : Fin (n + m) → ℝ := Fin.append (fun j ↦ -w.ofLp j) c
    η ⬝ᵥ (nngpKernelMatrix Φ (Fin.append 𝒳 𝒳') *ᵥ η) = c ⬝ᵥ (gpMultiCov Φ Φ' 𝒳 t 𝒳' *ᵥ c) := by
  intro a w η
  have hIt := isSymm_matrixIt t (isSymm_limitingNTKMatrix Φ Φ' 𝒳)
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    nngpKernelMatrix_apply, gpMultiCov_apply, η]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h11 : (∑ j : Fin n, -w.ofLp j * ∑ j' : Fin n, nngpKernel Φ (𝒳 j) (𝒳 j') * -w.ofLp j') =
      ∑ i : Fin m, ∑ i' : Fin m, c i * c i' *
        ⟪a i, Matrix.toEuclideanLin (nngpKernelMatrix Φ 𝒳) (a i')⟫ := by
    have hdot : (∑ j : Fin n, -w.ofLp j * ∑ j' : Fin n, nngpKernel Φ (𝒳 j) (𝒳 j') * -w.ofLp j') =
        ⟪w, Matrix.toEuclideanLin (nngpKernelMatrix Φ 𝒳) w⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, nngpKernelMatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_mul, mul_comm (w.ofLp j), ← neg_mul, ← Finset.sum_neg_distrib]
      exact congrArg (· * w.ofLp j) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hw_sum : w = ∑ i : Fin m, c i • a i := rfl
    rw [hdot]; conv_lhs => rw [hw_sum]
    simp_rw [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h12 : (∑ j : Fin n, -w.ofLp j * ∑ i' : Fin m, nngpKernel Φ (𝒳 j) (𝒳' i') * c i') =
      -(∑ i : Fin m, ∑ i' : Fin m, c i * c i' * ⟪limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳,
        Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
          (nngpTestVec Φ (𝒳' i') 𝒳)⟫) := by
    have hdot : (∑ j : Fin n, -w.ofLp j * ∑ i' : Fin m, nngpKernel Φ (𝒳 j) (𝒳' i') * c i') =
        -⟪w, ∑ i' : Fin m, c i' • nngpTestVec Φ (𝒳' i') 𝒳⟫ := by
      rw [inner_sum, ← Finset.sum_neg_distrib]
      have hl : (∑ j : Fin n, -w.ofLp j * ∑ i' : Fin m, nngpKernel Φ (𝒳 j) (𝒳' i') * c i') =
          ∑ i' : Fin m, -(c i' * ∑ j : Fin n, nngpKernel Φ (𝒳' i') (𝒳 j) * w.ofLp j) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [nngpKernel_comm Φ (𝒳 j) (𝒳' i')]; ring
      rw [hl]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [real_inner_smul_right]; congr 2
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nngpTestVec_ofLp_apply]
    rw [hdot, show w = ∑ i : Fin m, c i • a i from rfl]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    dsimp only [a]; rw [inner_toEuclideanLin_symm hIt]; ring
  have h21 : (∑ i : Fin m, c i * ∑ j' : Fin n, nngpKernel Φ (𝒳' i) (𝒳 j') * -w.ofLp j') =
      -(∑ i : Fin m, ∑ i' : Fin m, c i * c i' * ⟪nngpTestVec Φ (𝒳' i) 𝒳, a i'⟫) := by
    have hdot : (∑ i : Fin m, c i * ∑ j' : Fin n, nngpKernel Φ (𝒳' i) (𝒳 j') * -w.ofLp j') =
        -⟪∑ i : Fin m, c i • nngpTestVec Φ (𝒳' i) 𝒳, w⟫ := by
      rw [sum_inner, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, ← mul_neg]; congr 1
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nngpTestVec_ofLp_apply,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j' _ ↦ by ring
    rw [hdot, show w = ∑ i' : Fin m, c i' • a i' from rfl]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul2 : ∀ F : Fin m → Fin m → ℝ, (∑ i : Fin m, c i * ∑ i' : Fin m, F i i' * c i') =
      ∑ i : Fin m, ∑ i' : Fin m, c i * c i' * F i i' := fun F ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h11, h12, h21, hmul2 _, hmul2 _]
  simp_rw [gpCov_def, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  dsimp only [a]; abel

/-- Positive semidefiniteness of `gpMultiCov Φ Φ' 𝒳 t 𝒳'` under `IsBoundedLipActivation Φ Φ'`. -/
theorem posSemidef_gpMultiCov {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (t : ℝ)
    (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) : (gpMultiCov Φ Φ' 𝒳 t 𝒳').PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_gpMultiCov Φ Φ' 𝒳 t 𝒳')) fun c ↦ ?_
  rw [star_trivial, ← append_nngp_quad_eq_gpMultiCov Φ Φ' 𝒳 t 𝒳' c]
  simpa only [star_trivial] using
    (hΦ.posSemidef_nngpKernelMatrix (Fin.append 𝒳 𝒳')).dotProduct_mulVec_nonneg _

/-- Joint centered NNGP Gaussian law on `EuclideanSpace ℝ (Fin (n + m))` for the combined
training-and-test family `Fin.append 𝒳 𝒳'`. -/
noncomputable def gpJointMultiInitLaw (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) : Measure (EuclideanSpace ℝ (Fin (n + m))) :=
  multivariateGaussian 0 (nngpKernelMatrix Φ (Fin.append 𝒳 𝒳'))

theorem gpJointMultiInitLaw_def (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) : gpJointMultiInitLaw Φ 𝒳 𝒳' =
      multivariateGaussian 0 (nngpKernelMatrix Φ (Fin.append 𝒳 𝒳')) := by rfl

/-- `gpJointMultiInitLaw` is a probability measure. -/
instance instIsProbabilityMeasureGpJointMultiInitLaw (Φ : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) :
    IsProbabilityMeasure (gpJointMultiInitLaw Φ 𝒳 𝒳') := by
  rw [gpJointMultiInitLaw_def]; infer_instance

/-- Pathwise realization of the limiting Gaussian process across a finite test family `𝒳'`
driven by `g ∈ EuclideanSpace ℝ (Fin (n + m))`. -/
noncomputable def gpMultiSample (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀))
    (g : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ g.ofLp (Fin.natAdd n i) -
    ⟪limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳, Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
      ((WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)) - y)⟫

theorem gpMultiSample_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀))
    (g : EuclideanSpace ℝ (Fin (n + m))) : gpMultiSample Φ Φ' 𝒳 y t 𝒳' g =
      WithLp.toLp 2 fun i ↦ g.ofLp (Fin.natAdd n i) - ⟪limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳,
        Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
          ((WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)) - y)⟫ := by rfl

@[simp] theorem gpMultiSample_ofLp_apply (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀))
    (g : EuclideanSpace ℝ (Fin (n + m))) (i : Fin m) :
    (gpMultiSample Φ Φ' 𝒳 y t 𝒳' g).ofLp i = g.ofLp (Fin.natAdd n i) -
      ⟪limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳,
        Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
          ((WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)) - y)⟫ := by rfl

private lemma continuous_castAddProj : Continuous (fun g : EuclideanSpace ℝ (Fin (n + m)) ↦
    (WithLp.toLp 2 fun j : Fin n ↦ g.ofLp (Fin.castAdd m j) : EuclideanSpace ℝ (Fin n))) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ _)

/-- Continuity of `gpMultiSample Φ Φ' 𝒳 y t 𝒳'`. -/
@[fun_prop] theorem continuous_gpMultiSample (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) : Continuous (gpMultiSample Φ Φ' 𝒳 y t 𝒳') :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (PiLp.continuous_apply 2 _ (Fin.natAdd n i)).sub ((innerSL ℝ
      (limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳)).continuous.comp ((Matrix.toEuclideanLin (matrixIt t
        (limitingNTKMatrix Φ Φ' 𝒳))).toContinuousLinearMap.continuous.comp
        (continuous_castAddProj.sub continuous_const)))

/-- Measurability of `gpMultiSample Φ Φ' 𝒳 y t 𝒳'`. -/
@[fun_prop] theorem measurable_gpMultiSample (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) : Measurable (gpMultiSample Φ Φ' 𝒳 y t 𝒳') :=
  (continuous_gpMultiSample Φ Φ' 𝒳 y t 𝒳').measurable

/-- Time derivative of the multi-point pathwise realization `s ↦ gpMultiSample Φ Φ' 𝒳 y s 𝒳' g`. -/
theorem hasDerivAt_gpMultiSample (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀))
    (g : EuclideanSpace ℝ (Fin (n + m))) (t : ℝ) :
    HasDerivAt (fun s ↦ gpMultiSample Φ Φ' 𝒳 y s 𝒳' g) (WithLp.toLp 2 fun i ↦
      -⟪limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳,
        Matrix.toEuclideanLin (NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳))
          ((WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)) - y)⟫) t := by
  have hd_it := hasDerivAt_matrixIt_toEuclideanLin (isSymm_limitingNTKMatrix Φ Φ' 𝒳)
    ((WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)) - y) t
  have hpi_i : ∀ i : Fin m, HasDerivAt (fun s : ℝ ↦ (gpMultiSample Φ Φ' 𝒳 y s 𝒳' g).ofLp i)
      (-⟪limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳, Matrix.toEuclideanLin (NormedSpace.exp ((-t) •
        limitingNTKMatrix Φ Φ' 𝒳)) ((WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)) - y)⟫) t :=
    fun i ↦ (((innerSL ℝ (limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳)).hasFDerivAt.comp_hasDerivAt t
      hd_it).const_sub (g.ofLp (Fin.natAdd n i))).congr_deriv (by simp)
  have hpi : HasDerivAt (fun s : ℝ ↦ fun i : Fin m ↦ (gpMultiSample Φ Φ' 𝒳 y s 𝒳' g).ofLp i)
      (fun i : Fin m ↦ -⟪limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳, Matrix.toEuclideanLin
        (NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳))
          ((WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)) - y)⟫) t :=
    (hasFDerivAt_pi.mpr fun i ↦ (hpi_i i).hasFDerivAt).hasDerivAt.congr_deriv (by funext i; simp)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t hpi).congr_of_eventuallyEq (.of_forall fun _ ↦ by ext i; rfl)

/-- Pushforward of `gpJointMultiInitLaw Φ 𝒳 𝒳'` along `gpMultiSample Φ Φ' 𝒳 y t 𝒳'` equals
`multivariateGaussian (gpMultiMean Φ Φ' 𝒳 y t 𝒳') (gpMultiCov Φ Φ' 𝒳 t 𝒳')`. -/
theorem map_gpMultiSample {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) :
    (gpJointMultiInitLaw Φ 𝒳 𝒳').map (gpMultiSample Φ Φ' 𝒳 y t 𝒳') =
      multivariateGaussian (gpMultiMean Φ Φ' 𝒳 y t 𝒳') (gpMultiCov Φ Φ' 𝒳 t 𝒳') := by
  apply Measure.ext_of_charFun; ext ξ
  rw [MeasureTheory.charFun_apply, MeasureTheory.integral_map
      (measurable_gpMultiSample Φ Φ' 𝒳 y t 𝒳').aemeasurable (by fun_prop),
    charFun_multivariateGaussian (posSemidef_gpMultiCov hΦ 𝒳 t 𝒳') ξ]
  have hIt := isSymm_matrixIt t (isSymm_limitingNTKMatrix Φ Φ' 𝒳)
  let a : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ Matrix.toEuclideanLin
    (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)) (limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳)
  let w : EuclideanSpace ℝ (Fin n) := ∑ i : Fin m, ξ.ofLp i • a i
  let η : EuclideanSpace ℝ (Fin (n + m)) :=
    WithLp.toLp 2 (Fin.append (fun j ↦ -w.ofLp j) ξ.ofLp)
  have hinner : ∀ g : EuclideanSpace ℝ (Fin (n + m)),
      ⟪gpMultiSample Φ Φ' 𝒳 y t 𝒳' g, ξ⟫ = ⟪g, η⟫ + ⟪gpMultiMean Φ Φ' 𝒳 y t 𝒳', ξ⟫ := fun g ↦ by
    have hcoord : ∀ i : Fin m, (gpMultiSample Φ Φ' 𝒳 y t 𝒳' g).ofLp i = g.ofLp (Fin.natAdd n i) -
        ⟪a i, WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)⟫ + gpMean Φ Φ' 𝒳 y t (𝒳' i) :=
      fun i ↦ by rw [gpMultiSample_ofLp_apply, map_sub, inner_sub_right, gpMean_def,
        inner_toEuclideanLin_symm hIt]; dsimp only [a]; ring
    have hη_g : ⟪g, η⟫ = (∑ i : Fin m, ξ.ofLp i * g.ofLp (Fin.natAdd n i)) -
        ∑ i : Fin m, ξ.ofLp i * ⟪a i, WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)⟫ := by
      let g_tr : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)
      have hw_dot : (∑ j : Fin n, -w.ofLp j * g.ofLp (Fin.castAdd m j)) = -⟪w, g_tr⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, g_tr,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h_w_sum : ⟪w, g_tr⟫ = ∑ i : Fin m, ξ.ofLp i * ⟪a i, g_tr⟫ := by
        rw [show w = ∑ i : Fin m, ξ.ofLp i • a i from rfl, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
      conv_lhs =>
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_add,
          Fin.append_left, Fin.append_right, η]
      rw [hw_dot, h_w_sum, add_comm, sub_eq_add_neg]
    have hlhs : ⟪gpMultiSample Φ Φ' 𝒳 y t 𝒳' g, ξ⟫ =
        (∑ i : Fin m, ξ.ofLp i * g.ofLp (Fin.natAdd n i)) -
          (∑ i : Fin m, ξ.ofLp i * ⟪a i, WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)⟫) +
          ∑ i : Fin m, ξ.ofLp i * gpMean Φ Φ' 𝒳 y t (𝒳' i) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      calc (∑ i : Fin m, ξ.ofLp i * (gpMultiSample Φ Φ' 𝒳 y t 𝒳' g).ofLp i)
          = ∑ i : Fin m, (ξ.ofLp i * g.ofLp (Fin.natAdd n i) - ξ.ofLp i *
              ⟪a i, WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)⟫ +
              ξ.ofLp i * gpMean Φ Φ' 𝒳 y t (𝒳' i)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]; ring
        _ = (∑ i : Fin m, ξ.ofLp i * g.ofLp (Fin.natAdd n i)) -
              (∑ i : Fin m, ξ.ofLp i * ⟪a i, WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)⟫) +
              ∑ i : Fin m, ξ.ofLp i * gpMean Φ Φ' 𝒳 y t (𝒳' i) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hrhs : ⟪gpMultiMean Φ Φ' 𝒳 y t 𝒳', ξ⟫ =
        ∑ i : Fin m, ξ.ofLp i * gpMean Φ Φ' 𝒳 y t (𝒳' i) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gpMultiMean_ofLp_apply]
    rw [hη_g, hlhs, hrhs]
  have hexp : ∫ g, Complex.exp ((⟪gpMultiSample Φ Φ' 𝒳 y t 𝒳' g, ξ⟫ : ℂ) * Complex.I)
        ∂(gpJointMultiInitLaw Φ 𝒳 𝒳') =
      Complex.exp ((⟪gpMultiMean Φ Φ' 𝒳 y t 𝒳', ξ⟫ : ℂ) * Complex.I) *
        MeasureTheory.charFun (gpJointMultiInitLaw Φ 𝒳 𝒳') η := by
    rw [MeasureTheory.charFun_apply, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun g ↦ by
      dsimp only; rw [hinner g, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm])
  rw [hexp, gpJointMultiInitLaw_def,
    charFun_multivariateGaussian (hΦ.posSemidef_nngpKernelMatrix (Fin.append 𝒳 𝒳')) η]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]; congr 1
  rw [show η.ofLp = Fin.append (fun j ↦ -w.ofLp j) ξ.ofLp from rfl,
    append_nngp_quad_eq_gpMultiCov Φ Φ' 𝒳 t 𝒳' ξ.ofLp, real_inner_comm]; ring

/-- Joint centered NNGP Gaussian law on `EuclideanSpace ℝ (Fin (n + 2))` for the training set `𝒳`
paired with two test points `x` and `x'`. -/
noncomputable def gpPairInitLaw (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (x x' : EuclideanSpace ℝ (Fin n₀)) : Measure (EuclideanSpace ℝ (Fin (n + 2))) :=
  gpJointMultiInitLaw Φ 𝒳 ![x, x']

/-- Two-point pathwise realization `(G_t^x(g), G_t^{x'}(g)) ∈ EuclideanSpace ℝ (Fin 2)` driven by
`g ∈ EuclideanSpace ℝ (Fin (n + 2))`. -/
noncomputable def gpPairSample (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x x' : EuclideanSpace ℝ (Fin n₀))
    (g : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin 2) :=
  gpMultiSample Φ Φ' 𝒳 y t ![x, x'] g

theorem gpPairInitLaw_def (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (x x' : EuclideanSpace ℝ (Fin n₀)) :
    gpPairInitLaw Φ 𝒳 x x' = gpJointMultiInitLaw Φ 𝒳 ![x, x'] := by rfl

theorem gpPairSample_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x x' : EuclideanSpace ℝ (Fin n₀))
    (g : EuclideanSpace ℝ (Fin (n + 2))) :
    gpPairSample Φ Φ' 𝒳 y t x x' g = gpMultiSample Φ Φ' 𝒳 y t ![x, x'] g := by rfl

@[simp] theorem gpPairSample_ofLp_apply (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x x' : EuclideanSpace ℝ (Fin n₀))
    (g : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin 2) :
    (gpPairSample Φ Φ' 𝒳 y t x x' g).ofLp i = g.ofLp (Fin.natAdd n i) -
      ⟪limitingNTKTestVec Φ Φ' (![x, x'] i) 𝒳,
        Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
          ((WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd 2 j)) - y)⟫ := by rfl

/-- `gpPairInitLaw` is a probability measure. -/
instance instIsProbabilityMeasureGpPairInitLaw (Φ : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (x x' : EuclideanSpace ℝ (Fin n₀)) :
    IsProbabilityMeasure (gpPairInitLaw Φ 𝒳 x x') := by rw [gpPairInitLaw_def]; infer_instance

/-- Continuity of `gpPairSample Φ Φ' 𝒳 y t x x'`. -/
@[fun_prop] theorem continuous_gpPairSample (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x x' : EuclideanSpace ℝ (Fin n₀)) : Continuous (gpPairSample Φ Φ' 𝒳 y t x x') :=
  continuous_gpMultiSample Φ Φ' 𝒳 y t ![x, x']

/-- Measurability of `gpPairSample Φ Φ' 𝒳 y t x x'`. -/
@[fun_prop] theorem measurable_gpPairSample (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x x' : EuclideanSpace ℝ (Fin n₀)) : Measurable (gpPairSample Φ Φ' 𝒳 y t x x') :=
  measurable_gpMultiSample Φ Φ' 𝒳 y t ![x, x']

/-- Pushforward of `gpPairInitLaw Φ 𝒳 x x'` along `gpPairSample Φ Φ' 𝒳 y t x x'` equals the
two-point limiting Gaussian law on `![x, x']`. -/
theorem map_gpPairSample {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x x' : EuclideanSpace ℝ (Fin n₀)) :
    (gpPairInitLaw Φ 𝒳 x x').map (gpPairSample Φ Φ' 𝒳 y t x x') =
      multivariateGaussian (gpMultiMean Φ Φ' 𝒳 y t ![x, x']) (gpMultiCov Φ Φ' 𝒳 t ![x, x']) :=
  map_gpMultiSample hΦ 𝒳 y t ![x, x']

private lemma integral_gpMultiSample_ofLp (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (𝒳' : Fin m → EuclideanSpace ℝ (Fin n₀)) (i : Fin m) :
    ∫ g, (gpMultiSample Φ Φ' 𝒳 y t 𝒳' g).ofLp i ∂(gpJointMultiInitLaw Φ 𝒳 𝒳') =
      gpMean Φ Φ' 𝒳 y t (𝒳' i) := by
  have hIt := isSymm_matrixIt t (isSymm_limitingNTKMatrix Φ Φ' 𝒳)
  let a := Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
    (limitingNTKTestVec Φ Φ' (𝒳' i) 𝒳)
  let L : EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd n i)) -
      ∑ j : Fin n, a.ofLp j • (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd m j))
  have hdecomp : ∀ g : EuclideanSpace ℝ (Fin (n + m)),
      (gpMultiSample Φ Φ' 𝒳 y t 𝒳' g).ofLp i = L g + gpMean Φ Φ' 𝒳 y t (𝒳' i) := fun g ↦ by
    rw [gpMultiSample_ofLp_apply, map_sub, inner_sub_right, gpMean_def,
      inner_toEuclideanLin_symm hIt]
    have hL : L g =
        g.ofLp (Fin.natAdd n i) - ⟪a, WithLp.toLp 2 fun j ↦ g.ofLp (Fin.castAdd m j)⟫ := by
      simp only [L, sub_apply, sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hL]; dsimp only [a]; ring
  have hid : Integrable (fun g : EuclideanSpace ℝ (Fin (n + m)) ↦ g)
      (multivariateGaussian 0 (nngpKernelMatrix Φ (Fin.append 𝒳 𝒳'))) := IsGaussian.integrable_id
  have hL_int : Integrable L (gpJointMultiInitLaw Φ 𝒳 𝒳') := by
    rw [gpJointMultiInitLaw_def]; exact L.integrable_comp hid
  have hL_zero : ∫ g, L g ∂(gpJointMultiInitLaw Φ 𝒳 𝒳') = 0 := by
    rw [gpJointMultiInitLaw_def, L.integral_comp_comm hid, integral_id_multivariateGaussian,
      map_zero]
  simp_rw [hdecomp]; rw [integral_add hL_int (integrable_const _), hL_zero, zero_add,
    integral_const, probReal_univ, one_smul]

/-- Expectation of the first coordinate of `gpPairSample` equals `gpMean Φ Φ' 𝒳 y t x`. -/
theorem integral_gpPairSample_fst (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) :
    ∫ g, (gpPairSample Φ Φ' 𝒳 y t x x' g).ofLp 0 ∂(gpPairInitLaw Φ 𝒳 x x') =
      gpMean Φ Φ' 𝒳 y t x := integral_gpMultiSample_ofLp Φ Φ' 𝒳 y t ![x, x'] 0

/-- Expectation of the second coordinate of `gpPairSample` equals `gpMean Φ Φ' 𝒳 y t x'`. -/
theorem integral_gpPairSample_snd (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) :
    ∫ g, (gpPairSample Φ Φ' 𝒳 y t x x' g).ofLp 1 ∂(gpPairInitLaw Φ 𝒳 x x') =
      gpMean Φ Φ' 𝒳 y t x' := integral_gpMultiSample_ofLp Φ Φ' 𝒳 y t ![x, x'] 1

/-- Explicit off-diagonal two-point covariance identity: under `IsBoundedLipActivation Φ Φ'`, the
covariance between the two coordinates of `gpPairSample` under `gpPairInitLaw` equals
`gpCov Φ Φ' 𝒳 t x x'`. -/
theorem cov_gpPairSample_eq_gpCov {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x x' : EuclideanSpace ℝ (Fin n₀)) :
    ∫ g, ((gpPairSample Φ Φ' 𝒳 y t x x' g).ofLp 0 - gpMean Φ Φ' 𝒳 y t x) *
        ((gpPairSample Φ Φ' 𝒳 y t x x' g).ofLp 1 - gpMean Φ Φ' 𝒳 y t x')
        ∂(gpPairInitLaw Φ 𝒳 x x') = gpCov Φ Φ' 𝒳 t x x' := by
  let ν := multivariateGaussian (gpMultiMean Φ Φ' 𝒳 y t ![x, x']) (gpMultiCov Φ Φ' 𝒳 t ![x, x'])
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    (z.ofLp 0 - gpMean Φ Φ' 𝒳 y t x) * (z.ofLp 1 - gpMean Φ Φ' 𝒳 y t x')
  have hF_cont : Continuous F := ((PiLp.continuous_apply 2 _ 0).sub continuous_const).mul
    ((PiLp.continuous_apply 2 _ 1).sub continuous_const)
  have hmap := integral_map (μ := gpPairInitLaw Φ 𝒳 x x')
    (measurable_gpPairSample Φ Φ' 𝒳 y t x x').aemeasurable hF_cont.aestronglyMeasurable
  rw [map_gpPairSample hΦ 𝒳 y t x x'] at hmap; rw [← hmap]
  have hcov_eq : ∫ z, F z ∂ν = TauCeti.covMatrix ν 0 1 := by
    rw [TauCeti.covMatrix_apply, covariance,
      TauCeti.Probability.integral_eval_multivariateGaussian _ _ 0,
      TauCeti.Probability.integral_eval_multivariateGaussian _ _ 1]; rfl
  rw [hcov_eq, TauCeti.Probability.covMatrix_multivariateGaussian _
    (posSemidef_gpMultiCov hΦ 𝒳 t ![x, x'])]; rfl

end MultiPointGP

/-! ### 2. Wide-Limit Mean and Two-Point Covariance Convergence -/

section WideLimitMoments

variable {n₀ n : ℕ}

private lemma integrable_and_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P) :
    Integrable (fun ω ↦ X ω * Y ω) P ∧
      |∫ ω, X ω * Y ω ∂P| ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) := by
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P := by
    refine ((hX2.add hY2).const_mul (1 / 2 : ℝ)).mono' (hX.mul hY) (.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|X ω| - |Y ω|), sq_abs (X ω), sq_abs (Y ω)]
  refine ⟨hXY_int, ?_⟩
  set IX := ∫ ω, X ω ^ 2 ∂P; set IY := ∫ ω, Y ω ^ 2 ∂P; set IXY := ∫ ω, X ω * Y ω ∂P
  have hIX : 0 ≤ IX := integral_nonneg fun _ ↦ sq_nonneg _
  have hIY : 0 ≤ IY := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ r : ℝ, 0 ≤ IX - 2 * r * IXY + r ^ 2 * IY := fun r ↦ by
    have hnn : 0 ≤ ∫ ω, (X ω - r * Y ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (X ω - r * Y ω) ^ 2) =
        fun ω ↦ (X ω ^ 2 - 2 * r * (X ω * Y ω)) + r ^ 2 * Y ω ^ 2 := by ext ω; ring
    have h12 : Integrable (fun ω ↦ X ω ^ 2 - 2 * r * (X ω * Y ω)) P :=
      hX2.sub (hXY_int.const_mul (2 * r))
    rw [hexp, integral_add h12 (hY2.const_mul (r ^ 2)), integral_sub hX2 (hXY_int.const_mul _),
      integral_const_mul, integral_const_mul] at hnn; exact hnn
  rcases eq_or_lt_of_le hIY with hIY0 | hIY_pos
  · have hIXY0 : IXY = 0 := by
      by_contra hne; have hq := hquad ((IX + 1) / IXY); rw [← hIY0, mul_zero, add_zero] at hq
      have hdiv : ((IX + 1) / IXY) * IXY = IX + 1 := div_mul_cancel₀ _ hne
      linarith [show 2 * ((IX + 1) / IXY) * IXY = 2 * (IX + 1) by linear_combination 2 * hdiv]
    rw [hIXY0, abs_zero, ← hIY0, Real.sqrt_zero, mul_zero]
  · have hmul : 0 ≤ (IX - 2 * (IXY / IY) * IXY + (IXY / IY) ^ 2 * IY) * IY :=
      mul_nonneg (hquad (IXY / IY)) hIY_pos.le
    have hsimp : (IX - 2 * (IXY / IY) * IXY + (IXY / IY) ^ 2 * IY) * IY =
        IX * IY - IXY ^ 2 := by field_simp [hIY_pos.ne']; ring
    have hsq : |IXY| ^ 2 ≤ (Real.sqrt IX * Real.sqrt IY) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hIX, Real.sq_sqrt hIY]; linarith
    nlinarith [abs_nonneg IXY, mul_nonneg (Real.sqrt_nonneg IX) (Real.sqrt_nonneg IY)]

private lemma le_of_hasDerivAt_nonneg {F F' : ℝ → ℝ} (hF : ∀ s : ℝ, HasDerivAt F (F' s) s)
    (hF' : ∀ s : ℝ, 0 ≤ s → 0 ≤ F' s) {t : ℝ} (ht : 0 ≤ t) : F 0 ≤ F t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact le_rfl
  · have hcont : ContinuousOn F (Icc 0 t) :=
      (continuous_iff_continuousAt.mpr fun s ↦ (hF s).continuousAt).continuousOn
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' ht_pos hcont fun s _ ↦ hF s
    have hnn : 0 ≤ (F t - F 0) / (t - 0) := hslope ▸ hF' c hc.1.le
    rw [sub_zero, div_nonneg_iff] at hnn; rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma norm_toEuclideanLin_le_frobenius {M : Matrix (Fin n) (Fin n) ℝ}
    (v : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
  have hfrob : ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
    have hnn : ‖M‖₊ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖₊ ^ 2 := by
      rw [Matrix.frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.sq_sqrt]
      simp_rw [NNReal.rpow_two]
    simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_sum, Real.norm_eq_abs, sq_abs] using
      congrArg ((↑) : ℝ≥0 → ℝ) hnn
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg M) (norm_nonneg v)) ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, hfrob, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show ((Matrix.toEuclideanLin M v).ofLp i) ^ 2 = (∑ j : Fin n, M i j * v.ofLp j) ^ 2 by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct],
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v.ofLp j)

private lemma norm_matrixIt_sub_toEuclideanLin_le_time_sq {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (matrixIt t A - matrixIt t B) v‖ ≤ t ^ 2 * ‖A - B‖ * ‖v‖ := by
  have hAs := hA.isHermitian.isSymm; have hBs := hB.isHermitian.isSymm
  let w : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toEuclideanLin (matrixIt s A) v - Matrix.toEuclideanLin (matrixIt s B) v
  let w' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ Matrix.toEuclideanLin
    (NormedSpace.exp ((-s) • A)) v - Matrix.toEuclideanLin (NormedSpace.exp ((-s) • B)) v
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (w' s) s := fun s ↦
    (hasDerivAt_matrixIt_toEuclideanLin hAs v s).sub (hasDerivAt_matrixIt_toEuclideanLin hBs v s)
  have hw0 : w 0 = 0 := by simp [w, matrixIt_eq_spectral 0 hAs, matrixIt_eq_spectral 0 hBs]
  have hw'_eq : ∀ s : ℝ, w' s = -Matrix.toEuclideanLin A (w s) -
      Matrix.toEuclideanLin (A - B) (Matrix.toEuclideanLin (matrixIt s B) v) := fun s ↦ by
    have hexp_eq : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm →
        Matrix.toEuclideanLin (NormedSpace.exp ((-s) • M)) v =
          v - Matrix.toEuclideanLin M (Matrix.toEuclideanLin (matrixIt s M) v) := fun M hM ↦ by
      rw [show NormedSpace.exp ((-s) • M) = 1 - M * matrixIt s M by
        rw [self_mul_matrixIt s hM]; abel]
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_apply]
    dsimp only [w']; rw [hexp_eq A hAs, hexp_eq B hBs]
    have hlin : Matrix.toEuclideanLin A (w s) = Matrix.toEuclideanLin A (Matrix.toEuclideanLin
        (matrixIt s A) v) - Matrix.toEuclideanLin A (Matrix.toEuclideanLin (matrixIt s B) v) := by
      simp only [w, map_sub]
    have hdiff : Matrix.toEuclideanLin (A - B) (Matrix.toEuclideanLin (matrixIt s B) v) =
        Matrix.toEuclideanLin A (Matrix.toEuclideanLin (matrixIt s B) v) -
          Matrix.toEuclideanLin B (Matrix.toEuclideanLin (matrixIt s B) v) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hlin, hdiff]; abel
  have hinner_le : ∀ s : ℝ, 0 ≤ s → ⟪w s, w' s⟫ ≤ s * (‖A - B‖ * ‖v‖) * ‖w s‖ := fun s hs ↦ by
    rw [hw'_eq s, inner_sub_right, inner_neg_right]
    have hpsd : 0 ≤ ⟪w s, Matrix.toEuclideanLin A (w s)⟫ :=
      (mul_nonneg (posSemidef_imp_symmLamMin_nonneg hA) (sq_nonneg ‖w s‖)).trans
        (symmLamMin_mul_norm_sq_le_inner hAs (w s))
    have hn_op : ‖Matrix.toEuclideanLin (A - B) (Matrix.toEuclideanLin (matrixIt s B) v)‖ ≤
        ‖A - B‖ * (s * ‖v‖) := (norm_toEuclideanLin_le_frobenius _).trans
      (mul_le_mul_of_nonneg_left (norm_matrixIt_toEuclideanLin_le_time hB hs v) (norm_nonneg _))
    have hpert : |-⟪w s, Matrix.toEuclideanLin (A - B)
          (Matrix.toEuclideanLin (matrixIt s B) v)⟫| ≤ s * (‖A - B‖ * ‖v‖) * ‖w s‖ := by
      rw [abs_neg]; exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hn_op (norm_nonneg _)).trans_eq (by ring))
    linarith [le_abs_self (-⟪w s, Matrix.toEuclideanLin (A - B)
      (Matrix.toEuclideanLin (matrixIt s B) v)⟫)]
  have hhalf : ‖w t‖ ≤ (t ^ 2 / 2) * (‖A - B‖ * ‖v‖) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let g : ℝ → ℝ := fun s ↦ Real.sqrt (‖w s‖ ^ 2 + ε ^ 2)
    let H : ℝ → ℝ := fun s ↦ (s ^ 2 / 2) * (‖A - B‖ * ‖v‖) + ε
    have hg_pos : ∀ s : ℝ, 0 < g s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (⟪w s, w' s⟫ / g s) s := fun s ↦ by
      have hnsq : HasDerivAt (fun τ ↦ ‖w τ‖ ^ 2) (2 * ⟪w s, w' s⟫) s := by
        have hinn := (hw_deriv s).inner ℝ (hw_deriv s)
        rw [funext fun τ ↦ real_inner_self_eq_norm_sq (w τ)] at hinn
        exact hinn.congr_deriv (by rw [real_inner_comm (w' s) (w s)]; ring)
      exact ((hnsq.add_const (ε ^ 2)).sqrt (by positivity)).congr_deriv
        (by dsimp [g]; field_simp [(hg_pos s).ne'])
    have hH_deriv : ∀ s : ℝ, HasDerivAt H (s * (‖A - B‖ * ‖v‖)) s := fun s ↦
      ((by simpa using ((hasDerivAt_id s).pow 2).div_const 2 :
        HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) s s).mul_const (‖A - B‖ * ‖v‖)).add_const ε
    have hmon := le_of_hasDerivAt_nonneg (F := fun s ↦ H s - g s)
      (fun s ↦ (hH_deriv s).sub (hg_deriv s)) (fun s hs ↦ by
        have hw_le_g : ‖w s‖ ≤ g s :=
          (Real.sqrt_sq (norm_nonneg (w s))).symm ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        linarith [(div_le_iff₀ (hg_pos s)).mpr ((hinner_le s hs).trans
          (mul_le_mul_of_nonneg_left hw_le_g (by positivity)))]) ht
    have h0 : H 0 - g 0 = 0 := by simp [H, g, hw0, Real.sqrt_sq hε.le]
    have hle_t : ‖w t‖ ≤ g t :=
      (Real.sqrt_sq (norm_nonneg (w t))).symm ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hHt : H t = (t ^ 2 / 2) * (‖A - B‖ * ‖v‖) + ε := rfl
    linarith
  rw [show Matrix.toEuclideanLin (matrixIt t A - matrixIt t B) v = w t by
    ext i; simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply]]
  have hnn : 0 ≤ ‖A - B‖ * ‖v‖ := by positivity
  nlinarith [sq_nonneg t]

private lemma integrable_shallowNet_sq {n₁ : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (u : EuclideanSpace ℝ (Fin n₀)) :
    Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ (shallowNet Φ u θ₀) ^ 2) (gaussianInitMeasure n₀ n₁) :=
  (integrable_norm_shallowNetVec_sub_pow (n₁ := n₁) hΦ ![u] 0 2).congr
    (.of_forall fun _ ↦ by simp [EuclideanSpace.real_norm_sq_eq])

private lemma integrable_shallowNet {n₁ : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (u : EuclideanSpace ℝ (Fin n₀)) :
    Integrable (shallowNet Φ u) (gaussianInitMeasure n₀ n₁) := by
  refine (integrable_norm_shallowNetVec_sub_pow (n₁ := n₁) hΦ ![u] 0 1).mono'
    (continuous_shallowNet hΦ.continuous u).aestronglyMeasurable (.of_forall fun θ₀ ↦ ?_)
  have hsq : ‖shallowNetVec Φ ![u] θ₀‖ ^ 2 = |shallowNet Φ u θ₀| ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, sq_abs]
  have hn : ‖shallowNetVec Φ ![u] θ₀‖ = |shallowNet Φ u θ₀| := by
    nlinarith [norm_nonneg (shallowNetVec Φ ![u] θ₀), abs_nonneg (shallowNet Φ u θ₀)]
  simp [Real.norm_eq_abs, hn]

/-- Centeredness of `shallowNet Φ u` at standard Gaussian initialization for every width `n₁`. -/
theorem integral_shallowNet_eq_zero {n₁ : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (u : EuclideanSpace ℝ (Fin n₀)) :
    ∫ θ₀ : ParamSpace n₀ n₁, shallowNet Φ u θ₀ ∂(gaussianInitMeasure n₀ n₁) = 0 := by
  let flip : ParamSpace n₀ n₁ → ParamSpace n₀ n₁ :=
    fun θ ↦ mkParams (innerWeights θ) (-outerWeights θ)
  have hflip_cont : Continuous flip :=
    continuous_mkParams.comp (continuous_innerWeights.prodMk continuous_outerWeights.neg)
  have hflip_map : (gaussianInitMeasure n₀ n₁).map flip = gaussianInitMeasure n₀ n₁ := by
    apply Measure.ext_of_charFun; ext ξ
    rw [gaussianInitMeasure_def, charFun_apply,
      integral_map hflip_cont.measurable.aemeasurable (by fun_prop), charFun_stdGaussian]
    let ξ' : ParamSpace n₀ n₁ := mkParams (innerWeights ξ) (-outerWeights ξ)
    have hinner : ∀ θ, ⟪flip θ, ξ⟫ = ⟪θ, ξ'⟫ := fun θ ↦ by
      rw [inner_paramSpace_eq, inner_paramSpace_eq]
      simp [flip, ξ', inner_neg_left, inner_neg_right]
    have hnorm : ‖ξ'‖ ^ 2 = ‖ξ‖ ^ 2 := by rw [norm_paramSpace_sq, norm_paramSpace_sq]; simp [ξ']
    simp_rw [hinner, ← charFun_apply, charFun_stdGaussian, ← Complex.ofReal_pow, hnorm]
  have hodd : ∀ θ : ParamSpace n₀ n₁, shallowNet Φ u (flip θ) = -shallowNet Φ u θ := fun θ ↦ by
    simp only [flip, shallowNet_def, preactivation_mkParams, outerWeights_mkParams,
      WithLp.ofLp_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    congr 2; conv_rhs => rw [← mkParams_innerWeights_outerWeights θ]
    simp only [preactivation_mkParams, outerWeights_mkParams]
  have hint := integrable_shallowNet (n₁ := n₁) hΦ u
  have heq : ∫ θ₀, shallowNet Φ u θ₀ ∂(gaussianInitMeasure n₀ n₁) =
      -∫ θ₀, shallowNet Φ u θ₀ ∂(gaussianInitMeasure n₀ n₁) := by
    calc ∫ θ₀, shallowNet Φ u θ₀ ∂(gaussianInitMeasure n₀ n₁)
        = ∫ θ₀, shallowNet Φ u θ₀ ∂((gaussianInitMeasure n₀ n₁).map flip) := by rw [hflip_map]
      _ = ∫ θ₀, shallowNet Φ u (flip θ₀) ∂(gaussianInitMeasure n₀ n₁) :=
          integral_map hflip_cont.measurable.aemeasurable
            (hflip_map.symm ▸ hint.aestronglyMeasurable)
      _ = -∫ θ₀, shallowNet Φ u θ₀ ∂(gaussianInitMeasure n₀ n₁) := by
          simp_rw [hodd]; exact integral_neg _
  linarith

/-- Exact two-point covariance of `shallowNet Φ` at standard Gaussian initialization (`1 ≤ n₁`),
equaling `nngpKernel Φ u v` identically for every finite width `n₁ ≥ 1`. -/
theorem integral_shallowNet_mul_eq_nngpKernel {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (u v : EuclideanSpace ℝ (Fin n₀)) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    ∫ θ₀ : ParamSpace n₀ n₁, shallowNet Φ u θ₀ * shallowNet Φ v θ₀
      ∂(gaussianInitMeasure n₀ n₁) = nngpKernel Φ u v := by
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : Matrix (Fin n₀) (Fin n₁) ℝ × EuclideanSpace ℝ (Fin n₁) → ℝ :=
    fun p ↦ shallowNet Φ u (mkParams p.1 p.2) * shallowNet Φ v (mkParams p.1 p.2)
  have hg_cont : Continuous g :=
    ((continuous_shallowNet hΦ.continuous u).comp continuous_mkParams).mul
      ((continuous_shallowNet hΦ.continuous v).comp continuous_mkParams)
  have hprod_int : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      shallowNet Φ u θ₀ * shallowNet Φ v θ₀) (gaussianInitMeasure n₀ n₁) :=
    (integrable_and_cauchy_schwarz (continuous_shallowNet hΦ.continuous u).aestronglyMeasurable
      (continuous_shallowNet hΦ.continuous v).aestronglyMeasurable
      (integrable_shallowNet_sq hΦ u) (integrable_shallowNet_sq hΦ v)).1
  have hg_int : Integrable g
      ((innerGaussianMeasure n₀ n₁).prod (stdGaussian (EuclideanSpace ℝ (Fin n₁)))) := by
    rw [← map_innerWeights_prod_outerWeights_gaussianInitMeasure]
    exact (integrable_map_measure hg_cont.aestronglyMeasurable
      (measurable_innerWeights.prodMk measurable_outerWeights).aemeasurable).mpr
      (hprod_int.congr (.of_forall fun θ₀ ↦ by simp [g]))
  have hmap_outer := integral_map (μ := gaussianInitMeasure n₀ n₁)
    (measurable_innerWeights.prodMk measurable_outerWeights).aemeasurable
    hg_cont.aestronglyMeasurable
  rw [map_innerWeights_prod_outerWeights_gaussianInitMeasure] at hmap_outer
  have hlhs : ∫ θ₀, shallowNet Φ u θ₀ * shallowNet Φ v θ₀ ∂(gaussianInitMeasure n₀ n₁) =
      ∫ p, g p ∂((innerGaussianMeasure n₀ n₁).prod (stdGaussian (EuclideanSpace ℝ (Fin n₁)))) :=
    (integral_congr_ae (.of_forall fun θ₀ ↦ by simp [g])).trans hmap_outer.symm
  let K01 : Matrix (Fin n₀) (Fin n₁) ℝ → ℝ := fun W ↦ (n₁ : ℝ)⁻¹ * ∑ k : Fin n₁,
    Φ (preactivation u (mkParams W 0) k) * Φ (preactivation v (mkParams W 0) k)
  have hslice : ∀ W : Matrix (Fin n₀) (Fin n₁) ℝ,
      ∫ a, g (W, a) ∂(stdGaussian (EuclideanSpace ℝ (Fin n₁))) = K01 W := fun W ↦ by
    let νW := multivariateGaussian 0 (empiricalNNGPMatrix Φ ![u, v] (mkParams W 0))
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z.ofLp 0 * z.ofLp 1
    have hW_meas : Measurable (fun a : EuclideanSpace ℝ (Fin n₁) ↦
        shallowNetVec Φ ![u, v] (mkParams W a)) :=
      ((continuous_shallowNetVec hΦ.continuous ![u, v]).comp
        (continuous_mkParams.comp (continuous_const.prodMk continuous_id))).measurable
    have hm := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin n₁))) hW_meas.aemeasurable
      ((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1)).aestronglyMeasurable
    rw [map_shallowNetVec_mkParams_stdGaussian Φ ![u, v] W] at hm
    have hga : (fun a ↦ g (W, a)) = fun a ↦
        ((fun f : EuclideanSpace ℝ (Fin 2) ↦ f.ofLp 0) *
          fun f : EuclideanSpace ℝ (Fin 2) ↦ f.ofLp 1) (shallowNetVec Φ ![u, v] (mkParams W a)) :=
      funext fun a ↦ by simp [g]
    rw [hga, ← hm]
    have hcov_eq : ∫ z, F z ∂νW = TauCeti.covMatrix νW 0 1 := by
      rw [TauCeti.covMatrix_apply, covariance,
        TauCeti.Probability.integral_eval_multivariateGaussian 0 _ 0,
        TauCeti.Probability.integral_eval_multivariateGaussian 0 _ 1]
      exact integral_congr_ae (.of_forall fun z ↦ by dsimp [F]; ring)
    change ∫ z, F z ∂νW = K01 W
    rw [hcov_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0
      (posSemidef_empiricalNNGPMatrix Φ ![u, v] (mkParams W 0))]
    simp [K01, empiricalNNGPMatrix_apply]
  rw [hlhs, integral_prod _ hg_int]; simp_rw [hslice]
  have hK_cont : Continuous K01 := by
    have hv : ∀ k : Fin n₁, Continuous (fun W : Matrix (Fin n₀) (Fin n₁) ℝ ↦
        Φ (preactivation u (mkParams W 0) k) * Φ (preactivation v (mkParams W 0) k)) := fun k ↦
      (hΦ.continuous.comp ((continuous_preactivation u k).comp (continuous_mkParams.comp
        (continuous_id.prodMk continuous_const)))).mul
      (hΦ.continuous.comp ((continuous_preactivation v k).comp (continuous_mkParams.comp
        (continuous_id.prodMk continuous_const))))
    dsimp [K01]; fun_prop
  have hmap_W := integral_map (μ := gaussianInitMeasure n₀ n₁) measurable_innerWeights.aemeasurable
    hK_cont.aestronglyMeasurable
  rw [map_innerWeights_gaussianInitMeasure] at hmap_W; rw [hmap_W]
  rw [show (fun θ₀ : ParamSpace n₀ n₁ ↦ K01 (innerWeights θ₀)) = fun θ₀ ↦ (n₁ : ℝ)⁻¹ *
      ∑ k : Fin n₁, Φ (preactivation u θ₀ k) * Φ (preactivation v θ₀ k) by
    ext θ₀; dsimp only [K01]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp [preactivation_def], integral_const_mul]
  have hterm : ∀ k : Fin n₁, Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ Φ (preactivation u θ₀ k) *
        Φ (preactivation v θ₀ k)) (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ₀, Φ (preactivation u θ₀ k) * Φ (preactivation v θ₀ k) ∂(gaussianInitMeasure n₀ n₁) =
        nngpKernel Φ u v := fun k ↦ by
    have hint : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
        Φ (preactivation u θ₀ k) * Φ (preactivation v θ₀ k)) (gaussianInitMeasure n₀ n₁) :=
      Integrable.of_bound ((hΦ.continuous.comp (continuous_preactivation u k)).mul
          (hΦ.continuous.comp (continuous_preactivation v k))).aestronglyMeasurable
        (funcSupNorm Φ * funcSupNorm Φ) (.of_forall fun θ₀ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hΦ.abs_le_funcSupNorm _) (hΦ.abs_le_funcSupNorm _)
            (abs_nonneg _) hΦ.funcSupNorm_nonneg)
    let ψ : EuclideanSpace ℝ (Fin n₀) → ℝ :=
      fun ξ ↦ Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪u, ξ⟫) * Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪v, ξ⟫)
    have hψ_cont : Continuous ψ :=
      (hΦ.continuous.comp (continuous_const.mul (continuous_const.inner continuous_id))).mul
        (hΦ.continuous.comp (continuous_const.mul (continuous_const.inner continuous_id)))
    have hmap_col := integral_map (μ := gaussianInitMeasure n₀ n₁)
      (measurable_neuronCol k).aemeasurable hψ_cont.aestronglyMeasurable
    rw [map_neuronCol_gaussianInitMeasure] at hmap_col; refine ⟨hint, ?_⟩
    rw [nngpKernel_eq_integral_stdGaussian hΦ.measurable, hmap_col]
    exact integral_congr_ae (.of_forall fun θ₀ ↦ by
      dsimp [ψ]; simp_rw [preactivation_eq_inner_neuronCol])
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hterm k).1]
  simp_rw [fun k ↦ (hterm k).2]; simp [hn₁_ne]

private noncomputable def linSurrogate {n₁ : ℕ} (Φ Φ' : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (θ₀ : ParamSpace n₀ n₁) : ℝ :=
  shallowNet Φ u θ₀ - ⟪limitingNTKTestVec Φ Φ' u 𝒳,
    Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)) (shallowNetVec Φ 𝒳 θ₀ - y)⟫

private lemma continuous_linSurrogate {n₁ : ℕ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (Φ' : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Continuous (linSurrogate (n₁ := n₁) Φ Φ' u 𝒳 y t) :=
  (continuous_shallowNet hΦ u).sub ((innerSL ℝ (limitingNTKTestVec Φ Φ' u 𝒳)).continuous.comp
    ((Matrix.toEuclideanLin (matrixIt t
      (limitingNTKMatrix Φ Φ' 𝒳))).toContinuousLinearMap.continuous.comp
      ((continuous_shallowNetVec hΦ 𝒳).sub continuous_const)))

private lemma continuous_linearizedNet_linParamFlow {n₁ : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (u : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Continuous (fun θ₀ : ParamSpace n₀ n₁ ↦
      linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)) := by
  rw [funext fun θ₀ ↦ linearizedNet_def Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)]
  have hg_cont : Continuous (shallowNetGrad Φ Φ' u : ParamSpace n₀ n₁ → ParamSpace n₀ n₁) := by
    rw [funext (shallowNetGrad_def Φ Φ' u)]
    exact continuous_mkParams.comp ((continuous_matrix fun a b ↦
      (((continuous_const.mul continuous_const).mul
        (hΦ.continuous_deriv.comp (continuous_preactivation u b))).mul
        ((PiLp.continuous_apply 2 _ b).comp continuous_outerWeights))).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun b ↦
        continuous_const.mul (hΦ.continuous.comp (continuous_preactivation u b)))))
  exact (continuous_shallowNet hΦ.continuous u).add (hg_cont.inner
    ((continuous_linParamFlow_init hΦ.continuous hΦ.continuous_deriv 𝒳 y t).sub continuous_id))

private lemma linSurrogate_sub_gpMean {n₁ : ℕ} (Φ Φ' : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (θ₀ : ParamSpace n₀ n₁) :
    linSurrogate Φ Φ' u 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t u = shallowNet Φ u θ₀ - ∑ i : Fin n,
      (Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
        (limitingNTKTestVec Φ Φ' u 𝒳)).ofLp i * shallowNet Φ (𝒳 i) θ₀ := by
  have hIt := isSymm_matrixIt t (isSymm_limitingNTKMatrix Φ Φ' 𝒳)
  rw [linSurrogate, gpMean_def, map_sub, inner_sub_right, inner_toEuclideanLin_symm hIt]
  have hinner : ⟪Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
        (limitingNTKTestVec Φ Φ' u 𝒳), shallowNetVec Φ 𝒳 θ₀⟫ =
      ∑ i : Fin n, (Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
        (limitingNTKTestVec Φ Φ' u 𝒳)).ofLp i * shallowNet Φ (𝒳 i) θ₀ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, shallowNetVec_ofLp_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner]; ring

private lemma integrable_linSurrogate {n₁ : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (u : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Integrable (linSurrogate (n₁ := n₁) Φ Φ' u 𝒳 y t) (gaussianInitMeasure n₀ n₁) := by
  have hsub : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      linSurrogate Φ Φ' u 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t u) (gaussianInitMeasure n₀ n₁) := by
    rw [funext (linSurrogate_sub_gpMean Φ Φ' u 𝒳 y t)]
    exact (integrable_shallowNet hΦ u).sub (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_shallowNet hΦ (𝒳 i)).const_mul _)
  exact (hsub.add (integrable_const _)).congr (.of_forall fun _ ↦ sub_add_cancel _ _)

private lemma integral_linSurrogate_eq_gpMean {n₁ : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (u : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ∫ θ₀ : ParamSpace n₀ n₁, linSurrogate Φ Φ' u 𝒳 y t θ₀ ∂(gaussianInitMeasure n₀ n₁) =
      gpMean Φ Φ' 𝒳 y t u := by
  have hsub_zero : ∫ θ₀, (linSurrogate Φ Φ' u 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t u)
      ∂(gaussianInitMeasure n₀ n₁) = 0 := by
    simp_rw [linSurrogate_sub_gpMean]
    rw [integral_sub (integrable_shallowNet hΦ u) (integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_shallowNet hΦ (𝒳 i)).const_mul _),
      integral_shallowNet_eq_zero hΦ u, integral_finsetSum Finset.univ fun i _ ↦
        (integrable_shallowNet hΦ (𝒳 i)).const_mul _]
    simp_rw [integral_const_mul, integral_shallowNet_eq_zero hΦ, mul_zero]; simp
  have h := integral_sub (integrable_linSurrogate (n₁ := n₁) hΦ u 𝒳 y t)
    (integrable_const (gpMean Φ Φ' 𝒳 y t u))
  rw [integral_const, probReal_univ, one_smul] at h; linarith

private lemma integral_linSurrogate_cov_eq_gpCov {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) {n₁ : ℕ}
    (hn₁ : 1 ≤ n₁) :
    Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      (linSurrogate Φ Φ' x 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t x) ^ 2) (gaussianInitMeasure n₀ n₁) ∧
    ∫ θ₀ : ParamSpace n₀ n₁, (linSurrogate Φ Φ' x 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t x) *
      (linSurrogate Φ Φ' x' 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t x') ∂(gaussianInitMeasure n₀ n₁) =
      gpCov Φ Φ' 𝒳 t x x' := by
  let Itk := matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)
  have hIt := isSymm_matrixIt t (isSymm_limitingNTKMatrix Φ Φ' 𝒳)
  let a := Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' x 𝒳)
  let b := Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' x' 𝒳)
  have hp_int : ∀ u v : EuclideanSpace ℝ (Fin n₀),
      Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ shallowNet Φ u θ₀ * shallowNet Φ v θ₀)
        (gaussianInitMeasure n₀ n₁) := fun u v ↦ (integrable_and_cauchy_schwarz
      (continuous_shallowNet hΦ.continuous u).aestronglyMeasurable
      (continuous_shallowNet hΦ.continuous v).aestronglyMeasurable
      (integrable_shallowNet_sq hΦ u) (integrable_shallowNet_sq hΦ v)).1
  have hsq_int : ∀ u : EuclideanSpace ℝ (Fin n₀), Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      (linSurrogate Φ Φ' u 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t u) ^ 2)
      (gaussianInitMeasure n₀ n₁) := fun u ↦ by
    let au := Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' u 𝒳)
    have hsum_sq : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
        (∑ i : Fin n, au.ofLp i * shallowNet Φ (𝒳 i) θ₀) ^ 2) (gaussianInitMeasure n₀ n₁) := by
      have heq : (fun θ₀ : ParamSpace n₀ n₁ ↦ (∑ i : Fin n, au.ofLp i *
            shallowNet Φ (𝒳 i) θ₀) ^ 2) = fun θ₀ ↦ ∑ i : Fin n, ∑ j : Fin n,
            (au.ofLp i * au.ofLp j) * (shallowNet Φ (𝒳 i) θ₀ * shallowNet Φ (𝒳 j) θ₀) := by
        ext θ₀; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq]; exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hp_int (𝒳 i) (𝒳 j)).const_mul _
    refine (((integrable_shallowNet_sq hΦ u).const_mul 2).add (hsum_sq.const_mul 2)).mono'
      (((continuous_linSurrogate hΦ.continuous Φ' u 𝒳 y t).sub
        continuous_const).pow 2).aestronglyMeasurable (.of_forall fun θ₀ ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _), linSurrogate_sub_gpMean]
    dsimp only [au, Itk]
    nlinarith [sq_nonneg (shallowNet Φ u θ₀ + ∑ i : Fin n, au.ofLp i * shallowNet Φ (𝒳 i) θ₀)]
  refine ⟨hsq_int x, ?_⟩
  have hexpand : (fun θ₀ : ParamSpace n₀ n₁ ↦ (linSurrogate Φ Φ' x 𝒳 y t θ₀ -
        gpMean Φ Φ' 𝒳 y t x) * (linSurrogate Φ Φ' x' 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t x')) =
      fun θ₀ ↦ ((shallowNet Φ x θ₀ * shallowNet Φ x' θ₀ -
          ∑ j : Fin n, b.ofLp j * (shallowNet Φ x θ₀ * shallowNet Φ (𝒳 j) θ₀)) -
          ∑ i : Fin n, a.ofLp i * (shallowNet Φ (𝒳 i) θ₀ * shallowNet Φ x' θ₀)) +
        ∑ i : Fin n, ∑ j : Fin n,
          (a.ofLp i * b.ofLp j) * (shallowNet Φ (𝒳 i) θ₀ * shallowNet Φ (𝒳 j) θ₀) := by
    ext θ₀; rw [linSurrogate_sub_gpMean, linSurrogate_sub_gpMean]; dsimp only [a, b, Itk]
    rw [sub_mul, mul_sub, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [show (∑ j : Fin n, shallowNet Φ x θ₀ * (b.ofLp j * shallowNet Φ (𝒳 j) θ₀)) =
        ∑ j : Fin n, b.ofLp j * (shallowNet Φ x θ₀ * shallowNet Φ (𝒳 j) θ₀) from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
      show (∑ i : Fin n, a.ofLp i * shallowNet Φ (𝒳 i) θ₀ * shallowNet Φ x' θ₀) =
        ∑ i : Fin n, a.ofLp i * (shallowNet Φ (𝒳 i) θ₀ * shallowNet Φ x' θ₀) from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
      show (∑ i : Fin n, (a.ofLp i * shallowNet Φ (𝒳 i) θ₀) *
          ∑ j : Fin n, b.ofLp j * shallowNet Φ (𝒳 j) θ₀) = ∑ i : Fin n, ∑ j : Fin n,
          (a.ofLp i * b.ofLp j) * (shallowNet Φ (𝒳 i) θ₀ * shallowNet Φ (𝒳 j) θ₀) from
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have hs1 : Integrable (fun θ₀ ↦ ∑ j : Fin n, b.ofLp j *
      (shallowNet Φ x θ₀ * shallowNet Φ (𝒳 j) θ₀)) (gaussianInitMeasure n₀ n₁) :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hp_int x (𝒳 j)).const_mul _
  have hs2 : Integrable (fun θ₀ ↦ ∑ i : Fin n, a.ofLp i *
      (shallowNet Φ (𝒳 i) θ₀ * shallowNet Φ x' θ₀)) (gaussianInitMeasure n₀ n₁) :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hp_int (𝒳 i) x').const_mul _
  have hs3 : Integrable (fun θ₀ ↦ ∑ i : Fin n, ∑ j : Fin n, (a.ofLp i * b.ofLp j) *
      (shallowNet Φ (𝒳 i) θ₀ * shallowNet Φ (𝒳 j) θ₀)) (gaussianInitMeasure n₀ n₁) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hp_int (𝒳 i) (𝒳 j)).const_mul _
  have h12 : Integrable (fun θ₀ ↦ shallowNet Φ x θ₀ * shallowNet Φ x' θ₀ -
      ∑ j : Fin n, b.ofLp j * (shallowNet Φ x θ₀ * shallowNet Φ (𝒳 j) θ₀))
      (gaussianInitMeasure n₀ n₁) := (hp_int x x').sub hs1
  have h123 : Integrable (fun θ₀ ↦ (shallowNet Φ x θ₀ * shallowNet Φ x' θ₀ -
        ∑ j : Fin n, b.ofLp j * (shallowNet Φ x θ₀ * shallowNet Φ (𝒳 j) θ₀)) -
      ∑ i : Fin n, a.ofLp i * (shallowNet Φ (𝒳 i) θ₀ * shallowNet Φ x' θ₀))
      (gaussianInitMeasure n₀ n₁) := h12.sub hs2
  rw [hexpand, integral_add h123 hs3, integral_sub h12 hs2, integral_sub (hp_int x x') hs1,
    integral_shallowNet_mul_eq_nngpKernel hΦ x x' hn₁,
    integral_finsetSum Finset.univ fun j _ ↦ (hp_int x (𝒳 j)).const_mul _,
    integral_finsetSum Finset.univ fun i _ ↦ (hp_int (𝒳 i) x').const_mul _,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hp_int (𝒳 i) (𝒳 j)).const_mul _]
  have ht4 : (∑ i : Fin n, ∫ θ₀, (∑ j : Fin n, (a.ofLp i * b.ofLp j) *
      (shallowNet Φ (𝒳 i) θ₀ * shallowNet Φ (𝒳 j) θ₀)) ∂(gaussianInitMeasure n₀ n₁)) =
      ⟪a, Matrix.toEuclideanLin (nngpKernelMatrix Φ 𝒳) b⟫ := by
    refine (Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum Finset.univ fun j _ ↦ (hp_int (𝒳 i) (𝒳 j)).const_mul _).trans ?_
    simp only [integral_const_mul, integral_shallowNet_mul_eq_nngpKernel hΦ _ _ hn₁,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, nngpKernelMatrix_apply]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ht4]; simp_rw [integral_const_mul, integral_shallowNet_mul_eq_nngpKernel hΦ _ _ hn₁]
  have ht2 : (∑ j : Fin n, b.ofLp j * nngpKernel Φ x (𝒳 j)) = ⟪nngpTestVec Φ x 𝒳, b⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nngpTestVec_ofLp_apply]
  have ht3 : (∑ i : Fin n, a.ofLp i * nngpKernel Φ (𝒳 i) x') =
      ⟪limitingNTKTestVec Φ Φ' x 𝒳, Matrix.toEuclideanLin Itk (nngpTestVec Φ x' 𝒳)⟫ := by
    rw [inner_toEuclideanLin_symm hIt]
    simp only [a, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nngpTestVec_ofLp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [nngpKernel_comm Φ (𝒳 i) x']; ring
  rw [ht2, ht3, gpCov_def]

private lemma integral_linearizedNet_sub_linSurrogate_sq_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (u : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
          (linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
            linSurrogate Φ Φ' u 𝒳 y t θ₀) ^ 2) (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ₀ : ParamSpace n₀ n₁,
        (linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
          linSurrogate Φ Φ' u 𝒳 y t θ₀) ^ 2 ∂(gaussianInitMeasure n₀ n₁) ≤ C / (n₁ : ℝ) := by
  obtain ⟨C_u, hCu_pos, hCu⟩ :=
    integral_norm_empiricalNTKTestVec_sub_pow_le hΦ u 𝒳 (p := 4) (by omega)
  obtain ⟨C_K, hCK_pos, hCK⟩ :=
    integral_frobenius_empiricalNTKMatrix_sub_pow_le hΦ 𝒳 (p := 4) (by omega)
  set M_r4 : ℝ := 32 * (n : ℝ) ^ 2 * funcSupNorm Φ ^ 4 + 8 * ‖y‖ ^ 4
  set C : ℝ := 2 * t ^ 2 * (Real.sqrt C_u * Real.sqrt M_r4) +
    2 * t ^ 4 * ‖limitingNTKTestVec Φ Φ' u 𝒳‖ ^ 2 * (Real.sqrt C_K * Real.sqrt M_r4) + 1
  refine ⟨C, by dsimp [C, M_r4]; positivity, fun {n₁} hn₁ ↦ ?_⟩
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  let Δ : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦
    linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - linSurrogate Φ Φ' u 𝒳 y t θ₀
  have hΔ_eq : ∀ θ₀, Δ θ₀ =
      -⟪empiricalNTKTestVec Φ Φ' u 𝒳 θ₀ - limitingNTKTestVec Φ Φ' u 𝒳,
          Matrix.toEuclideanLin (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
            (shallowNetVec Φ 𝒳 θ₀ - y)⟫ -
        ⟪limitingNTKTestVec Φ Φ' u 𝒳,
          Matrix.toEuclideanLin (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) -
            matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)) (shallowNetVec Φ 𝒳 θ₀ - y)⟫ := fun θ₀ ↦ by
    dsimp only [Δ]; rw [linearizedNet_linParamFlow, linSurrogate]
    rw [show Matrix.toEuclideanLin (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) -
          matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)) (shallowNetVec Φ 𝒳 θ₀ - y) =
        Matrix.toEuclideanLin (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
          (shallowNetVec Φ 𝒳 θ₀ - y) - Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
            (shallowNetVec Φ 𝒳 θ₀ - y) by ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply],
      inner_sub_left, inner_sub_right]; ring
  have hpt : ∀ θ₀ : ParamSpace n₀ n₁, Δ θ₀ ^ 2 ≤
      2 * t ^ 2 * (‖empiricalNTKTestVec Φ Φ' u 𝒳 θ₀ - limitingNTKTestVec Φ Φ' u 𝒳‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) + 2 * t ^ 4 * ‖limitingNTKTestVec Φ Φ' u 𝒳‖ ^ 2 *
        (‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) := fun θ₀ ↦ by
    set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set kInf := limitingNTKMatrix Φ Φ' 𝒳
    set du := empiricalNTKTestVec Φ Φ' u 𝒳 θ₀ - limitingNTKTestVec Φ Φ' u 𝒳
    set ku := limitingNTKTestVec Φ Φ' u 𝒳; set r₀ := shallowNetVec Φ 𝒳 θ₀ - y
    have hb1 : |-⟪du, Matrix.toEuclideanLin (matrixIt t k₀) r₀⟫| ≤ t * ‖du‖ * ‖r₀‖ := by
      rw [abs_neg]; exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_matrixIt_toEuclideanLin_le_time (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) ht r₀)
        (norm_nonneg _))).trans_eq (by ring)
    have hb2 : |⟪ku, Matrix.toEuclideanLin (matrixIt t k₀ - matrixIt t kInf) r₀⟫| ≤
        t ^ 2 * ‖ku‖ * ‖k₀ - kInf‖ * ‖r₀‖ :=
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_matrixIt_sub_toEuclideanLin_le_time_sq (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
          (hΦ.posSemidef_limitingNTKMatrix 𝒳) ht r₀) (norm_nonneg _))).trans_eq (by ring)
    have habs : |Δ θ₀| ≤ t * ‖du‖ * ‖r₀‖ + t ^ 2 * ‖ku‖ * ‖k₀ - kInf‖ * ‖r₀‖ := by
      rw [hΔ_eq]; exact (abs_sub _ _).trans (add_le_add hb1 hb2)
    rw [← sq_abs]; have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [sq_nonneg (t * ‖du‖ * ‖r₀‖ - t ^ 2 * ‖ku‖ * ‖k₀ - kInf‖ * ‖r₀‖)]
  let nu : ParamSpace n₀ n₁ → ℝ :=
    fun θ₀ ↦ ‖empiricalNTKTestVec Φ Φ' u 𝒳 θ₀ - limitingNTKTestVec Φ Φ' u 𝒳‖ ^ 2
  let nK : ParamSpace n₀ n₁ → ℝ :=
    fun θ₀ ↦ ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2
  let nr : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2
  have hnu_ae : AEStronglyMeasurable nu (gaussianInitMeasure n₀ n₁) :=
    (((continuous_empiricalNTKTestVec hΦ.continuous hΦ.continuous_deriv u 𝒳).sub
      continuous_const).norm.pow 2).aestronglyMeasurable
  have hnK_ae : AEStronglyMeasurable nK (gaussianInitMeasure n₀ n₁) :=
    (((continuous_empiricalNTKMatrix hΦ.continuous hΦ.continuous_deriv 𝒳).sub
      continuous_const).norm.pow 2).aestronglyMeasurable
  have hnr_ae : AEStronglyMeasurable nr (gaussianInitMeasure n₀ n₁) :=
    (((continuous_shallowNetVec (n₁ := n₁) hΦ.continuous 𝒳).sub
      continuous_const).norm.pow 2).aestronglyMeasurable
  have hnu4 : Integrable (fun θ₀ ↦ nu θ₀ ^ 2) (gaussianInitMeasure n₀ n₁) := by
    simpa only [nu, ← pow_mul] using integrable_norm_empiricalNTKTestVec_sub_pow hΦ u 𝒳 4
  have hnK4 : Integrable (fun θ₀ ↦ nK θ₀ ^ 2) (gaussianInitMeasure n₀ n₁) := by
    simpa only [nK, ← pow_mul] using integrable_frobenius_empiricalNTKMatrix_sub_pow hΦ 𝒳 4
  have hnr4 : Integrable (fun θ₀ ↦ nr θ₀ ^ 2) (gaussianInitMeasure n₀ n₁) := by
    simpa only [nr, ← pow_mul] using integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 4
  obtain ⟨hp1_int, hp1_cs⟩ := integrable_and_cauchy_schwarz hnu_ae hnr_ae hnu4 hnr4
  obtain ⟨hp2_int, hp2_cs⟩ := integrable_and_cauchy_schwarz hnK_ae hnr_ae hnK4 hnr4
  let dom : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦
    2 * t ^ 2 * (nu θ₀ * nr θ₀) + 2 * t ^ 4 * ‖limitingNTKTestVec Φ Φ' u 𝒳‖ ^ 2 * (nK θ₀ * nr θ₀)
  have hdom_int : Integrable dom (gaussianInitMeasure n₀ n₁) :=
    (hp1_int.const_mul _).add (hp2_int.const_mul _)
  have hΔ2_int : Integrable (fun θ₀ ↦ Δ θ₀ ^ 2) (gaussianInitMeasure n₀ n₁) :=
    hdom_int.mono' (((continuous_linearizedNet_linParamFlow hΦ u 𝒳 y t).sub
      (continuous_linSurrogate hΦ.continuous Φ' u 𝒳 y t)).pow 2).aestronglyMeasurable
      (.of_forall fun θ₀ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt θ₀)
  refine ⟨hΔ2_int, (integral_mono hΔ2_int hdom_int hpt).trans ?_⟩
  dsimp only [dom]; rw [integral_add (hp1_int.const_mul _) (hp2_int.const_mul _),
    integral_const_mul, integral_const_mul]
  have hsqrt_div : ∀ {A : ℝ} (_ : 0 ≤ A),
      Real.sqrt (A / (n₁ : ℝ) ^ ((4 : ℕ) / 2 : ℝ)) = Real.sqrt A / (n₁ : ℝ) := fun {A} hA ↦ by
    rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sqrt_div hA, Real.sqrt_sq hn₁_pos.le]
  have hB := Real.sqrt_le_sqrt (integral_norm_shallowNetVec_sub_pow_four_le (n₁ := n₁) hΦ 𝒳 y)
  have h1_le : ∫ θ₀, nu θ₀ * nr θ₀ ∂(gaussianInitMeasure n₀ n₁) ≤
      (Real.sqrt C_u * Real.sqrt M_r4) / (n₁ : ℝ) :=
    ((le_abs_self _).trans (by simpa only [nu, nr, ← pow_mul] using hp1_cs)).trans
      (mul_le_mul ((Real.sqrt_le_sqrt (hCu (n₁ := n₁) hn₁)).trans_eq (hsqrt_div hCu_pos.le)) hB
        (Real.sqrt_nonneg _) (by positivity)) |>.trans_eq (div_mul_eq_mul_div _ _ _)
  have h2_le : ∫ θ₀, nK θ₀ * nr θ₀ ∂(gaussianInitMeasure n₀ n₁) ≤
      (Real.sqrt C_K * Real.sqrt M_r4) / (n₁ : ℝ) :=
    ((le_abs_self _).trans (by simpa only [nK, nr, ← pow_mul] using hp2_cs)).trans
      (mul_le_mul ((Real.sqrt_le_sqrt (hCK (n₁ := n₁) hn₁)).trans_eq (hsqrt_div hCK_pos.le)) hB
        (Real.sqrt_nonneg _) (by positivity)) |>.trans_eq (div_mul_eq_mul_div _ _ _)
  have hcomb : 2 * t ^ 2 * (∫ θ₀, nu θ₀ * nr θ₀ ∂(gaussianInitMeasure n₀ n₁)) +
      2 * t ^ 4 * ‖limitingNTKTestVec Φ Φ' u 𝒳‖ ^ 2 *
        (∫ θ₀, nK θ₀ * nr θ₀ ∂(gaussianInitMeasure n₀ n₁)) ≤ (C - 1) / (n₁ : ℝ) :=
    (add_le_add (mul_le_mul_of_nonneg_left h1_le (by positivity))
      (mul_le_mul_of_nonneg_left h2_le (by positivity))).trans_eq (by dsimp [C]; ring)
  exact hcomb.trans (div_le_div_of_nonneg_right (by linarith) hn₁_pos.le)

private lemma integrable_linearizedNet_linParamFlow {n₁ : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (u : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)) (gaussianInitMeasure n₀ n₁) := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rw [show (fun θ₀ : ParamSpace n₀ 0 ↦ linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)) =
        fun _ ↦ 0 by
      ext θ₀
      have hg0 : ∀ x, shallowNetGrad Φ Φ' x θ₀ = 0 := fun x ↦ by ext (⟨a, b⟩ | b) <;> exact b.elim0
      have hk0 : empiricalNTKTestVec Φ Φ' u 𝒳 θ₀ = 0 := by ext i; simp [empiricalNTK_def, hg0]
      rw [linearizedNet_linParamFlow, shallowNet_def, hk0]; simp]
    exact integrable_zero _ _ _
  · obtain ⟨_, _, hΔ⟩ := integral_linearizedNet_sub_linSurrogate_sq_le hΦ u 𝒳 y ht
    obtain ⟨hΔ2_int, _⟩ := hΔ (n₁ := n₁) hn₁
    let Δ : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦
      linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - linSurrogate Φ Φ' u 𝒳 y t θ₀
    have hΔ_ae : AEStronglyMeasurable Δ (gaussianInitMeasure n₀ n₁) :=
      ((continuous_linearizedNet_linParamFlow hΦ u 𝒳 y t).sub
        (continuous_linSurrogate hΦ.continuous Φ' u 𝒳 y t)).aestronglyMeasurable
    have hΔ_int : Integrable Δ (gaussianInitMeasure n₀ n₁) :=
      ((integrable_and_cauchy_schwarz (X := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const hΔ_ae
        (by simp) hΔ2_int).1).congr (.of_forall fun θ₀ ↦ one_mul (Δ θ₀))
    exact (hΔ_int.add (integrable_linSurrogate hΦ u 𝒳 y t)).congr
      (.of_forall fun _ ↦ sub_add_cancel _ _)

/-- Quantitative $O(1 / \sqrt{n_1})$ convergence of the expected linearized test output
$\mathbb{E}[f^{\mathrm{lin}}(x; \overline{\theta}_t)]$ to `gpMean Φ Φ' 𝒳 y t x` for `0 ≤ t`. -/
theorem abs_integral_linearizedNet_sub_gpMean_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n₀)) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      |(∫ θ₀ : ParamSpace n₀ n₁, linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)
        ∂(gaussianInitMeasure n₀ n₁)) - gpMean Φ Φ' 𝒳 y t x| ≤ C / Real.sqrt (n₁ : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := integral_linearizedNet_sub_linSurrogate_sq_le hΦ x 𝒳 y ht
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀_pos, fun {n₁} hn₁ ↦ ?_⟩
  obtain ⟨hΔ2_int, hΔ2_le⟩ := hC₀ (n₁ := n₁) hn₁
  have hf_int := integrable_linearizedNet_linParamFlow (n₁ := n₁) hΦ x 𝒳 y ht
  have hs_int := integrable_linSurrogate (n₁ := n₁) hΦ x 𝒳 y t
  rw [← integral_linSurrogate_eq_gpMean (n₁ := n₁) hΦ x 𝒳 y t, ← integral_sub hf_int hs_int]
  have hcs := (integrable_and_cauchy_schwarz (X := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
    (hf_int.sub hs_int).aestronglyMeasurable (by simp) hΔ2_int).2
  simp only [one_pow, one_mul, integral_const, probReal_univ, one_smul, Real.sqrt_one] at hcs
  exact hcs.trans ((Real.sqrt_le_sqrt hΔ2_le).trans_eq (Real.sqrt_div hC₀_pos.le _))

private lemma tendsto_const_div_sqrt_atTop (C : ℝ) :
    Tendsto (fun n₁ : ℕ ↦ C / Real.sqrt (n₁ : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n₁ : ℕ ↦ Real.sqrt (n₁ : ℝ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt)

/-- Wide-limit convergence of the expected linearized test output
$\mathbb{E}[f^{\mathrm{lin}}(x; \overline{\theta}_t)]$ to `gpMean Φ Φ' 𝒳 y t x` as $n_1 \to \infty$
for `0 ≤ t`. -/
theorem tendsto_integral_linearizedNet_gpMean {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n₀)) :
    Tendsto (fun n₁ : ℕ ↦ ∫ θ₀ : ParamSpace n₀ n₁,
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) ∂(gaussianInitMeasure n₀ n₁))
      atTop (𝓝 (gpMean Φ Φ' 𝒳 y t x)) := by
  obtain ⟨C, _, hC⟩ := abs_integral_linearizedNet_sub_gpMean_le hΦ 𝒳 y ht x
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(tendsto_const_div_sqrt_atTop C).eventually (gt_mem_nhds hε),
    eventually_ge_atTop 1] with n₁ hn₁_lt hn₁
  rw [Real.dist_eq]; exact (hC hn₁).trans_lt hn₁_lt

/-- Quantitative $O(1 / \sqrt{n_1})$ convergence of the two-point covariance of the linearized
network outputs at `x` and `x'` to `gpCov Φ Φ' 𝒳 t x x'` for `0 ≤ t`. -/
theorem abs_cov_linearizedNet_sub_gpCov_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) (x x' : EuclideanSpace ℝ (Fin n₀)) :
    let μ_lin (n₁ : ℕ) (u : EuclideanSpace ℝ (Fin n₀)) : ℝ :=
      ∫ θ₀ : ParamSpace n₀ n₁,
        linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) ∂(gaussianInitMeasure n₀ n₁)
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      |(∫ θ₀ : ParamSpace n₀ n₁,
          (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - μ_lin n₁ x) *
            (linearizedNet Φ Φ' x' θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - μ_lin n₁ x')
          ∂(gaussianInitMeasure n₀ n₁)) - gpCov Φ Φ' 𝒳 t x x'| ≤ C / Real.sqrt (n₁ : ℝ) := by
  intro μ_lin
  obtain ⟨C_x, hCx_pos, hCx⟩ := integral_linearizedNet_sub_linSurrogate_sq_le hΦ x 𝒳 y ht
  obtain ⟨C_x', hCx'_pos, hCx'⟩ := integral_linearizedNet_sub_linSurrogate_sq_le hΦ x' 𝒳 y ht
  have hcov_x'x' := gpCov_self_nonneg hΦ 𝒳 t x'
  set M_Y : ℝ := 2 * C_x' + 2 * gpCov Φ Φ' 𝒳 t x' x'
  set C : ℝ := Real.sqrt C_x * Real.sqrt M_Y + Real.sqrt (gpCov Φ Φ' 𝒳 t x x) * Real.sqrt C_x' + 1
  refine ⟨C, by dsimp [C, M_Y]; positivity, fun {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let X : ParamSpace n₀ n₁ → ℝ :=
    fun θ₀ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - μ_lin n₁ x
  let Y : ParamSpace n₀ n₁ → ℝ :=
    fun θ₀ ↦ linearizedNet Φ Φ' x' θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - μ_lin n₁ x'
  let X₀ : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦ linSurrogate Φ Φ' x 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t x
  let Y₀ : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦ linSurrogate Φ Φ' x' 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t x'
  obtain ⟨hΔx2_int, hΔx2_le⟩ := hCx (n₁ := n₁) hn₁
  obtain ⟨hΔx'2_int, hΔx'2_le⟩ := hCx' (n₁ := n₁) hn₁
  obtain ⟨hX₀2_int, hX₀Y₀_cov⟩ := integral_linSurrogate_cov_eq_gpCov hΦ 𝒳 y t x x' hn₁
  obtain ⟨hY₀2_int, hY₀_var⟩ := integral_linSurrogate_cov_eq_gpCov hΦ 𝒳 y t x' x' hn₁
  obtain ⟨_, hX₀_var⟩ := integral_linSurrogate_cov_eq_gpCov hΦ 𝒳 y t x x hn₁
  have hX_int : Integrable X P :=
    (integrable_linearizedNet_linParamFlow hΦ x 𝒳 y ht).sub (integrable_const _)
  have hY_int : Integrable Y P :=
    (integrable_linearizedNet_linParamFlow hΦ x' 𝒳 y ht).sub (integrable_const _)
  have hX₀_int : Integrable X₀ P := (integrable_linSurrogate hΦ x 𝒳 y t).sub (integrable_const _)
  have hY₀_int : Integrable Y₀ P := (integrable_linSurrogate hΦ x' 𝒳 y t).sub (integrable_const _)
  have hcen_sq : ∀ {u : EuclideanSpace ℝ (Fin n₀)} {C_u : ℝ},
      Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
        (linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
          linSurrogate Φ Φ' u 𝒳 y t θ₀) ^ 2) P →
      ∫ θ₀ : ParamSpace n₀ n₁, (linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        linSurrogate Φ Φ' u 𝒳 y t θ₀) ^ 2 ∂P ≤ C_u / (n₁ : ℝ) →
      Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
        ((linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - μ_lin n₁ u) -
          (linSurrogate Φ Φ' u 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t u)) ^ 2) P ∧
      ∫ θ₀ : ParamSpace n₀ n₁, ((linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
          μ_lin n₁ u) - (linSurrogate Φ Φ' u 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t u)) ^ 2 ∂P ≤
        C_u / (n₁ : ℝ) := by
    intro u C_u hu2 hC_le
    let Δu : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦
      linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - linSurrogate Φ Φ' u 𝒳 y t θ₀
    let c : ℝ := μ_lin n₁ u - gpMean Φ Φ' 𝒳 y t u
    have hΔ1 : Integrable Δu P :=
      (integrable_linearizedNet_linParamFlow hΦ u 𝒳 y ht).sub (integrable_linSurrogate hΦ u 𝒳 y t)
    have hc : c = ∫ θ₀, Δu θ₀ ∂P := by
      dsimp only [c, Δu]; rw [← integral_linSurrogate_eq_gpMean (n₁ := n₁) hΦ u 𝒳 y t,
        ← integral_sub (integrable_linearizedNet_linParamFlow hΦ u 𝒳 y ht)
          (integrable_linSurrogate hΦ u 𝒳 y t)]
    have heq : (fun θ₀ ↦ (Δu θ₀ - c) ^ 2) = fun θ₀ ↦ ((linearizedNet Φ Φ' u θ₀
        (linParamFlow Φ Φ' 𝒳 y θ₀ t) - μ_lin n₁ u) -
        (linSurrogate Φ Φ' u 𝒳 y t θ₀ - gpMean Φ Φ' 𝒳 y t u)) ^ 2 := by ext θ₀; dsimp [Δu, c]; ring
    have hexp : (fun θ₀ ↦ (Δu θ₀ - c) ^ 2) = fun θ₀ ↦ (Δu θ₀ ^ 2 - 2 * c * Δu θ₀) + c ^ 2 := by
      ext θ₀; ring
    have h12 : Integrable (fun θ₀ ↦ Δu θ₀ ^ 2 - 2 * c * Δu θ₀) P := hu2.sub (hΔ1.const_mul (2 * c))
    refine ⟨heq ▸ hexp ▸ h12.add (integrable_const (c ^ 2)), le_trans ?_ hC_le⟩
    rw [← heq, hexp, integral_add h12 (integrable_const _), integral_sub hu2 (hΔ1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← hc]; nlinarith [sq_nonneg c]
  obtain ⟨hXX₀2_int, hXX₀2_le⟩ := hcen_sq hΔx2_int hΔx2_le
  obtain ⟨hYY₀2_int, hYY₀2_le⟩ := hcen_sq hΔx'2_int hΔx'2_le
  have hsq_sum : ∀ {A B : ParamSpace n₀ n₁ → ℝ}, AEStronglyMeasurable A P →
      Integrable (fun θ₀ ↦ (A θ₀ - B θ₀) ^ 2) P → Integrable (fun θ₀ ↦ B θ₀ ^ 2) P →
      Integrable (fun θ₀ ↦ A θ₀ ^ 2) P := by
    intro A B hA hAB hB2
    refine (Integrable.add (f := fun θ₀ ↦ 2 * (A θ₀ - B θ₀) ^ 2) (g := fun θ₀ ↦ 2 * B θ₀ ^ 2)
      (hAB.const_mul 2) (hB2.const_mul 2)).mono' (hA.pow 2) (.of_forall fun θ₀ ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ((A θ₀ - B θ₀) - B θ₀)]
  have hY2_int := hsq_sum hY_int.aestronglyMeasurable hYY₀2_int hY₀2_int
  have hX2_int := hsq_sum hX_int.aestronglyMeasurable hXX₀2_int hX₀2_int
  have hY2_le : ∫ θ₀, Y θ₀ ^ 2 ∂P ≤ M_Y := by
    have hY2_dom : Integrable (fun θ₀ ↦ 2 * (Y θ₀ - Y₀ θ₀) ^ 2 + 2 * Y₀ θ₀ ^ 2) P :=
      Integrable.add (f := fun θ₀ ↦ 2 * (Y θ₀ - Y₀ θ₀) ^ 2) (g := fun θ₀ ↦ 2 * Y₀ θ₀ ^ 2)
        (hYY₀2_int.const_mul 2) (hY₀2_int.const_mul 2)
    have h1 := integral_mono hY2_int hY2_dom
      fun θ₀ ↦ by nlinarith [sq_nonneg ((Y θ₀ - Y₀ θ₀) - Y₀ θ₀)]
    rw [integral_add (f := fun θ₀ ↦ 2 * (Y θ₀ - Y₀ θ₀) ^ 2) (g := fun θ₀ ↦ 2 * Y₀ θ₀ ^ 2)
      (hYY₀2_int.const_mul 2) (hY₀2_int.const_mul 2), integral_const_mul, integral_const_mul] at h1
    have hY₀_sq : ∫ θ₀, Y₀ θ₀ ^ 2 ∂P = gpCov Φ Φ' 𝒳 t x' x' := by simpa only [sq] using hY₀_var
    have hYY₀_bound : ∫ θ₀, (Y θ₀ - Y₀ θ₀) ^ 2 ∂P ≤ C_x' := hYY₀2_le.trans
      ((div_le_div_of_nonneg_left hCx'_pos.le zero_lt_one (by exact_mod_cast hn₁)).trans_eq
        (div_one _))
    dsimp [M_Y]; linarith
  obtain ⟨hXY_int, _⟩ := integrable_and_cauchy_schwarz hX_int.aestronglyMeasurable
    hY_int.aestronglyMeasurable hX2_int hY2_int
  obtain ⟨hX₀Y₀_int, _⟩ := integrable_and_cauchy_schwarz hX₀_int.aestronglyMeasurable
    hY₀_int.aestronglyMeasurable hX₀2_int hY₀2_int
  obtain ⟨hterm1_int, hterm1_cs⟩ := integrable_and_cauchy_schwarz
    (hX_int.sub hX₀_int).aestronglyMeasurable hY_int.aestronglyMeasurable hXX₀2_int hY2_int
  obtain ⟨hterm2_int, hterm2_cs⟩ := integrable_and_cauchy_schwarz
    hX₀_int.aestronglyMeasurable (hY_int.sub hY₀_int).aestronglyMeasurable hX₀2_int hYY₀2_int
  rw [← hX₀Y₀_cov, ← integral_sub hXY_int hX₀Y₀_int, show (fun θ₀ ↦ X θ₀ * Y θ₀ - X₀ θ₀ * Y₀ θ₀) =
      fun θ₀ ↦ (X θ₀ - X₀ θ₀) * Y θ₀ + X₀ θ₀ * (Y θ₀ - Y₀ θ₀) by ext θ₀; ring,
    integral_add (f := fun θ₀ ↦ (X θ₀ - X₀ θ₀) * Y θ₀)
      (g := fun θ₀ ↦ X₀ θ₀ * (Y θ₀ - Y₀ θ₀)) hterm1_int hterm2_int]
  have hb1 : |∫ θ₀, (X θ₀ - X₀ θ₀) * Y θ₀ ∂P| ≤
      (Real.sqrt C_x * Real.sqrt M_Y) / Real.sqrt (n₁ : ℝ) :=
    (hterm1_cs.trans (mul_le_mul ((Real.sqrt_le_sqrt hXX₀2_le).trans_eq
        (Real.sqrt_div hCx_pos.le _)) (Real.sqrt_le_sqrt hY2_le) (Real.sqrt_nonneg _)
      (by positivity))).trans_eq (div_mul_eq_mul_div _ _ _)
  have hb2 : |∫ θ₀, X₀ θ₀ * (Y θ₀ - Y₀ θ₀) ∂P| ≤
      (Real.sqrt (gpCov Φ Φ' 𝒳 t x x) * Real.sqrt C_x') / Real.sqrt (n₁ : ℝ) := by
    rw [show ∫ θ₀, X₀ θ₀ ^ 2 ∂P = gpCov Φ Φ' 𝒳 t x x by simpa only [sq] using hX₀_var] at hterm2_cs
    exact (hterm2_cs.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hYY₀2_le).trans_eq
      (Real.sqrt_div hCx'_pos.le _)) (Real.sqrt_nonneg _))).trans_eq (mul_div_assoc _ _ _).symm
  exact ((abs_add_le _ _).trans (add_le_add hb1 hb2)).trans
    ((by dsimp [C]; ring_nf; exact le_rfl : _ ≤ (C - 1) / Real.sqrt (n₁ : ℝ)).trans
      (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))

/-- Wide-limit convergence of the two-point covariance of `linearizedNet` at `x` and `x'` to
`gpCov Φ Φ' 𝒳 t x x'` as $n_1 \to \infty$ for `0 ≤ t`. -/
theorem tendsto_cov_linearizedNet_gpCov {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) (x x' : EuclideanSpace ℝ (Fin n₀)) :
    let μ_lin (n₁ : ℕ) (u : EuclideanSpace ℝ (Fin n₀)) : ℝ := ∫ θ₀ : ParamSpace n₀ n₁,
      linearizedNet Φ Φ' u θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) ∂(gaussianInitMeasure n₀ n₁)
    Tendsto (fun n₁ : ℕ ↦ ∫ θ₀ : ParamSpace n₀ n₁,
      (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - μ_lin n₁ x) *
        (linearizedNet Φ Φ' x' θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - μ_lin n₁ x')
      ∂(gaussianInitMeasure n₀ n₁)) atTop (𝓝 (gpCov Φ Φ' 𝒳 t x x')) := by
  intro μ_lin; obtain ⟨C, _, hC⟩ := abs_cov_linearizedNet_sub_gpCov_le hΦ 𝒳 y ht x x'
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(tendsto_const_div_sqrt_atTop C).eventually (gt_mem_nhds hε),
    eventually_ge_atTop 1] with n₁ hn₁_lt hn₁
  rw [Real.dist_eq]; exact (hC hn₁).trans_lt hn₁_lt

end WideLimitMoments

/-! ### 3. Output Tensor-Square Wasserstein Bound -/

section OutputTensorSq
variable {n₀ n : ℕ}

/-- Tensor-square post-composition $\varphi(u)^{\otimes 2} \in \mathbb{R}^{n \times n}$ embedded in
`EuclideanSpace ℝ (Fin n × Fin n)` with coordinates `(i, j) ↦ φ(u_i) * φ(u_j)`. -/
noncomputable def outputTensorSq (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun ij ↦ φ (u.ofLp ij.1) * φ (u.ofLp ij.2)

theorem outputTensorSq_def (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    outputTensorSq φ u = WithLp.toLp 2 fun ij ↦ φ (u.ofLp ij.1) * φ (u.ofLp ij.2) := by rfl

@[simp] theorem outputTensorSq_ofLp_apply (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (ij : Fin n × Fin n) :
    (outputTensorSq φ u).ofLp ij = φ (u.ofLp ij.1) * φ (u.ofLp ij.2) := by rfl

/-- Continuity of `outputTensorSq φ` when `φ` is continuous. -/
@[fun_prop] theorem continuous_outputTensorSq {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (outputTensorSq φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin n)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ij ↦
    (hφ.comp (PiLp.continuous_apply 2 _ ij.1)).mul (hφ.comp (PiLp.continuous_apply 2 _ ij.2))

/-- Measurability of `outputTensorSq φ` when `φ` is measurable. -/
@[fun_prop] theorem measurable_outputTensorSq {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (outputTensorSq φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin n)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp <| measurable_pi_iff.mpr fun ij ↦
    (hφ.comp (PiLp.continuous_apply 2 _ ij.1).measurable).mul
      (hφ.comp (PiLp.continuous_apply 2 _ ij.2).measurable)

private lemma norm_outputTensorSq_sub_le {φ : ℝ → ℝ} (hφ : ∃ K : ℝ≥0, LipschitzWith K φ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖outputTensorSq φ u - outputTensorSq φ v‖ ≤
      (funcLipConst φ + |φ 0|) ^ 2 * (2 * Real.sqrt (n : ℝ) + ‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hlip_nn : 0 ≤ funcLipConst φ := by
    rcases hφ with ⟨K, hK⟩; rw [funcLipConst_def]
    exact le_csInf ⟨(K : ℝ), K.coe_nonneg, K, rfl, hK⟩ fun _ hL ↦ hL.1
  have habs_lip : ∀ z₁ z₂ : ℝ, |φ z₁ - φ z₂| ≤ funcLipConst φ * |z₁ - z₂| := fun z₁ z₂ ↦ by
    by_cases hz : z₁ = z₂
    · subst hz; simp
    · have hpos : 0 < |z₁ - z₂| := abs_sub_pos.mpr hz; rcases hφ with ⟨K₀, hK₀⟩
      rw [← div_le_iff₀ hpos, funcLipConst_def]
      refine le_csInf ⟨(K₀ : ℝ), K₀.coe_nonneg, K₀, rfl, hK₀⟩ fun L ⟨_, K, hKL, hK⟩ ↦ ?_
      subst hKL; rw [div_le_iff₀ hpos]; simpa only [Real.dist_eq] using hK.dist_le_mul z₁ z₂
  set S : ℝ := funcLipConst φ + |φ 0|; have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  let φVec : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2 fun i ↦ φ (w.ofLp i)
  have hφVec_sub : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin n),
      ‖φVec w₁ - φVec w₂‖ ≤ funcLipConst φ * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hlip_nn (norm_nonneg _)) ?_
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; dsimp [φVec]
    rw [← sq_abs (φ (w₁.ofLp i) - φ (w₂.ofLp i)), ← sq_abs (w₁.ofLp i - w₂.ofLp i), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs_lip _ _) 2
  have hφVec_zero : ‖φVec 0‖ = Real.sqrt (n : ℝ) * |φ 0| := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs]
    simp [φVec]
  have hφVec_norm : ∀ w : EuclideanSpace ℝ (Fin n),
      ‖φVec w‖ ≤ S * (Real.sqrt (n : ℝ) + ‖w‖) := fun w ↦ by
    have htri := norm_le_norm_sub_add (φVec w) (φVec 0)
    have hd0 : ‖φVec w - φVec 0‖ ≤ funcLipConst φ * ‖w‖ := by simpa using hφVec_sub w 0
    rw [hφVec_zero] at htri
    dsimp [S]; nlinarith [Real.sqrt_nonneg (n : ℝ), norm_nonneg w, abs_nonneg (φ 0), hlip_nn]
  let tPair : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n × Fin n) := fun a b ↦ WithLp.toLp 2 fun ij ↦ a.ofLp ij.1 * b.ofLp ij.2
  have htPair_norm : ∀ a b : EuclideanSpace ℝ (Fin n), ‖tPair a b‖ = ‖a‖ * ‖b‖ := fun a b ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [tPair]; ring
  rw [show outputTensorSq φ u - outputTensorSq φ v =
      tPair (φVec u - φVec v) (φVec u) + tPair (φVec v) (φVec u - φVec v) by
    ext ij; simp [outputTensorSq, tPair, φVec]; ring]
  have h1 : ‖tPair (φVec u - φVec v) (φVec u) + tPair (φVec v) (φVec u - φVec v)‖ ≤
      (‖φVec u‖ + ‖φVec v‖) * ‖φVec u - φVec v‖ := by
    refine (norm_add_le _ _).trans ?_; rw [htPair_norm, htPair_norm]; ring_nf; exact le_rfl
  have hS_lip : funcLipConst φ ≤ S := by dsimp [S]; linarith [abs_nonneg (φ 0)]
  exact h1.trans ((mul_le_mul (by linarith [hφVec_norm u, hφVec_norm v] :
      ‖φVec u‖ + ‖φVec v‖ ≤ S * (2 * Real.sqrt (n : ℝ) + ‖u‖ + ‖v‖))
    ((hφVec_sub u v).trans (mul_le_mul_of_nonneg_right hS_lip (norm_nonneg _)))
    (norm_nonneg _) (mul_nonneg hS_nn (by positivity))).trans_eq (by ring))

private lemma holderTriple_two_mul_nat {p : ℕ} (hp : 1 ≤ p) :
    ENNReal.HolderTriple (ENNReal.ofReal ((2 * p : ℕ) : ℝ))
      (ENNReal.ofReal ((2 * p : ℕ) : ℝ)) (ENNReal.ofReal (p : ℝ)) := by
  let p_nn : ℝ≥0 := p; let q_nn : ℝ≥0 := 2 * p
  rw [show ENNReal.ofReal (p : ℝ) = (p_nn : ℝ≥0∞) by simp [p_nn],
    show ENNReal.ofReal ((2 * p : ℕ) : ℝ) = (q_nn : ℝ≥0∞) by simp [q_nn],
    ENNReal.holderTriple_coe_iff (Nat.cast_ne_zero.mpr (by omega)), ← NNReal.holderTriple_coe_iff]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  exact ⟨by dsimp [p_nn, q_nn]; push_cast; field_simp [hp_pos.ne']; ring,
    by dsimp [q_nn]; positivity, by dsimp [q_nn]; positivity⟩

/-- Quantitative $p$-Wasserstein normal approximation for the tensor-square post-composition
`outputTensorSq φ` of the initial shallow network output vector: for any Lipschitz activation `Φ`,
dataset `𝒳`, and `1 ≤ p`, there exists `c > 0` independent of `φ` and `n₁` such that for every
Lipschitz `φ : ℝ → ℝ` and every `1 ≤ n₁`, the $p$-Wasserstein distance between the pushforwards of
the initial network law and the NNGP Gaussian law along `outputTensorSq φ` is at most
`c * (funcLipConst φ + |φ 0|) ^ 2 / √n₁`. -/
theorem trevisan_output_tensorSq_wasserstein_bound {Φ : ℝ → ℝ}
    (hΦ : ∃ K₀ : ℝ≥0, LipschitzWith K₀ Φ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ c > 0, ∀ {φ : ℝ → ℝ}, (∃ K : ℝ≥0, LipschitzWith K φ) → ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      TauCeti.wassersteinEDist (ENNReal.ofReal (p : ℝ))
        (((gaussianInitMeasure n₀ n₁).map (shallowNetVec Φ 𝒳)).map (outputTensorSq φ))
        ((multivariateGaussian 0 (nngpKernelMatrix Φ 𝒳)).map (outputTensorSq φ)) ≤
        ENNReal.ofReal (c * (funcLipConst φ + |φ 0|) ^ 2 / Real.sqrt (n₁ : ℝ)) := by
  rcases hΦ with ⟨K₀, hK₀⟩; let E := EuclideanSpace ℝ (Fin n)
  let p_enn := ENNReal.ofReal (p : ℝ); let q_enn := ENNReal.ofReal ((2 * p : ℕ) : ℝ)
  have hq_ge_one : 1 ≤ q_enn := by rw [ENNReal.one_le_ofReal]; exact_mod_cast (by omega : 1 ≤ 2 * p)
  have hq_ne_zero : q_enn ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact_mod_cast (by omega : 0 < 2 * p)
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := trevisan_init_wasserstein_bound ⟨K₀, hK₀⟩ 𝒳 (p := 2 * p) (by omega)
  let ν : Measure E := multivariateGaussian 0 (nngpKernelMatrix Φ 𝒳)
  have hed0_meas : Measurable (fun y : E ↦ edist y 0) :=
    measurable_edist.comp (measurable_id.prodMk measurable_const)
  have hν_dirac_eq : TauCeti.wassersteinEDist q_enn ν (Measure.dirac 0) = eLpNorm id q_enn ν := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist q_enn ν 0]
    exact eLpNorm_congr_eNorm_ae hed0_meas.aestronglyMeasurable measurable_id.aestronglyMeasurable
      (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])
  have hν_lt_top : TauCeti.wassersteinEDist q_enn ν (Measure.dirac 0) < ∞ :=
    hν_dirac_eq ▸ (IsGaussian.memLp_id ν q_enn ENNReal.ofReal_ne_top).eLpNorm_lt_top
  set M_ν : ℝ := (TauCeti.wassersteinEDist q_enn ν (Measure.dirac 0)).toReal
  have hMν_nn : 0 ≤ M_ν := ENNReal.toReal_nonneg
  set M_tot : ℝ := 2 * Real.sqrt (n : ℝ) + (c₀ + M_ν) + M_ν + 1; set c : ℝ := M_tot * c₀
  refine ⟨c, by dsimp [c, M_tot]; positivity, fun {φ} hφ {n₁} hn₁ ↦ ?_⟩
  rcases hφ with ⟨Kφ, hKφ⟩; let μ : Measure E := (gaussianInitMeasure n₀ n₁).map (shallowNetVec Φ 𝒳)
  have : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply (measurable_shallowNetVec hK₀.continuous.measurable 𝒳) .univ,
      Set.preimage_univ, measure_univ]⟩
  obtain ⟨π, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    hq_ne_zero ENNReal.ofReal_ne_top μ ν ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
  have : IsProbabilityMeasure π := ⟨by
    have h := congrArg (fun m : Measure E ↦ m Set.univ) hπ.fst_eq
    rwa [Measure.fst, Measure.map_apply measurable_fst .univ, Set.preimage_univ,
      @measure_univ _ _ μ] at h⟩
  let T := outputTensorSq (n := n) φ
  have hT_meas : Measurable T := measurable_outputTensorSq hKφ.continuous.measurable
  have hTdiff_meas : Measurable (fun z : E × E ↦ T z.1 - T z.2) :=
    (hT_meas.comp measurable_fst).sub (hT_meas.comp measurable_snd)
  have hπT : TauCeti.IsCoupling (π.map (Prod.map T T)) (μ.map T) (ν.map T) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hT_meas.prodMap hT_meas),
        show Prod.fst ∘ Prod.map T T = T ∘ Prod.fst from rfl,
        ← Measure.map_map hT_meas measurable_fst, ← Measure.fst, hπ.fst_eq],
     by rw [Measure.snd, Measure.map_map measurable_snd (hT_meas.prodMap hT_meas),
        show Prod.snd ∘ Prod.map T T = T ∘ Prod.snd from rfl,
        ← Measure.map_map hT_meas measurable_snd, ← Measure.snd, hπ.snd_eq]⟩
  have hw_le := TauCeti.wassersteinEDist_le hπT p_enn
  rw [show eLpNorm (fun w : EuclideanSpace ℝ (Fin n × Fin n) × EuclideanSpace ℝ (Fin n × Fin n) ↦
      edist w.1 w.2) p_enn (π.map (Prod.map T T)) =
      eLpNorm (fun z : E × E ↦ T z.1 - T z.2) p_enn π by
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      (hT_meas.prodMap hT_meas).aemeasurable]
    exact eLpNorm_congr_eNorm_ae (measurable_edist.comp
      (hT_meas.prodMap hT_meas)).aestronglyMeasurable hTdiff_meas.aestronglyMeasurable
      (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])] at hw_le
  set S : ℝ := funcLipConst φ + |φ 0|
  let f : E × E → ℝ := fun z ↦ 2 * Real.sqrt (n : ℝ) + ‖z.1‖ + ‖z.2‖
  let g : E × E → ℝ := fun z ↦ ‖z.1 - z.2‖
  have hf_ae : AEStronglyMeasurable f π :=
    ((continuous_const.add continuous_fst.norm).add continuous_snd.norm).aestronglyMeasurable
  have hg_ae : AEStronglyMeasurable g π :=
    (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
  have hmono : eLpNorm (fun z : E × E ↦ T z.1 - T z.2) p_enn π ≤
      eLpNorm (fun z : E × E ↦ (S ^ 2 * f z) * g z) p_enn π :=
    eLpNorm_mono_ae hTdiff_meas.aestronglyMeasurable (.of_forall fun z ↦ by
      have hfg_nn : 0 ≤ (S ^ 2 * f z) * g z := by dsimp [f, g]; positivity
      rw [Real.norm_of_nonneg hfg_nn]; exact norm_outputTensorSq_sub_le ⟨Kφ, hKφ⟩ z.1 z.2)
  have : ENNReal.HolderTriple q_enn q_enn p_enn := holderTriple_two_mul_nat hp
  have hholder := MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := π) (p := q_enn)
    (q := q_enn) (r := p_enn) (fun a b : ℝ ↦ a * b) 1 continuous_mul (hf_ae.const_mul (S ^ 2))
    hg_ae (.of_forall fun _ ↦ by simp)
  rw [ENNReal.coe_one, one_mul] at hholder
  have hf_smul : eLpNorm (fun z : E × E ↦ S ^ 2 * f z) q_enn π =
      ENNReal.ofReal (S ^ 2) * eLpNorm f q_enn π :=
    (eLpNorm_const_smul (S ^ 2) f q_enn π).trans (by rw [Real.eNorm_eq_ofReal (sq_nonneg S)])
  have hf_mink : eLpNorm f q_enn π ≤ ENNReal.ofReal M_tot := by
    have hc_norm : eLpNorm (fun _ : E × E ↦ 2 * Real.sqrt (n : ℝ)) q_enn π =
        ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) := by
      rw [eLpNorm_const _ hq_ne_zero (IsProbabilityMeasure.ne_zero π), measure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal (by positivity)]
    have hproj_ed : ∀ {m : Measure E} {proj : E × E → E}, [IsProbabilityMeasure m] →
        Continuous proj → π.map proj = m → eLpNorm (fun z : E × E ↦ ‖proj z‖) q_enn π =
          TauCeti.wassersteinEDist q_enn m (Measure.dirac 0) := by
      intro m proj _ hc hpm
      rw [TauCeti.wassersteinEDist_dirac_right measurable_edist q_enn m 0, ← hpm,
        eLpNorm_map_measure hed0_meas.aestronglyMeasurable hc.measurable.aemeasurable]
      exact eLpNorm_congr_eNorm_ae hc.norm.aestronglyMeasurable
        (hed0_meas.comp hc.measurable).aestronglyMeasurable
        (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])
    have hfst_norm : eLpNorm (fun z : E × E ↦ ‖z.1‖) q_enn π ≤ ENNReal.ofReal (c₀ + M_ν) := by
      have heq1 := hproj_ed continuous_fst hπ.fst_eq; rw [heq1]
      have hc₀_le : TauCeti.wassersteinEDist q_enn μ ν ≤ ENNReal.ofReal c₀ :=
        (hc₀ hn₁).trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_left hc₀_pos.le
          zero_lt_one (Real.one_le_sqrt.mpr (by exact_mod_cast hn₁))).trans_eq (div_one _)))
      exact ((TauCeti.wassersteinEDist_triangle_dirac measurable_edist hq_ge_one μ ν 0).trans
        (add_le_add hc₀_le ((ENNReal.ofReal_toReal hν_lt_top.ne).symm).le)).trans_eq
        (ENNReal.ofReal_add hc₀_pos.le hMν_nn).symm
    have hsnd_norm : eLpNorm (fun z : E × E ↦ ‖z.2‖) q_enn π = ENNReal.ofReal M_ν := by
      rw [hproj_ed continuous_snd hπ.snd_eq, ENNReal.ofReal_toReal hν_lt_top.ne]
    refine ((eLpNorm_add_le (f := fun z : E × E ↦ 2 * Real.sqrt (n : ℝ) + ‖z.1‖)
      (g := fun z : E × E ↦ ‖z.2‖) hq_ge_one).trans (add_le_add (eLpNorm_add_le
      (f := fun _ : E × E ↦ 2 * Real.sqrt (n : ℝ)) (g := fun z : E × E ↦ ‖z.1‖) hq_ge_one)
      le_rfl)).trans ?_
    rw [hc_norm, hsnd_norm]; refine (add_le_add (add_le_add le_rfl hfst_norm) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hMν_nn]
    exact ENNReal.ofReal_le_ofReal (by dsimp [M_tot]; linarith)
  have hg_norm : eLpNorm g q_enn π ≤ ENNReal.ofReal (c₀ / Real.sqrt (n₁ : ℝ)) := by
    rw [eLpNorm_congr_eNorm_ae hg_ae measurable_edist.aestronglyMeasurable
      (.of_forall fun z ↦ by simp [g, eDist_eq_eNorm_sub]), hπ_eq]; exact hc₀ hn₁
  refine (hw_le.trans (hmono.trans hholder)).trans ?_; rw [hf_smul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hf_mink (by positivity)) hg_norm
    (by positivity) (by positivity)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg S), ← ENNReal.ofReal_mul (by dsimp [M_tot]; positivity)]
  congr 1; dsimp [c, S]; ring

end OutputTensorSq

end Papers.arxiv_2509_24544
