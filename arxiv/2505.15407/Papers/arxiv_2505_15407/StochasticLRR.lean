module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naiqi Li, Yuqiu Xie, Peiyuan Liu, Tao Dai,
   Yong Jiang, Shu-Tao Xia, "Efficient Differentiable Approximation of Generalized Low-rank
   Regularization", arXiv:2505.15407 (v1), https://arxiv.org/abs/2505.15407. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15407.DeterministicApprox
public import Papers.arxiv_2505_15407.Estimators
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
import TauCeti.Probability.Moments.Pi

/-!
# Stochastic Representations of Rank, Schatten Norms, and Generalized LRR

Formalizes the Gaussian quadratic-form expectations and variances of
Li, Xie, Liu, Dai, Jiang, and Xia (*Efficient Differentiable Approximation of Generalized
Low-rank Regularization*, `arXiv:2505.15407v1`):

1. **Gaussian quadratic-form moments and variances**:
   `memLp_two_inner_toEuclideanLin_stdGaussian`,
   `integral_inner_toEuclideanLin_stdGaussian`,
   `variance_inner_toEuclideanLin_hermitian_stdGaussian`, and
   `variance_inner_toEuclideanLin_stdGaussian_le`, together with
   `lemma_evar`.
2. **Stochastic trace identities for rank and Schatten-`p` norms**:
   - `prop_drank`: `E[‖rangeProj S g‖^2] = S.rank`
   - `prop_dnuclear`: `E[⟨rangeProj S g, (S Sᵀ)^{1/2} g⟩] = ‖S‖_1`
   - `the_pnorm` & `the_pnorm_powSum`:
     `E[⟨rangeProj S g, (S Sᵀ)^{p/2} g⟩] = ∑_{i=1}^r σ_i(S)^p = ‖S‖_p^p`
3. **Stochastic series expansions for generalized LRR**:
   - `thm_taylor` & `thm_taylor_tsum`
   - `thm_laguerre` & `thm_laguerre_tsum`
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2505_15407

/-! ### 1. Gaussian Quadratic-Form Expectations and Variances -/

section QuadraticFormGaussian

private lemma memLp_sq_gaussianReal :
    MemLp (fun u : ℝ ↦ u ^ 2) 2 (gaussianReal (0 : ℝ) 1) := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  have h4 : Integrable (fun u : ℝ ↦ ‖u‖ ^ 4) (gaussianReal (0 : ℝ) 1) :=
    (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 4 (by simp)).integrable_norm_pow
      (by norm_num)
  refine h4.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_pow]
  ring

private lemma integral_sq_gaussianReal_std :
    ∫ u : ℝ, u ^ 2 ∂gaussianReal (0 : ℝ) 1 = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

private lemma variance_sq_gaussianReal :
    Var[fun u : ℝ ↦ u ^ 2; gaussianReal (0 : ℝ) 1] = 2 := by
  have h4 : (∫ u : ℝ, u ^ 4 ∂gaussianReal (0 : ℝ) 1) = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [variance_eq_sub memLp_sq_gaussianReal]
  have hsq : (∫ x : ℝ, ((fun u : ℝ ↦ u ^ 2) ^ 2) x ∂gaussianReal (0 : ℝ) 1) = 3 := by
    have hfun : ((fun u : ℝ ↦ u ^ 2) ^ 2 : ℝ → ℝ) = fun u : ℝ ↦ u ^ 4 := by
      ext u
      simp only [Pi.pow_apply]
      ring
    rw [hfun, h4]
  rw [hsq, integral_sq_gaussianReal_std]
  norm_num

private lemma memLp_sum_weights_pi_gaussianReal {m : ℕ} (w : Fin m → ℝ) :
    MemLp (fun c : Fin m → ℝ ↦ ∑ j : Fin m, w j * c j ^ 2) 2
      (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1) := by
  have hsum : (fun c : Fin m → ℝ ↦ ∑ j : Fin m, w j * c j ^ 2) =
      ∑ j : Fin m, fun c : Fin m → ℝ ↦ w j * c j ^ 2 := by
    ext c; simp
  rw [hsum]
  exact memLp_finsetSum' Finset.univ fun j _ ↦
    (memLp_sq_gaussianReal.const_mul (w j)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1) j)

private lemma integral_sum_weights_pi_gaussianReal {m : ℕ} (w : Fin m → ℝ) :
    (∫ c : Fin m → ℝ, ∑ j : Fin m, w j * c j ^ 2
      ∂Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1) = ∑ j : Fin m, w j := by
  have hterm (j : Fin m) :
      Integrable (fun u : ℝ ↦ w j * u ^ 2) (gaussianReal (0 : ℝ) 1) :=
    (memLp_sq_gaussianReal.const_mul (w j)).integrable one_le_two
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun c : Fin m → ℝ ↦ w j * c j ^ 2)
        (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1) :=
    fun j _ ↦ integrable_comp_eval (μ := fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1)
      (f := fun u : ℝ ↦ w j * u ^ 2) (i := j) (hterm j)
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_comp_eval (μ := fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1)
    (f := fun u : ℝ ↦ w j * u ^ 2) (i := j) (hterm j).aestronglyMeasurable,
    integral_const_mul, integral_sq_gaussianReal_std, mul_one]

private lemma variance_sum_weights_pi_gaussianReal {m : ℕ} (w : Fin m → ℝ) :
    Var[fun c : Fin m → ℝ ↦ ∑ j : Fin m, w j * c j ^ 2;
      Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1] = 2 * ∑ j : Fin m, w j ^ 2 := by
  let X : Fin m → ℝ → ℝ := fun j u ↦ w j * u ^ 2
  have hX : ∀ j : Fin m, MemLp (X j) 2 (gaussianReal (0 : ℝ) 1) :=
    fun j ↦ memLp_sq_gaussianReal.const_mul (w j)
  have hsum : (fun c : Fin m → ℝ ↦ ∑ j : Fin m, w j * c j ^ 2) =
      ∑ j : Fin m, fun c : Fin m → ℝ ↦ X j (c j) := by
    ext c; simp [X]
  rw [hsum, variance_sum_pi hX, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [X]
  rw [variance_const_mul, variance_sq_gaussianReal]
  ring

private noncomputable def eigBasisMap {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m) :=
  fun c ↦ ∑ j : Fin m, c j • hB.eigenvectorBasis j

private lemma measurable_eigBasisMap {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) : Measurable (eigBasisMap hB) := by
  unfold eigBasisMap
  fun_prop

private lemma aesm_inner_toEuclideanLin {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) :
    AEStronglyMeasurable (fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, B.toEuclideanLin g⟫_ℝ) μ :=
  (continuous_id.inner B.toEuclideanLin.toContinuousLinearMap.continuous).aestronglyMeasurable

private lemma inner_eigBasisMap_comp {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) :
    (fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, B.toEuclideanLin g⟫_ℝ) ∘ eigBasisMap hB =
      fun c : Fin m → ℝ ↦ ∑ j : Fin m, hB.eigenvalues j * c j ^ 2 := by
  ext c
  simp only [Function.comp_apply, eigBasisMap]
  rw [hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis c]
  simp [Real.norm_eq_abs, sq_abs]

private lemma memLp_two_inner_toEuclideanLin_hermitian_stdGaussian {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsHermitian) :
    MemLp (fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, B.toEuclideanLin g⟫_ℝ) 2
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis]
  change MemLp (fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, B.toEuclideanLin g⟫_ℝ) 2
    ((Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1).map (eigBasisMap hB))
  rw [memLp_map_measure_iff (aesm_inner_toEuclideanLin B _)
    (measurable_eigBasisMap hB).aemeasurable, inner_eigBasisMap_comp hB]
  exact memLp_sum_weights_pi_gaussianReal hB.eigenvalues

private lemma integral_inner_toEuclideanLin_hermitian_stdGaussian {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsHermitian) :
    (∫ g : EuclideanSpace ℝ (Fin m),
      ⟪g, B.toEuclideanLin g⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = B.trace := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis]
  change (∫ g : EuclideanSpace ℝ (Fin m), ⟪g, B.toEuclideanLin g⟫_ℝ
    ∂(Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1).map (eigBasisMap hB)) = B.trace
  rw [integral_map (measurable_eigBasisMap hB).aemeasurable (aesm_inner_toEuclideanLin B _)]
  have hcomp : ∀ c : Fin m → ℝ,
      ⟪eigBasisMap hB c, B.toEuclideanLin (eigBasisMap hB c)⟫_ℝ =
        ∑ j : Fin m, hB.eigenvalues j * c j ^ 2 :=
    fun c ↦ congrFun (inner_eigBasisMap_comp hB) c
  simp_rw [hcomp]
  rw [integral_sum_weights_pi_gaussianReal hB.eigenvalues, hB.trace_eq_sum_eigenvalues]
  simp

/-- Exact variance of a symmetric quadratic form under the standard Gaussian vector:
`Var[⟪g, B g⟫] = 2 * ‖B‖_2 ^ 2` for symmetric `B`. -/
theorem variance_inner_toEuclideanLin_hermitian_stdGaussian {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsHermitian) :
    Var[fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, B.toEuclideanLin g⟫_ℝ;
      stdGaussian (EuclideanSpace ℝ (Fin m))] = 2 * Matrix.schattenNorm 2 B ^ 2 := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis]
  change Var[fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, B.toEuclideanLin g⟫_ℝ;
    (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1).map (eigBasisMap hB)] =
    2 * Matrix.schattenNorm 2 B ^ 2
  rw [variance_map (aesm_inner_toEuclideanLin B _).aemeasurable
    (measurable_eigBasisMap hB).aemeasurable, inner_eigBasisMap_comp hB,
    variance_sum_weights_pi_gaussianReal hB.eigenvalues]
  have hschatten : Matrix.schattenNorm 2 B ^ 2 = ∑ j : Fin m, hB.eigenvalues j ^ 2 := by
    rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul B, hB.eq, ← sq,
      hB.trace_pow_eq_sum_eigenvalues_pow 2]
    rfl
  rw [hschatten]

private noncomputable def symPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

private lemma isHermitian_symPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (symPart M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symPart, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private lemma inner_toEuclideanLin_symPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) :
    ⟪g, (symPart M).toEuclideanLin g⟫_ℝ = ⟪g, M.toEuclideanLin g⟫_ℝ := by
  have hT : ⟪g, Mᵀ.toEuclideanLin g⟫_ℝ = ⟪g, M.toEuclideanLin g⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  rw [symPart, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    inner_smul_right, inner_add_right, hT]
  ring

/-- Any matrix quadratic form `g ↦ ⟪g, M g⟫` belongs to `L²` under `stdGaussian`. -/
theorem memLp_two_inner_toEuclideanLin_stdGaussian {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    MemLp (fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, M.toEuclideanLin g⟫_ℝ) 2
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have hfun : (fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, M.toEuclideanLin g⟫_ℝ) =
      fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, (symPart M).toEuclideanLin g⟫_ℝ := by
    ext g; exact (inner_toEuclideanLin_symPart M g).symm
  rw [hfun]
  exact memLp_two_inner_toEuclideanLin_hermitian_stdGaussian (isHermitian_symPart M)

/-- Expectation of any matrix quadratic form under `stdGaussian`:
`E[⟪g, M g⟫] = M.trace`. -/
theorem integral_inner_toEuclideanLin_stdGaussian {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (∫ g : EuclideanSpace ℝ (Fin m),
      ⟪g, M.toEuclideanLin g⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = M.trace := by
  have hfun : (fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, M.toEuclideanLin g⟫_ℝ) =
      fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, (symPart M).toEuclideanLin g⟫_ℝ := by
    ext g; exact (inner_toEuclideanLin_symPart M g).symm
  rw [hfun, integral_inner_toEuclideanLin_hermitian_stdGaussian (isHermitian_symPart M)]
  rw [symPart, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]
  ring

/-- Variance bound for any matrix quadratic form under `stdGaussian`:
`Var[⟪g, M g⟫] ≤ 2 * ‖M‖_2 ^ 2`. -/
theorem variance_inner_toEuclideanLin_stdGaussian_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Var[fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, M.toEuclideanLin g⟫_ℝ;
      stdGaussian (EuclideanSpace ℝ (Fin m))] ≤ 2 * Matrix.schattenNorm 2 M ^ 2 := by
  have hfun : (fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, M.toEuclideanLin g⟫_ℝ) =
      fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, (symPart M).toEuclideanLin g⟫_ℝ := by
    ext g; exact (inner_toEuclideanLin_symPart M g).symm
  rw [hfun, variance_inner_toEuclideanLin_hermitian_stdGaussian (isHermitian_symPart M)]
  have hnorm_le : Matrix.schattenNorm 2 (symPart M) ≤ Matrix.schattenNorm 2 M := by
    have h2 : (0 : ℝ) < 2 := two_pos
    have h12 : (1 : ℝ) ≤ 2 := one_le_two
    rw [symPart, Matrix.schattenNorm_smul h2]
    have htri := Matrix.schattenNorm_add_le h12 M Mᵀ
    have hT : Matrix.schattenNorm 2 Mᵀ = Matrix.schattenNorm 2 M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.schattenNorm_conjTranspose h2 M
    rw [hT] at htri
    rw [Real.norm_of_nonneg (by norm_num)]
    linarith
  have hsq : Matrix.schattenNorm 2 (symPart M) ^ 2 ≤ Matrix.schattenNorm 2 M ^ 2 :=
    pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 _) hnorm_le 2
  linarith

/-- **Lemma 1 (`lemma:evar`)**: for any matrix `S : Matrix (Fin m) (Fin n) ℝ` of rank `r`,
any matrix `U : Matrix (Fin m) (Fin r) ℝ` with orthonormal columns (`Uᵀ * U = 1`), and any
`p : ℕ`, with `Σp = diagonal (i ↦ σ_i(S)^p)`:
- `E[gᵀ U Σp Uᵀ g] = ∑_{i=1}^r σ_i(S)^p`
- `Var[gᵀ U Σp Uᵀ g] = 2 * ∑_{i=1}^r σ_i(S)^{2p}`. -/
theorem lemma_evar {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin S.rank) ℝ) (hU : Uᵀ * U = 1) (p : ℕ) :
    let Sp : Matrix (Fin S.rank) (Fin S.rank) ℝ :=
      Matrix.diagonal fun i : Fin S.rank ↦ singularValue S i ^ p
    (∫ g : EuclideanSpace ℝ (Fin m),
      ⟪g, (U * Sp * Uᵀ).toEuclideanLin g⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
        schattenPowSum S p) ∧
    (Var[fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, (U * Sp * Uᵀ).toEuclideanLin g⟫_ℝ;
      stdGaussian (EuclideanSpace ℝ (Fin m))] = 2 * schattenPowSum S (2 * p)) := by
  intro Sp
  have hherm : (U * Sp * Uᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have htr : (U * Sp * Uᵀ).trace = schattenPowSum S p := by
    rw [Matrix.trace_mul_comm (U * Sp) Uᵀ, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.trace_diagonal, schattenPowSum_def]
  have hschatten : Matrix.schattenNorm 2 (U * Sp * Uᵀ) ^ 2 = schattenPowSum S (2 * p) := by
    rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hherm.eq]
    have hmul : (U * Sp * Uᵀ) * (U * Sp * Uᵀ) = U * (Sp * Sp) * Uᵀ := by
      calc
        (U * Sp * Uᵀ) * (U * Sp * Uᵀ)
            = U * (Sp * (Uᵀ * U) * Sp) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Sp * 1 * Sp) * Uᵀ := by rw [hU]
        _ = U * (Sp * Sp) * Uᵀ := by rw [Matrix.mul_one]
    rw [hmul, Matrix.trace_mul_comm (U * (Sp * Sp)) Uᵀ, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [RCLike.re_to_real, schattenPowSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ⟨?_, ?_⟩
  · rw [integral_inner_toEuclideanLin_stdGaussian, htr]
  · rw [variance_inner_toEuclideanLin_hermitian_stdGaussian hherm, hschatten]

/-- Schatten-norm form of Lemma 1 (`lemma:evar`) for positive integers `0 < p`. -/
theorem lemma_evar_schatten {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin S.rank) ℝ) (hU : Uᵀ * U = 1) {p : ℕ} (hp : 0 < p) :
    let Sp : Matrix (Fin S.rank) (Fin S.rank) ℝ :=
      Matrix.diagonal fun i : Fin S.rank ↦ singularValue S i ^ p
    (∫ g : EuclideanSpace ℝ (Fin m),
      ⟪g, (U * Sp * Uᵀ).toEuclideanLin g⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
        Matrix.schattenNorm p S ^ p) ∧
    (Var[fun g : EuclideanSpace ℝ (Fin m) ↦ ⟪g, (U * Sp * Uᵀ).toEuclideanLin g⟫_ℝ;
      stdGaussian (EuclideanSpace ℝ (Fin m))] =
        2 * Matrix.schattenNorm (2 * p : ℕ) S ^ (2 * p)) := by
  intro Sp
  have hbase := lemma_evar S U hU p
  rw [← schattenPowSum_eq_schattenNorm_pow S hp,
    ← schattenPowSum_eq_schattenNorm_pow S (by omega)]
  exact hbase

end QuadraticFormGaussian

/-! ### 2. Stochastic Representations of Rank, Nuclear Norm, Schatten Norm, and Generalized LRR -/

section StochasticRepresentations

private lemma toEuclideanLin_mul_apply {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

theorem singularValue_mul_conjTranspose_self {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (j : ℕ) : singularValue (S * Sᴴ) j = singularValue S j ^ 2 := by
  have hadj : singularValue Sᵀ j = singularValue S j := by
    rw [singularValue_def, singularValue_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  have h3 := singularValue_transpose_mul_self Sᵀ j
  rw [Matrix.transpose_transpose] at h3
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, h3, hadj]

private lemma exactSchattenOp_spectral {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    ∃ (U : Matrix.unitaryGroup (Fin m) ℝ) (d : Fin m → ℝ)
      (e : Fin m ≃ Fin (Fintype.card (Fin m))),
      (S * S.pinv) * (CFC.sqrt (S * Sᵀ)) ^ p =
        Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d) ∧
      ∀ j : Fin m,
        d j = if (e j : ℕ) < S.rank then singularValue S (e j) ^ p else 0 := by
  let hG := Matrix.isHermitian_mul_conjTranspose_self S
  let hP := Matrix.posSemidef_self_mul_conjTranspose S
  let U := hG.eigenvectorUnitary
  let d : Fin m → ℝ := fun i ↦
    if hG.eigenvalues i = 0 then 0 else Real.sqrt (hG.eigenvalues i) ^ p
  have hlin : ((S * S.pinv) * (CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin =
      (Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d)).toEuclideanLin := by
    have hLHS (i : Fin m) :
        ((S * S.pinv) * (CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin (hG.eigenvectorBasis i) =
          d i • hG.eigenvectorBasis i := by
      have hGv : (S * Sᴴ).toEuclideanLin (hG.eigenvectorBasis i) =
          hG.eigenvalues i • hG.eigenvectorBasis i := by
        apply WithLp.ofLp_injective 2
        simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hG.mulVec_eigenvectorBasis i
      have hPv : (S * S.pinv).toEuclideanLin (hG.eigenvectorBasis i) =
          if hG.eigenvalues i = 0 then 0 else hG.eigenvectorBasis i := by
        split_ifs with hμ
        · have hGv0 : (S * Sᴴ).toEuclideanLin (hG.eigenvectorBasis i) = 0 := by
            rw [hGv, hμ, zero_smul]
          have hinner : ⟪Sᴴ.toEuclideanLin (hG.eigenvectorBasis i),
              Sᴴ.toEuclideanLin (hG.eigenvectorBasis i)⟫_ℝ = 0 := by
            rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_conjTranspose, ← toEuclideanLin_mul_apply, hGv0,
              inner_zero_right]
          have hSv0 : Sᴴ.toEuclideanLin (hG.eigenvectorBasis i) = 0 :=
            inner_self_eq_zero.mp hinner
          have hPeq : S * S.pinv = S.pinvᴴ * Sᴴ := by
            rw [← Matrix.conjTranspose_mul, (Matrix.isHermitian_mul_pinv S).eq]
          rw [hPeq, toEuclideanLin_mul_apply, hSv0, map_zero]
        · have hPmul :
              (S * S.pinv).toEuclideanLin ((S * Sᴴ).toEuclideanLin (hG.eigenvectorBasis i)) =
                (S * Sᴴ).toEuclideanLin (hG.eigenvectorBasis i) := by
            rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
          rw [hGv, map_smul] at hPmul
          exact smul_right_injective (EuclideanSpace ℝ (Fin m)) hμ hPmul
      have hsqrtv : (CFC.sqrt (S * Sᵀ)).toEuclideanLin (hG.eigenvectorBasis i) =
          Real.sqrt (hG.eigenvalues i) • hG.eigenvectorBasis i := by
        have hST : S * Sᵀ = S * Sᴴ := by
          simp [Matrix.conjTranspose_eq_transpose_of_trivial]
        have hsqeq : CFC.sqrt (S * Sᵀ) =
            Unitary.conjStarAlgAut ℝ _ U
              (Matrix.diagonal fun j ↦ Real.sqrt (hG.eigenvalues j)) := by
          rw [hST]
          exact Matrix.PosSemidef.sqrt_eq_conj_diagonal hP
        have hUi : (U : Matrix (Fin m) (Fin m) ℝ) *ᵥ Pi.single i (1 : ℝ) =
            (hG.eigenvectorBasis i).ofLp := by
          ext j; simp [U, Matrix.mulVec_single]
        have hUstar : (star (U : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
            (hG.eigenvectorBasis i).ofLp = Pi.single i (1 : ℝ) := by
          rw [← hUi, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
        have hdiag_i : Matrix.diagonal (fun j ↦ Real.sqrt (hG.eigenvalues j)) *ᵥ
            Pi.single i (1 : ℝ) = Real.sqrt (hG.eigenvalues i) • Pi.single i (1 : ℝ) := by
          ext j; rw [Matrix.mulVec_diagonal]; by_cases hj : j = i <;> simp [hj]
        apply WithLp.ofLp_injective 2
        rw [WithLp.ofLp_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp, hsqeq,
          Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hUstar, hdiag_i, Matrix.mulVec_smul, hUi]
      have hpowv : ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin (hG.eigenvectorBasis i) =
          (Real.sqrt (hG.eigenvalues i) ^ p) • hG.eigenvectorBasis i := by
        induction p with
        | zero => simp
        | succ q ih =>
            rw [pow_succ, toEuclideanLin_mul_apply, hsqrtv, map_smul, ih, smul_smul, pow_succ,
              mul_comm]
      rw [toEuclideanLin_mul_apply, hpowv, map_smul, hPv]
      dsimp only [d]
      split_ifs <;> simp
    have hRHS (i : Fin m) :
        (Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d)).toEuclideanLin
          (hG.eigenvectorBasis i) = d i • hG.eigenvectorBasis i := by
      have hUi : (U : Matrix (Fin m) (Fin m) ℝ) *ᵥ Pi.single i (1 : ℝ) =
          (hG.eigenvectorBasis i).ofLp := by
        ext j; simp [U, Matrix.mulVec_single]
      have hUstar : (star (U : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
          (hG.eigenvectorBasis i).ofLp = Pi.single i (1 : ℝ) := by
        rw [← hUi, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
      have hdiag_i : Matrix.diagonal d *ᵥ Pi.single i (1 : ℝ) =
          d i • Pi.single i (1 : ℝ) := by
        ext j; rw [Matrix.mulVec_diagonal]; by_cases hj : j = i <;> simp [hj]
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hUstar, hdiag_i, Matrix.mulVec_smul, hUi]
    refine LinearMap.ext fun x ↦ ?_
    rw [← hG.eigenvectorBasis.sum_repr x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, hLHS i, hRHS i]
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm
  refine ⟨U, d, e, Matrix.toEuclideanLin.injective hlin, fun j ↦ ?_⟩
  have heig : hG.eigenvalues j = singularValue S (e j) ^ 2 := by
    have h1 : hG.eigenvalues j = hG.eigenvalues₀ (e j) := rfl
    have hsv : hG.eigenvalues₀ (e j) = (S * Sᴴ).toEuclideanLin.singularValues (e j) :=
      (Matrix.singularValues_toEuclideanLin_of_posSemidef hP (e j)).symm
    exact h1.trans (hsv.trans (singularValue_mul_conjTranspose_self S (e j)))
  dsimp only [d]
  rw [heig, Real.sqrt_sq (singularValue_nonneg S (e j))]
  by_cases hj : ((e j : Fin (Fintype.card (Fin m))) : ℕ) < S.rank
  · have hpos : 0 < singularValue S (e j) := (singularValue_pos_iff_lt_rank S (e j)).mpr hj
    simp [hj, hpos.ne']
  · have hge : S.rank ≤ e j := le_of_not_gt hj
    have h0 : singularValue S (e j) = 0 := (singularValue_eq_zero_iff_le_rank S (e j)).mpr hge
    simp [hj, h0]

/-- Spectral bridge for `(S * S.pinv) * (CFC.sqrt (S * Sᵀ)) ^ p`:
its trace equals `schattenPowSum S p` and its squared Frobenius norm equals
`schattenPowSum S (2 * p)` for every `p : ℕ`. -/
theorem exactSchattenOp_spec {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    let B : Matrix (Fin m) (Fin m) ℝ := (S * S.pinv) * (CFC.sqrt (S * Sᵀ)) ^ p
    B.IsHermitian ∧
      B.trace = schattenPowSum S p ∧
      Matrix.schattenNorm 2 B ^ 2 = schattenPowSum S (2 * p) := by
  intro B
  obtain ⟨U, d, e, hdiag, hd_eq⟩ := exactSchattenOp_spectral S p
  have hB : B = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d) := hdiag
  have hstarU : (star (U : Matrix (Fin m) (Fin m) ℝ)) = (U : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hherm : B.IsHermitian := by
    rw [hB, Unitary.conjStarAlgAut_apply, hstarU, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hr_le : S.rank ≤ Fintype.card (Fin m) := S.rank_le_card_height
  have hsum_d : ∑ i : Fin m, d i = schattenPowSum S p := by
    rw [← e.symm.sum_comp d]
    have hd_symm : ∀ k : Fin (Fintype.card (Fin m)),
        d (e.symm k) = if (k : ℕ) < S.rank then singularValue S k ^ p else 0 := fun k ↦ by
      simpa only [Equiv.apply_symm_apply] using hd_eq (e.symm k)
    simp_rw [hd_symm]
    rw [← Finset.sum_filter]
    have hbij := Finset.sum_bij
      (s := Finset.univ.filter fun j : Fin (Fintype.card (Fin m)) ↦ (j : ℕ) < S.rank)
      (t := (Finset.univ : Finset (Fin S.rank)))
      (f := fun j : Fin (Fintype.card (Fin m)) ↦ singularValue S j ^ p)
      (g := fun j : Fin S.rank ↦ singularValue S j ^ p)
      (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨Fin.castLE hr_le j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
    exact hbij.trans (schattenPowSum_def S p).symm
  have htr : B.trace = schattenPowSum S p := by
    rw [hB, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hUU : (star (U : Matrix (Fin m) (Fin m) ℝ)) * (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    rw [hUU, Matrix.one_mul, Matrix.trace_diagonal, hsum_d]
  have hsq : Matrix.schattenNorm 2 B ^ 2 = schattenPowSum S (2 * p) := by
    rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hherm.eq, hB,
      Unitary.conjStarAlgAut_apply]
    have hmul :
        ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d *
          star (U : Matrix (Fin m) (Fin m) ℝ)) *
        ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d *
          star (U : Matrix (Fin m) (Fin m) ℝ)) =
        (U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (fun i ↦ d i ^ 2) *
          star (U : Matrix (Fin m) (Fin m) ℝ) := by
      calc
        ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d *
            star (U : Matrix (Fin m) (Fin m) ℝ)) *
          ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d *
            star (U : Matrix (Fin m) (Fin m) ℝ))
            = (U : Matrix (Fin m) (Fin m) ℝ) *
                (Matrix.diagonal d * ((star (U : Matrix (Fin m) (Fin m) ℝ)) *
                  (U : Matrix (Fin m) (Fin m) ℝ)) * Matrix.diagonal d) *
                star (U : Matrix (Fin m) (Fin m) ℝ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix (Fin m) (Fin m) ℝ) *
              (Matrix.diagonal d * 1 * Matrix.diagonal d) *
              star (U : Matrix (Fin m) (Fin m) ℝ) := by rw [Unitary.coe_star_mul_self]
        _ = (U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (fun i ↦ d i ^ 2) *
              star (U : Matrix (Fin m) (Fin m) ℝ) := by
              rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              simp only [← sq]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal, RCLike.re_to_real]
    rw [← e.symm.sum_comp (fun i : Fin m ↦ d i ^ 2)]
    have hd_symm : ∀ k : Fin (Fintype.card (Fin m)),
        d (e.symm k) = if (k : ℕ) < S.rank then singularValue S k ^ p else 0 := fun k ↦ by
      simpa only [Equiv.apply_symm_apply] using hd_eq (e.symm k)
    simp_rw [hd_symm]
    have hsq_ite : (fun j : Fin (Fintype.card (Fin m)) ↦
        (if (j : ℕ) < S.rank then singularValue S j ^ p else 0) ^ 2) =
        fun j : Fin (Fintype.card (Fin m)) ↦
          if (j : ℕ) < S.rank then singularValue S j ^ (2 * p) else 0 := by
      ext j
      split_ifs <;> ring
    rw [hsq_ite, ← Finset.sum_filter]
    have hbij := Finset.sum_bij
      (s := Finset.univ.filter fun j : Fin (Fintype.card (Fin m)) ↦ (j : ℕ) < S.rank)
      (t := (Finset.univ : Finset (Fin S.rank)))
      (f := fun j : Fin (Fintype.card (Fin m)) ↦ singularValue S j ^ (2 * p))
      (g := fun j : Fin S.rank ↦ singularValue S j ^ (2 * p))
      (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨Fin.castLE hr_le j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
    exact hbij.trans (schattenPowSum_def S (2 * p)).symm
  exact ⟨hherm, htr, hsq⟩

private lemma inner_rangeProj_sqrt_pow_eq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (p : ℕ) (g : EuclideanSpace ℝ (Fin m)) :
    ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ =
      ⟪g, ((S * S.pinv) * (CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ := by
  have hhermP : (S * S.pinv).IsHermitian := Matrix.isHermitian_mul_pinv S
  rw [rangeProj_def, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hhermP.eq, ← toEuclideanLin_mul_apply]

/-- Square-integrability of the exact Gaussian quadratic estimator sample
`g ↦ ⟨rangeProj S g, (S Sᵀ)^{p/2} g⟩` under `stdGaussian`. -/
theorem memLp_two_inner_rangeProj_sqrt_pow {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    MemLp (fun g : EuclideanSpace ℝ (Fin m) ↦
      ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ) 2
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  simp_rw [inner_rangeProj_sqrt_pow_eq]
  exact memLp_two_inner_toEuclideanLin_stdGaussian ((S * S.pinv) * (CFC.sqrt (S * Sᵀ)) ^ p)

/-- Variance of the exact Gaussian quadratic estimator sample
`g ↦ ⟨rangeProj S g, (S Sᵀ)^{p/2} g⟩` under `stdGaussian`: equals `2 * schattenPowSum S (2 * p)`. -/
theorem variance_inner_rangeProj_sqrt_pow {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    Var[fun g : EuclideanSpace ℝ (Fin m) ↦
      ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ;
      stdGaussian (EuclideanSpace ℝ (Fin m))] = 2 * schattenPowSum S (2 * p) := by
  simp_rw [inner_rangeProj_sqrt_pow_eq]
  obtain ⟨hherm, _, hsq⟩ := exactSchattenOp_spec S p
  rw [variance_inner_toEuclideanLin_hermitian_stdGaussian hherm, hsq]

/-- **Theorem 1 (`the:pnorm`)**, general power-sum form for every `p : ℕ`:
`E[⟨rangeProj S g, (S Sᵀ)^{p/2} g⟩] = ∑_{i=1}^r σ_i(S)^p = schattenPowSum S p`. -/
theorem the_pnorm_powSum {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    (∫ g : EuclideanSpace ℝ (Fin m),
      ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = schattenPowSum S p := by
  simp_rw [inner_rangeProj_sqrt_pow_eq]
  obtain ⟨_, htr, _⟩ := exactSchattenOp_spec S p
  rw [integral_inner_toEuclideanLin_stdGaussian, htr]

/-- **Proposition 3 (`prop:drank`)**: for `g ~ N(0, I_m)`,
`E[‖rangeProj S g‖^2] = S.rank`. -/
theorem prop_drank {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    (∫ g : EuclideanSpace ℝ (Fin m),
      ‖rangeProj S g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = (S.rank : ℝ) := by
  have h0 := the_pnorm_powSum S 0
  have hnorm : (fun g : EuclideanSpace ℝ (Fin m) ↦ ‖rangeProj S g‖ ^ 2) =
      fun g : EuclideanSpace ℝ (Fin m) ↦
        ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ 0).toEuclideanLin g⟫_ℝ := by
    ext g
    have hpow0 : (CFC.sqrt (S * Sᵀ)) ^ 0 = (1 : Matrix (Fin m) (Fin m) ℝ) := pow_zero _
    rw [hpow0]
    have hone : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin g = g := by
      ext i
      simp [Matrix.toEuclideanLin]
    rw [hone, ← real_inner_self_eq_norm_sq, inner_rangeProj_self, real_inner_comm]
  rw [hnorm, h0, schattenPowSum_zero_exp]

/-- **Proposition 4 (`prop:dnuclear`)**: for `g ~ N(0, I_m)`,
`E[⟨rangeProj S g, (S Sᵀ)^{1/2} g⟩] = ‖S‖_1` (the nuclear norm). -/
theorem prop_dnuclear {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    (∫ g : EuclideanSpace ℝ (Fin m),
      ⟪rangeProj S g, (CFC.sqrt (S * Sᵀ)).toEuclideanLin g⟫_ℝ
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = Matrix.schattenNorm 1 S := by
  have h1 := the_pnorm_powSum S 1
  simp only [pow_one, schattenPowSum_one_exp] at h1
  exact h1

/-- **Theorem 1 (`the:pnorm`)**: for `p ∈ ℕ⁺` (`0 < p`) and `g ~ N(0, I_m)`,
`E[⟨rangeProj S g, (S Sᵀ)^{p/2} g⟩] = ‖S‖_p^p`. -/
theorem the_pnorm {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) {p : ℕ} (hp : 0 < p) :
    (∫ g : EuclideanSpace ℝ (Fin m),
      ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = Matrix.schattenNorm p S ^ p := by
  rw [the_pnorm_powSum S p, schattenPowSum_eq_schattenNorm_pow S hp]

/-- **Theorem 2 (`thm:taylor`)**: whenever `h : ℝ → ℝ` agrees with its Maclaurin series at each
nonzero singular value `σ_i(S)` (`i < S.rank`), the generalized LRR `generalizedLRR h S` is the
sum of the Maclaurin-weighted Gaussian trace expectations. -/
theorem thm_taylor {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (h : ℝ → ℝ)
    (hh : ∀ i : Fin S.rank,
      HasSum (fun p : ℕ ↦ (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * singularValue S i ^ p)
        (h (singularValue S i))) :
    HasSum
      (fun p : ℕ ↦
        (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) *
          ∫ g : EuclideanSpace ℝ (Fin m),
            ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ
              ∂stdGaussian (EuclideanSpace ℝ (Fin m)))
      (generalizedLRR h S) := by
  have hterm :
      (fun p : ℕ ↦
        (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) *
          ∫ g : EuclideanSpace ℝ (Fin m),
            ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ
              ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      fun p : ℕ ↦ ∑ i : Fin S.rank,
        (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * singularValue S i ^ p := by
    ext p
    rw [the_pnorm_powSum S p, schattenPowSum_def, Finset.mul_sum]
  rw [hterm, generalizedLRR_def]
  exact hasSum_sum fun i _ ↦ hh i

/-- `tsum` form of Theorem 2 (`thm:taylor`). -/
theorem thm_taylor_tsum {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (h : ℝ → ℝ)
    (hh : ∀ i : Fin S.rank,
      HasSum (fun p : ℕ ↦ (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * singularValue S i ^ p)
        (h (singularValue S i))) :
    generalizedLRR h S =
      ∑' p : ℕ,
        (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) *
          ∫ g : EuclideanSpace ℝ (Fin m),
            ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ
              ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
  (thm_taylor S h hh).tsum_eq.symm

/-- **Theorem 3 (`thm:laguerre`)**: whenever `h : ℝ → ℝ` agrees with its Laguerre expansion at
each nonzero singular value `σ_i(S)` (`i < S.rank`), `generalizedLRR h S` equals the infinite sum
over `k` of the Laguerre-weighted Gaussian trace expectations. -/
theorem thm_laguerre {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (h : ℝ → ℝ)
    (hh : ∀ i : Fin S.rank,
      HasSum (fun k : ℕ ↦ laguerreExpansionCoeff h k * (laguerrePoly k).eval (singularValue S i))
        (h (singularValue S i))) :
    HasSum
      (fun k : ℕ ↦
        ∑ p ∈ Finset.range (k + 1),
          laguerreExpansionCoeff h k * laguerreCoeff k p *
            ∫ g : EuclideanSpace ℝ (Fin m),
              ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ
                ∂stdGaussian (EuclideanSpace ℝ (Fin m)))
      (generalizedLRR h S) := by
  have hterm :
      (fun k : ℕ ↦
        ∑ p ∈ Finset.range (k + 1),
          laguerreExpansionCoeff h k * laguerreCoeff k p *
            ∫ g : EuclideanSpace ℝ (Fin m),
              ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ
                ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      fun k : ℕ ↦ ∑ i : Fin S.rank,
        laguerreExpansionCoeff h k * (laguerrePoly k).eval (singularValue S i) := by
    ext k
    simp_rw [the_pnorm_powSum S, schattenPowSum_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [laguerrePoly_eval_eq_sum k (singularValue S i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hterm, generalizedLRR_def]
  exact hasSum_sum fun i _ ↦ hh i

/-- `tsum` form of Theorem 3 (`thm:laguerre`). -/
theorem thm_laguerre_tsum {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (h : ℝ → ℝ)
    (hh : ∀ i : Fin S.rank,
      HasSum (fun k : ℕ ↦ laguerreExpansionCoeff h k * (laguerrePoly k).eval (singularValue S i))
        (h (singularValue S i))) :
    generalizedLRR h S =
      ∑' k : ℕ,
        ∑ p ∈ Finset.range (k + 1),
          laguerreExpansionCoeff h k * laguerreCoeff k p *
            ∫ g : EuclideanSpace ℝ (Fin m),
              ⟪rangeProj S g, ((CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin g⟫_ℝ
                ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
  (thm_laguerre S h hh).tsum_eq.symm

end StochasticRepresentations

end Papers.arxiv_2505_15407
