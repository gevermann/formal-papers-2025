module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Dione, "Stabilization of the
   Gradient Method for Solving Linear Algebraic Systems -- A Method Related to the Normal
   Equation", arXiv:2506.00702 (v1), https://arxiv.org/abs/2506.00702. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_00702/README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2506_00702.StabilizedGradient

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Convergence Analysis, Symmetric Eigenvalue Bounds, and Stabilized Gradient Algorithm

Formalizes Section 3 (Remark 3 and Algorithm 1) of Ibrahima Dione, *Stabilization of the Gradient
Method for Solving Linear Algebraic Systems — A Method Related to the Normal Equation*
(`arXiv:2506.00702v1`), under standard Lean axioms on `EuclideanSpace ℝ (Fin n)` and
`Matrix (Fin n) (Fin n) ℝ`.

## Main declarations

- **Stationary iteration matrix, Oldenburger characterization & determinant divergence**:
  `Papers.arxiv_2506_00702.stabIterMat`,
  `Papers.arxiv_2506_00702.stabGradIter_const_sub_of_toEuclideanLin_eq`,
  `Papers.arxiv_2506_00702.stabGradIter_const_sub_exactSol`,
  `Papers.arxiv_2506_00702.forall_tendsto_stabGradIter_const_iff_spectralRadius_lt_one`,
  `Papers.arxiv_2506_00702.one_le_spectralRadius_of_one_le_abs_det`,
  `Papers.arxiv_2506_00702.one_lt_spectralRadius_of_one_lt_abs_det`.
- **Contraction bound vs. spectral radius & symmetric eigenvalue analysis**:
  `Papers.arxiv_2506_00702.tendsto_geometric_error_bound_iff`,
  `Papers.arxiv_2506_00702.spectralRadius_stabIterMat_lt_one_of_norm_mul_lt_one`,
  `Papers.arxiv_2506_00702.rm31_sufficient_not_necessary_witness`,
  `Papers.arxiv_2506_00702.l2_opNorm_one_sub_smul_of_isSymm`,
  `Papers.arxiv_2506_00702.min_singularValue_sq_eq_inf_eigenvalues_sq`,
  `Papers.arxiv_2506_00702.symmetric_contraction_bound_iff_eigenvalues`,
  `Papers.arxiv_2506_00702.symmetric_contraction_bound_iff_eigenvalues_fullSVD`,
  `Papers.arxiv_2506_00702.one_sub_div_lt_zero_iff`,
  `Papers.arxiv_2506_00702.orthogonal_cond_sub_one_div_eq_zero`,
  `Papers.arxiv_2506_00702.indefinite_symm_gradient_diverges_stabGrad_converges`.
- **Relative residual criterion & stabilized gradient solver**:
  `Papers.arxiv_2506_00702.relResidualRatio`, `Papers.arxiv_2506_00702.sgAlgorithmRun`,
  `Papers.arxiv_2506_00702.sgAlgorithm`, `Papers.arxiv_2506_00702.sgAlgorithmSteps`,
  `Papers.arxiv_2506_00702.sgAlgorithm_eq_stabGradIter`,
  `Papers.arxiv_2506_00702.sgAlgorithmSteps_le`, `Papers.arxiv_2506_00702.sgAlgorithm_outcome`,
  `Papers.arxiv_2506_00702.relResidualRatio_sgAlgorithm_le_of_lt`,
  `Papers.arxiv_2506_00702.exists_kMax_relResidualRatio_sgAlgorithm_le`,
  `Papers.arxiv_2506_00702.exists_kMax_one_le_steps_and_relResidualRatio_le`,
  `Papers.arxiv_2506_00702.exists_step_relError_lt_of_tendsto`,
  `Papers.arxiv_2506_00702.exists_step_norm_linearResidual_le_of_tendsto`.

## Source correspondence

Corresponds to `Main_File.tex` (`arXiv:2506.00702v1`), lines 326–369,
615, and 671:
- Remark 3, stationary error & spectral radius (lines 326–334, 398): `stabIterMat`,
  `stabGradIter_const_sub_of_toEuclideanLin_eq`, `stabGradIter_const_sub_exactSol`,
  `forall_tendsto_stabGradIter_const_iff_spectralRadius_lt_one`,
  `one_le_spectralRadius_of_one_le_abs_det`, `one_lt_spectralRadius_of_one_lt_abs_det`.
- Remark 3, `\eqref{Rm31}` (lines 331–334): `tendsto_geometric_error_bound_iff`,
  `spectralRadius_stabIterMat_lt_one_of_norm_mul_lt_one`, `rm31_sufficient_not_necessary_witness`.
- Remark 3, `\eqref{Err1}`–`\eqref{Err1Bis}` (lines 335–345): `l2_opNorm_one_sub_smul_of_isSymm`,
  `min_singularValue_sq_eq_inf_eigenvalues_sq`, `symmetric_contraction_bound_iff_eigenvalues`,
  `symmetric_contraction_bound_iff_eigenvalues_fullSVD`, `one_sub_div_lt_zero_iff`,
  `orthogonal_cond_sub_one_div_eq_zero`, `indefinite_symm_gradient_diverges_stabGrad_converges`.
- Stopping criterion `\eqref{CTR1}` & Algorithm 1 `\label{alg1}` (lines 350–368):
  `relResidualRatio`, `sgAlgorithmLoop`, `sgAlgorithmRun`, `sgAlgorithm`, `sgAlgorithmSteps`,
  `sgAlgorithm_eq_stabGradIter`, `sgAlgorithmSteps_le`, `sgAlgorithm_outcome`,
  `le_norm_linearResidual_of_lt_sgAlgorithmSteps`, `relResidualRatio_sgAlgorithm_lt_of_le`,
  `relResidualRatio_sgAlgorithm_le_of_lt`, `one_le_sgAlgorithmSteps`,
  `sgAlgorithmSteps_eq_zero_of_one_lt`, `exists_kMax_relResidualRatio_sgAlgorithm_le`,
  `exists_kMax_one_le_steps_and_relResidualRatio_le`.
- Stopping criteria `\eqref{CTR2}` (line 615) & `\eqref{SCI2}` (line 671):
  `exists_step_relError_lt_of_tendsto`, `exists_step_norm_linearResidual_le_of_tendsto`.

## Formalization notes

1. In Remark 3 (`arXiv:2506.00702v1`, lines 331–334), `\eqref{Rm31}` states that with respect to
   `\eqref{Reslt1FinBis1}`, $\bm{x}_\gamma^{[k]} - \bm{x}^\star \to 0$ iff
   $\frac{\kappa(\mathbf{V})}{1 + \gamma \sigma_n^2}\|\mathbf{I} - \alpha \mathbf{A}\| < 1$. While
   $q < 1$ is exact for $q^k \|\bm{x}_0 - \bm{x}^\star\| \to 0$ when $\bm{x}_0 \neq \bm{x}^\star$
   (`tendsto_geometric_error_bound_iff`), global iterate convergence is governed by
   $\varrho(\mathbf{M}_\gamma^{-1}\mathbf{N}) < 1$
   (`forall_tendsto_stabGradIter_const_iff_spectralRadius_lt_one`); the factored norm bound is
   sufficient (`spectralRadius_stabIterMat_lt_one_of_norm_mul_lt_one`) but not necessary, as shown
   by $\mathbf{A} = \mathrm{diag}(4, 1)$ at $\alpha = \gamma = 1$
   (`rm31_sufficient_not_necessary_witness`).
2. In Remark 3 (`arXiv:2506.00702v1`, line 343), `\eqref{Err1Bis}` writes
   $\gamma > \frac{\kappa(\mathbf{V}) - 1}{\lambda_n^2} > 0$. For orthogonal $\mathbf{V} \in O(n)$,
   $\kappa_2(\mathbf{V}) = 1$, so $\frac{\kappa_2(\mathbf{V}) - 1}{\lambda_n^2} = 0$ rather than
   being strictly positive (`orthogonal_cond_sub_one_div_eq_zero`).
-/

public section
open Filter Polynomial
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace NNReal ENNReal
namespace Papers.arxiv_2506_00702

/-! ### 1. Stationary Iteration Matrix, Oldenburger Characterization, and Determinant Bounds -/

private lemma toEuclideanLin_mul_apply {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; change (M * N) *ᵥ v.ofLp = M *ᵥ (N *ᵥ v.ofLp)
  rw [Matrix.mulVec_mulVec]
private lemma norm_toEuclideanLin_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := M.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v := rfl
  rwa [heq] at h

/-- Stationary iteration matrix $M_\gamma^{-1} N_\alpha = (I + \gamma A^T A)^{-1} (I - \alpha A)$
of the constant-stepsize stabilized gradient method. -/
noncomputable def stabIterMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (stabPrecond A γ)⁻¹ * stabRem A α
/-- Definitional expansion of `stabIterMat`. -/
theorem stabIterMat_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α γ : ℝ) :
    stabIterMat A α γ = (stabPrecond A γ)⁻¹ * stabRem A α := by rfl
/-- At $\gamma = 0$, `stabIterMat` reduces to $I - \alpha A$. -/
@[simp, grind =] theorem stabIterMat_zero_gamma {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    stabIterMat A α 0 = 1 - α • A := by
  rw [stabIterMat_def, stabPrecond_zero, inv_one, Matrix.one_mul, stabRem_def]
/-- At $\alpha = 0$, `stabIterMat` reduces to $(I + \gamma A^T A)^{-1}$. -/
@[simp, grind =] theorem stabIterMat_zero_stepsize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    stabIterMat A 0 γ = (stabPrecond A γ)⁻¹ := by rw [stabIterMat_def, stabRem_zero, Matrix.mul_one]
/-- Exact $k$-step error propagation $x_\gamma^{[k]} - x^\star = (M_\gamma^{-1} N_\alpha)^k
(x_0 - x^\star)$ for constant stepsize $\alpha$, $\gamma > 0$, and any solution $A x^\star = b$. -/
theorem stabGradIter_const_sub_of_toEuclideanLin_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x_star : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x_star = b) (α : ℝ)
    {γ : ℝ} (hγ : 0 < γ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    stabGradIter A b (fun _ ↦ α) γ x₀ k - x_star =
      ((stabIterMat A α γ) ^ k).toEuclideanLin (x₀ - x_star) := by
  induction k with
  | zero => rw [stabGradIter_zero, pow_zero]; apply WithLp.ofLp_injective 2; simp
  | succ k ih =>
    rw [stabGradIter_succ, stabGradStep_sub_of_toEuclideanLin_eq hx α hγ, ← stabIterMat_def, ih,
      ← toEuclideanLin_mul_apply, ← pow_succ']
/-- Exact $k$-step error propagation relative to `exactSol A b` for nonsingular $A$ and
$\gamma > 0$. -/
theorem stabGradIter_const_sub_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    stabGradIter A b (fun _ ↦ α) γ x₀ k - exactSol A b =
      ((stabIterMat A α γ) ^ k).toEuclideanLin (x₀ - exactSol A b) :=
  stabGradIter_const_sub_of_toEuclideanLin_eq (toEuclideanLin_exactSol hA b) α hγ x₀ k

private lemma map_ofReal_pow {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (T.map Complex.ofReal) ^ k = (T ^ k).map Complex.ofReal := by
  have hfn : ⇑Complex.ofRealHom = Complex.ofReal := rfl
  simpa only [RingHom.mapMatrix_apply, hfn] using
    ((Complex.ofRealHom : ℝ →+* ℂ).mapMatrix.map_pow T k).symm
private lemma forall_tendsto_toEuclideanLin_pow_iff_spectralRadius_lt_one {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) :
    (∀ v : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k : ℕ ↦ (T ^ k).toEuclideanLin v) atTop (nhds 0)) ↔
      spectralRadius ℂ (T.map Complex.ofReal) < 1 := by
  rw [← Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
  refine ⟨fun hreal w ↦ ?_, fun hcomp v ↦ ?_⟩
  · have hre : Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ fun j ↦ (w j).re) atTop (nhds 0) := by
      simpa only [Function.comp_def, WithLp.ofLp_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
        ((PiLp.continuous_ofLp 2 _).tendsto 0).comp (hreal (WithLp.toLp 2 fun j ↦ (w j).re))
    have him : Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ fun j ↦ (w j).im) atTop (nhds 0) := by
      simpa only [Function.comp_def, WithLp.ofLp_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
        ((PiLp.continuous_ofLp 2 _).tendsto 0).comp (hreal (WithLp.toLp 2 fun j ↦ (w j).im))
    rw [tendsto_pi_nhds]; intro i
    have hsplit : ∀ k : ℕ, ((T.map Complex.ofReal ^ k) *ᵥ w) i =
        (((T ^ k) *ᵥ fun j ↦ (w j).re) i : ℂ) +
          (((T ^ k) *ᵥ fun j ↦ (w j).im) i : ℂ) * Complex.I := fun k ↦ by
      rw [map_ofReal_pow]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simpa only [Complex.ofReal_mul] using
          (congrArg (((T ^ k) i j : ℂ) * ·) (Complex.re_add_im (w j)).symm).trans (by ring)
    simp_rw [hsplit]
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp ((tendsto_pi_nhds.mp hre) i)).add
      ((Complex.continuous_ofReal.tendsto 0 |>.comp ((tendsto_pi_nhds.mp him) i)).mul_const
        Complex.I)
  · have hcv := hcomp (fun j ↦ (v.ofLp j : ℂ))
    have hreal_vec : Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ v.ofLp) atTop (nhds 0) := by
      rw [tendsto_pi_nhds]; intro i
      have hi := (Complex.continuous_re.tendsto 0).comp ((tendsto_pi_nhds.mp hcv) i)
      have heq : (fun k : ℕ ↦ (((T.map Complex.ofReal ^ k) *ᵥ fun j ↦ (v.ofLp j : ℂ)) i).re) =
          fun k : ℕ ↦ ((T ^ k) *ᵥ v.ofLp) i := by
        funext k; rw [map_ofReal_pow]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Complex.ofReal_mul,
          ← Complex.ofReal_sum, Complex.ofReal_re]
      simpa only [Function.comp_def, Complex.zero_re, Pi.zero_apply, heq] using hi
    have htoLp : (fun k : ℕ ↦ WithLp.toLp 2 ((T ^ k) *ᵥ v.ofLp)) =
        fun k : ℕ ↦ (T ^ k).toEuclideanLin v := rfl
    simpa only [Function.comp_def, WithLp.toLp_zero, htoLp] using
      ((PiLp.continuous_toLp 2 _).tendsto 0).comp hreal_vec

/-- Oldenburger global convergence equivalence for the constant-stepsize stabilized gradient
method: for nonsingular $A$ and $\gamma > 0$, $x_\gamma^{[k]} \to x^\star$ for every $x_0$ if and
only if $\varrho(M_\gamma^{-1} N_\alpha) < 1$. -/
theorem forall_tendsto_stabGradIter_const_iff_spectralRadius_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (stabGradIter A b (fun _ ↦ α) γ x₀) atTop (nhds (exactSol A b))) ↔
      spectralRadius ℂ ((stabIterMat A α γ).map Complex.ofReal) < 1 := by
  rw [← forall_tendsto_toEuclideanLin_pow_iff_spectralRadius_lt_one]
  refine ⟨fun hconv v ↦ ?_, fun hpow x₀ ↦ ?_⟩
  · simpa only [stabGradIter_const_sub_exactSol hA b α hγ (v + exactSol A b),
      add_sub_cancel_right] using tendsto_sub_nhds_zero_iff.mpr (hconv (v + exactSol A b))
  · rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [stabGradIter_const_sub_exactSol hA b α hγ x₀]; exact hpow (x₀ - exactSol A b)

/-- Any real square matrix with Euclidean operator norm strictly below $1$ has complex spectral
radius strictly below $1$. -/
theorem spectralRadius_lt_one_of_l2_opNorm_lt_one {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : ‖T‖ < 1) : spectralRadius ℂ (T.map Complex.ofReal) < 1 := by
  rw [← forall_tendsto_toEuclideanLin_pow_iff_spectralRadius_lt_one]; intro v
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ m : ℕ, ‖(T ^ (m + 1)).toEuclideanLin v‖ ≤ ‖T‖ ^ (m + 1) * ‖v‖ := fun m ↦
    (norm_toEuclideanLin_le (T ^ (m + 1)) v).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le' T (Nat.succ_pos m)) (norm_nonneg v))
  have hrhs : Tendsto (fun m : ℕ ↦ ‖T‖ ^ (m + 1) * ‖v‖) atTop (nhds 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hT)).mul_const ‖v‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ norm_nonneg _) hbound

private lemma nnnorm_le_spectralRadius {A : Type*} [Ring A] [Algebra ℂ A] {a : A} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ a) : ((‖μ‖₊ : ℝ≥0) : ℝ≥0∞) ≤ spectralRadius ℂ a := by
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ a) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ

private lemma nnnorm_det_le_pow_spectralRadius {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    ((‖T.det‖₊ : ℝ≥0) : ℝ≥0∞) ≤ spectralRadius ℂ (T.map Complex.ofReal) ^ n := by
  set Tc : Matrix (Fin n) (Fin n) ℂ := T.map Complex.ofReal
  have hfn : ⇑Complex.ofRealHom = Complex.ofReal := rfl
  have hdet_map : Tc.det = (T.det : ℂ) := by
    simpa only [Tc, RingHom.mapMatrix_apply, hfn] using
      ((Complex.ofRealHom : ℝ →+* ℂ).map_det T).symm
  have hprod_le : ∀ (m : Multiset ℂ),
      (∀ μ ∈ m, ((‖μ‖₊ : ℝ≥0) : ℝ≥0∞) ≤ spectralRadius ℂ Tc) →
      ((‖m.prod‖₊ : ℝ≥0) : ℝ≥0∞) ≤ spectralRadius ℂ Tc ^ m.card := fun m ↦
    Multiset.induction_on m (by simp) fun μ s ih hm ↦ by
      rw [Multiset.prod_cons, nnNorm_mul, ENNReal.coe_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul' (hm μ (Multiset.mem_cons_self μ s))
        (ih fun ν hν ↦ hm ν (Multiset.mem_cons_of_mem hν))
  have hcard : Tc.charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits Tc.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmem : ∀ μ ∈ Tc.charpoly.roots, ((‖μ‖₊ : ℝ≥0) : ℝ≥0∞) ≤ spectralRadius ℂ Tc :=
    fun μ hμ ↦ nnnorm_le_spectralRadius (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic Tc).ne_zero).mp hμ))
  have hdet_nnnorm : ‖Tc.det‖₊ = ‖T.det‖₊ := by rw [hdet_map, Complex.nnNorm_real]
  rw [← hdet_nnnorm, Matrix.det_eq_prod_roots_charpoly Tc]
  exact (hprod_le Tc.charpoly.roots hmem).trans_eq (by rw [hcard])

/-- Determinant lower bound on spectral radius: if $n \ge 1$ and $|\det T| \ge 1$, then
$1 \le \varrho(T)$. -/
theorem one_le_spectralRadius_of_one_le_abs_det {n : ℕ} [NeZero n]
    {T : Matrix (Fin n) (Fin n) ℝ} (hdet : 1 ≤ |T.det|) :
    1 ≤ spectralRadius ℂ (T.map Complex.ofReal) := by
  have h1 : (1 : ℝ≥0∞) ≤ ((‖T.det‖₊ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (show (1 : ℝ) ≤ ‖T.det‖ by rwa [Real.norm_eq_abs])
  have hpow := h1.trans (nnnorm_det_le_pow_spectralRadius T)
  by_contra! hlt
  exact (le_trans hpow (pow_le_of_le_one zero_le hlt.le (NeZero.ne n))).not_gt hlt

/-- Strict determinant divergence criterion: if $|\det T| > 1$, then $1 < \varrho(T)$. -/
theorem one_lt_spectralRadius_of_one_lt_abs_det {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hdet : 1 < |T.det|) :
    1 < spectralRadius ℂ (T.map Complex.ofReal) := by
  have h1 : (1 : ℝ≥0∞) < ((‖T.det‖₊ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (show (1 : ℝ) < ‖T.det‖ by rwa [Real.norm_eq_abs])
  have hpow := h1.trans_le (nnnorm_det_le_pow_spectralRadius T)
  by_contra! hle
  exact (hpow.trans_le (by simpa only [one_pow] using pow_le_pow_left' hle n)).false

/-! ### 2. Contraction Bound vs. Spectral Radius and Symmetric Eigenvalue Analysis -/

/-- For $q \ge 0$ and $x_0 \neq x^\star$, the geometric majorant $q^k \|x_0 - x^\star\|$ converges
to $0$ as $k \to \infty$ if and only if $q < 1$. -/
theorem tendsto_geometric_error_bound_iff {n : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} (hx : x₀ ≠ x_star) :
    Tendsto (fun k : ℕ ↦ q ^ k * ‖x₀ - x_star‖) atTop (nhds 0) ↔ q < 1 := by
  have hpos : 0 < ‖x₀ - x_star‖ := norm_sub_pos_iff.mpr hx
  refine ⟨fun ht ↦ ?_, fun hlt ↦ ?_⟩
  · have hq0 : Tendsto (fun k : ℕ ↦ q ^ k) atTop (nhds 0) := by
      simpa only [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one, zero_mul] using
        ht.mul_const ‖x₀ - x_star‖⁻¹
    simpa only [Real.norm_of_nonneg hq] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hq0
  · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).mul_const _

/-- Submultiplicative norm contraction sufficiency: if $\|(I + \gamma A^T A)^{-1}\| \|I - \alpha A\|
< 1$, then $\|M_\gamma^{-1} N_\alpha\| < 1$ and $\varrho(M_\gamma^{-1} N_\alpha) < 1$. -/
theorem spectralRadius_stabIterMat_lt_one_of_norm_mul_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {α γ : ℝ} (h : ‖(stabPrecond A γ)⁻¹‖ * ‖1 - α • A‖ < 1) :
    ‖stabIterMat A α γ‖ < 1 ∧ spectralRadius ℂ ((stabIterMat A α γ).map Complex.ofReal) < 1 := by
  have hnorm : ‖stabIterMat A α γ‖ < 1 := by
    rw [stabIterMat_def, stabRem_def]; exact (norm_mul_le _ _).trans_lt h
  exact ⟨hnorm, spectralRadius_lt_one_of_l2_opNorm_lt_one hnorm⟩

private lemma l2_opNorm_diagonal_two (a b : ℝ) :
    ‖(Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)‖ = max |a| |b| := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [Real.norm_eq_abs]
  · exact max_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ![a, b] 0)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ![a, b] 1)
private lemma inv_diagonal_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
private lemma stabPrecond_diagonal_two (a b γ : ℝ) :
    stabPrecond (Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ) γ =
      Matrix.diagonal ![1 + γ * (a * a), 1 + γ * (b * b)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stabPrecond_def, Matrix.diagonal_mul_diagonal]
private lemma one_sub_smul_diagonal_two (a b α : ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - α • Matrix.diagonal ![a, b] =
      Matrix.diagonal ![1 - α * a, 1 - α * b] := by ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma mul_diagonal_two (a₁ b₁ a₂ b₂ : ℝ) :
    (Matrix.diagonal ![a₁, b₁] : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![a₂, b₂] =
      Matrix.diagonal ![a₁ * a₂, b₁ * b₂] := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Concrete $2 \times 2$ SPD witness $A = \mathrm{diag}(4, 1)$ at $\alpha = \gamma = 1$ showing
that $\|(I + \gamma A^T A)^{-1}\| \|I - \alpha A\| < 1$ is sufficient for convergence but not
necessary: $\|(I + A^T A)^{-1}\| \|I - A\| = 3 / 2 \ge 1$, while $\|M_1^{-1} N_1\| = 3 / 17 < 1$
and $\varrho(M_1^{-1} N_1) < 1$. -/
theorem rm31_sufficient_not_necessary_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    A.PosDef ∧ ‖stabIterMat A 1 1‖ < 1 ∧
      spectralRadius ℂ ((stabIterMat A 1 1).map Complex.ofReal) < 1 ∧
      ¬ (‖(stabPrecond A 1)⁻¹‖ * ‖1 - (1 : ℝ) • A‖ < 1) := by
  dsimp only; set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  have hpos : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hMinv : (stabPrecond A 1)⁻¹ = Matrix.diagonal ![(17 : ℝ)⁻¹, (2 : ℝ)⁻¹] := by
    rw [show stabPrecond A 1 = Matrix.diagonal ![17, 2] by
      simpa [A] using (stabPrecond_diagonal_two 4 1 1).trans (by norm_num)]
    exact inv_diagonal_two (by norm_num) (by norm_num)
  have hN : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • A = Matrix.diagonal ![-3, 0] := by
    simpa [A] using (one_sub_smul_diagonal_two 4 1 1).trans (by norm_num)
  have hIter_norm : ‖stabIterMat A 1 1‖ < 1 := by
    rw [stabIterMat_def, stabRem_def, hMinv, hN, mul_diagonal_two, l2_opNorm_diagonal_two]; norm_num
  have hprod_not_lt : ¬ (‖(stabPrecond A 1)⁻¹‖ * ‖1 - (1 : ℝ) • A‖ < 1) := by
    rw [hMinv, hN, l2_opNorm_diagonal_two, l2_opNorm_diagonal_two]; norm_num
  exact ⟨hpos, hIter_norm, spectralRadius_lt_one_of_l2_opNorm_lt_one hIter_norm, hprod_not_lt⟩

/-- For a symmetric matrix $A \in \mathbb{R}^{n \times n}$ ($n \ge 1$) and $\alpha \in \mathbb{R}$,
the Euclidean operator norm $\|I - \alpha A\|$ equals $\max_i |1 - \alpha \lambda_i|$. -/
theorem l2_opNorm_one_sub_smul_of_isSymm {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : A.IsSymm) (α : ℝ) :
    ‖1 - α • A‖ = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ |1 - α * (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues i|) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
  rw [hH.one_sub_smul_eq_conjStarAlgAut_diagonal α, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  simp only [RCLike.ofReal_real_eq_id, id_eq]; set f : Fin n → ℝ := fun i ↦ 1 - α * hH.eigenvalues i
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |f i|) :=
    (abs_nonneg (f 0)).trans (Finset.le_sup' (fun i ↦ |f i|) (Finset.mem_univ 0))
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hsup_nn).mpr fun i ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  · rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ i)
  · have hle := norm_le_pi_norm f i; rwa [Real.norm_eq_abs] at hle

/-- For a nonsingular symmetric matrix $A \in \mathbb{R}^{n \times n}$ ($n \ge 1$), the square of
its smallest singular value $\sigma_{n-1}(A)^2$ equals $\min_i \lambda_i(A)^2$. -/
theorem min_singularValue_sq_eq_inf_eigenvalues_sq {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) (hA : IsUnit A) :
    (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2 =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ ((Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues i) ^ 2) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hSymm; let U := hH.eigenvectorUnitary
  set eig : Fin n → ℝ := hH.eigenvalues
  have hspec : A = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal eig *
      star (U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [eig, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have heig_ne : ∀ i : Fin n, eig i ≠ 0 := fun i hi0 ↦ by
    have hdet_ne : A.det ≠ 0 := (A.isUnit_iff_isUnit_det.mp hA).ne_zero
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ i) hi0, mul_zero, zero_mul] at hdet_ne
    exact hdet_ne rfl
  have hAinv : A⁻¹ = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ (eig i)⁻¹) *
      star (U : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hd : Matrix.diagonal eig * Matrix.diagonal (fun i ↦ (eig i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (heig_ne i)]
      · simp [hij]
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix (Fin n) (Fin n) ℝ)) (U : Matrix (Fin n) (Fin n) ℝ),
      Unitary.star_mul_self_of_mem U.prop, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal eig), hd, Matrix.one_mul,
      Unitary.mul_star_self_of_mem U.prop]
  have hnorm_inv : ‖fun i : Fin n ↦ (eig i)⁻¹‖ =
      ((Matrix.toEuclideanLin A).singularValues (n - 1))⁻¹ := by
    rw [← Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hA, hAinv, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  set σMin := (Matrix.toEuclideanLin A).singularValues (n - 1)
  have hσ_pos : 0 < σMin := Matrix.singularValues_pred_pos_of_isUnit hA
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · have hi_le : |eig i|⁻¹ ≤ σMin⁻¹ := by
      rw [← abs_inv, ← hnorm_inv]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j ↦ (eig j)⁻¹) i
    have hle_abs : σMin ≤ |eig i| := (inv_le_inv₀ (abs_pos.mpr (heig_ne i)) hσ_pos).mp hi_le
    simpa only [sq_abs] using pow_le_pow_left₀ hσ_pos.le hle_abs 2
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ (eig i) ^ 2)
    have hi₀_pos : 0 < |eig i₀| := abs_pos.mpr (heig_ne i₀)
    have hnorm_le : σMin⁻¹ ≤ |eig i₀|⁻¹ := by
      rw [← hnorm_inv]
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hi₀_pos.le)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_inv]
      exact inv_anti₀ hi₀_pos
        (sq_le_sq.mp (hi₀.symm.trans_le (Finset.inf'_le (fun j ↦ (eig j) ^ 2) (Finset.mem_univ i))))
    rw [hi₀, ← sq_abs]
    exact pow_le_pow_left₀ hi₀_pos.le ((inv_le_inv₀ hσ_pos hi₀_pos).mp hnorm_le) 2

/-- Eigenvalue interval characterization of the contraction condition
$\frac{\kappa}{1 + \gamma \sigma_{n-1}^2} \|I - \alpha A\| < 1$ for nonsingular symmetric
$A \in \mathbb{R}^{n \times n}$ ($n \ge 1$), $\kappa > 0$, and $\gamma > 0$. -/
theorem symmetric_contraction_bound_iff_eigenvalues {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) (hA : IsUnit A)
    {κ : ℝ} (hκ : 0 < κ) {γ : ℝ} (hγ : 0 < γ) (α : ℝ) :
    let eig := (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues
    let σMin := (Matrix.toEuclideanLin A).singularValues (n - 1)
    let eigMinSq := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (eig i) ^ 2)
    (κ / (1 + γ * σMin ^ 2)) * ‖1 - α • A‖ < 1 ↔
      ∀ i : Fin n,
        1 - (1 + γ * eigMinSq) / κ < α * eig i ∧ α * eig i < 1 + (1 + γ * eigMinSq) / κ := by
  dsimp only
  set eig := (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues
  set σMin := (Matrix.toEuclideanLin A).singularValues (n - 1)
  have hden_pos : 0 < 1 + γ * σMin ^ 2 :=
    add_pos zero_lt_one (mul_pos hγ (sq_pos_of_pos (Matrix.singularValues_pred_pos_of_isUnit hA)))
  rw [div_mul_eq_mul_div, div_lt_one hden_pos, ← lt_div_iff₀' hκ,
    min_singularValue_sq_eq_inf_eigenvalues_sq hSymm hA,
    l2_opNorm_one_sub_smul_of_isSymm hSymm α, Finset.sup'_lt_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · obtain ⟨hl, hu⟩ := abs_lt.mp (h i (Finset.mem_univ i)); exact ⟨by linarith, by linarith⟩
  · obtain ⟨hl, hu⟩ := h i; exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Full-SVD specialization of `symmetric_contraction_bound_iff_eigenvalues` for nonsingular
symmetric $A \in \mathbb{R}^{n \times n}$ ($n \ge 1$) with full SVD $D$ and $\gamma > 0$. -/
theorem symmetric_contraction_bound_iff_eigenvalues_fullSVD {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) (hA : IsUnit A)
    {D : Matrix.FullSVD n n} (hSVD : D.IsFullSVD A) {γ : ℝ} (hγ : 0 < γ) (α : ℝ) :
    let eig := (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues
    let σMin := (Matrix.toEuclideanLin A).singularValues (n - 1)
    let eigMinSq := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (eig i) ^ 2)
    (D.V.l2CondNumber / (1 + γ * σMin ^ 2)) * ‖1 - α • A‖ < 1 ↔
      ∀ i : Fin n,
        1 - (1 + γ * eigMinSq) / D.V.l2CondNumber < α * eig i ∧
          α * eig i < 1 + (1 + γ * eigMinSq) / D.V.l2CondNumber := by
  have hVu : D.V ∈ Matrix.unitaryGroup (Fin n) ℝ := Matrix.mem_unitaryGroup_iff.mpr <| by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hSVD.2.1
  exact symmetric_contraction_bound_iff_eigenvalues hSymm hA
    (by rw [Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup hVu]; exact zero_lt_one) hγ α

/-- Threshold equivalence $1 - \frac{1 + \gamma \mu^2}{\kappa} < 0 \iff
\frac{\kappa - 1}{\mu^2} < \gamma$ for $\kappa > 0$ and $\mu \neq 0$, characterizing when the
lower endpoint of the admissible $\alpha \lambda_i$ interval becomes negative. -/
theorem one_sub_div_lt_zero_iff {κ : ℝ} (hκ : 0 < κ) {eigMin : ℝ} (heig : eigMin ≠ 0) (γ : ℝ) :
    1 - (1 + γ * eigMin ^ 2) / κ < 0 ↔ (κ - 1) / eigMin ^ 2 < γ := by
  rw [sub_lt_zero, one_lt_div hκ, div_lt_iff₀ (sq_pos_of_ne_zero heig)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For any orthogonal matrix $V \in O(n)$ ($n \ge 1$), $\kappa_2(V) = 1$, so
$(\kappa_2(V) - 1) / \mu^2 = 0$ and $1 - (1 + \gamma \mu^2) / \kappa_2(V) < 0$ holds for every
$\gamma > 0$ and $\mu \neq 0$. -/
theorem orthogonal_cond_sub_one_div_eq_zero {n : ℕ} [NeZero n]
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {eigMin : ℝ} (heig : eigMin ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    V.l2CondNumber = 1 ∧ (V.l2CondNumber - 1) / eigMin ^ 2 = 0 ∧
      1 - (1 + γ * eigMin ^ 2) / V.l2CondNumber < 0 := by
  have hVu : V ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  have hcond : V.l2CondNumber = 1 := Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup hVu
  have hdiv0 : (V.l2CondNumber - 1) / eigMin ^ 2 = 0 := by rw [hcond, sub_self, zero_div]
  have hlt : 1 - (1 + γ * eigMin ^ 2) / V.l2CondNumber < 0 := by
    rw [(one_sub_div_lt_zero_iff (by rw [hcond]; exact zero_lt_one) heig γ), hdiv0]; exact hγ
  exact ⟨hcond, hdiv0, hlt⟩

private lemma diag_mem_spectrum_complex {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    (d i : ℂ) ∈ spectrum ℂ ((Matrix.diagonal d).map Complex.ofReal) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdiag : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (d i : ℂ) -
      (Matrix.diagonal d).map Complex.ofReal) =
      Matrix.diagonal (fun j : Fin n ↦ (d i : ℂ) - (d j : ℂ)) := by
    ext r s; by_cases hrs : r = s
    · subst hrs; simp [Matrix.algebraMap_eq_diagonal]
    · simp [Matrix.algebraMap_eq_diagonal, hrs]
  rw [hdiag, Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

/-- Concrete $2 \times 2$ indefinite symmetric witness $A = \mathrm{diag}(1, -2)$ demonstrating
sign-independent stabilization: for **every** constant stepsize $\alpha \in \mathbb{R}$, standard
gradient has $\varrho(I - \alpha A) \ge 1$, whereas at $\alpha = 1$ (opposite in sign to
eigenvalue $-2$) and $\gamma = 1$, stabilized gradient has $\|M_1^{-1} N_1\| = 3 / 5 < 1$ and
converges globally to `exactSol A b` for all $b$ and $x_0$. -/
theorem indefinite_symm_gradient_diverges_stabGrad_converges :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]
    A.IsSymm ∧ IsUnit A ∧ A 0 0 = 1 ∧ A 1 1 = -2 ∧
      (∀ α : ℝ, 1 ≤ spectralRadius ℂ ((1 - α • A).map Complex.ofReal)) ∧
      ‖stabIterMat A 1 1‖ = 3 / 5 ∧
      (∀ b x₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (stabGradIter A b (fun _ ↦ 1) 1 x₀) atTop (nhds (exactSol A b))) := by
  dsimp only; set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]
  have hSymm : A.IsSymm := Matrix.diagonal_transpose _
  have hUnit : IsUnit A := by
    rw [A.isUnit_iff_isUnit_det]; simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hdiv : ∀ α : ℝ, 1 ≤ spectralRadius ℂ ((1 - α • A).map Complex.ofReal) := fun α ↦ by
    have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) - α • A = Matrix.diagonal ![1 - α, 1 + 2 * α] := by
      simpa [A, sub_neg_eq_add, mul_comm] using one_sub_smul_diagonal_two 1 (-2) α
    rw [hdiag]; rcases le_or_gt α 0 with hα | hα
    · refine (?_ : (1 : ℝ≥0∞) ≤ _).trans
        (nnnorm_le_spectralRadius (diag_mem_spectrum_complex ![1 - α, 1 + 2 * α] 0))
      exact_mod_cast (show (1 : ℝ) ≤ ‖((1 - α : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
    · refine (?_ : (1 : ℝ≥0∞) ≤ _).trans
        (nnnorm_le_spectralRadius (diag_mem_spectrum_complex ![1 - α, 1 + 2 * α] 1))
      exact_mod_cast (show (1 : ℝ) ≤ ‖((1 + 2 * α : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
  have hMinv : (stabPrecond A 1)⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹, (5 : ℝ)⁻¹] := by
    rw [show stabPrecond A 1 = Matrix.diagonal ![2, 5] by
      simpa [A] using (stabPrecond_diagonal_two 1 (-2) 1).trans (by norm_num)]
    exact inv_diagonal_two (by norm_num) (by norm_num)
  have hN : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • A = Matrix.diagonal ![0, 3] := by
    simpa [A] using (one_sub_smul_diagonal_two 1 (-2) 1).trans (by norm_num)
  have hnorm : ‖stabIterMat A 1 1‖ = 3 / 5 := by
    rw [stabIterMat_def, stabRem_def, hMinv, hN, mul_diagonal_two, l2_opNorm_diagonal_two]; norm_num
  have hrho : spectralRadius ℂ ((stabIterMat A 1 1).map Complex.ofReal) < 1 :=
    spectralRadius_lt_one_of_l2_opNorm_lt_one (by rw [hnorm]; norm_num)
  exact ⟨hSymm, hUnit, by simp [A], by simp [A], hdiv, hnorm, fun b x₀ ↦
    (forall_tendsto_stabGradIter_const_iff_spectralRadius_lt_one hUnit b 1 zero_lt_one).mpr
      hrho x₀⟩

/-! ### 3. Relative Residual Stopping Criterion and Stabilized Gradient Solver -/

/-- Relative Euclidean residual ratio $\|b - A x\| / \|b - A x_0\|$ relative to $x_0$. -/
noncomputable def relResidualRatio {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖A.linearResidual b x‖ / ‖A.linearResidual b x₀‖
/-- Definitional expansion of `relResidualRatio`. -/
theorem relResidualRatio_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ x : EuclideanSpace ℝ (Fin n)) :
    relResidualRatio A b x₀ x = ‖A.linearResidual b x‖ / ‖A.linearResidual b x₀‖ := by rfl
/-- The relative residual ratio is always nonnegative. -/
theorem relResidualRatio_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ x : EuclideanSpace ℝ (Fin n)) : 0 ≤ relResidualRatio A b x₀ x :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- When $A$ is nonsingular, `relResidualRatio` vanishes at `exactSol A b`. -/
@[simp, grind =] theorem relResidualRatio_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b x₀ : EuclideanSpace ℝ (Fin n)) :
    relResidualRatio A b x₀ (exactSol A b) = 0 := by
  rw [relResidualRatio_def, linearResidual_exactSol hA, norm_zero, zero_div]
/-- When $A x_0 \neq b$, `relResidualRatio` at $x = x_0$ equals $1$. -/
@[simp, grind =] theorem relResidualRatio_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ : EuclideanSpace ℝ (Fin n)} (hr₀ : A.linearResidual b x₀ ≠ 0) :
    relResidualRatio A b x₀ x₀ = 1 := by
  rw [relResidualRatio_def, div_self (norm_ne_zero_iff.mpr hr₀)]

/-- Bounded `while`-loop kernel for the stabilized gradient solver: while
$\varepsilon \|r_0\| \le \|A x - b\|$ and $k \le k_{\max}$, advances
$(x, k) \mapsto (\mathrm{stabGradStep}(A, b, \alpha, \gamma, x), k + 1)$. -/
noncomputable def sgAlgorithmLoop {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (r₀Norm ε : ℝ) (kMax : ℕ) (γ α : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × ℕ → EuclideanSpace ℝ (Fin n) × ℕ
  | 0, state => state
  | fuel + 1, (x, k) =>
      if ε * r₀Norm ≤ ‖A.toEuclideanLin x - b‖ ∧ k ≤ kMax then
        sgAlgorithmLoop A b r₀Norm ε kMax γ α fuel (stabGradStep A b α γ x, k + 1)
      else (x, k)
/-- Full execution of the stabilized gradient solver starting at $(x_0, 0)$ with initial residual
$r_0 = A x_0 - b$, tolerance $\varepsilon$, and cap $k_{\max}$, returning `(x, k)`. -/
noncomputable def sgAlgorithmRun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℕ :=
  sgAlgorithmLoop A b ‖A.toEuclideanLin x₀ - b‖ ε kMax γ α (kMax + 1) (x₀, 0)
/-- Definitional expansion of `sgAlgorithmRun`. -/
theorem sgAlgorithmRun_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) :
    sgAlgorithmRun A b x₀ ε kMax γ α =
      sgAlgorithmLoop A b ‖A.toEuclideanLin x₀ - b‖ ε kMax γ α (kMax + 1) (x₀, 0) := by rfl
/-- Approximate solution vector returned by the stabilized gradient solver. -/
noncomputable def sgAlgorithm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (sgAlgorithmRun A b x₀ ε kMax γ α).1
/-- Definitional expansion of `sgAlgorithm`. -/
theorem sgAlgorithm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) :
    sgAlgorithm A b x₀ ε kMax γ α = (sgAlgorithmRun A b x₀ ε kMax γ α).1 := by rfl
/-- Number of stabilized gradient steps executed by `sgAlgorithmRun` before termination. -/
noncomputable def sgAlgorithmSteps {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) : ℕ :=
  (sgAlgorithmRun A b x₀ ε kMax γ α).2
/-- Definitional expansion of `sgAlgorithmSteps`. -/
theorem sgAlgorithmSteps_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) :
    sgAlgorithmSteps A b x₀ ε kMax γ α = (sgAlgorithmRun A b x₀ ε kMax γ α).2 := by rfl

private lemma norm_toEuclideanLin_sub_eq_norm_linearResidual {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x - b‖ = ‖A.linearResidual b x‖ := by
  rw [Matrix.linearResidual_def, norm_sub_rev]
private lemma sgAlgorithmLoop_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (r₀Norm ε : ℝ) (kMax : ℕ) (γ α : ℝ) :
    ∀ (fuel k : ℕ), k + fuel = kMax + 1 →
      let out := sgAlgorithmLoop A b r₀Norm ε kMax γ α fuel
        (stabGradIter A b (fun _ ↦ α) γ x₀ k, k)
      out.1 = stabGradIter A b (fun _ ↦ α) γ x₀ out.2 ∧
        k ≤ out.2 ∧ out.2 ≤ kMax + 1 ∧
        (‖A.toEuclideanLin out.1 - b‖ < ε * r₀Norm ∨ out.2 = kMax + 1) ∧
        (∀ j : ℕ, k ≤ j → j < out.2 →
          ε * r₀Norm ≤ ‖A.toEuclideanLin (stabGradIter A b (fun _ ↦ α) γ x₀ j) - b‖) := by
  intro fuel; induction fuel with
  | zero =>
    intro k hk; have hk_eq : k = kMax + 1 := by omega
    exact ⟨rfl, le_rfl, hk_eq.le, Or.inr hk_eq,
      fun j hkj hjk ↦ (lt_irrefl _ (hkj.trans_lt hjk)).elim⟩
  | succ fuel ih =>
    intro k hk; have hk_le : k ≤ kMax := by omega
    dsimp only [sgAlgorithmLoop]; split_ifs with hcond
    · rw [← stabGradIter_succ A b (fun _ ↦ α) γ x₀ k]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (k + 1) (by omega)
      refine ⟨h1, by omega, h3, h4, fun j hkj hjk ↦ ?_⟩
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact hcond.1
      · exact h5 j (by omega) hjk
    · have hlt : ‖A.toEuclideanLin (stabGradIter A b (fun _ ↦ α) γ x₀ k) - b‖ < ε * r₀Norm := by
        by_contra! hge; exact hcond ⟨hge, hk_le⟩
      exact ⟨rfl, le_rfl, by omega, Or.inl hlt,
        fun j hkj hjk ↦ (lt_irrefl _ (hkj.trans_lt hjk)).elim⟩
private lemma sgAlgorithmRun_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) :
    sgAlgorithm A b x₀ ε kMax γ α =
      stabGradIter A b (fun _ ↦ α) γ x₀ (sgAlgorithmSteps A b x₀ ε kMax γ α) ∧
      sgAlgorithmSteps A b x₀ ε kMax γ α ≤ kMax + 1 ∧
      (‖A.toEuclideanLin (sgAlgorithm A b x₀ ε kMax γ α) - b‖ <
          ε * ‖A.toEuclideanLin x₀ - b‖ ∨
        sgAlgorithmSteps A b x₀ ε kMax γ α = kMax + 1) ∧
      (∀ j : ℕ, j < sgAlgorithmSteps A b x₀ ε kMax γ α →
        ε * ‖A.toEuclideanLin x₀ - b‖ ≤
          ‖A.toEuclideanLin (stabGradIter A b (fun _ ↦ α) γ x₀ j) - b‖) := by
  have h := sgAlgorithmLoop_spec A b x₀ ‖A.toEuclideanLin x₀ - b‖ ε kMax γ α
    (kMax + 1) 0 (Nat.zero_add (kMax + 1))
  dsimp only at h; rw [stabGradIter_zero] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, fun j hj ↦ h.2.2.2.2 j (Nat.zero_le j) hj⟩

/-- The vector returned by `sgAlgorithm` equals the `sgAlgorithmSteps`-th constant-stepsize
stabilized gradient iterate `stabGradIter`. -/
theorem sgAlgorithm_eq_stabGradIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) :
    sgAlgorithm A b x₀ ε kMax γ α =
      stabGradIter A b (fun _ ↦ α) γ x₀ (sgAlgorithmSteps A b x₀ ε kMax γ α) :=
  (sgAlgorithmRun_spec A b x₀ ε kMax γ α).1
/-- `sgAlgorithmSteps` performs at most $k_{\max} + 1$ stabilized gradient steps. -/
theorem sgAlgorithmSteps_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) :
    sgAlgorithmSteps A b x₀ ε kMax γ α ≤ kMax + 1 :=
  (sgAlgorithmRun_spec A b x₀ ε kMax γ α).2.1
/-- Termination dichotomy for `sgAlgorithm`: either $\|b - A x\| < \varepsilon \|b - A x_0\|$ or
all $k_{\max} + 1$ allowed loop steps were exhausted. -/
theorem sgAlgorithm_outcome {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) :
    ‖A.linearResidual b (sgAlgorithm A b x₀ ε kMax γ α)‖ < ε * ‖A.linearResidual b x₀‖ ∨
      sgAlgorithmSteps A b x₀ ε kMax γ α = kMax + 1 := by
  have hout := (sgAlgorithmRun_spec A b x₀ ε kMax γ α).2.2.1
  rwa [norm_toEuclideanLin_sub_eq_norm_linearResidual A b (sgAlgorithm A b x₀ ε kMax γ α),
    norm_toEuclideanLin_sub_eq_norm_linearResidual A b x₀] at hout
/-- Minimality of `sgAlgorithmSteps`: every earlier iterate $0 \le j < \mathrm{sgAlgorithmSteps}$
satisfied $\varepsilon \|b - A x_0\| \le \|b - A x_\gamma^{[j]}\|$. -/
theorem le_norm_linearResidual_of_lt_sgAlgorithmSteps {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (kMax : ℕ) (γ α : ℝ) {j : ℕ}
    (hj : j < sgAlgorithmSteps A b x₀ ε kMax γ α) :
    ε * ‖A.linearResidual b x₀‖ ≤
      ‖A.linearResidual b (stabGradIter A b (fun _ ↦ α) γ x₀ j)‖ := by
  have hprev := (sgAlgorithmRun_spec A b x₀ ε kMax γ α).2.2.2 j hj
  rwa [norm_toEuclideanLin_sub_eq_norm_linearResidual A b x₀,
    norm_toEuclideanLin_sub_eq_norm_linearResidual A b _] at hprev
/-- Whenever `sgAlgorithmSteps ≤ kMax` and $A x_0 \neq b$, the returned iterate satisfies
`relResidualRatio < ε`. -/
theorem relResidualRatio_sgAlgorithm_lt_of_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} {kMax : ℕ} {γ α : ℝ}
    (hk : sgAlgorithmSteps A b x₀ ε kMax γ α ≤ kMax) (hr₀ : A.linearResidual b x₀ ≠ 0) :
    relResidualRatio A b x₀ (sgAlgorithm A b x₀ ε kMax γ α) < ε := by
  rcases sgAlgorithm_outcome A b x₀ ε kMax γ α with hlt | heq
  · rw [relResidualRatio_def, div_lt_iff₀ (norm_pos_iff.mpr hr₀)]; exact hlt
  · omega
/-- Whenever `sgAlgorithmSteps ≤ kMax` and $A x_0 \neq b$, the returned iterate satisfies
`relResidualRatio ≤ ε`. -/
theorem relResidualRatio_sgAlgorithm_le_of_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} {kMax : ℕ} {γ α : ℝ}
    (hk : sgAlgorithmSteps A b x₀ ε kMax γ α ≤ kMax) (hr₀ : A.linearResidual b x₀ ≠ 0) :
    relResidualRatio A b x₀ (sgAlgorithm A b x₀ ε kMax γ α) ≤ ε :=
  (relResidualRatio_sgAlgorithm_lt_of_le hk hr₀).le
/-- For any tolerance $\varepsilon \le 1$, `sgAlgorithmRun` executes at least one iteration step. -/
theorem one_le_sgAlgorithmSteps {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε1 : ε ≤ 1) (kMax : ℕ) (γ α : ℝ) :
    1 ≤ sgAlgorithmSteps A b x₀ ε kMax γ α := by
  have hcond : ε * ‖A.toEuclideanLin x₀ - b‖ ≤ ‖A.toEuclideanLin x₀ - b‖ ∧ 0 ≤ kMax :=
    ⟨by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hε1 (norm_nonneg (A.toEuclideanLin x₀ - b)), Nat.zero_le kMax⟩
  rw [sgAlgorithmSteps_def, sgAlgorithmRun_def, sgAlgorithmLoop,
    ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
  have hspec := sgAlgorithmLoop_spec A b x₀ ‖A.toEuclideanLin x₀ - b‖ ε kMax γ α kMax 1 (by omega)
  dsimp only at hspec; rw [stabGradIter_succ, stabGradIter_zero] at hspec; exact hspec.2.1
/-- Conversely, when $\varepsilon > 1$ and $A x_0 \neq b$, `sgAlgorithmRun` halts immediately at
$0$ steps because $\|r_0\| < \varepsilon \|r_0\|$. -/
theorem sgAlgorithmSteps_eq_zero_of_one_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 1 < ε) (hr₀ : A.linearResidual b x₀ ≠ 0)
    (kMax : ℕ) (γ α : ℝ) : sgAlgorithmSteps A b x₀ ε kMax γ α = 0 := by
  have hpos : 0 < ‖A.toEuclideanLin x₀ - b‖ := by
    rw [norm_toEuclideanLin_sub_eq_norm_linearResidual]; exact norm_pos_iff.mpr hr₀
  have hnot : ¬ (ε * ‖A.toEuclideanLin x₀ - b‖ ≤ ‖A.toEuclideanLin x₀ - b‖ ∧ 0 ≤ kMax) := by
    rintro ⟨hle, -⟩
    exact hle.not_gt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hε hpos)
  rw [sgAlgorithmSteps_def, sgAlgorithmRun_def, sgAlgorithmLoop,
    ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

/-- Finite-step termination under iterate convergence: if $A$ is nonsingular, $\varepsilon > 0$,
$A x_0 \neq b$, and `stabGradIter` converges to `exactSol A b`, then there exists $K \in \mathbb{N}$
such that for all $k_{\max} \ge K$, the solver halts within at most $k_{\max}$ steps and satisfies
`relResidualRatio ≤ ε`. -/
theorem exists_kMax_relResidualRatio_sgAlgorithm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {b x₀ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (hr₀ : A.linearResidual b x₀ ≠ 0) {γ α : ℝ}
    (hconv : Tendsto (stabGradIter A b (fun _ ↦ α) γ x₀) atTop (nhds (exactSol A b))) :
    ∃ K : ℕ, ∀ kMax ≥ K,
      sgAlgorithmSteps A b x₀ ε kMax γ α ≤ kMax ∧
        relResidualRatio A b x₀ (sgAlgorithm A b x₀ ε kMax γ α) ≤ ε := by
  have hnorm_zero : Tendsto
      (fun k : ℕ ↦ ‖A.linearResidual b (stabGradIter A b (fun _ ↦ α) γ x₀ k)‖) atTop (nhds 0) := by
    have herr : Tendsto (fun k : ℕ ↦ ‖A‖ * ‖stabGradIter A b (fun _ ↦ α) γ x₀ k - exactSol A b‖)
        atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hconv).const_mul ‖A‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [linearResidual_eq_toEuclideanLin_exactSol_sub hA]
    exact (norm_toEuclideanLin_le A _).trans_eq (congrArg (‖A‖ * ·) (norm_sub_rev (exactSol A b) _))
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hnorm_zero.eventually (gt_mem_nhds (mul_pos hε (norm_pos_iff.mpr hr₀))))
  refine ⟨K, fun kMax hkMax ↦ ?_⟩
  have hsteps_le_K : sgAlgorithmSteps A b x₀ ε kMax γ α ≤ K := by
    by_contra! hlt
    exact (hK K le_rfl).not_ge
      (le_norm_linearResidual_of_lt_sgAlgorithmSteps A b x₀ ε kMax γ α hlt)
  have hsteps_le : sgAlgorithmSteps A b x₀ ε kMax γ α ≤ kMax := hsteps_le_K.trans hkMax
  exact ⟨hsteps_le, relResidualRatio_sgAlgorithm_le_of_lt hsteps_le hr₀⟩
/-- Standard-tolerance refinement of `exists_kMax_relResidualRatio_sgAlgorithm_le`: when
$0 < \varepsilon \le 1$, for all $k_{\max} \ge K$ the solver executes at least $1$ and at most
$k_{\max}$ steps and satisfies `relResidualRatio ≤ ε`. -/
theorem exists_kMax_one_le_steps_and_relResidualRatio_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {b x₀ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr₀ : A.linearResidual b x₀ ≠ 0) {γ α : ℝ}
    (hconv : Tendsto (stabGradIter A b (fun _ ↦ α) γ x₀) atTop (nhds (exactSol A b))) :
    ∃ K : ℕ, ∀ kMax ≥ K,
      1 ≤ sgAlgorithmSteps A b x₀ ε kMax γ α ∧
        sgAlgorithmSteps A b x₀ ε kMax γ α ≤ kMax ∧
        relResidualRatio A b x₀ (sgAlgorithm A b x₀ ε kMax γ α) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_kMax_relResidualRatio_sgAlgorithm_le hA hε hr₀ hconv
  exact ⟨K, fun kMax hkMax ↦ ⟨one_le_sgAlgorithmSteps A b x₀ hε1 kMax γ α, hK kMax hkMax⟩⟩
/-- Relative-error stopping guarantee: if `seq` tends to $x^\star \neq 0$, then eventually
$\|x^\star - \mathrm{seq}\,k\| / \|x^\star\| < \varepsilon$ for any $\varepsilon > 0$. -/
theorem exists_step_relError_lt_of_tendsto {n : ℕ} {x_star : EuclideanSpace ℝ (Fin n)}
    {seq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : x_star ≠ 0)
    (hconv : Tendsto seq atTop (nhds x_star)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ‖x_star - seq k‖ / ‖x_star‖ < ε := by
  have hx_pos : 0 < ‖x_star‖ := norm_pos_iff.mpr hx
  have hnorm : Tendsto (fun k : ℕ ↦ ‖x_star - seq k‖) atTop (nhds 0) := by
    simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hconv
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hnorm.eventually (gt_mem_nhds (mul_pos hε hx_pos)))
  exact ⟨K, fun k hk ↦ (div_lt_iff₀ hx_pos).mpr (hK k hk)⟩
/-- Absolute-residual stopping guarantee: if $A$ is nonsingular and `seq` tends to `exactSol A b`,
then eventually $\|b - A(\mathrm{seq}\,k)\| \le \varepsilon$ for any $\varepsilon > 0$. -/
theorem exists_step_norm_linearResidual_le_of_tendsto {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {b : EuclideanSpace ℝ (Fin n)} {seq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hconv : Tendsto seq atTop (nhds (exactSol A b))) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ‖A.linearResidual b (seq k)‖ ≤ ε := by
  have hnorm_zero : Tendsto (fun k : ℕ ↦ ‖A.linearResidual b (seq k)‖) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hconv).const_mul ‖A‖)
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [linearResidual_eq_toEuclideanLin_exactSol_sub hA]
    exact (norm_toEuclideanLin_le A _).trans_eq (congrArg (‖A‖ * ·) (norm_sub_rev (exactSol A b) _))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hnorm_zero.eventually (gt_mem_nhds hε))
  exact ⟨K, fun k hk ↦ (hK k hk).le⟩

end Papers.arxiv_2506_00702
