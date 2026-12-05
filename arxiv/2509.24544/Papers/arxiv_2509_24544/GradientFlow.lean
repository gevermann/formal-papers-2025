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

public import Papers.arxiv_2509_24544.Defs
public import Papers.arxiv_2509_24544.MatrixOperator
public import Papers.arxiv_2509_24544.WassersteinProps

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Nonlinear and Linearized Gradient Flows and the Limiting Gaussian Process $G_t$

Formalizes Subsection 2.2, Appendix A, and Appendix A.1 of Mosig, Agazzi, and Trevisan
(`arXiv:2509.24544v1`):
1. **Empirical risk and dataset Jacobian**: `empiricalRisk`, `datasetJacobianMatrix`,
   `empiricalRiskGrad`, Gram factorization `Jᵀ * J = empiricalNTKMatrix`, and `HasFDerivAt`.
2. **Nonlinear gradient flow (`\eqref{pre_eq1}`)**: global forward existence, uniqueness,
   residual monotonicity, initialization continuity/measurability, and network ODEs (`paramFlow`).
3. **Linearized network and flow (`\eqref{eq1}` & `\label{ap:eq1}`)**: `linearizedNet`,
   `linearizedNetVec`, `linParamFlow`, closed forms, ODEs, uniqueness, decay, and $t \to \infty$.
4. **Limiting Gaussian process $G_t$ (`\eqref{characterization}` & `\label{ap:sub:proofGt}`)**:
   `gpMean`, `gpTrainMean`, `nngpTestVec`, `gpCov`, `gpTrainCov`, PSD verification, pathwise
   realization `(gpTrainSample, gpTestSample)` on `gpJointInitLaw`, and exact marginal laws.

## Source correspondence & errata
- `versione_finale.tex` (`arXiv:2509.24544v1`): Subsection 2.2,
  Appendix A, and Appendix A.1.
- None in this module (in `\eqref{eq1:soltest}` at line 578, `f(x; \theta_0) - y` prints the
  training residual `f(\mathcal{X}; \theta_0) - y`, matching `\eqref{eq1:soltest_a}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Set Topology WithLp
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_24544

/-! ### 1. Empirical Risk, Dataset Jacobian, and Risk Gradient -/
section EmpiricalRisk
variable {n₀ n₁ n : ℕ}

/-- Mean-squared-error empirical risk $\frac{1}{2} \|f(\mathcal{X}; \theta) - y\|_2^2$. -/
noncomputable def empiricalRisk (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ : ParamSpace n₀ n₁) : ℝ :=
  (1 / 2 : ℝ) * ‖shallowNetVec Φ 𝒳 θ - y‖ ^ 2
/-- Dataset Jacobian matrix $\nabla_\theta f(\mathcal{X}; \theta) \in \mathbb{R}^{N \times n}$. -/
noncomputable def datasetJacobianMatrix (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : Matrix (ParamIdx n₀ n₁) (Fin n) ℝ :=
  Matrix.of fun idx i ↦ (shallowNetGrad Φ Φ' (𝒳 i) θ).ofLp idx
/-- Empirical risk gradient $\sum_{i=1}^n (f(x_i; \theta) - y_i) \nabla_\theta f(x_i; \theta)$. -/
noncomputable def empiricalRiskGrad (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ : ParamSpace n₀ n₁) : ParamSpace n₀ n₁ :=
  ∑ i : Fin n, (shallowNet Φ (𝒳 i) θ - y.ofLp i) • shallowNetGrad Φ Φ' (𝒳 i) θ
theorem empiricalRisk_def (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ : ParamSpace n₀ n₁) :
    empiricalRisk Φ 𝒳 y θ = (1 / 2 : ℝ) * ‖shallowNetVec Φ 𝒳 θ - y‖ ^ 2 := by rfl
theorem datasetJacobianMatrix_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : datasetJacobianMatrix Φ Φ' 𝒳 θ =
      Matrix.of fun idx i ↦ (shallowNetGrad Φ Φ' (𝒳 i) θ).ofLp idx := by rfl
theorem empiricalRiskGrad_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ : ParamSpace n₀ n₁) : empiricalRiskGrad Φ Φ' 𝒳 y θ =
      ∑ i : Fin n, (shallowNet Φ (𝒳 i) θ - y.ofLp i) • shallowNetGrad Φ Φ' (𝒳 i) θ := by rfl
@[simp] theorem datasetJacobianMatrix_apply (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁)
    (idx : ParamIdx n₀ n₁) (i : Fin n) :
    datasetJacobianMatrix Φ Φ' 𝒳 θ idx i = (shallowNetGrad Φ Φ' (𝒳 i) θ).ofLp idx := by rfl
/-- Linear combination expansion of `Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ)`. -/
theorem toEuclideanLin_datasetJacobianMatrix (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁)
    (v : EuclideanSpace ℝ (Fin n)) : Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ) v =
      ∑ i : Fin n, v.ofLp i • shallowNetGrad Φ Φ' (𝒳 i) θ := by
  ext idx; rw [WithLp.ofLp_sum]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    datasetJacobianMatrix_apply, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
/-- Coordinate action of `(datasetJacobianMatrix Φ Φ' 𝒳 θ)ᵀ` via parameter inner products. -/
theorem toEuclideanLin_datasetJacobianMatrix_transpose (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁)
    (η : ParamSpace n₀ n₁) (i : Fin n) :
    (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ)ᵀ η).ofLp i =
      ⟪shallowNetGrad Φ Φ' (𝒳 i) θ, η⟫ := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, datasetJacobianMatrix_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  exact Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
/-- Gram factorization `Jᵀ * J = empiricalNTKMatrix Φ Φ' 𝒳 θ`. -/
theorem datasetJacobianMatrix_transpose_mul_self (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    (datasetJacobianMatrix Φ Φ' 𝒳 θ)ᵀ * datasetJacobianMatrix Φ Φ' 𝒳 θ =
      empiricalNTKMatrix Φ Φ' 𝒳 θ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, datasetJacobianMatrix_apply,
    empiricalNTKMatrix_apply, empiricalNTK_def, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  exact Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
/-- Matrix-vector form of `empiricalRiskGrad` via `datasetJacobianMatrix`. -/
theorem empiricalRiskGrad_eq_toEuclideanLin (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ : ParamSpace n₀ n₁) : empiricalRiskGrad Φ Φ' 𝒳 y θ =
      Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ) (shallowNetVec Φ 𝒳 θ - y) := by
  rw [toEuclideanLin_datasetJacobianMatrix, empiricalRiskGrad_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp
/-- Vector-valued Fréchet derivative of `θ ↦ shallowNetVec Φ 𝒳 θ` on `ParamSpace n₀ n₁`. -/
theorem hasFDerivAt_shallowNetVec {Φ Φ' : ℝ → ℝ} (hΦ : ∀ z, HasDerivAt Φ (Φ' z) z)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    HasFDerivAt (shallowNetVec Φ 𝒳)
      (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ)ᵀ).toContinuousLinearMap θ := by
  have hpi : HasFDerivAt (fun θ' : ParamSpace n₀ n₁ ↦ fun i : Fin n ↦ shallowNet Φ (𝒳 i) θ')
      (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (shallowNetGrad Φ Φ' (𝒳 i) θ)) θ :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_shallowNet hΦ (𝒳 i) θ
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp θ hpi
  rw [show ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap ∘
      fun θ' : ParamSpace n₀ n₁ ↦ fun i : Fin n ↦ shallowNet Φ (𝒳 i) θ') = shallowNetVec Φ 𝒳 by
    funext θ'; ext i; simp] at hcomp
  exact hcomp.congr_fderiv (by ext η j; simp [toEuclideanLin_datasetJacobianMatrix_transpose])
/-- Fréchet differentiability of `empiricalRisk Φ 𝒳 y` with gradient `empiricalRiskGrad`. -/
theorem hasFDerivAt_empiricalRisk {Φ Φ' : ℝ → ℝ} (hΦ : ∀ z, HasDerivAt Φ (Φ' z) z)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ : ParamSpace n₀ n₁) :
    HasFDerivAt (empiricalRisk Φ 𝒳 y) (innerSL ℝ (empiricalRiskGrad Φ Φ' 𝒳 y θ)) θ := by
  rw [show empiricalRisk Φ 𝒳 y = fun θ' : ParamSpace n₀ n₁ ↦
      (1 / 2 : ℝ) * ∑ i : Fin n, (shallowNet Φ (𝒳 i) θ' - y.ofLp i) ^ 2 by
    funext θ'; simp [empiricalRisk_def, EuclideanSpace.real_norm_sq_eq]]
  have hterm : ∀ i : Fin n, HasFDerivAt (fun θ' ↦ (shallowNet Φ (𝒳 i) θ' - y.ofLp i) ^ 2)
      ((2 * (shallowNet Φ (𝒳 i) θ - y.ofLp i)) • innerSL ℝ (shallowNetGrad Φ Φ' (𝒳 i) θ)) θ :=
    fun i ↦ (((hasFDerivAt_shallowNet hΦ (𝒳 i) θ).sub_const (y.ofLp i)).pow 2).congr_fderiv
      (by ext η; simp [smul_eq_mul])
  refine ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).const_mul
    (1 / 2 : ℝ)).congr_fderiv ?_
  ext η; simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul,
    empiricalRiskGrad_def, sum_inner, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
end EmpiricalRisk

/-! ### 2. Nonlinear Parameter Gradient Flow -/
section NonlinearFlow
variable {n₀ n₁ n : ℕ}

private lemma euclid_norm_le_sum_abs {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ‖u‖ ≤ ∑ i : ι, |u.ofLp i| := by
  have hsq : ‖u‖ ^ 2 ≤ (∑ i : ι, |u.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs, sq, Finset.mul_sum]
    exact Finset.single_le_sum (f := fun j ↦ |u.ofLp i| * |u.ofLp j|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg u, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (u.ofLp i)]
private def HasBallBddLip (R : ℝ) (f : ParamSpace n₀ n₁ → ℝ) : Prop :=
  (∃ M ≥ 0, ∀ θ : ParamSpace n₀ n₁, ‖θ‖ ≤ R → |f θ| ≤ M) ∧
    ∃ L ≥ 0, ∀ θ₁ θ₂ : ParamSpace n₀ n₁, ‖θ₁‖ ≤ R → ‖θ₂‖ ≤ R → |f θ₁ - f θ₂| ≤ L * ‖θ₁ - θ₂‖
private lemma hasBallBddLip_const (R c : ℝ) : HasBallBddLip (n₀ := n₀) (n₁ := n₁) R (fun _ ↦ c) :=
  ⟨⟨|c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩, ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩⟩
private lemma hasBallBddLip_coord {R : ℝ} (hR : 0 ≤ R) (idx : ParamIdx n₀ n₁) :
    HasBallBddLip R (fun θ : ParamSpace n₀ n₁ ↦ θ.ofLp idx) :=
  ⟨⟨R, hR, fun θ hθ ↦ (abs_ofLp_le_paramInfNorm θ idx).trans ((paramInfNorm_le_norm θ).trans hθ)⟩,
   ⟨1, zero_le_one, fun θ₁ θ₂ _ _ ↦ by
     simpa only [one_mul, WithLp.ofLp_sub, Pi.sub_apply] using
       (abs_ofLp_le_paramInfNorm (θ₁ - θ₂) idx).trans (paramInfNorm_le_norm (θ₁ - θ₂))⟩⟩
private lemma HasBallBddLip.add {R : ℝ} {f g : ParamSpace n₀ n₁ → ℝ}
    (hf : HasBallBddLip R f) (hg : HasBallBddLip R g) : HasBallBddLip R (fun θ ↦ f θ + g θ) := by
  rcases hf with ⟨⟨Mf, hMf, hfM⟩, ⟨Lf, hLf, hfL⟩⟩; rcases hg with ⟨⟨Mg, hMg, hgM⟩, ⟨Lg, hLg, hgL⟩⟩
  refine ⟨⟨Mf + Mg, add_nonneg hMf hMg, fun θ hθ ↦
    (abs_add_le _ _).trans (add_le_add (hfM θ hθ) (hgM θ hθ))⟩,
    ⟨Lf + Lg, add_nonneg hLf hLg, fun θ₁ θ₂ h₁ h₂ ↦ ?_⟩⟩
  rw [show (f θ₁ + g θ₁) - (f θ₂ + g θ₂) = (f θ₁ - f θ₂) + (g θ₁ - g θ₂) by ring]
  linarith [abs_add_le (f θ₁ - f θ₂) (g θ₁ - g θ₂), hfL θ₁ θ₂ h₁ h₂, hgL θ₁ θ₂ h₁ h₂]
private lemma HasBallBddLip.mul {R : ℝ} {f g : ParamSpace n₀ n₁ → ℝ}
    (hf : HasBallBddLip R f) (hg : HasBallBddLip R g) : HasBallBddLip R (fun θ ↦ f θ * g θ) := by
  rcases hf with ⟨⟨Mf, hMf, hfM⟩, ⟨Lf, hLf, hfL⟩⟩; rcases hg with ⟨⟨Mg, hMg, hgM⟩, ⟨Lg, hLg, hgL⟩⟩
  refine ⟨⟨Mf * Mg, mul_nonneg hMf hMg, fun θ hθ ↦ by
    rw [abs_mul]; exact mul_le_mul (hfM θ hθ) (hgM θ hθ) (abs_nonneg _) hMf⟩,
    ⟨Mf * Lg + Lf * Mg, by positivity, fun θ₁ θ₂ h₁ h₂ ↦ ?_⟩⟩
  rw [show f θ₁ * g θ₁ - f θ₂ * g θ₂ = f θ₁ * (g θ₁ - g θ₂) + (f θ₁ - f θ₂) * g θ₂ by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul (hfM θ₁ h₁) (hgL θ₁ θ₂ h₁ h₂) (abs_nonneg _) hMf)
    (mul_le_mul (hfL θ₁ θ₂ h₁ h₂) (hgM θ₂ h₂) (abs_nonneg _)
      (mul_nonneg hLf (norm_nonneg _)))).trans_eq (by ring)
private lemma hasBallBddLip_sum {ι : Type*} (s : Finset ι) {R : ℝ}
    {f : ι → ParamSpace n₀ n₁ → ℝ} (hf : ∀ i ∈ s, HasBallBddLip R (f i)) :
    HasBallBddLip R (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasBallBddLip_const R 0
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma HasBallBddLip.comp_bddLip {R : ℝ} {f : ParamSpace n₀ n₁ → ℝ}
    (hf : HasBallBddLip R f) {g : ℝ → ℝ} {Mg Lg : ℝ} (hMg : 0 ≤ Mg) (hLg : 0 ≤ Lg)
    (hg_bdd : ∀ z, |g z| ≤ Mg) (hg_lip : ∀ z₁ z₂, |g z₁ - g z₂| ≤ Lg * |z₁ - z₂|) :
    HasBallBddLip R (fun θ ↦ g (f θ)) := by
  rcases hf with ⟨_, ⟨Lf, hLf, hfL⟩⟩
  exact ⟨⟨Mg, hMg, fun _ _ ↦ hg_bdd _⟩, ⟨Lg * Lf, mul_nonneg hLg hLf, fun θ₁ θ₂ h₁ h₂ ↦
    (hg_lip _ _).trans ((mul_le_mul_of_nonneg_left (hfL θ₁ θ₂ h₁ h₂) hLg).trans_eq (by ring))⟩⟩

private lemma inv_sqrt_natCast_le_one (k : ℕ) : (Real.sqrt (k : ℝ))⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hk))
private lemma norm_outerWeights_shallowNetGrad_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    ‖outerWeights (shallowNetGrad Φ Φ' x θ)‖ ≤ funcSupNorm Φ := by
  have hsq : ‖outerWeights (shallowNetGrad Φ Φ' x θ)‖ ^ 2 ≤ (funcSupNorm Φ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁; · simp [sq_nonneg]
    calc ∑ v : Fin n₁, ((outerWeights (shallowNetGrad Φ Φ' x θ)).ofLp v) ^ 2
        ≤ ∑ _v : Fin n₁, ((Real.sqrt (n₁ : ℝ))⁻¹) ^ 2 * (funcSupNorm Φ) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ by
            rw [outerWeights_shallowNetGrad_apply, mul_pow, ← sq_abs (Φ _)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hΦ.abs_le_funcSupNorm _) 2) (sq_nonneg _)
      _ = (funcSupNorm Φ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_pow, Real.sq_sqrt (Nat.cast_nonneg n₁)]
          have hn1_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'; field_simp [hn1_ne]
  nlinarith [norm_nonneg (outerWeights (shallowNetGrad Φ Φ' x θ)), hΦ.funcSupNorm_nonneg]
private lemma norm_shallowNetGrad_le_coarse {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    ‖shallowNetGrad Φ Φ' x θ‖ ≤ ‖x‖ * funcSupNorm Φ' * ‖outerWeights θ‖ + funcSupNorm Φ := by
  have hfrob : ‖innerWeights (shallowNetGrad Φ Φ' x θ)‖ ^ 2 =
      ∑ u : Fin n₀, ∑ v : Fin n₁, (innerWeights (shallowNetGrad Φ Φ' x θ) u v) ^ 2 := by
    have hnn : ‖innerWeights (shallowNetGrad Φ Φ' x θ)‖₊ ^ 2 =
        ∑ u : Fin n₀, ∑ v : Fin n₁, ‖innerWeights (shallowNetGrad Φ Φ' x θ) u v‖₊ ^ 2 := by
      rw [Matrix.frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.sq_sqrt]
      simp_rw [NNReal.rpow_two]
    simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_sum, Real.norm_eq_abs, sq_abs] using
      congrArg ((↑) : ℝ≥0 → ℝ) hnn
  have hc1 : ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 ≤ 1 := by
    rw [← Nat.cast_mul]
    simpa using pow_le_pow_left₀ (by positivity) (inv_sqrt_natCast_le_one (n₁ * n₀)) 2
  have hin : ‖innerWeights (shallowNetGrad Φ Φ' x θ)‖ ^ 2 ≤
      (‖x‖ * funcSupNorm Φ' * ‖outerWeights θ‖) ^ 2 := by
    rw [hfrob, mul_pow, mul_pow, EuclideanSpace.real_norm_sq_eq x,
      EuclideanSpace.real_norm_sq_eq (outerWeights θ), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ ↦ (Finset.sum_le_sum fun v _ ↦ ?_).trans_eq
      (Finset.mul_sum Finset.univ _ _).symm
    rw [innerWeights_shallowNetGrad_apply]
    have hd : (Φ' (preactivation x θ v)) ^ 2 ≤ (funcSupNorm Φ') ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΦ.abs_deriv_le_funcSupNorm _) 2
    have hm := mul_le_mul hc1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (sq_nonneg (x.ofLp u))) (sq_nonneg ((outerWeights θ).ofLp v))) (by positivity) zero_le_one
    linarith [show ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * x.ofLp u *
      Φ' (preactivation x θ v) * (outerWeights θ).ofLp v) ^ 2 =
      ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * (((x.ofLp u) ^ 2 *
        (Φ' (preactivation x θ v)) ^ 2) * ((outerWeights θ).ofLp v) ^ 2) by ring]
  have hout := pow_le_pow_left₀ (norm_nonneg _) (norm_outerWeights_shallowNetGrad_le hΦ x θ) 2
  have ha : 0 ≤ ‖x‖ * funcSupNorm Φ' * ‖outerWeights θ‖ := by
    have := hΦ.funcSupNorm_deriv_nonneg; positivity
  have hsq : ‖shallowNetGrad Φ Φ' x θ‖ ^ 2 ≤
      (‖x‖ * funcSupNorm Φ' * ‖outerWeights θ‖ + funcSupNorm Φ) ^ 2 := by
    rw [norm_paramSpace_sq]; nlinarith [mul_nonneg ha hΦ.funcSupNorm_nonneg]
  nlinarith [norm_nonneg (shallowNetGrad Φ Φ' x θ), add_nonneg ha hΦ.funcSupNorm_nonneg]
private lemma abs_shallowNet_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    |shallowNet Φ x θ| ≤ funcSupNorm Φ * ‖θ‖ := by
  have heq : shallowNet Φ x θ = ⟪outerWeights (shallowNetGrad Φ Φ' x θ), outerWeights θ⟫ := by
    rw [shallowNet_def, Finset.mul_sum]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      outerWeights_shallowNetGrad_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [heq]; exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_outerWeights_shallowNetGrad_le hΦ x θ) (norm_outerWeights_le θ)
      (norm_nonneg _) hΦ.funcSupNorm_nonneg)

section PrivateNonlinear
variable {Φ Φ' : ℝ → ℝ} (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
private lemma exists_lipschitzOnWith_neg_empiricalRiskGrad_closedBall
    (hΦ : IsBoundedLipActivation Φ Φ') {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun θ : ParamSpace n₀ n₁ ↦ -empiricalRiskGrad Φ Φ' 𝒳 y θ)
      (Metric.closedBall 0 R) := by
  have hpre : ∀ x : EuclideanSpace ℝ (Fin n₀), ∀ v : Fin n₁,
      HasBallBddLip R (fun θ : ParamSpace n₀ n₁ ↦ preactivation x θ v) := fun x v ↦ by
    have heq : (fun θ : ParamSpace n₀ n₁ ↦ preactivation x θ v) = fun θ ↦
        (Real.sqrt (n₀ : ℝ))⁻¹ * ∑ u : Fin n₀, x.ofLp u * θ.ofLp (Sum.inl (u, v)) := by
      funext θ; simp [preactivation_def]
    rw [heq]; exact (hasBallBddLip_const R _).mul (hasBallBddLip_sum Finset.univ fun u _ ↦
      (hasBallBddLip_const R (x.ofLp u)).mul (hasBallBddLip_coord hR (Sum.inl (u, v))))
  have hnet : ∀ x : EuclideanSpace ℝ (Fin n₀),
      HasBallBddLip R (shallowNet Φ x : ParamSpace n₀ n₁ → ℝ) := fun x ↦ by
    have heq : (shallowNet Φ x : ParamSpace n₀ n₁ → ℝ) = fun θ ↦
        (Real.sqrt (n₁ : ℝ))⁻¹ * ∑ v : Fin n₁, Φ (preactivation x θ v) * θ.ofLp (Sum.inr v) := by
      funext θ; simp [shallowNet_def]
    rw [heq]; exact (hasBallBddLip_const R _).mul (hasBallBddLip_sum Finset.univ fun v _ ↦
      ((hpre x v).comp_bddLip hΦ.funcSupNorm_nonneg hΦ.funcLipConst_nonneg hΦ.abs_le_funcSupNorm
        hΦ.abs_sub_le_funcLipConst).mul (hasBallBddLip_coord hR (Sum.inr v)))
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n₀), ∀ idx : ParamIdx n₀ n₁,
      HasBallBddLip R (fun θ : ParamSpace n₀ n₁ ↦ (shallowNetGrad Φ Φ' x θ).ofLp idx) := by
    intro x idx; rcases idx with ⟨u, v⟩ | v
    · simp only [shallowNetGrad_ofLp_inl, outerWeights_ofLp_apply]
      exact (((hasBallBddLip_const R _).mul ((hpre x v).comp_bddLip hΦ.funcSupNorm_deriv_nonneg
        hΦ.funcLipConst_deriv_nonneg hΦ.abs_deriv_le_funcSupNorm
        hΦ.abs_deriv_sub_le_funcLipConst)).mul (hasBallBddLip_coord hR (Sum.inr v)))
    · simp only [shallowNetGrad_ofLp_inr]
      exact (hasBallBddLip_const R _).mul ((hpre x v).comp_bddLip hΦ.funcSupNorm_nonneg
        hΦ.funcLipConst_nonneg hΦ.abs_le_funcSupNorm hΦ.abs_sub_le_funcLipConst)
  have hv : ∀ idx : ParamIdx n₀ n₁,
      HasBallBddLip R (fun θ : ParamSpace n₀ n₁ ↦ (-empiricalRiskGrad Φ Φ' 𝒳 y θ).ofLp idx) := by
    intro idx
    have heq : (fun θ : ParamSpace n₀ n₁ ↦ (-empiricalRiskGrad Φ Φ' 𝒳 y θ).ofLp idx) =
        fun θ ↦ (-1 : ℝ) * ∑ i : Fin n, (shallowNet Φ (𝒳 i) θ + (-y.ofLp i)) *
          (shallowNetGrad Φ Φ' (𝒳 i) θ).ofLp idx := by
      funext θ; simp [empiricalRiskGrad_def, WithLp.ofLp_sum, WithLp.ofLp_smul, sub_eq_add_neg]
    rw [heq]; exact (hasBallBddLip_const R (-1)).mul (hasBallBddLip_sum Finset.univ fun i _ ↦
      ((hnet (𝒳 i)).add (hasBallBddLip_const R (-y.ofLp i))).mul (hgrad (𝒳 i) idx))
  choose L hL0 hL using fun idx ↦ (hv idx).2
  let K : ℝ≥0 := ∑ idx : ParamIdx n₀ n₁, Real.toNNReal (L idx)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hθ₁ hθ₂; rw [dist_eq_norm, dist_eq_norm]
  refine (euclid_norm_le_sum_abs _).trans ((Finset.sum_le_sum fun idx _ ↦
    hL idx θ₁ θ₂ hθ₁ hθ₂).trans_eq ?_)
  rw [← Finset.sum_mul]; congr 1; simp only [K, NNReal.coe_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ (Real.coe_toNNReal (L idx) (hL0 idx)).symm
private lemma abs_shallowNet_sub_le_norm (Φ : ℝ → ℝ) (θ : ParamSpace n₀ n₁) (i : Fin n) :
    |shallowNet Φ (𝒳 i) θ - y.ofLp i| ≤ ‖shallowNetVec Φ 𝒳 θ - y‖ := by
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, shallowNetVec_ofLp_apply] using
    (abs_ofLp_le_outerInfNorm (shallowNetVec Φ 𝒳 θ - y) i).trans (outerInfNorm_le_norm _)
private lemma norm_shallowNetVec_sub_le_init (hΦ : IsBoundedLipActivation Φ Φ')
    {θ : ParamSpace n₀ n₁} {B : ℝ} (hθ : ‖θ‖ ≤ B) :
    ‖shallowNetVec Φ 𝒳 θ - y‖ ≤ (n : ℝ) * (funcSupNorm Φ * B) + ‖y‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ((euclid_norm_le_sum_abs _).trans ?_) le_rfl)
  refine (Finset.sum_le_sum (g := fun _ ↦ funcSupNorm Φ * B) fun i _ ↦ ?_).trans_eq (by simp)
  rw [shallowNetVec_ofLp_apply]
  exact (abs_shallowNet_le hΦ (𝒳 i) θ).trans (mul_le_mul_of_nonneg_left hθ hΦ.funcSupNorm_nonneg)
private lemma norm_empiricalRiskGrad_le_coarse (hΦ : IsBoundedLipActivation Φ Φ')
    (θ : ParamSpace n₀ n₁) : ‖empiricalRiskGrad Φ Φ' 𝒳 y θ‖ ≤ (n : ℝ) * ‖shallowNetVec Φ 𝒳 θ - y‖ *
      (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * ‖outerWeights θ‖ + funcSupNorm Φ) := by
  rw [empiricalRiskGrad_def]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ ↦ ‖shallowNetVec Φ 𝒳 θ - y‖ *
    (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * ‖outerWeights θ‖ + funcSupNorm Φ))
    fun i _ ↦ ?_)).trans_eq (by simp [mul_assoc])
  rw [norm_smul, Real.norm_eq_abs]
  have hg : ‖shallowNetGrad Φ Φ' (𝒳 i) θ‖ ≤
      ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * ‖outerWeights θ‖ + funcSupNorm Φ := by
    refine (norm_shallowNetGrad_le_coarse hΦ (𝒳 i) θ).trans ?_
    have := hΦ.funcSupNorm_deriv_nonneg; have := norm_apply_le_norm_datasetMatrix 𝒳 i; gcongr
  exact mul_le_mul (abs_shallowNet_sub_le_norm 𝒳 y Φ θ i) hg (norm_nonneg _) (norm_nonneg _)
private noncomputable def truncGradField (Φ Φ' : ℝ → ℝ) (R : ℝ)
    (θ : ParamSpace n₀ n₁) : ParamSpace n₀ n₁ :=
  -empiricalRiskGrad Φ Φ' 𝒳 y (TauCeti.radialRetraction R θ)
private lemma truncGradField_eq_of_norm_le (Φ Φ' : ℝ → ℝ) {R : ℝ} {θ : ParamSpace n₀ n₁}
    (hθ : ‖θ‖ ≤ R) : truncGradField 𝒳 y Φ Φ' R θ = -empiricalRiskGrad Φ Φ' 𝒳 y θ := by
  rw [truncGradField, TauCeti.radialRetraction_of_norm_le hθ]
private lemma truncGradField_lip (n₁ : ℕ) (hΦ : IsBoundedLipActivation Φ Φ') {R : ℝ} (hR : 0 ≤ R) :
    ∀ θ : ParamSpace n₀ n₁, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (truncGradField 𝒳 y Φ Φ' R) (Metric.ball θ r) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_neg_empiricalRiskGrad_closedBall 𝒳 y (n₁ := n₁) hΦ hR
  exact fun _ ↦ ⟨1, zero_lt_one, K * 2, (hK.comp_radialRetraction hR).lipschitzOnWith⟩
private lemma truncGradField_bdd (n₁ : ℕ) (hΦ : IsBoundedLipActivation Φ Φ') {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ParamSpace n₀ n₁, ‖truncGradField 𝒳 y Φ Φ' R θ‖ ≤ M := by
  let M : ℝ := (n : ℝ) * ((n : ℝ) * (funcSupNorm Φ * R) + ‖y‖) *
    (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * R + funcSupNorm Φ)
  have hM : 0 ≤ M := by
    have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg; positivity
  refine ⟨M, hM, fun θ ↦ ?_⟩; set w := TauCeti.radialRetraction R θ
  have hw : ‖w‖ ≤ R := by rw [TauCeti.norm_radialRetraction hR]; exact min_le_right _ _
  rw [truncGradField, norm_neg]; refine (norm_empiricalRiskGrad_le_coarse 𝒳 y hΦ w).trans ?_
  have h1 := norm_shallowNetVec_sub_le_init 𝒳 y hΦ hw
  have h2 : ‖outerWeights w‖ ≤ R := (norm_outerWeights_le w).trans hw
  dsimp only [M]; have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg; gcongr
private noncomputable def truncFlow (hΦ : IsBoundedLipActivation Φ Φ') {R : ℝ} (hR : 0 ≤ R)
    (θ₀ : ParamSpace n₀ n₁) (t : ℝ) : ParamSpace n₀ n₁ :=
  ODE.boundedLipschitzFlow (truncGradField 𝒳 y Φ Φ' R)
    (truncGradField_lip 𝒳 y n₁ hΦ hR) (truncGradField_bdd 𝒳 y n₁ hΦ hR) θ₀ t
private lemma truncFlow_zero (hΦ : IsBoundedLipActivation Φ Φ') {R : ℝ} (hR : 0 ≤ R)
    (θ₀ : ParamSpace n₀ n₁) : truncFlow 𝒳 y hΦ hR θ₀ 0 = θ₀ :=
  ODE.boundedLipschitzFlow_zero _ _ _ θ₀
private lemma hasDerivAt_truncFlow (hΦ : IsBoundedLipActivation Φ Φ') {R : ℝ} (hR : 0 ≤ R)
    (θ₀ : ParamSpace n₀ n₁) (t : ℝ) : HasDerivAt (truncFlow 𝒳 y hΦ hR θ₀)
      (truncGradField 𝒳 y Φ Φ' R (truncFlow 𝒳 y hΦ hR θ₀ t)) t :=
  ODE.hasDerivAt_boundedLipschitzFlow _ _ _ θ₀ t
private lemma continuous_truncFlow_time (hΦ : IsBoundedLipActivation Φ Φ') {R : ℝ} (hR : 0 ≤ R)
    (θ₀ : ParamSpace n₀ n₁) : Continuous (truncFlow 𝒳 y hΦ hR θ₀) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_truncFlow 𝒳 y hΦ hR θ₀ s).continuousAt
private noncomputable def trapRadius (Φ Φ' : ℝ → ℝ) (B T : ℝ) : ℝ :=
  let B' := max B 0; let T' := max T 0; let Mres := (n : ℝ) * (funcSupNorm Φ * B') + ‖y‖
  let Bout := B' + (n : ℝ) * Mres * funcSupNorm Φ * T'
  B' + (n : ℝ) * Mres * (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * Bout + funcSupNorm Φ) * T' + 1
private lemma trapRadius_nonneg (hΦ : IsBoundedLipActivation Φ Φ') (B T : ℝ) :
    0 ≤ trapRadius 𝒳 y Φ Φ' B T := by
  dsimp only [trapRadius]; have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg
  positivity
private lemma trapRadius_mono (hΦ : IsBoundedLipActivation Φ Φ')
    {B₁ B₂ T₁ T₂ : ℝ} (hB : B₁ ≤ B₂) (hT : T₁ ≤ T₂) :
    trapRadius 𝒳 y Φ Φ' B₁ T₁ ≤ trapRadius 𝒳 y Φ Φ' B₂ T₂ := by
  dsimp only [trapRadius]; have := max_le_max_right 0 hB; have := max_le_max_right 0 hT
  have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg; gcongr
private lemma risk_nonincreasing_on_Icc (hΦ : IsBoundedLipActivation Φ Φ')
    {γ : ℝ → ParamSpace n₀ n₁} {T : ℝ} (hcont : ContinuousOn γ (Icc 0 T))
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (-empiricalRiskGrad Φ Φ' 𝒳 y (γ t)) (Ici t) t) :
    ∀ t ∈ Icc 0 T, ‖shallowNetVec Φ 𝒳 (γ t) - y‖ ≤ ‖shallowNetVec Φ 𝒳 (γ 0) - y‖ := by
  let g : ℝ → ℝ := fun s ↦ empiricalRisk Φ 𝒳 y (γ s)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (continuous_const.mul (((continuous_shallowNetVec hΦ.continuous 𝒳).sub
      continuous_const).norm.pow 2)).comp_continuousOn hcont
  have hg_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt g (-‖empiricalRiskGrad Φ Φ' 𝒳 y (γ t)‖ ^ 2) (Ici t) t := fun t ht ↦
    ((hasFDerivAt_empiricalRisk hΦ.hasDerivAt 𝒳 y (γ t)).comp_hasDerivWithinAt t
      (hderiv t ht)).congr_deriv (by simp [innerSL_apply_apply])
  have hle := image_le_of_deriv_right_le_deriv_boundary hg_cont hg_deriv
    (B := fun _ ↦ g 0) (B' := fun _ ↦ 0) le_rfl continuousOn_const
    (fun t _ ↦ hasDerivWithinAt_const t (Ici t) (g 0))
    (fun t _ ↦ by linarith [sq_nonneg ‖empiricalRiskGrad Φ Φ' 𝒳 y (γ t)‖])
  intro t ht
  have hrisk : (1 / 2 : ℝ) * ‖shallowNetVec Φ 𝒳 (γ t) - y‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖shallowNetVec Φ 𝒳 (γ 0) - y‖ ^ 2 := hle ht
  nlinarith [norm_nonneg (shallowNetVec Φ 𝒳 (γ t) - y), norm_nonneg (shallowNetVec Φ 𝒳 (γ 0) - y)]
private lemma norm_lt_trapRadius_of_sol_Icc (hΦ : IsBoundedLipActivation Φ Φ')
    {B T : ℝ} {γ : ℝ → ParamSpace n₀ n₁} (h0 : ‖γ 0‖ ≤ B) (hcont : ContinuousOn γ (Icc 0 T))
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (-empiricalRiskGrad Φ Φ' 𝒳 y (γ t)) (Ici t) t) :
    ∀ t ∈ Icc 0 T, ‖γ t‖ < trapRadius 𝒳 y Φ Φ' B T := by
  rcases lt_or_ge T 0 with hTneg | hT0; · intro t ht; linarith [ht.1, ht.2]
  have hB0 : ‖γ 0‖ ≤ max B 0 := h0.trans (le_max_left B 0)
  set B' := max B 0; set Mres := (n : ℝ) * (funcSupNorm Φ * B') + ‖y‖
  have hMres : 0 ≤ Mres := by have := hΦ.funcSupNorm_nonneg; positivity
  have hres0 := norm_shallowNetVec_sub_le_init 𝒳 y hΦ hB0
  have hres := risk_nonincreasing_on_Icc 𝒳 y hΦ hcont hderiv
  let Pout : ParamSpace n₀ n₁ →L[ℝ] EuclideanSpace ℝ (Fin n₁) :=
    { toFun := outerWeights, map_add' := outerWeights_add,
      map_smul' := fun _ _ ↦ by simp, cont := continuous_outerWeights }
  set Cout := (n : ℝ) * Mres * funcSupNorm Φ
  have hCout : 0 ≤ Cout := by have := hΦ.funcSupNorm_nonneg; positivity
  have hout_mvt := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun s ↦ outerWeights (γ s))
    (f' := fun s ↦ outerWeights (-empiricalRiskGrad Φ Φ' 𝒳 y (γ s)))
    (a := 0) (b := T) (C := Cout) (continuous_outerWeights.comp_continuousOn hcont)
    (fun s hs ↦ Pout.hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs)) fun s hs ↦ by
      have hsum : outerWeights (-empiricalRiskGrad Φ Φ' 𝒳 y (γ s)) =
          -∑ i : Fin n, (shallowNet Φ (𝒳 i) (γ s) - y.ofLp i) •
            outerWeights (shallowNetGrad Φ Φ' (𝒳 i) (γ s)) := by
        rw [outerWeights_neg, empiricalRiskGrad_def]; congr 1; ext v
        rw [outerWeights_ofLp_apply, WithLp.ofLp_sum, WithLp.ofLp_sum]; simp [WithLp.ofLp_smul]
      rw [hsum, norm_neg]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ ↦ Mres * funcSupNorm Φ)
        fun i _ ↦ ?_)).trans_eq (by simp [Cout, mul_assoc])
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((abs_shallowNet_sub_le_norm 𝒳 y Φ (γ s) i).trans
        ((hres s (Ico_subset_Icc_self hs)).trans hres0))
        (norm_outerWeights_shallowNetGrad_le hΦ (𝒳 i) (γ s)) (norm_nonneg _) hMres
  set Bout := B' + Cout * T
  have hout_le : ∀ s ∈ Icc 0 T, ‖outerWeights (γ s)‖ ≤ Bout := fun s hs ↦ by
    have hm := hout_mvt s hs
    have htri := norm_le_norm_sub_add (outerWeights (γ s)) (outerWeights (γ 0))
    have h0' : ‖outerWeights (γ 0)‖ ≤ B' := (norm_outerWeights_le (γ 0)).trans hB0
    have hsT := mul_le_mul_of_nonneg_left (by linarith [hs.2] : s - 0 ≤ T) hCout
    dsimp only [Bout]; linarith
  set Cfull := (n : ℝ) * Mres * (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * Bout + funcSupNorm Φ)
  have hCfull : 0 ≤ Cfull := by
    have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg
    have : 0 ≤ Bout := by dsimp only [Bout]; positivity
    positivity
  have hfull_mvt := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := γ) (f' := fun s ↦ -empiricalRiskGrad Φ Φ' 𝒳 y (γ s))
    (a := 0) (b := T) (C := Cfull) hcont hderiv fun s hs ↦ by
      rw [norm_neg]; refine (norm_empiricalRiskGrad_le_coarse 𝒳 y hΦ (γ s)).trans ?_
      have := (hres s (Ico_subset_Icc_self hs)).trans hres0
      have := hout_le s (Ico_subset_Icc_self hs); dsimp only [Cfull]
      have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg; gcongr
  intro t ht; have hm := hfull_mvt t ht; have htri := norm_le_norm_sub_add (γ t) (γ 0)
  have htT := mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - 0 ≤ T) hCfull
  dsimp only [trapRadius]; rw [max_eq_left hT0]
  dsimp only [Cfull, Bout, Cout, Mres, B'] at hm htT; linarith
private lemma truncFlow_stays_in_ball (hΦ : IsBoundedLipActivation Φ Φ')
    {B T R : ℝ} (hR_ge : trapRadius 𝒳 y Φ Φ' B T ≤ R) {hR0 : 0 ≤ R}
    {θ₀ : ParamSpace n₀ n₁} (hθ₀ : ‖θ₀‖ ≤ B) :
    ∀ t ∈ Icc 0 T, ‖truncFlow 𝒳 y hΦ hR0 θ₀ t‖ < trapRadius 𝒳 y Φ Φ' B T := by
  set γ := truncFlow 𝒳 y hΦ hR0 θ₀
  have hγ_cont : Continuous γ := continuous_truncFlow_time 𝒳 y hΦ hR0 θ₀
  by_contra hnot; push Not at hnot; obtain ⟨tbad, htbad_mem, htbad_ge⟩ := hnot
  let S : Set ℝ := {s ∈ Icc 0 T | trapRadius 𝒳 y Φ Φ' B T ≤ ‖γ s‖}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hγ_cont.norm)
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨tbad, htbad_mem, htbad_ge⟩ hS_bdd
  have hderiv_Ico : ∀ s ∈ Ico 0 t₁,
      HasDerivWithinAt γ (-empiricalRiskGrad Φ Φ' 𝒳 y (γ s)) (Ici s) s := fun s hs ↦ by
    have hs_lt : ‖γ s‖ < trapRadius 𝒳 y Φ Φ' B T := by
      by_contra hge
      exact hs.2.not_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hge⟩)
    have hd := (hasDerivAt_truncFlow 𝒳 y hΦ hR0 θ₀ s).hasDerivWithinAt (s := Ici s)
    rwa [truncGradField_eq_of_norm_le 𝒳 y Φ Φ' (hs_lt.le.trans hR_ge)] at hd
  have hlt := norm_lt_trapRadius_of_sol_Icc 𝒳 y hΦ (B := B) (T := t₁)
    (by simpa only [γ, truncFlow_zero] using hθ₀) hγ_cont.continuousOn hderiv_Ico
    t₁ ⟨ht₁_mem.1.1, le_rfl⟩
  exact (hlt.trans_le (trapRadius_mono 𝒳 y hΦ le_rfl ht₁_mem.1.2)).not_ge ht₁_mem.2
private lemma eqOn_of_sol_Icc (hΦ : IsBoundedLipActivation Φ Φ') {T : ℝ}
    {γ₁ γ₂ : ℝ → ParamSpace n₀ n₁} (h0 : γ₁ 0 = γ₂ 0) (hc₁ : ContinuousOn γ₁ (Icc 0 T))
    (hd₁ : ∀ s ∈ Ico 0 T, HasDerivWithinAt γ₁ (-empiricalRiskGrad Φ Φ' 𝒳 y (γ₁ s)) (Ici s) s)
    (hc₂ : ContinuousOn γ₂ (Icc 0 T))
    (hd₂ : ∀ s ∈ Ico 0 T, HasDerivWithinAt γ₂ (-empiricalRiskGrad Φ Φ' 𝒳 y (γ₂ s)) (Ici s) s) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  let R := trapRadius 𝒳 y Φ Φ' ‖γ₁ 0‖ T
  have hstay₁ := norm_lt_trapRadius_of_sol_Icc 𝒳 y hΦ le_rfl hc₁ hd₁
  have hstay₂ := norm_lt_trapRadius_of_sol_Icc 𝒳 y hΦ (by rw [← h0]) hc₂ hd₂
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_neg_empiricalRiskGrad_closedBall 𝒳 y
    (n₁ := n₁) hΦ (trapRadius_nonneg 𝒳 y hΦ ‖γ₁ 0‖ T)
  have hgron := dist_le_of_trajectories_ODE_of_mem (v := fun _ θ ↦ -empiricalRiskGrad Φ Φ' 𝒳 y θ)
    (s := fun _ ↦ Metric.closedBall 0 R) (K := K) (a := 0) (b := T) (f := γ₁) (g := γ₂) (δ := 0)
    (fun _ _ ↦ hK) hc₁ hd₁
    (fun s hs ↦ mem_closedBall_zero_iff.mpr (hstay₁ s (Ico_subset_Icc_self hs)).le) hc₂ hd₂
    (fun s hs ↦ mem_closedBall_zero_iff.mpr (hstay₂ s (Ico_subset_Icc_self hs)).le) (by simp [h0])
  exact fun t ht ↦ dist_le_zero.mp (by simpa using hgron t ht)
private lemma truncFlow_eq_of_le (hΦ : IsBoundedLipActivation Φ Φ')
    {B T R₁ R₂ : ℝ} (hR₁ : trapRadius 𝒳 y Φ Φ' B T ≤ R₁) (hR₂ : trapRadius 𝒳 y Φ Φ' B T ≤ R₂)
    {h1 : 0 ≤ R₁} {h2 : 0 ≤ R₂} {θ₀ : ParamSpace n₀ n₁} (hθ₀ : ‖θ₀‖ ≤ B) :
    EqOn (truncFlow 𝒳 y hΦ h1 θ₀) (truncFlow 𝒳 y hΦ h2 θ₀) (Icc 0 T) := by
  have hstay₁ := truncFlow_stays_in_ball 𝒳 y hΦ hR₁ (hR0 := h1) hθ₀
  have hstay₂ := truncFlow_stays_in_ball 𝒳 y hΦ hR₂ (hR0 := h2) hθ₀
  refine eqOn_of_sol_Icc 𝒳 y hΦ (by simp [truncFlow_zero])
    (continuous_truncFlow_time 𝒳 y hΦ h1 θ₀).continuousOn (fun s hs ↦ ?_)
    (continuous_truncFlow_time 𝒳 y hΦ h2 θ₀).continuousOn (fun s hs ↦ ?_)
  · have hd := (hasDerivAt_truncFlow 𝒳 y hΦ h1 θ₀ s).hasDerivWithinAt (s := Ici s)
    rwa [truncGradField_eq_of_norm_le 𝒳 y Φ Φ'
      ((hstay₁ s (Ico_subset_Icc_self hs)).le.trans hR₁)] at hd
  · have hd := (hasDerivAt_truncFlow 𝒳 y hΦ h2 θ₀ s).hasDerivWithinAt (s := Ici s)
    rwa [truncGradField_eq_of_norm_le 𝒳 y Φ Φ'
      ((hstay₂ s (Ico_subset_Icc_self hs)).le.trans hR₂)] at hd
end PrivateNonlinear

/-- Nonlinear parameter gradient flow $\theta_t$ solving
$\frac{d}{dt} \theta_t = -\nabla_\theta \mathcal{R}_{\mathcal{D}}[f, \theta_t]$ for $t \ge 0$
under `IsBoundedLipActivation Φ Φ'` (returning `θ₀` otherwise or for $t < 0$). -/
noncomputable def paramFlow (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) (t : ℝ) : ParamSpace n₀ n₁ :=
  @dite _ (IsBoundedLipActivation Φ Φ') (Classical.propDecidable _)
    (fun hΦ ↦ if 0 ≤ t then truncFlow 𝒳 y hΦ (trapRadius_nonneg 𝒳 y hΦ ‖θ₀‖ t) θ₀ t else θ₀)
    (fun _ ↦ θ₀)

private lemma paramFlow_eq_truncFlow {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    {B T R : ℝ} (hR : trapRadius 𝒳 y Φ Φ' B T ≤ R) {hR0 : 0 ≤ R}
    {θ₀ : ParamSpace n₀ n₁} (hθ₀ : ‖θ₀‖ ≤ B) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramFlow Φ Φ' 𝒳 y θ₀ t = truncFlow 𝒳 y hΦ hR0 θ₀ t := by
  rw [paramFlow, dite_eq_left_of_eq_true (eq_true hΦ),
    ite_eq_left_iff.mpr (fun h ↦ absurd ht.1 h)]
  exact truncFlow_eq_of_le 𝒳 y hΦ (B := ‖θ₀‖) (T := t) le_rfl
    ((trapRadius_mono 𝒳 y hΦ hθ₀ ht.2).trans hR) le_rfl ⟨ht.1, le_rfl⟩

/-- At time `0`, `paramFlow` equals `θ₀`. -/
@[simp] theorem paramFlow_zero (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) : paramFlow Φ Φ' 𝒳 y θ₀ 0 = θ₀ := by
  classical
  by_cases hΦ : IsBoundedLipActivation Φ Φ'
  · rw [paramFlow_eq_truncFlow hΦ 𝒳 y (B := ‖θ₀‖) (T := 0) le_rfl
      (hR0 := trapRadius_nonneg 𝒳 y hΦ ‖θ₀‖ 0) le_rfl ⟨le_rfl, le_rfl⟩, truncFlow_zero]
  · simp [paramFlow, hΦ]

/-- Right-hand / `[0, ∞)` derivative of `paramFlow` for every $t \ge 0$. -/
theorem hasDerivWithinAt_paramFlow {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramFlow Φ Φ' 𝒳 y θ₀)
      (-empiricalRiskGrad Φ Φ' 𝒳 y (paramFlow Φ Φ' 𝒳 y θ₀ t)) (Ici 0) t := by
  have hR : 0 ≤ trapRadius 𝒳 y Φ Φ' ‖θ₀‖ (t + 1) := trapRadius_nonneg 𝒳 y hΦ ‖θ₀‖ (t + 1)
  have hstay := truncFlow_stays_in_ball 𝒳 y hΦ (B := ‖θ₀‖) (T := t + 1) le_rfl (hR0 := hR) le_rfl
    t ⟨ht, by linarith⟩
  have heq_t : paramFlow Φ Φ' 𝒳 y θ₀ t = truncFlow 𝒳 y hΦ hR θ₀ t :=
    paramFlow_eq_truncFlow hΦ 𝒳 y le_rfl le_rfl ⟨ht, by linarith⟩
  have hev : paramFlow Φ Φ' 𝒳 y θ₀ =ᶠ[𝓝[Ici 0] t] truncFlow 𝒳 y hΦ hR θ₀ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : t < t + 1)),
      self_mem_nhdsWithin] with s hs1 hs2
    exact paramFlow_eq_truncFlow hΦ 𝒳 y le_rfl le_rfl ⟨hs2, hs1.le⟩
  have hd := (hasDerivAt_truncFlow 𝒳 y hΦ hR θ₀ t).hasDerivWithinAt (s := Ici 0)
  rw [truncGradField_eq_of_norm_le 𝒳 y Φ Φ' hstay.le] at hd
  rw [heq_t]; exact hd.congr_of_eventuallyEq hev heq_t
/-- Forward continuity of `t ↦ paramFlow Φ Φ' 𝒳 y θ₀ t` on `[0, ∞)`. -/
theorem continuousOn_paramFlow {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) : ContinuousOn (paramFlow Φ Φ' 𝒳 y θ₀) (Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ ht).continuousWithinAt
/-- Two-sided derivative of `paramFlow` for every $t > 0$. -/
theorem hasDerivAt_paramFlow {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paramFlow Φ Φ' 𝒳 y θ₀)
      (-empiricalRiskGrad Φ Φ' 𝒳 y (paramFlow Φ Φ' 𝒳 y θ₀ t)) t :=
  (hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Global forward uniqueness on `[0, ∞)` for the nonlinear parameter gradient flow. -/
theorem eqOn_paramFlow {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    {θ₀ : ParamSpace n₀ n₁} {γ : ℝ → ParamSpace n₀ n₁} (h0 : γ 0 = θ₀)
    (hcont : ContinuousOn γ (Ici 0))
    (hderiv : ∀ t ∈ Ici 0, HasDerivWithinAt γ (-empiricalRiskGrad Φ Φ' 𝒳 y (γ t)) (Ici 0) t) :
    EqOn γ (paramFlow Φ Φ' 𝒳 y θ₀) (Ici 0) := fun t ht ↦
  eqOn_of_sol_Icc 𝒳 y hΦ (by simp [h0]) (hcont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hderiv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ hs.1).mono (Ici_subset_Ici.mpr hs.1))
    ⟨ht, le_rfl⟩

/-- Continuity of `θ₀ ↦ paramFlow Φ Φ' 𝒳 y θ₀ t` in the initialization for $t \ge 0$. -/
theorem continuous_paramFlow_init {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) : Continuous (fun θ₀ : ParamSpace n₀ n₁ ↦ paramFlow Φ Φ' 𝒳 y θ₀ t) := by
  refine continuous_iff_continuousAt.mpr fun θ₀ ↦ ?_
  have hR : 0 ≤ trapRadius 𝒳 y Φ Φ' (‖θ₀‖ + 1) t := trapRadius_nonneg 𝒳 y hΦ (‖θ₀‖ + 1) t
  have hΨ_cont : Continuous (fun θ : ParamSpace n₀ n₁ ↦ truncFlow 𝒳 y hΦ hR θ t) :=
    (ODE.continuous_boundedLipschitzFlow _ _ _).comp (continuous_id.prodMk continuous_const)
  have hev : (fun θ ↦ paramFlow Φ Φ' 𝒳 y θ t) =ᶠ[𝓝 θ₀] fun θ ↦ truncFlow 𝒳 y hΦ hR θ t := by
    filter_upwards [Metric.ball_mem_nhds θ₀ zero_lt_one] with θ hθ
    have hθ_norm : ‖θ‖ ≤ ‖θ₀‖ + 1 := by
      have : ‖θ - θ₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hθ
      linarith [norm_le_norm_sub_add θ θ₀]
    exact paramFlow_eq_truncFlow hΦ 𝒳 y le_rfl hθ_norm ⟨ht, le_rfl⟩
  exact hΨ_cont.continuousAt.congr hev.symm
/-- Measurability of `θ₀ ↦ paramFlow Φ Φ' 𝒳 y θ₀ t` in the initialization for $t \ge 0$. -/
theorem measurable_paramFlow_init {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) : Measurable (fun θ₀ : ParamSpace n₀ n₁ ↦ paramFlow Φ Φ' 𝒳 y θ₀ t) :=
  (continuous_paramFlow_init hΦ 𝒳 y ht).measurable

/-- Training residual monotonicity $\|f(\mathcal{X}; \theta_t) - y\|_2 \le
\|f(\mathcal{X}; \theta_0) - y\|_2$ for $t \ge 0$. -/
theorem norm_shallowNetVec_paramFlow_sub_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) - y‖ ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ := by
  simpa only [paramFlow_zero] using risk_nonincreasing_on_Icc 𝒳 y hΦ
    ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ hs.1).mono (Ici_subset_Ici.mpr hs.1))
    t ⟨ht, le_rfl⟩

/-- Induced training-output ODE $\frac{d}{dt} f(\mathcal{X}; \theta_t) =
-k(\mathcal{X}, \mathcal{X}; \theta_t) (f(\mathcal{X}; \theta_t) - y)$ on `[0, ∞)`. -/
theorem hasDerivWithinAt_shallowNetVec_paramFlow {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s))
      (-Matrix.toEuclideanLin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t))
        (shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) - y)) (Ici 0) t := by
  refine ((hasFDerivAt_shallowNetVec hΦ.hasDerivAt 𝒳
    (paramFlow Φ Φ' 𝒳 y θ₀ t)).comp_hasDerivWithinAt t
    (hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ ht)).congr_deriv ?_
  simp only [LinearMap.coe_toContinuousLinearMap', map_neg, empiricalRiskGrad_eq_toEuclideanLin,
    ← datasetJacobianMatrix_transpose_mul_self, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply]

/-- Induced test-output ODE $\frac{d}{dt} f(x; \theta_t) =
-\langle k(x, \mathcal{X}; \theta_t), f(\mathcal{X}; \theta_t) - y \rangle$ on `[0, ∞)`. -/
theorem hasDerivWithinAt_shallowNet_paramFlow {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ s))
      (-⟪empiricalNTKTestVec Φ Φ' x 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t),
        shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) - y⟫) (Ici 0) t := by
  refine ((hasFDerivAt_shallowNet hΦ.hasDerivAt x
    (paramFlow Φ Φ' 𝒳 y θ₀ t)).comp_hasDerivWithinAt t
    (hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ ht)).congr_deriv ?_
  rw [innerSL_apply_apply, inner_neg_right, empiricalRiskGrad_def, inner_sum]; congr 1
  simp only [inner_smul_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    empiricalNTKTestVec_ofLp_apply, empiricalNTK_def, WithLp.ofLp_sub, Pi.sub_apply,
    shallowNetVec_ofLp_apply]

end NonlinearFlow

/-! ### 3. Linearized Network and Linearized Gradient Flow -/

section LinearizedFlow

variable {n₀ n₁ n : ℕ}

private lemma toEuclideanLin_sub {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) :
    Matrix.toEuclideanLin (A - B) v = Matrix.toEuclideanLin A v - Matrix.toEuclideanLin B v := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
private lemma toEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) v = v := by
  ext i; simp [Matrix.toEuclideanLin]
private lemma continuous_toEuclideanLin_apply {X ι κ : Type*} [TopologicalSpace X]
    [Fintype κ] [DecidableEq κ] {M : X → Matrix ι κ ℝ} {v : X → EuclideanSpace ℝ κ}
    (hM : Continuous M) (hv : Continuous v) :
    Continuous (fun x ↦ Matrix.toEuclideanLin (M x) (v x)) := by
  have hv' : ∀ j, Continuous (fun x ↦ (v x).ofLp j) :=
    fun j ↦ (PiLp.continuous_apply 2 _ j).comp hv
  have hM' : ∀ i j, Continuous (fun x ↦ M x i j) :=
    fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp hM)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  change Continuous fun x ↦ ∑ j : κ, M x i j * (v x).ofLp j; fun_prop

/-- Linearized shallow network $f(x; \theta_0) +
\langle \nabla_\theta f(x; \theta_0), \theta - \theta_0 \rangle$. -/
noncomputable def linearizedNet (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ₀ θ : ParamSpace n₀ n₁) : ℝ :=
  shallowNet Φ x θ₀ + ⟪shallowNetGrad Φ Φ' x θ₀, θ - θ₀⟫
/-- Vector of linearized network outputs across the training set $\mathcal{X}$. -/
noncomputable def linearizedNetVec (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ₀ θ : ParamSpace n₀ n₁) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ linearizedNet Φ Φ' (𝒳 i) θ₀ θ
/-- Closed-form linearized parameter gradient flow $\overline{\theta}_t = \theta_0 -
\nabla_\theta f(\mathcal{X}; \theta_0) I_t(k_0) (f(\mathcal{X}; \theta_0) - y)$. -/
noncomputable def linParamFlow (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) (t : ℝ) : ParamSpace n₀ n₁ :=
  θ₀ - Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)
    (Matrix.toEuclideanLin (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) (shallowNetVec Φ 𝒳 θ₀ - y))

theorem linearizedNet_def (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ₀ θ : ParamSpace n₀ n₁) :
    linearizedNet Φ Φ' x θ₀ θ = shallowNet Φ x θ₀ + ⟪shallowNetGrad Φ Φ' x θ₀, θ - θ₀⟫ := by rfl
theorem linearizedNetVec_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ₀ θ : ParamSpace n₀ n₁) :
    linearizedNetVec Φ Φ' 𝒳 θ₀ θ = WithLp.toLp 2 fun i ↦ linearizedNet Φ Φ' (𝒳 i) θ₀ θ := by rfl
theorem linParamFlow_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) (t : ℝ) : linParamFlow Φ Φ' 𝒳 y θ₀ t =
      θ₀ - Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀) (Matrix.toEuclideanLin
        (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) (shallowNetVec Φ 𝒳 θ₀ - y)) := by rfl
@[simp] theorem linearizedNetVec_ofLp_apply (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ₀ θ : ParamSpace n₀ n₁) (i : Fin n) :
    (linearizedNetVec Φ Φ' 𝒳 θ₀ θ).ofLp i = linearizedNet Φ Φ' (𝒳 i) θ₀ θ := by rfl
@[simp] theorem linearizedNet_self (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ₀ : ParamSpace n₀ n₁) : linearizedNet Φ Φ' x θ₀ θ₀ = shallowNet Φ x θ₀ := by
  simp [linearizedNet]
@[simp] theorem linearizedNetVec_self (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ₀ : ParamSpace n₀ n₁) : linearizedNetVec Φ Φ' 𝒳 θ₀ θ₀ = shallowNetVec Φ 𝒳 θ₀ := by
  ext i; simp
/-- At time `0`, `linParamFlow` equals `θ₀`. -/
@[simp] theorem linParamFlow_zero (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) : linParamFlow Φ Φ' 𝒳 y θ₀ 0 = θ₀ := by
  have h0 : matrixIt 0 (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) = 0 := by
    rw [matrixIt_eq_spectral 0 (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)]; simp
  simp [linParamFlow, h0]

/-- Vector form $f^{\mathrm{lin}}(\mathcal{X}; \theta) = f(\mathcal{X}; \theta_0) +
(\nabla_\theta f(\mathcal{X}; \theta_0))^\top (\theta - \theta_0)$. -/
theorem linearizedNetVec_eq_add_toEuclideanLin (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ₀ θ : ParamSpace n₀ n₁) :
    linearizedNetVec Φ Φ' 𝒳 θ₀ θ = shallowNetVec Φ 𝒳 θ₀ +
      Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)ᵀ (θ - θ₀) := by
  ext i; simp only [linearizedNetVec_ofLp_apply, linearizedNet_def, WithLp.ofLp_add, Pi.add_apply,
    shallowNetVec_ofLp_apply, toEuclideanLin_datasetJacobianMatrix_transpose]

/-- Closed-form linearized residual $f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t) - y
= \exp(-t k_0) (f(\mathcal{X}; \theta_0) - y)$. -/
theorem linearizedNetVec_linParamFlow_sub (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) (t : ℝ) :
    linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - y =
      Matrix.toEuclideanLin (NormedSpace.exp ((-t) • empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
        (shallowNetVec Φ 𝒳 θ₀ - y) := by
  rw [linearizedNetVec_eq_add_toEuclideanLin, linParamFlow_def, sub_sub_cancel_left, map_neg]
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set r₀ := shallowNetVec Φ 𝒳 θ₀ - y
  have hmul : Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)ᵀ
      (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)
        (Matrix.toEuclideanLin (matrixIt t k₀) r₀)) =
      Matrix.toEuclideanLin (1 - NormedSpace.exp ((-t) • k₀)) r₀ := by
    rw [← self_mul_matrixIt t (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)]
    have hJJ : ∀ v : EuclideanSpace ℝ (Fin n),
        Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)ᵀ
          (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀) v) =
          Matrix.toEuclideanLin k₀ v := fun v ↦ by
      simp only [k₀, ← datasetJacobianMatrix_transpose_mul_self, Matrix.toEuclideanLin,
        Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hJJ]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]; rfl
  rw [hmul, toEuclideanLin_sub, toEuclideanLin_one]; dsimp only [r₀]; abel

/-- Closed-form linearized training trajectory
$\exp(-t k_0) f(\mathcal{X}; \theta_0) + (I - \exp(-t k_0)) y$. -/
theorem linearizedNetVec_linParamFlow (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) (t : ℝ) :
    linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) =
      Matrix.toEuclideanLin (NormedSpace.exp ((-t) • empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
          (shallowNetVec Φ 𝒳 θ₀) +
        Matrix.toEuclideanLin (1 - NormedSpace.exp ((-t) • empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) y := by
  rw [eq_add_of_sub_eq (linearizedNetVec_linParamFlow_sub Φ Φ' 𝒳 y θ₀ t), toEuclideanLin_sub,
    toEuclideanLin_one, map_sub]; abel

/-- Closed-form linearized test trajectory $f(x; \theta_0) -
\langle k(x, \mathcal{X}; \theta_0), I_t(k_0) (f(\mathcal{X}; \theta_0) - y) \rangle$. -/
theorem linearizedNet_linParamFlow (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) (t : ℝ) :
    linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) = shallowNet Φ x θ₀ -
      ⟪empiricalNTKTestVec Φ Φ' x 𝒳 θ₀, Matrix.toEuclideanLin
        (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) (shallowNetVec Φ 𝒳 θ₀ - y)⟫ := by
  rw [linearizedNet_def, linParamFlow_def, sub_sub_cancel_left, inner_neg_right,
    toEuclideanLin_datasetJacobianMatrix, inner_sum, sub_eq_add_neg]; congr 2
  simp only [inner_smul_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    empiricalNTKTestVec_ofLp_apply, empiricalNTK_def]

/-- Linearized parameter ODE $\frac{d}{dt} \overline{\theta}_t =
-\nabla_\theta f(\mathcal{X}; \theta_0) (f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t) - y)$
for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_linParamFlow (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) (t : ℝ) :
    HasDerivAt (linParamFlow Φ Φ' 𝒳 y θ₀)
      (-Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)
        (linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - y)) t := by
  have hd := hasDerivAt_matrixIt_toEuclideanLin (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
    (shallowNetVec Φ 𝒳 θ₀ - y) t
  exact (((Matrix.toEuclideanLin
    (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    hd).const_sub θ₀).congr_deriv
    (by simp only [LinearMap.coe_toContinuousLinearMap', linearizedNetVec_linParamFlow_sub])

/-- Linearized training ODE $\frac{d}{dt} f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t)
= -k_0 (f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t) - y)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_linearizedNetVec_linParamFlow (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) (t : ℝ) :
    HasDerivAt (fun s ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s))
      (-Matrix.toEuclideanLin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
        (linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - y)) t := by
  rw [show (fun s ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s)) =
      fun s ↦ shallowNetVec Φ 𝒳 θ₀ + Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)ᵀ
        (linParamFlow Φ Φ' 𝒳 y θ₀ s - θ₀) from
    funext fun _ ↦ linearizedNetVec_eq_add_toEuclideanLin Φ Φ' 𝒳 θ₀ _]
  refine (((Matrix.toEuclideanLin
    (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)ᵀ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ t).sub_const θ₀)).const_add _).congr_deriv ?_
  simp only [LinearMap.coe_toContinuousLinearMap', map_neg,
    ← datasetJacobianMatrix_transpose_mul_self, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply]

/-- Linearized test-output ODE $\frac{d}{dt} f^{\mathrm{lin}}(x; \overline{\theta}_t) =
-\langle k(x, \mathcal{X}; \theta_0),
f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t) - y \rangle$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_linearizedNet_linParamFlow (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) (t : ℝ) :
    HasDerivAt (fun s ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s))
      (-⟪empiricalNTKTestVec Φ Φ' x 𝒳 θ₀,
        linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - y⟫) t := by
  rw [funext fun s ↦ linearizedNet_linParamFlow Φ Φ' x 𝒳 y θ₀ s,
    linearizedNetVec_linParamFlow_sub]
  have hd := hasDerivAt_matrixIt_toEuclideanLin (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
    (shallowNetVec Φ 𝒳 θ₀ - y) t
  exact (((innerSL ℝ (empiricalNTKTestVec Φ Φ' x 𝒳 θ₀)).hasFDerivAt.comp_hasDerivAt t
    hd).const_sub (shallowNet Φ x θ₀)).congr_deriv (by simp only [innerSL_apply_apply])

/-- Uniqueness on `[0, ∞)` of solutions to the linearized parameter gradient flow ODE. -/
theorem eqOn_linParamFlow (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {θ₀ : ParamSpace n₀ n₁} {γ : ℝ → ParamSpace n₀ n₁}
    (h0 : γ 0 = θ₀) (hcont : ContinuousOn γ (Ici 0))
    (hderiv : ∀ t ∈ Ici 0, HasDerivWithinAt γ
      (-Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)
        (linearizedNetVec Φ Φ' 𝒳 θ₀ (γ t) - y)) (Ici 0) t) :
    EqOn γ (linParamFlow Φ Φ' 𝒳 y θ₀) (Ici 0) := by
  let J := (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)).toContinuousLinearMap
  let Jt := (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)ᵀ).toContinuousLinearMap
  let v : ParamSpace n₀ n₁ → ParamSpace n₀ n₁ :=
    fun θ ↦ -Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)
      (linearizedNetVec Φ Φ' 𝒳 θ₀ θ - y)
  have hv_lip : LipschitzWith (‖J‖₊ * ‖Jt‖₊) v := by
    refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : v θ₁ - v θ₂ = -(J (Jt (θ₁ - θ₂))) := by
      simp only [v, J, Jt, linearizedNetVec_eq_add_toEuclideanLin,
        LinearMap.coe_toContinuousLinearMap']
      rw [neg_sub_neg, ← map_sub, ← neg_sub, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub,
        ← map_sub, sub_sub_sub_cancel_right, map_neg]
    rw [hdiff, norm_neg, NNReal.coe_mul, mul_assoc]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Jt.le_opNorm _) (norm_nonneg _))
  intro t ht
  have hgron := dist_le_of_trajectories_ODE (v := fun _ θ ↦ v θ) (K := ‖J‖₊ * ‖Jt‖₊)
    (a := 0) (b := t) (f := γ) (g := linParamFlow Φ Φ' 𝒳 y θ₀) (δ := 0)
    (fun _ ↦ hv_lip) (hcont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hderiv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).continuousAt).continuousOn
    (fun s _ ↦ (hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).hasDerivWithinAt)
    (by simp [h0]) t ⟨ht, le_rfl⟩
  exact dist_le_zero.mp (by simpa using hgron)

/-- Continuity of `θ₀ ↦ linParamFlow Φ Φ' 𝒳 y θ₀ t` when `Φ` and `Φ'` are continuous. -/
theorem continuous_linParamFlow_init {Φ Φ' : ℝ → ℝ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Continuous (fun θ₀ : ParamSpace n₀ n₁ ↦ linParamFlow Φ Φ' 𝒳 y θ₀ t) := by
  have hgrad_cont : ∀ x : EuclideanSpace ℝ (Fin n₀),
      Continuous (shallowNetGrad Φ Φ' x : ParamSpace n₀ n₁ → ParamSpace n₀ n₁) := fun x ↦ by
    rw [funext (shallowNetGrad_def Φ Φ' x)]
    exact continuous_mkParams.comp ((continuous_matrix fun u v ↦
      (((continuous_const.mul continuous_const).mul (hΦ'.comp (continuous_preactivation x v))).mul
        ((PiLp.continuous_apply 2 _ v).comp continuous_outerWeights))).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun v ↦
        continuous_const.mul (hΦ.comp (continuous_preactivation x v)))))
  have hJ_cont : Continuous (datasetJacobianMatrix Φ Φ' 𝒳 :
      ParamSpace n₀ n₁ → Matrix (ParamIdx n₀ n₁) (Fin n) ℝ) :=
    continuous_matrix fun idx i ↦ (PiLp.continuous_apply 2 _ idx).comp (hgrad_cont (𝒳 i))
  have hk_cont : Continuous (empiricalNTKMatrix Φ Φ' 𝒳 :
      ParamSpace n₀ n₁ → Matrix (Fin n) (Fin n) ℝ) :=
    continuous_matrix fun i j ↦ by
      simp only [empiricalNTKMatrix_apply, empiricalNTK_def]
      exact (hgrad_cont (𝒳 i)).inner (hgrad_cont (𝒳 j))
  have hIt_cont : Continuous (fun θ₀ : ParamSpace n₀ n₁ ↦
      matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) := by
    rw [continuous_iff_seqContinuous]
    exact fun seq θ₀ hseq ↦ tendsto_matrixIt t (fun k ↦ isSymm_empiricalNTKMatrix Φ Φ' 𝒳 (seq k))
      (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) ((hk_cont.tendsto θ₀).comp hseq)
  exact continuous_id.sub (continuous_toEuclideanLin_apply hJ_cont
    (continuous_toEuclideanLin_apply hIt_cont
      ((continuous_shallowNetVec hΦ 𝒳).sub continuous_const)))
/-- Measurability of `θ₀ ↦ linParamFlow Φ Φ' 𝒳 y θ₀ t` when `Φ` and `Φ'` are continuous. -/
theorem measurable_linParamFlow_init {Φ Φ' : ℝ → ℝ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Measurable (fun θ₀ : ParamSpace n₀ n₁ ↦ linParamFlow Φ Φ' 𝒳 y θ₀ t) :=
  (continuous_linParamFlow_init hΦ hΦ' 𝒳 y t).measurable

/-- Exponential decay $\|f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t) - y\|_2 \le
e^{-\lambda_{\min}(k_0) t} \|f(\mathcal{X}; \theta_0) - y\|_2$ for $t \ge 0$. -/
theorem norm_linearizedNetVec_linParamFlow_sub_le (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - y‖ ≤
      Real.exp (-symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) * t) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ := by
  rw [linearizedNetVec_linParamFlow_sub]
  exact norm_exp_neg_smul_toEuclideanLin_le (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) ht _

/-- Infinite-time NTK prediction when $k(\mathcal{X}, \mathcal{X}; \theta_0)$ is positive
definite and $n \ge 1$. -/
theorem tendsto_linearizedNet_linParamFlow_atTop {Φ Φ' : ℝ → ℝ}
    {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)} {θ₀ : ParamSpace n₀ n₁}
    (hpd : (empiricalNTKMatrix Φ Φ' 𝒳 θ₀).PosDef) (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)) atTop
      (𝓝 (shallowNet Φ x θ₀ - ⟪empiricalNTKTestVec Φ Φ' x 𝒳 θ₀,
        Matrix.toEuclideanLin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)⁻¹
          (shallowNetVec Φ 𝒳 θ₀ - y)⟫)) := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set r₀ := shallowNetVec Φ 𝒳 θ₀ - y
  have hsymm : k₀.IsSymm := isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀
  have hpos : 0 < symmLamMin k₀ := (posDef_iff_symmLamMin_pos hsymm hn).mp hpd
  have hunit : IsUnit k₀ := (Matrix.isUnit_iff_isUnit_det k₀).mpr hpd.det_pos.ne'.isUnit
  set w := Matrix.toEuclideanLin k₀⁻¹ r₀
  have hexp_zero : Tendsto (fun t : ℝ ↦ Matrix.toEuclideanLin (NormedSpace.exp ((-t) • k₀)) w)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hneg : Tendsto (fun t : ℝ ↦ -symmLamMin k₀ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos) tendsto_id
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
        norm_exp_neg_smul_toEuclideanLin_le hsymm ht w)
      (by simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const ‖w‖)
  have hIt_tend : Tendsto (fun t : ℝ ↦ Matrix.toEuclideanLin (matrixIt t k₀) r₀) atTop (𝓝 w) := by
    have heq : ∀ t : ℝ, Matrix.toEuclideanLin (matrixIt t k₀) r₀ =
        w - Matrix.toEuclideanLin (NormedSpace.exp ((-t) • k₀)) w := fun t ↦ by
      rw [matrixIt_eq_sub_exp_mul_inv t hsymm hunit, Matrix.sub_mul, Matrix.one_mul,
        toEuclideanLin_sub]
      congr 1; simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toEuclideanLin, w]
    simp_rw [heq]; simpa only [sub_zero] using tendsto_const_nhds.sub hexp_zero
  simp_rw [linearizedNet_linParamFlow]
  exact tendsto_const_nhds.sub
    ((innerSL ℝ (empiricalNTKTestVec Φ Φ' x 𝒳 θ₀)).continuous.tendsto w |>.comp hIt_tend)

end LinearizedFlow

/-! ### 4. Limiting Gaussian Process $G_t$ -/

section LimitingGP

variable {n₀ n : ℕ}

/-- NNGP test-to-train covariance vector $\mathcal{K}(x, \mathcal{X}) \in \mathbb{R}^n$. -/
noncomputable def nngpTestVec (Φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ nngpKernel Φ x (𝒳 i)
/-- Limiting Gaussian process mean $\mu_t(x) = k_\infty(x, \mathcal{X}) I_t(k_\infty) y$. -/
noncomputable def gpMean (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n₀)) : ℝ :=
  ⟪limitingNTKTestVec Φ Φ' x 𝒳, Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)) y⟫
/-- Limiting Gaussian process training mean vector $(I - \exp(-t k_\infty)) y$. -/
noncomputable def gpTrainMean (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (1 - NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳)) y
/-- Limiting Gaussian process covariance kernel $\Sigma_t(x, x')$. -/
noncomputable def gpCov (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (t : ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) : ℝ :=
  let Itk := matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)
  nngpKernel Φ x x'
    - ⟪nngpTestVec Φ x 𝒳, Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' x' 𝒳)⟫
    - ⟪limitingNTKTestVec Φ Φ' x 𝒳, Matrix.toEuclideanLin Itk (nngpTestVec Φ x' 𝒳)⟫
    + ⟪Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' x 𝒳),
        Matrix.toEuclideanLin (nngpKernelMatrix Φ 𝒳)
          (Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' x' 𝒳))⟫
/-- Limiting Gaussian process training covariance matrix $\Sigma_t(\mathcal{X}, \mathcal{X})$. -/
noncomputable def gpTrainCov (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ gpCov Φ Φ' 𝒳 t (𝒳 i) (𝒳 j)

theorem nngpTestVec_def (Φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    nngpTestVec Φ x 𝒳 = WithLp.toLp 2 fun i ↦ nngpKernel Φ x (𝒳 i) := by rfl
theorem gpMean_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n₀)) : gpMean Φ Φ' 𝒳 y t x =
      ⟪limitingNTKTestVec Φ Φ' x 𝒳,
        Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)) y⟫ := by rfl
theorem gpTrainMean_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : gpTrainMean Φ Φ' 𝒳 y t =
      Matrix.toEuclideanLin (1 - NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳)) y := by rfl
theorem gpCov_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (t : ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) : gpCov Φ Φ' 𝒳 t x x' = nngpKernel Φ x x'
      - ⟪nngpTestVec Φ x 𝒳, Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
          (limitingNTKTestVec Φ Φ' x' 𝒳)⟫
      - ⟪limitingNTKTestVec Φ Φ' x 𝒳,
          Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)) (nngpTestVec Φ x' 𝒳)⟫
      + ⟪Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
            (limitingNTKTestVec Φ Φ' x 𝒳), Matrix.toEuclideanLin (nngpKernelMatrix Φ 𝒳)
          (Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
            (limitingNTKTestVec Φ Φ' x' 𝒳))⟫ := by rfl
theorem gpTrainCov_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (t : ℝ) :
    gpTrainCov Φ Φ' 𝒳 t = Matrix.of fun i j ↦ gpCov Φ Φ' 𝒳 t (𝒳 i) (𝒳 j) := by rfl
@[simp] theorem nngpTestVec_ofLp_apply (Φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (i : Fin n) :
    (nngpTestVec Φ x 𝒳).ofLp i = nngpKernel Φ x (𝒳 i) := by rfl
@[simp] theorem gpTrainCov_apply (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (t : ℝ) (i j : Fin n) : gpTrainCov Φ Φ' 𝒳 t i j = gpCov Φ Φ' 𝒳 t (𝒳 i) (𝒳 j) := by rfl

private lemma inner_toEuclideanLin_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin M v⟫ = ⟪Matrix.toEuclideanLin M u, v⟫ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq] at hadj
  rw [← LinearMap.adjoint_inner_left, ← hadj]

/-- The $i$-th coordinate of `gpTrainMean` coincides with `gpMean` evaluated at `𝒳 i`. -/
theorem gpTrainMean_ofLp_apply (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    (gpTrainMean Φ Φ' 𝒳 y t).ofLp i = gpMean Φ Φ' 𝒳 y t (𝒳 i) := by
  rw [gpTrainMean_def, gpMean_def, ← self_mul_matrixIt t (isSymm_limitingNTKMatrix Φ Φ' 𝒳)]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, limitingNTKMatrix_apply, limitingNTKTestVec_ofLp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Symmetry of the limiting Gaussian process covariance kernel `gpCov`. -/
theorem gpCov_comm (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (t : ℝ) (x x' : EuclideanSpace ℝ (Fin n₀)) : gpCov Φ Φ' 𝒳 t x x' = gpCov Φ Φ' 𝒳 t x' x := by
  set Itk := matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)
  have hIt := isSymm_matrixIt t (isSymm_limitingNTKMatrix Φ Φ' 𝒳)
  have h1 (a b) : ⟪nngpTestVec Φ a 𝒳, Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' b 𝒳)⟫ =
      ⟪limitingNTKTestVec Φ Φ' b 𝒳, Matrix.toEuclideanLin Itk (nngpTestVec Φ a 𝒳)⟫ := by
    rw [inner_toEuclideanLin_symm hIt, real_inner_comm]
  have h3 : ⟪Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' x 𝒳),
      Matrix.toEuclideanLin (nngpKernelMatrix Φ 𝒳)
        (Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' x' 𝒳))⟫ =
      ⟪Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' x' 𝒳),
        Matrix.toEuclideanLin (nngpKernelMatrix Φ 𝒳)
          (Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' x 𝒳))⟫ := by
    rw [inner_toEuclideanLin_symm (isSymm_nngpKernelMatrix Φ 𝒳), real_inner_comm]
  rw [gpCov_def, gpCov_def, nngpKernel_comm Φ x x', h1 x x', ← h1 x' x, h3]; ring
/-- Factorization $\Sigma_t(\mathcal{X}, \mathcal{X}) =
\exp(-t k_\infty) \mathcal{K}(\mathcal{X}, \mathcal{X}) \exp(-t k_\infty)$. -/
theorem gpTrainCov_eq_exp_mul_nngp_mul_exp (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (t : ℝ) : gpTrainCov Φ Φ' 𝒳 t =
      NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳) * nngpKernelMatrix Φ 𝒳 *
        NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳) := by
  set kInf := limitingNTKMatrix Φ Φ' 𝒳; set K := nngpKernelMatrix Φ 𝒳; set Itk := matrixIt t kInf
  have hk_symm : kInf.IsSymm := isSymm_limitingNTKMatrix Φ Φ' 𝒳
  have hIt_symm : Itk.IsSymm := isSymm_matrixIt t hk_symm
  have hK_symm : K.IsSymm := isSymm_nngpKernelMatrix Φ 𝒳
  have hE1 : NormedSpace.exp ((-t) • kInf) = 1 - kInf * Itk := by
    rw [self_mul_matrixIt t hk_symm]; abel
  have hE2 : NormedSpace.exp ((-t) • kInf) = 1 - Itk * kInf := by
    rw [matrixIt_mul_self t hk_symm]; abel
  have hexpand : NormedSpace.exp ((-t) • kInf) * K * NormedSpace.exp ((-t) • kInf) =
      K - K * Itk * kInf - kInf * Itk * K + kInf * Itk * K * Itk * kInf := by
    rw [congrArg₂ (· * ·) (congrArg (· * K) hE1) hE2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hexpand]; ext i j
  simp only [gpTrainCov_apply, gpCov_def, Matrix.add_apply, Matrix.sub_apply]
  have hcol_K (a : Fin n) : nngpTestVec Φ (𝒳 a) 𝒳 =
      Matrix.toEuclideanLin K (EuclideanSpace.single a 1) := by
    ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single, K,
      nngpKernel_comm Φ (𝒳 a) (𝒳 r)]
  have hcol_k (a : Fin n) : limitingNTKTestVec Φ Φ' (𝒳 a) 𝒳 =
      Matrix.toEuclideanLin kInf (EuclideanSpace.single a 1) := by
    ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single, kInf,
      limitingNTK_comm Φ Φ' (𝒳 a) (𝒳 r)]
  have hentry (M : Matrix (Fin n) (Fin n) ℝ) :
      ⟪EuclideanSpace.single i (1 : ℝ), Matrix.toEuclideanLin M (EuclideanSpace.single j 1)⟫ =
        M i j := by
    rw [EuclideanSpace.inner_single_left]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
  have ht1 : ⟪nngpTestVec Φ (𝒳 i) 𝒳,
      Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' (𝒳 j) 𝒳)⟫ = (K * Itk * kInf) i j := by
    rw [hcol_K i, hcol_k j, ← inner_toEuclideanLin_symm hK_symm, ← hentry (K * Itk * kInf)]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have ht2 : ⟪limitingNTKTestVec Φ Φ' (𝒳 i) 𝒳,
      Matrix.toEuclideanLin Itk (nngpTestVec Φ (𝒳 j) 𝒳)⟫ = (kInf * Itk * K) i j := by
    rw [hcol_k i, hcol_K j, ← inner_toEuclideanLin_symm hk_symm, ← hentry (kInf * Itk * K)]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have ht3 : ⟪Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' (𝒳 i) 𝒳),
      Matrix.toEuclideanLin K (Matrix.toEuclideanLin Itk (limitingNTKTestVec Φ Φ' (𝒳 j) 𝒳))⟫ =
      (kInf * Itk * K * Itk * kInf) i j := by
    rw [hcol_k i, hcol_k j, ← inner_toEuclideanLin_symm hIt_symm,
      ← inner_toEuclideanLin_symm hk_symm, ← hentry (kInf * Itk * K * Itk * kInf)]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [ht1, ht2, ht3]; simp [K]
/-- Positive semidefiniteness of `gpTrainCov Φ Φ' 𝒳 t` under `IsBoundedLipActivation Φ Φ'`. -/
theorem posSemidef_gpTrainCov {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (t : ℝ) : (gpTrainCov Φ Φ' 𝒳 t).PosSemidef := by
  rw [gpTrainCov_eq_exp_mul_nngp_mul_exp]
  have hexp_symm : (NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳)).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.exp_transpose, Matrix.transpose_smul,
      (isSymm_limitingNTKMatrix Φ Φ' 𝒳).eq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hexp_symm.eq] using
    (hΦ.posSemidef_nngpKernelMatrix 𝒳).mul_mul_conjTranspose_same
      (NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳))

private lemma snoc_nngp_quad_eq_gpCov (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n₀)) :
    let a := Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
      (limitingNTKTestVec Φ Φ' x 𝒳)
    let c : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ -a.ofLp i) 1
    c ⬝ᵥ (nngpKernelMatrix Φ (Fin.snoc 𝒳 x) *ᵥ c) = gpCov Φ Φ' 𝒳 t x x := by
  intro a c
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    nngpKernelMatrix_apply, c, one_mul, mul_one]
  have hsum1 : ∑ i : Fin n, (-a.ofLp i) *
      ((∑ j : Fin n, nngpKernel Φ (𝒳 i) (𝒳 j) * (-a.ofLp j)) + nngpKernel Φ (𝒳 i) x) =
      ⟪a, Matrix.toEuclideanLin (nngpKernelMatrix Φ 𝒳) a⟫ - ⟪nngpTestVec Φ x 𝒳, a⟫ := by
    simp_rw [mul_add, Finset.sum_add_distrib, neg_mul]
    have hA : ∑ i : Fin n, -(a.ofLp i * ∑ j : Fin n, nngpKernel Φ (𝒳 i) (𝒳 j) * (-a.ofLp j)) =
        ⟪a, Matrix.toEuclideanLin (nngpKernelMatrix Φ 𝒳) a⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, nngpKernelMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg, neg_neg, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hB : ∑ i : Fin n, -(a.ofLp i * nngpKernel Φ (𝒳 i) x) = -⟪nngpTestVec Φ x 𝒳, a⟫ := by
      rw [Finset.sum_neg_distrib]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nngpTestVec_ofLp_apply]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [nngpKernel_comm Φ (𝒳 i) x]
    rw [hA, hB, sub_eq_add_neg]
  have hsum2 : ∑ j : Fin n, nngpKernel Φ x (𝒳 j) * (-a.ofLp j) = -⟪nngpTestVec Φ x 𝒳, a⟫ := by
    simp only [mul_neg, Finset.sum_neg_distrib, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, nngpTestVec_ofLp_apply]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum1, hsum2, gpCov_def,
    inner_toEuclideanLin_symm (isSymm_matrixIt t (isSymm_limitingNTKMatrix Φ Φ' 𝒳))
      (limitingNTKTestVec Φ Φ' x 𝒳), real_inner_comm _ (nngpTestVec Φ x 𝒳)]; ring
/-- Nonnegativity of `gpCov Φ Φ' 𝒳 t x x` under `IsBoundedLipActivation Φ Φ'`. -/
theorem gpCov_self_nonneg {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n₀)) :
    0 ≤ gpCov Φ Φ' 𝒳 t x x := by
  rw [← snoc_nngp_quad_eq_gpCov Φ Φ' 𝒳 t x]
  simpa only [star_trivial] using
    (hΦ.posSemidef_nngpKernelMatrix (Fin.snoc 𝒳 x)).dotProduct_mulVec_nonneg _

/-- Limiting Gaussian process law on the training set $\mathcal{X}$ at time $t$. -/
noncomputable def gpTrainLaw (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (gpTrainMean Φ Φ' 𝒳 y t) (gpTrainCov Φ Φ' 𝒳 t)
/-- Limiting Gaussian process scalar law $\mathcal{N}(\mu_t(x), \Sigma_t(x, x))$ at $x$. -/
noncomputable def gpTestLaw (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n₀)) : Measure ℝ :=
  gaussianReal (gpMean Φ Φ' 𝒳 y t x) (Real.toNNReal (gpCov Φ Φ' 𝒳 t x x))
/-- Limiting Gaussian process law at test point $x$ embedded into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def gpTestLawEuclid (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n₀)) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  (gpTestLaw Φ Φ' 𝒳 y t x).map ProbabilityTheory.euclideanSpaceFinOneEquiv
theorem gpTrainLaw_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : gpTrainLaw Φ Φ' 𝒳 y t =
      multivariateGaussian (gpTrainMean Φ Φ' 𝒳 y t) (gpTrainCov Φ Φ' 𝒳 t) := by rfl
theorem gpTestLaw_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n₀)) :
    gpTestLaw Φ Φ' 𝒳 y t x =
      gaussianReal (gpMean Φ Φ' 𝒳 y t x) (Real.toNNReal (gpCov Φ Φ' 𝒳 t x x)) := by rfl
theorem gpTestLawEuclid_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n₀)) :
    gpTestLawEuclid Φ Φ' 𝒳 y t x =
      (gpTestLaw Φ Φ' 𝒳 y t x).map ProbabilityTheory.euclideanSpaceFinOneEquiv := by rfl
/-- `gpTrainLaw` is a probability measure. -/
instance instIsProbabilityMeasureGpTrainLaw (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    IsProbabilityMeasure (gpTrainLaw Φ Φ' 𝒳 y t) := by rw [gpTrainLaw_def]; infer_instance
/-- `gpTestLaw` is a probability measure. -/
instance instIsProbabilityMeasureGpTestLaw (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) :
    IsProbabilityMeasure (gpTestLaw Φ Φ' 𝒳 y t x) := by rw [gpTestLaw_def]; infer_instance
/-- `gpTestLawEuclid` is a probability measure. -/
instance instIsProbabilityMeasureGpTestLawEuclid (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) : IsProbabilityMeasure (gpTestLawEuclid Φ Φ' 𝒳 y t x) :=
  { measure_univ := by
      rw [gpTestLawEuclid_def, Measure.map_apply
        ProbabilityTheory.euclideanSpaceFinOneEquiv.continuous.measurable .univ,
        Set.preimage_univ, measure_univ] }
/-- `TauCeti.wassersteinEDist` to `gpTestLawEuclid` equals distance to `gpTestLaw` on `ℝ`. -/
theorem wassersteinEDist_gpTestLawEuclid (p : ℝ≥0∞) (μ : Measure ℝ) (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) :
    TauCeti.wassersteinEDist p
        (μ.map ProbabilityTheory.euclideanSpaceFinOneEquiv) (gpTestLawEuclid Φ Φ' 𝒳 y t x) =
      TauCeti.wassersteinEDist p μ (gpTestLaw Φ Φ' 𝒳 y t x) :=
  ProbabilityTheory.wassersteinEDist_map_linearIsometryEquiv
    ProbabilityTheory.euclideanSpaceFinOneEquiv p μ (gpTestLaw Φ Φ' 𝒳 y t x)

/-- Joint NNGP Gaussian law for $(G_0(\mathcal{X}), G_0(x)) \in \mathbb{R}^{n+1}$. -/
noncomputable def gpJointInitLaw (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (x : EuclideanSpace ℝ (Fin n₀)) : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  multivariateGaussian 0 (nngpKernelMatrix Φ (Fin.snoc 𝒳 x))
/-- Pathwise training-set realization $G_t^{\mathcal{X}}$ driven by $g \in \mathbb{R}^{n+1}$. -/
noncomputable def gpTrainSample (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳))
    (WithLp.toLp 2 fun i ↦ g.ofLp i.castSucc) + gpTrainMean Φ Φ' 𝒳 y t
/-- Pathwise test-point realization $G_t^x$ driven by $g \in \mathbb{R}^{n+1}$. -/
noncomputable def gpTestSample (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (g : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  g.ofLp (Fin.last n) - ⟪limitingNTKTestVec Φ Φ' x 𝒳,
    Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
      ((WithLp.toLp 2 fun i ↦ g.ofLp i.castSucc) - y)⟫
theorem gpJointInitLaw_def (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (x : EuclideanSpace ℝ (Fin n₀)) :
    gpJointInitLaw Φ 𝒳 x = multivariateGaussian 0 (nngpKernelMatrix Φ (Fin.snoc 𝒳 x)) := by rfl
theorem gpTrainSample_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    gpTrainSample Φ Φ' 𝒳 y t g =
      Matrix.toEuclideanLin (NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳))
        (WithLp.toLp 2 fun i ↦ g.ofLp i.castSucc) + gpTrainMean Φ Φ' 𝒳 y t := by rfl
theorem gpTestSample_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (g : EuclideanSpace ℝ (Fin (n + 1))) : gpTestSample Φ Φ' 𝒳 y t x g =
      g.ofLp (Fin.last n) - ⟪limitingNTKTestVec Φ Φ' x 𝒳,
        Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
          ((WithLp.toLp 2 fun i ↦ g.ofLp i.castSucc) - y)⟫ := by rfl
/-- `gpJointInitLaw` is a probability measure. -/
instance instIsProbabilityMeasureGpJointInitLaw (Φ : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (x : EuclideanSpace ℝ (Fin n₀)) :
    IsProbabilityMeasure (gpJointInitLaw Φ 𝒳 x) := by rw [gpJointInitLaw_def]; infer_instance
private lemma continuous_initProj : Continuous (fun g : EuclideanSpace ℝ (Fin (n + 1)) ↦
    (WithLp.toLp 2 fun i : Fin n ↦ g.ofLp i.castSucc : EuclideanSpace ℝ (Fin n))) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)
/-- Continuity of `gpTrainSample Φ Φ' 𝒳 y t`. -/
@[fun_prop] theorem continuous_gpTrainSample (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Continuous (gpTrainSample Φ Φ' 𝒳 y t) :=
  ((Matrix.toEuclideanLin (NormedSpace.exp ((-t) •
    limitingNTKMatrix Φ Φ' 𝒳))).toContinuousLinearMap.continuous.comp continuous_initProj).add
    continuous_const
/-- Measurability of `gpTrainSample Φ Φ' 𝒳 y t`. -/
@[fun_prop] theorem measurable_gpTrainSample (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Measurable (gpTrainSample Φ Φ' 𝒳 y t) := (continuous_gpTrainSample Φ Φ' 𝒳 y t).measurable
/-- Continuity of `gpTestSample Φ Φ' 𝒳 y t x`. -/
@[fun_prop] theorem continuous_gpTestSample (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) : Continuous (gpTestSample Φ Φ' 𝒳 y t x) :=
  (PiLp.continuous_apply 2 _ (Fin.last n)).sub
    ((innerSL ℝ (limitingNTKTestVec Φ Φ' x 𝒳)).continuous.comp
      ((Matrix.toEuclideanLin
        (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))).toContinuousLinearMap.continuous.comp
        (continuous_initProj.sub continuous_const)))
/-- Measurability of `gpTestSample Φ Φ' 𝒳 y t x`. -/
@[fun_prop] theorem measurable_gpTestSample (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) : Measurable (gpTestSample Φ Φ' 𝒳 y t x) :=
  (continuous_gpTestSample Φ Φ' 𝒳 y t x).measurable
/-- Residual formula $G_t^{\mathcal{X}}(g) - y = \exp(-t k_\infty) (g_{\mathcal{X}} - y)$. -/
theorem gpTrainSample_sub (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (g : EuclideanSpace ℝ (Fin (n + 1))) :
    gpTrainSample Φ Φ' 𝒳 y t g - y =
      Matrix.toEuclideanLin (NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳))
        ((WithLp.toLp 2 fun i ↦ g.ofLp i.castSucc) - y) := by
  rw [gpTrainSample_def, gpTrainMean_def, toEuclideanLin_sub, toEuclideanLin_one, map_sub]; abel
/-- Pathwise training ODE $\frac{d}{dt} G_t^{\mathcal{X}}(g) =
-k_\infty (G_t^{\mathcal{X}}(g) - y)$. -/
theorem hasDerivAt_gpTrainSample (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    HasDerivAt (fun s ↦ gpTrainSample Φ Φ' 𝒳 y s g)
      (-Matrix.toEuclideanLin (limitingNTKMatrix Φ Φ' 𝒳) (gpTrainSample Φ Φ' 𝒳 y t g - y)) t := by
  set kInf := limitingNTKMatrix Φ Φ' 𝒳
  set gTrain : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ g.ofLp i.castSucc
  have hsymm : kInf.IsSymm := isSymm_limitingNTKMatrix Φ Φ' 𝒳
  have hfun : (fun s ↦ gpTrainSample Φ Φ' 𝒳 y s g) = fun s ↦ gTrain -
      Matrix.toEuclideanLin kInf (Matrix.toEuclideanLin (matrixIt s kInf) (gTrain - y)) := by
    funext s
    have hmul : Matrix.toEuclideanLin kInf (Matrix.toEuclideanLin (matrixIt s kInf)
          (gTrain - y)) =
        Matrix.toEuclideanLin (1 - NormedSpace.exp ((-s) • kInf)) (gTrain - y) := by
      rw [← self_mul_matrixIt s hsymm]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, eq_add_of_sub_eq (gpTrainSample_sub Φ Φ' 𝒳 y s g), toEuclideanLin_sub,
      toEuclideanLin_one]
    dsimp only [gTrain, kInf]; abel
  rw [hfun, gpTrainSample_sub]
  have hd := hasDerivAt_matrixIt_toEuclideanLin hsymm (gTrain - y) t
  exact (((Matrix.toEuclideanLin kInf).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    hd).const_sub gTrain).congr_deriv
    (by simp only [LinearMap.coe_toContinuousLinearMap', kInf, gTrain])
/-- Pathwise test ODE $\frac{d}{dt} G_t^x(g) =
-\langle k_\infty(x, \mathcal{X}), G_t^{\mathcal{X}}(g) - y \rangle$. -/
theorem hasDerivAt_gpTestSample (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n₀))
    (g : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    HasDerivAt (fun s ↦ gpTestSample Φ Φ' 𝒳 y s x g)
      (-⟪limitingNTKTestVec Φ Φ' x 𝒳, gpTrainSample Φ Φ' 𝒳 y t g - y⟫) t := by
  rw [gpTrainSample_sub]
  have hd := hasDerivAt_matrixIt_toEuclideanLin (isSymm_limitingNTKMatrix Φ Φ' 𝒳)
    ((WithLp.toLp 2 fun i ↦ g.ofLp i.castSucc) - y) t
  have hcomp := (innerSL ℝ (limitingNTKTestVec Φ Φ' x 𝒳)).hasFDerivAt.comp_hasDerivAt t hd
  exact (hcomp.const_sub (g.ofLp (Fin.last n))).congr_deriv (by simp only [innerSL_apply_apply])

private lemma integral_exp_inner_add_gpJointInitLaw {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (x : EuclideanSpace ℝ (Fin n₀)) (η : EuclideanSpace ℝ (Fin (n + 1))) (m : ℝ) :
    ∫ g, Complex.exp (((⟪g, η⟫ + m : ℝ) : ℂ) * Complex.I) ∂(gpJointInitLaw Φ 𝒳 x) =
      Complex.exp ((m : ℂ) * Complex.I -
        Complex.ofReal (η.ofLp ⬝ᵥ (nngpKernelMatrix Φ (Fin.snoc 𝒳 x) *ᵥ η.ofLp)) / 2) := by
  have h : ∫ g, Complex.exp (((⟪g, η⟫ + m : ℝ) : ℂ) * Complex.I) ∂(gpJointInitLaw Φ 𝒳 x) =
      Complex.exp ((m : ℂ) * Complex.I) * MeasureTheory.charFun (gpJointInitLaw Φ 𝒳 x) η := by
    rw [MeasureTheory.charFun_apply, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun g ↦ by
      dsimp only; rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm])
  rw [h, gpJointInitLaw_def,
    charFun_multivariateGaussian (hΦ.posSemidef_nngpKernelMatrix (Fin.snoc 𝒳 x)) η]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1
/-- Pushforward of `gpJointInitLaw Φ 𝒳 x` along `gpTrainSample` equals `gpTrainLaw`. -/
theorem map_gpTrainSample {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) :
    (gpJointInitLaw Φ 𝒳 x).map (gpTrainSample Φ Φ' 𝒳 y t) = gpTrainLaw Φ Φ' 𝒳 y t := by
  apply Measure.ext_of_charFun; ext ξ
  rw [MeasureTheory.charFun_apply, MeasureTheory.integral_map
      (measurable_gpTrainSample Φ Φ' 𝒳 y t).aemeasurable (by fun_prop),
    gpTrainLaw_def, charFun_multivariateGaussian (posSemidef_gpTrainCov hΦ 𝒳 t) ξ]
  set E := NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳)
  have hE_symm : E.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.exp_transpose, Matrix.transpose_smul,
      (isSymm_limitingNTKMatrix Φ Φ' 𝒳).eq]
  set η : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ (Matrix.toEuclideanLin E ξ).ofLp i) 0)
  have hinner : ∀ g : EuclideanSpace ℝ (Fin (n + 1)),
      ⟪gpTrainSample Φ Φ' 𝒳 y t g, ξ⟫ = ⟪g, η⟫ + ⟪gpTrainMean Φ Φ' 𝒳 y t, ξ⟫ := fun g ↦ by
    rw [gpTrainSample_def, inner_add_left]; congr 1
    rw [← inner_toEuclideanLin_symm hE_symm, real_inner_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, η]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp_rw [hinner]; rw [integral_exp_inner_add_gpJointInitLaw hΦ]; congr 1
  have hquad : η.ofLp ⬝ᵥ (nngpKernelMatrix Φ (Fin.snoc 𝒳 x) *ᵥ η.ofLp) =
      ξ.ofLp ⬝ᵥ (gpTrainCov Φ Φ' 𝒳 t *ᵥ ξ.ofLp) := by
    rw [gpTrainCov_eq_exp_mul_nngp_mul_exp]
    have hη_dot : η.ofLp ⬝ᵥ (nngpKernelMatrix Φ (Fin.snoc 𝒳 x) *ᵥ η.ofLp) =
        (Matrix.toEuclideanLin E ξ).ofLp ⬝ᵥ
          (nngpKernelMatrix Φ 𝒳 *ᵥ (Matrix.toEuclideanLin E ξ).ofLp) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        nngpKernelMatrix_apply, η, zero_mul, mul_zero, add_zero]
    have hinner_dot : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)),
        u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = ⟪u, Matrix.toEuclideanLin M u⟫ := fun M u ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hη_dot, hinner_dot, hinner_dot, Matrix.inner_toEuclideanLin_toEuclideanLin E
      (nngpKernelMatrix Φ 𝒳) ξ, Matrix.conjTranspose_eq_transpose_of_trivial, hE_symm.eq]
  rw [hquad, real_inner_comm]
/-- Pushforward of `gpJointInitLaw Φ 𝒳 x` along `gpTestSample` equals `gpTestLaw`. -/
theorem map_gpTestSample {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) :
    (gpJointInitLaw Φ 𝒳 x).map (gpTestSample Φ Φ' 𝒳 y t x) = gpTestLaw Φ Φ' 𝒳 y t x := by
  apply Measure.ext_of_charFun; ext u
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.integral_map
      (measurable_gpTestSample Φ Φ' 𝒳 y t x).aemeasurable (by fun_prop),
    gpTestLaw_def, charFun_gaussianReal u]
  set kInf := limitingNTKMatrix Φ Φ' 𝒳
  have hIt_symm : (matrixIt t kInf).IsSymm := isSymm_matrixIt t (isSymm_limitingNTKMatrix Φ Φ' 𝒳)
  set a := Matrix.toEuclideanLin (matrixIt t kInf) (limitingNTKTestVec Φ Φ' x 𝒳)
  set η : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ -a.ofLp i) 1)
  have hval : ∀ g : EuclideanSpace ℝ (Fin (n + 1)),
      (u : ℂ) * (gpTestSample Φ Φ' 𝒳 y t x g : ℂ) * Complex.I =
        (((⟪g, u • η⟫ + u * gpMean Φ Φ' 𝒳 y t x : ℝ) : ℂ) * Complex.I) := fun g ↦ by
    have hg : gpTestSample Φ Φ' 𝒳 y t x g = ⟪g, η⟫ + gpMean Φ Φ' 𝒳 y t x := by
      rw [gpTestSample_def, gpMean_def, map_sub, inner_sub_right,
        inner_toEuclideanLin_symm hIt_symm]
      have h2 : ⟪g, η⟫ = g.ofLp (Fin.last n) - ⟪a, WithLp.toLp 2 fun i ↦ g.ofLp i.castSucc⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last, η, one_mul, neg_mul, Finset.sum_neg_distrib]
        rw [sub_eq_add_neg, add_comm]; congr 2; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [h2]; ring
    rw [hg, inner_smul_right]; push_cast; ring
  simp_rw [hval]; rw [integral_exp_inner_add_gpJointInitLaw hΦ]; congr 1
  have hquad_u : (u • η).ofLp ⬝ᵥ (nngpKernelMatrix Φ (Fin.snoc 𝒳 x) *ᵥ (u • η).ofLp) =
      u ^ 2 * gpCov Φ Φ' 𝒳 t x x := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, snoc_nngp_quad_eq_gpCov Φ Φ' 𝒳 t x]; ring
  rw [hquad_u, Real.coe_toNNReal _ (gpCov_self_nonneg hΦ 𝒳 t x)]; push_cast; ring
/-- Pushforward of `gpJointInitLaw` along `euclideanSpaceFinOneEquiv ∘ gpTestSample`. -/
theorem map_gpTestSample_euclid {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) :
    (gpJointInitLaw Φ 𝒳 x).map
        (fun g ↦ ProbabilityTheory.euclideanSpaceFinOneEquiv (gpTestSample Φ Φ' 𝒳 y t x g)) =
      gpTestLawEuclid Φ Φ' 𝒳 y t x := by
  rw [gpTestLawEuclid_def, ← map_gpTestSample hΦ 𝒳 y t x,
    Measure.map_map ProbabilityTheory.euclideanSpaceFinOneEquiv.continuous.measurable
      (measurable_gpTestSample Φ Φ' 𝒳 y t x)]
  congr 1

end LimitingGP

end Papers.arxiv_2509_24544
