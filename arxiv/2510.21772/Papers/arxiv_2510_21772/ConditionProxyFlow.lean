module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Chebyshev Moment
   Regularization (CMR): Condition-Number Control with Moment Shaping", arXiv:2510.21772 (v1),
   https://arxiv.org/abs/2510.21772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2510_21772.Method
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.Morse.GradientFlow
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Condition Proxy Gradient, Monotone Gradient-Flow Descent, and Log-Condition Control

This module formalizes Section 3 — Theorem 1 and
Corollary 2 — together with Appendix B.1 Lemma and Appendix B.2 of Jinwoo Baek, *Chebyshev
Moment Regularization
(CMR): Condition-Number Control with Moment Shaping* (`arXiv:2510.21772v1`):

1. **Simple Gram eigenvalues, singular vector pairs, and rank-one outer products**:
   `IsSimpleGramEigenvalue`, `IsSingularVectorPair`, existence of unit eigenvectors and singular
   vector pairs (`exists_unit_eigenvector_gramMatrix`, `IsSingularVectorPair.of_gram_eigenvector`,
   `exists_singularVectorPair_spectralNorm`, `exists_singularVectorPair_minSingularValue`),
   `frobenius_inner_vecMulVec`, `frobenius_norm_sq_vecMulVec`, `frobenius_norm_vecMulVec`, and
   `IsSingularVectorPair.orthogonal_of_ne`.
2. **Continuity and Frobenius gradients of simple Gram eigenvalues and extremal singular values**:
   `continuous_gramEigenvalue`, `continuous_gramMaxEigenvalue`, `continuous_gramMinEigenvalue`,
   `hasGradientAt_gramEigenvalue_of_simple`, `hasGradientAt_gramMaxEigenvalue_of_simple`,
   `hasGradientAt_gramMinEigenvalue_of_simple`, `hasGradientAt_spectralNorm_of_simple`, and
   `hasGradientAt_minSingularValue_of_simple`.
3. **Appendix B.1 Lemma**:
   `hasGradientAt_condProxy_of_simple`, `gradient_condProxy_of_simple`,
   `norm_sq_gradient_condProxy_of_simple`, `gradient_condProxy_ne_zero_of_simple`, and the
   vector-free generic statements `differentiableAt_condProxy_of_simple`,
   `norm_sq_gradient_condProxy_eq_of_simple`, and `gradient_condProxy_ne_zero_of_simple'` (covering
   both full-rank and rank-deficient $\sigma_{\min}(W) = 0$ matrices for $n \ge 2$).
4. **Section 3 Theorem 1 & Corollary 2**:
   `hasDerivAt_condProxy_along_gradientFlow`, `deriv_condProxy_along_gradientFlow_eq`,
   `deriv_condProxy_along_gradientFlow_nonpos`, `deriv_condProxy_along_gradientFlow_neg`,
   `condProxy_antitoneOn_along_gradientFlow`, `condProxy_strictAntiOn_along_gradientFlow`,
   `TauCeti` integral-curve and negative-gradient flow bridges,
   `log_pinvL2CondNumber_eq_condProxy_add`, `log_l2CondNumber_eq_condProxy_add`,
   `condProxy_lt_log_pinvL2CondNumber`, `log_pinvL2CondNumber_le_condProxy_add_div`,
   `log_pinvL2CondNumber_le_of_condProxy_le`, `log_pinvL2CondNumber_gradientFlow_le`, and
   `tendsto_condProxy_nhdsGT_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21772

open Filter Matrix
open scoped BigOperators Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### Simple Gram Eigenvalues, Singular Vector Pairs, and Rank-One Outer Products -/

/-- The `k`-th decreasing eigenvalue `(isHermitian_gramMatrix W).eigenvalues₀ k` of the source
Gram matrix `G = Wᵀ * W` is simple if every other index `j ≠ k` has a strictly different
eigenvalue (Section 3, line 99; Appendix B.1, line 378). -/
def IsSimpleGramEigenvalue [DecidableEq n] (W : Matrix m n ℝ) (k : Fin (Fintype.card n)) : Prop :=
  ∀ j : Fin (Fintype.card n), j ≠ k →
    (isHermitian_gramMatrix W).eigenvalues₀ j ≠ (isHermitian_gramMatrix W).eigenvalues₀ k

theorem isSimpleGramEigenvalue_def [DecidableEq n] (W : Matrix m n ℝ)
    (k : Fin (Fintype.card n)) :
    IsSimpleGramEigenvalue W k ↔
      ∀ j : Fin (Fintype.card n), j ≠ k →
        (isHermitian_gramMatrix W).eigenvalues₀ j ≠ (isHermitian_gramMatrix W).eigenvalues₀ k := by
  rfl

/-- A pair `(u, v) : (m → ℝ) × (n → ℝ)` is a unit left/right singular vector pair of
`W : Matrix m n ℝ` for singular value `σ : ℝ` if `‖u‖₂ = 1`, `‖v‖₂ = 1`, `W v = σ u`, and
`Wᵀ u = σ v` (Appendix B.1 Lemma). -/
def IsSingularVectorPair (W : Matrix m n ℝ) (σ : ℝ) (u : m → ℝ) (v : n → ℝ) : Prop :=
  u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ W *ᵥ v = σ • u ∧ Wᵀ *ᵥ u = σ • v

theorem isSingularVectorPair_def (W : Matrix m n ℝ) (σ : ℝ) (u : m → ℝ) (v : n → ℝ) :
    IsSingularVectorPair W σ u v ↔
      u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ W *ᵥ v = σ • u ∧ Wᵀ *ᵥ u = σ • v := by rfl

/-- If `(u, v)` is a singular vector pair of `W` for singular value `σ`, then `v` is a unit
eigenvector of `G = Wᵀ * W` with eigenvalue `σ ^ 2`. -/
theorem IsSingularVectorPair.gramMatrix_mulVec {W : Matrix m n ℝ} {σ : ℝ} {u : m → ℝ} {v : n → ℝ}
    (h : IsSingularVectorPair W σ u v) : gramMatrix W *ᵥ v = (σ ^ 2) • v := by
  rcases h with ⟨_, _, hWv, hWTu⟩
  rw [gramMatrix_def, ← mulVec_mulVec, hWv, mulVec_smul, hWTu, smul_smul, sq]

/-- If `v` is a unit eigenvector of `G = Wᵀ * W` with eigenvalue `σ ^ 2` for `σ > 0`, then
`u = σ⁻¹ • (W *ᵥ v)` pairs with `v` to form a unit singular vector pair for `σ`. -/
theorem IsSingularVectorPair.of_gram_eigenvector {W : Matrix m n ℝ} {σ : ℝ} (hσ : 0 < σ)
    {v : n → ℝ} (hv_unit : v ⬝ᵥ v = 1) (hv_eig : gramMatrix W *ᵥ v = (σ ^ 2) • v) :
    IsSingularVectorPair W σ (σ⁻¹ • (W *ᵥ v)) v := by
  have hWv_sq : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = σ ^ 2 := by
    calc (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = (v ᵥ* Wᵀ) ⬝ᵥ (W *ᵥ v) := by
          rw [← vecMul_transpose]
      _ = v ⬝ᵥ (Wᵀ *ᵥ (W *ᵥ v)) := (dotProduct_mulVec v Wᵀ (W *ᵥ v)).symm
      _ = v ⬝ᵥ (gramMatrix W *ᵥ v) := by rw [gramMatrix_def, mulVec_mulVec]
      _ = v ⬝ᵥ ((σ ^ 2) • v) := by rw [hv_eig]
      _ = σ ^ 2 := by rw [dotProduct_smul, hv_unit, smul_eq_mul, mul_one]
  refine ⟨?_, hv_unit, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hWv_sq]
    field_simp [hσ.ne']
  · rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  · rw [mulVec_smul, mulVec_mulVec, ← gramMatrix_def, hv_eig, smul_smul]
    congr 1
    field_simp [hσ.ne']

omit [Fintype m] in
private theorem mul_vecMulVec_self (W : Matrix m n ℝ) (v : n → ℝ) :
    W * vecMulVec v v = vecMulVec (W *ᵥ v) v := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- For a singular vector pair `(u, v)` of `W` with singular value `σ`,
`W * (v vᵀ) = σ • (u vᵀ)`. -/
theorem IsSingularVectorPair.mul_vecMulVec {W : Matrix m n ℝ} {σ : ℝ} {u : m → ℝ} {v : n → ℝ}
    (h : IsSingularVectorPair W σ u v) : W * vecMulVec v v = σ • vecMulVec u v := by
  rw [mul_vecMulVec_self, h.2.2.1]; ext i j; simp [vecMulVec_apply, mul_assoc]

/-- The Frobenius inner product of two rank-one outer products factors as
`⟪u₁ v₁ᵀ, u₂ v₂ᵀ⟫_F = (u₁ ⬝ᵥ u₂) (v₁ ⬝ᵥ v₂)` (Appendix B.1, line 394). -/
theorem frobenius_inner_vecMulVec (u₁ u₂ : m → ℝ) (v₁ v₂ : n → ℝ) :
    ⟪vecMulVec u₁ v₁, vecMulVec u₂ v₂⟫_ℝ = (u₁ ⬝ᵥ u₂) * (v₁ ⬝ᵥ v₂) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem frobenius_inner_vecMulVec_left (u : m → ℝ) (v : n → ℝ) (H : Matrix m n ℝ) :
    ⟪vecMulVec u v, H⟫_ℝ = u ⬝ᵥ (H *ᵥ v) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For unit vectors `u` and `v`, `‖u vᵀ‖_F^2 = 1` (Appendix B.1, line 398). -/
theorem frobenius_norm_sq_vecMulVec {u : m → ℝ} {v : n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : ‖vecMulVec u v‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_vecMulVec, hu, hv, mul_one]

/-- For unit vectors `u` and `v`, `‖u vᵀ‖_F = 1` (Appendix B.1, line 398). -/
theorem frobenius_norm_vecMulVec {u : m → ℝ} {v : n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : ‖vecMulVec u v‖ = 1 := by
  nlinarith [frobenius_norm_sq_vecMulVec hu hv, norm_nonneg (vecMulVec u v)]

/-- If `(u, v)` is a unit singular vector pair of `W`, then `‖u vᵀ‖_F = 1`. -/
theorem IsSingularVectorPair.frobenius_norm_vecMulVec {W : Matrix m n ℝ} {σ : ℝ}
    {u : m → ℝ} {v : n → ℝ} (h : IsSingularVectorPair W σ u v) : ‖vecMulVec u v‖ = 1 :=
  Papers.arxiv_2510_21772.frobenius_norm_vecMulVec h.1 h.2.1

/-- Singular vector pairs corresponding to distinct nonnegative singular values `σ₁ ≠ σ₂` have
orthogonal right singular vectors (`v₁ ⬝ᵥ v₂ = 0`) and Frobenius-orthogonal rank-one outer
products (`⟪u₁ v₁ᵀ, u₂ v₂ᵀ⟫_F = 0`) (Appendix B.1, line 394). -/
theorem IsSingularVectorPair.orthogonal_of_ne {W : Matrix m n ℝ} {σ₁ σ₂ : ℝ}
    {u₁ u₂ : m → ℝ} {v₁ v₂ : n → ℝ}
    (h₁ : IsSingularVectorPair W σ₁ u₁ v₁) (h₂ : IsSingularVectorPair W σ₂ u₂ v₂)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hne : σ₁ ≠ σ₂) :
    v₁ ⬝ᵥ v₂ = 0 ∧ ⟪vecMulVec u₁ v₁, vecMulVec u₂ v₂⟫_ℝ = 0 := by
  have hsym : (gramMatrix W)ᵀ = gramMatrix W := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_gramMatrix W).eq
  have hleft : (gramMatrix W *ᵥ v₁) ⬝ᵥ v₂ = σ₁ ^ 2 * (v₁ ⬝ᵥ v₂) := by
    rw [IsSingularVectorPair.gramMatrix_mulVec h₁, smul_dotProduct, smul_eq_mul]
  have hright : (gramMatrix W *ᵥ v₁) ⬝ᵥ v₂ = σ₂ ^ 2 * (v₁ ⬝ᵥ v₂) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsym,
      IsSingularVectorPair.gramMatrix_mulVec h₂, smul_dotProduct, smul_eq_mul,
      dotProduct_comm v₂ v₁]
  have hsq_ne : σ₁ ^ 2 ≠ σ₂ ^ 2 := fun hsq ↦ hne ((sq_eq_sq₀ hσ₁ hσ₂).mp hsq)
  have hv : v₁ ⬝ᵥ v₂ = 0 :=
    (mul_eq_zero.mp (by linarith : (σ₁ ^ 2 - σ₂ ^ 2) * (v₁ ⬝ᵥ v₂) = 0)).resolve_left
      (sub_ne_zero.mpr hsq_ne)
  exact ⟨hv, by rw [frobenius_inner_vecMulVec, hv, mul_zero]⟩

/-! ### Frobenius Calculus Helpers and Simple Eigenvalue Perturbation -/

private theorem frobenius_real_inner_smul_left (r : ℝ) (A B : Matrix m n ℝ) :
    ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simpa only [conj_trivial] using Matrix.frobenius_inner_smul_left r A B

private theorem frobenius_real_inner_smul_right (r : ℝ) (A B : Matrix m n ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]

private theorem frobeniusInnerProductSpace_toModule_eq :
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toModule =
      (Matrix.module : Module ℝ (Matrix m n ℝ)) := by
  apply Module.ext
  funext c A
  refine ext_inner_right ℝ fun B ↦ ?_
  refine (@real_inner_smul_left (Matrix m n ℝ) _
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)) A B c).trans ?_
  change c * ⟪A, B⟫_ℝ = ⟪c • A, B⟫_ℝ
  exact (frobenius_real_inner_smul_left c A B).symm

private theorem normedSpace_eq_of_toModule_eq {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] {A B : NormedSpace 𝕜 E} (h : A.toModule = B.toModule) :
    A = B := by
  cases A with | mk mA => cases B with | mk mB =>
  dsimp only at h
  subst h
  rfl

private theorem frobeniusInnerProductSpace_toNormedSpace_eq :
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toNormedSpace =
      Matrix.frobeniusNormedSpace :=
  normedSpace_eq_of_toModule_eq (frobeniusInnerProductSpace_toModule_eq (m := m) (n := n))

private theorem differentiableAt_of_hasGradientAt {f : Matrix m n ℝ → ℝ}
    {g W : Matrix m n ℝ} (hf : HasGradientAt f g W) : DifferentiableAt ℝ f W := by
  have h := hf.differentiableAt
  rw [frobeniusInnerProductSpace_toModule_eq] at h
  exact h

private theorem differentiableAt_to_frobenius {f : Matrix m n ℝ → ℝ} {W : Matrix m n ℝ}
    (hf : DifferentiableAt ℝ f W) :
    @DifferentiableAt ℝ _ (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toModule _ ℝ _ _ _
      f W := by
  rw [frobeniusInnerProductSpace_toModule_eq]
  exact hf

private theorem isIntegralCurveOn_to_frobenius {W : ℝ → Matrix m n ℝ}
    {v : ℝ → Matrix m n ℝ → Matrix m n ℝ} {s : Set ℝ}
    (hW : IsIntegralCurveOn W v s) :
    @IsIntegralCurveOn (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toNormedSpace
      W v s := by
  rw [frobeniusInnerProductSpace_toNormedSpace_eq (m := m) (n := n)]
  exact hW

private theorem isIntegralCurve_to_frobenius {W : ℝ → Matrix m n ℝ}
    {v : ℝ → Matrix m n ℝ → Matrix m n ℝ}
    (hW : IsIntegralCurve W v) :
    @IsIntegralCurve (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toNormedSpace
      W v := by
  rw [frobeniusInnerProductSpace_toNormedSpace_eq (m := m) (n := n)]
  exact hW

theorem hasGradientAt_matrix_add {f g : Matrix m n ℝ → ℝ} {f' g' W : Matrix m n ℝ}
    (hf : HasGradientAt f f' W) (hg : HasGradientAt g g' W) :
    HasGradientAt (fun W' ↦ f W' + g W') (f' + g') W := by
  rw [hasGradientAt_iff_isLittleO] at hf hg ⊢
  refine (hf.add hg).congr' (Eventually.of_forall fun W' ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [inner_add_left]; ring

theorem hasGradientAt_matrix_sub {f g : Matrix m n ℝ → ℝ} {f' g' W : Matrix m n ℝ}
    (hf : HasGradientAt f f' W) (hg : HasGradientAt g g' W) :
    HasGradientAt (fun W' ↦ f W' - g W') (f' - g') W := by
  rw [hasGradientAt_iff_isLittleO] at hf hg ⊢
  refine (hf.sub hg).congr' (Eventually.of_forall fun W' ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [inner_sub_left]; ring

theorem hasGradientAt_matrix_const_mul (c : ℝ) {f : Matrix m n ℝ → ℝ} {f' W : Matrix m n ℝ}
    (hf : HasGradientAt f f' W) :
    HasGradientAt (fun W' ↦ c * f W') (c • f') W := by
  rw [hasGradientAt_iff_isLittleO] at hf ⊢
  refine (hf.const_mul_left c).congr' (Eventually.of_forall fun W' ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [frobenius_real_inner_smul_left]; ring

theorem hasGradientAt_comp_hasDerivAt {φ : ℝ → ℝ} {φ' : ℝ}
    {g : Matrix m n ℝ → ℝ} {g' W : Matrix m n ℝ}
    (hφ : HasDerivAt φ φ' (g W)) (hg : HasGradientAt g g' W) :
    HasGradientAt (fun W' ↦ φ (g W')) (φ' • g') W := by
  rw [hasGradientAt_iff_isLittleO]
  have h1 : (fun W' ↦ φ (g W') - φ (g W) - φ' * (g W' - g W)) =o[𝓝 W] fun W' ↦ W' - W := by
    have hφ_o : (fun y ↦ φ y - φ (g W) - φ' * (y - g W)) =o[𝓝 (g W)] fun y ↦ y - g W := by
      simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
        mul_comm _ φ'] using hasDerivAt_iff_isLittleO.mp hφ
    exact (hφ_o.comp_tendsto (hg.tendsto_nhds le_rfl)).trans_isBigO hg.isBigO_sub
  have h2 : (fun W' ↦ φ' * (g W' - g W - ⟪g', W' - W⟫_ℝ)) =o[𝓝 W] fun W' ↦ W' - W :=
    (hasGradientAt_iff_isLittleO.mp hg).const_mul_left φ'
  refine (h1.add h2).congr' (Eventually.of_forall fun W' ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [frobenius_real_inner_smul_left]; ring

private theorem hasDerivAt_comp_hasGradientAt {f : Matrix m n ℝ → ℝ}
    {W : ℝ → Matrix m n ℝ} {G W' : Matrix m n ℝ} {t : ℝ}
    (hf : HasGradientAt f G (W t)) (hW : HasDerivAt W W' t) :
    HasDerivAt (fun s ↦ f (W s)) ⟪G, W'⟫_ℝ t := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun s ↦ f (W s) - f (W t) - ⟪G, W s - W t⟫_ℝ) =o[𝓝 t] fun s ↦ s - t :=
    ((hasGradientAt_iff_isLittleO.mp hf).comp_tendsto
      (hW.continuousAt.tendsto)).trans_isBigO hW.isBigO_sub
  have hW_o : (fun s ↦ W s - W t - (s - t) • W') =o[𝓝 t] fun s ↦ s - t :=
    hasDerivAt_iff_isLittleO.mp hW
  have h2 : (fun s ↦ ⟪G, W s - W t - (s - t) • W'⟫_ℝ) =o[𝓝 t] fun s ↦ s - t := by
    refine (Asymptotics.isBigO_of_le (𝓝 t) fun s ↦ ?_).trans_isLittleO
      (hW_o.norm_left.const_mul_left ‖G‖)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; exact abs_real_inner_le_norm G _
  refine (h1.add h2).congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [inner_sub_right G (W s - W t) ((s - t) • W'), frobenius_real_inner_smul_right, smul_eq_mul]
  ring

private theorem dotProduct_self_nonneg (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private theorem sq_dotProduct_le (x y : n → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private theorem mulVec_dotProduct_self_le_frobenius_norm_sq (A : Matrix m n ℝ) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ ^ 2 * (x ⬝ᵥ x) := by
  have hsq : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm
  rw [hsq, Finset.sum_mul]; simp only [dotProduct, mulVec]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x

private theorem gramMatrix_sub_quad_identity (W W' : Matrix m n ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((gramMatrix W' - gramMatrix W) *ᵥ v) - ⟪(2 : ℝ) • (W * vecMulVec v v), W' - W⟫_ℝ =
      ((W' - W) *ᵥ v) ⬝ᵥ ((W' - W) *ᵥ v) := by
  let H := W' - W
  have hgram : gramMatrix W' - gramMatrix W = Wᵀ * H + Hᵀ * W + Hᵀ * H := by
    rw [(add_sub_cancel W W').symm, gramMatrix_def, gramMatrix_def, transpose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add]; abel
  have hquad : ∀ M₁ M₂ : Matrix m n ℝ, v ⬝ᵥ ((M₁ᵀ * M₂) *ᵥ v) = (M₁ *ᵥ v) ⬝ᵥ (M₂ *ᵥ v) :=
    fun M₁ M₂ ↦ by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hinner : ⟪(2 : ℝ) • (W * vecMulVec v v), H⟫_ℝ = 2 * ((W *ᵥ v) ⬝ᵥ (H *ᵥ v)) := by
    rw [frobenius_real_inner_smul_left, mul_vecMulVec_self, frobenius_inner_vecMulVec_left]
  change v ⬝ᵥ ((gramMatrix W' - gramMatrix W) *ᵥ v) - ⟪(2 : ℝ) • (W * vecMulVec v v), H⟫_ℝ =
    (H *ᵥ v) ⬝ᵥ (H *ᵥ v)
  rw [hgram, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hquad W H, hquad H W,
    hquad H H, hinner, dotProduct_comm (H *ᵥ v) (W *ᵥ v)]; ring

variable [DecidableEq n]

private theorem abs_eigenvalues₀_sub_le_frobenius_norm {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card n)) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ‖A - B‖ := by
  refine (?_ : |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ (A - B).spectralNorm).trans
    (Matrix.spectralNorm_le_frobenius_norm (A - B))
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.spectralNorm_eq_l2OpNorm] using hA.abs_eigenvalues₀_sub_le_norm hB k

private def eigVec {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) : n → ℝ :=
  (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j)).ofLp

private theorem dotProduct_eq_sum_eigenvectorBasis {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (x y : n → ℝ) :
    x ⬝ᵥ y = ∑ j : Fin (Fintype.card n), (eigVec hA j ⬝ᵥ x) * (eigVec hA j ⬝ᵥ y) := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let xL : EuclideanSpace ℝ n := WithLp.toLp 2 x
  let yL : EuclideanSpace ℝ n := WithLp.toLp 2 y
  have hinner : ∀ u v : EuclideanSpace ℝ n, ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := fun u v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  have hrepr : ∀ (z : n → ℝ) (i : n), (hA.eigenvectorBasis.repr (WithLp.toLp 2 z)).ofLp i =
      (hA.eigenvectorBasis i).ofLp ⬝ᵥ z := fun z i ↦ by
    rw [hA.eigenvectorBasis.repr_apply_apply, hinner]
  calc x ⬝ᵥ y = ⟪xL, yL⟫_ℝ := (hinner xL yL).symm
    _ = ⟪hA.eigenvectorBasis.repr xL, hA.eigenvectorBasis.repr yL⟫_ℝ :=
      (hA.eigenvectorBasis.repr.inner_map_map xL yL).symm
    _ = ∑ i : n, ((hA.eigenvectorBasis i).ofLp ⬝ᵥ x) * ((hA.eigenvectorBasis i).ofLp ⬝ᵥ y) := by
      rw [hinner]; simp only [dotProduct, xL, yL, hrepr]
    _ = _ := (e.sum_comp fun i ↦
      ((hA.eigenvectorBasis i).ofLp ⬝ᵥ x) * ((hA.eigenvectorBasis i).ofLp ⬝ᵥ y)).symm

private theorem eigVec_mulVec {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    A *ᵥ eigVec hA j = (hA.eigenvalues₀ j) • eigVec hA j := by
  have h := hA.mulVec_eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j)
  rwa [hA.eigenvalues_apply_equivOfCardEq j] at h

private theorem eigVec_unit {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    eigVec hA j ⬝ᵥ eigVec hA j = 1 := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have h1 : ‖hA.eigenvectorBasis (e j)‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.norm_eq_one, one_pow]
  rw [← real_inner_self_eq_norm_sq] at h1
  simpa only [eigVec, e, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using h1

/-- Every sorted eigenvalue index `k` of `G = Wᵀ * W` admits a unit eigenvector `v` of `G`. -/
theorem exists_unit_eigenvector_gramMatrix (W : Matrix m n ℝ) (k : Fin (Fintype.card n)) :
    ∃ v : n → ℝ, v ⬝ᵥ v = 1 ∧ gramMatrix W *ᵥ v = (isHermitian_gramMatrix W).eigenvalues₀ k • v :=
  ⟨eigVec (isHermitian_gramMatrix W) k, eigVec_unit (isHermitian_gramMatrix W) k,
    eigVec_mulVec (isHermitian_gramMatrix W) k⟩

/-- Any matrix `W` with `0 < W.spectralNorm` admits a unit singular vector pair `(u₁, v₁)` for
`W.spectralNorm`. -/
theorem exists_singularVectorPair_spectralNorm [Nonempty n] (W : Matrix m n ℝ)
    (hpos : 0 < W.spectralNorm) :
    ∃ (u₁ : m → ℝ) (v₁ : n → ℝ), IsSingularVectorPair W W.spectralNorm u₁ v₁ := by
  obtain ⟨v₁, hv₁_unit, hv₁_eig⟩ :=
    exists_unit_eigenvector_gramMatrix W ⟨0, Fintype.card_pos⟩
  rw [← (isHermitian_gramMatrix W).maxEigenvalue_def, ← gramMaxEigenvalue_def,
    ← spectralNorm_sq_eq_gramMaxEigenvalue] at hv₁_eig
  exact ⟨W.spectralNorm⁻¹ • (W *ᵥ v₁), v₁,
    IsSingularVectorPair.of_gram_eigenvector hpos hv₁_unit hv₁_eig⟩

/-- Any matrix `W` with `0 < W.minSingularValue` admits a unit singular vector pair `(u_r, v_r)` for
`W.minSingularValue`. -/
theorem exists_singularVectorPair_minSingularValue [Nonempty n] (W : Matrix m n ℝ)
    (hpos : 0 < W.minSingularValue) :
    ∃ (u_r : m → ℝ) (v_r : n → ℝ), IsSingularVectorPair W W.minSingularValue u_r v_r := by
  obtain ⟨v_r, hv_unit, hv_eig⟩ := exists_unit_eigenvector_gramMatrix W
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [← (isHermitian_gramMatrix W).minEigenvalue_eq_eigenvalues₀_last, ← gramMinEigenvalue_def,
    ← minSingularValue_sq_eq_gramMinEigenvalue] at hv_eig
  exact ⟨W.minSingularValue⁻¹ • (W *ᵥ v_r), v_r,
    IsSingularVectorPair.of_gram_eigenvector hpos hv_unit hv_eig⟩

private theorem orth_comp_le_gap_sum_mul_residual {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {k : Fin (Fintype.card n)}
    (hsimple : ∀ j : Fin (Fintype.card n), j ≠ k → hA.eigenvalues₀ j ≠ hA.eigenvalues₀ k)
    {v u : n → ℝ} (hv_unit : v ⬝ᵥ v = 1) (hv_eig : A *ᵥ v = hA.eigenvalues₀ k • v)
    (hu_unit : u ⬝ᵥ u = 1) :
    1 - (v ⬝ᵥ u) ^ 2 ≤
      (∑ j ∈ Finset.univ.erase k, (1 / (hA.eigenvalues₀ j - hA.eigenvalues₀ k) ^ 2)) *
        ((A *ᵥ u - hA.eigenvalues₀ k • u) ⬝ᵥ (A *ᵥ u - hA.eigenvalues₀ k • u)) := by
  set lam := hA.eigenvalues₀ k
  have hsym : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hb_res : ∀ (x : n → ℝ) (j : Fin (Fintype.card n)),
      eigVec hA j ⬝ᵥ (A *ᵥ x - lam • x) = (hA.eigenvalues₀ j - lam) * (eigVec hA j ⬝ᵥ x) :=
    fun x j ↦ by
      rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, hsym, eigVec_mulVec,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_mul]
  have hbv_zero : ∀ j : Fin (Fintype.card n), j ≠ k → eigVec hA j ⬝ᵥ v = 0 := fun j hj ↦ by
    have h0 := hb_res v j; rw [hv_eig, sub_self, dotProduct_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (sub_ne_zero.mpr (hsimple j hj))
  have hbv_sq : (eigVec hA k ⬝ᵥ v) ^ 2 = 1 := by
    have hp := dotProduct_eq_sum_eigenvectorBasis hA v v
    rw [hv_unit, Finset.sum_eq_single k (fun j _ hj ↦ by rw [hbv_zero j hj, mul_zero])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)] at hp
    exact (sq (eigVec hA k ⬝ᵥ v)).trans hp.symm
  have hvu_sq : (v ⬝ᵥ u) ^ 2 = (eigVec hA k ⬝ᵥ u) ^ 2 := by
    have hp := dotProduct_eq_sum_eigenvectorBasis hA v u
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by rw [hbv_zero j hj, zero_mul])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)] at hp
    rw [hp, mul_pow, hbv_sq, one_mul]
  have hu_decomp : 1 - (v ⬝ᵥ u) ^ 2 = ∑ j ∈ Finset.univ.erase k, (eigVec hA j ⬝ᵥ u) ^ 2 := by
    have hp := dotProduct_eq_sum_eigenvectorBasis hA u u
    rw [hu_unit, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hp
    simp only [← sq] at hp; linarith
  have hres_decomp : (A *ᵥ u - lam • u) ⬝ᵥ (A *ᵥ u - lam • u) =
      ∑ j : Fin (Fintype.card n), ((hA.eigenvalues₀ j - lam) ^ 2 * (eigVec hA j ⬝ᵥ u) ^ 2) := by
    rw [dotProduct_eq_sum_eigenvectorBasis hA]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hb_res u j]; ring
  rw [hu_decomp, Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
  have hgap_pos : 0 < (hA.eigenvalues₀ j - lam) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (hsimple j (Finset.mem_erase.mp hj).1))
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hgap_pos, hres_decomp]
  exact Finset.single_le_sum
    (f := fun l : Fin (Fintype.card n) ↦ (hA.eigenvalues₀ l - lam) ^ 2 * (eigVec hA l ⬝ᵥ u) ^ 2)
    (fun l _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)

private theorem eigenvalue_perturbation_quadratic_bound {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {k : Fin (Fintype.card n)}
    (hsimple : ∀ j : Fin (Fintype.card n), j ≠ k → hA.eigenvalues₀ j ≠ hA.eigenvalues₀ k)
    {v : n → ℝ} (hv_unit : v ⬝ᵥ v = 1) (hv_eig : A *ᵥ v = hA.eigenvalues₀ k • v) :
    let C := ∑ j ∈ Finset.univ.erase k, (1 / (hA.eigenvalues₀ j - hA.eigenvalues₀ k) ^ 2)
    4 * C * ‖B - A‖ ^ 2 ≤ 1 / 2 →
      ((hB.eigenvalues₀ k - hA.eigenvalues₀ k) - v ⬝ᵥ ((B - A) *ᵥ v)) ^ 2 ≤
        8 * C * ‖B - A‖ ^ 4 := by
  intro C hsmall
  let u : n → ℝ := eigVec hB k
  have hu_unit : u ⬝ᵥ u = 1 := eigVec_unit hB k
  have hu_eig : B *ᵥ u = hB.eigenvalues₀ k • u := eigVec_mulVec hB k
  have hsymA : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.eq
  let w : n → ℝ := u - (v ⬝ᵥ u) • v
  have hident : ((hB.eigenvalues₀ k - hA.eigenvalues₀ k) - v ⬝ᵥ ((B - A) *ᵥ v)) * (v ⬝ᵥ u) =
      v ⬝ᵥ ((B - A) *ᵥ w) := by
    have hAu : v ⬝ᵥ (A *ᵥ u) = hA.eigenvalues₀ k * (v ⬝ᵥ u) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymA, hv_eig, smul_dotProduct, smul_eq_mul]
    have hBAu : v ⬝ᵥ ((B - A) *ᵥ u) = (hB.eigenvalues₀ k - hA.eigenvalues₀ k) * (v ⬝ᵥ u) := by
      rw [sub_mulVec, dotProduct_sub, hu_eig, dotProduct_smul, smul_eq_mul, hAu, sub_mul]
    dsimp [w]; rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, hBAu]
    ring
  have hw_dot : w ⬝ᵥ w = 1 - (v ⬝ᵥ u) ^ 2 := by
    simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu_unit, hv_unit, dotProduct_comm u v]; ring
  have hres_le : (A *ᵥ u - hA.eigenvalues₀ k • u) ⬝ᵥ (A *ᵥ u - hA.eigenvalues₀ k • u) ≤
      4 * ‖B - A‖ ^ 2 := by
    let p : n → ℝ := (hB.eigenvalues₀ k - hA.eigenvalues₀ k) • u
    let q : n → ℝ := (B - A) *ᵥ u
    have hpq : A *ᵥ u - hA.eigenvalues₀ k • u = p - q := by
      dsimp [p, q]; rw [sub_mulVec, hu_eig, sub_smul]; abel
    have h2 : (p - q) ⬝ᵥ (p - q) ≤ 2 * (p ⬝ᵥ p + q ⬝ᵥ q) := by
      have hpos : 0 ≤ (p + q) ⬝ᵥ (p + q) := dotProduct_self_nonneg (p + q)
      simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
        dotProduct_comm q p] at hpos ⊢; linarith
    have hp_le : p ⬝ᵥ p ≤ ‖B - A‖ ^ 2 := by
      dsimp [p]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu_unit, mul_one,
        ← sq]
      nlinarith [abs_le.mp (abs_eigenvalues₀_sub_le_frobenius_norm hB hA k), norm_nonneg (B - A)]
    have hq_le : q ⬝ᵥ q ≤ ‖B - A‖ ^ 2 := by
      simpa only [q, hu_unit, mul_one] using mulVec_dotProduct_self_le_frobenius_norm_sq (B - A) u
    rw [hpq]; linarith
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by positivity
  have hw_le : w ⬝ᵥ w ≤ 4 * C * ‖B - A‖ ^ 2 := by
    rw [hw_dot]
    exact (orth_comp_le_gap_sum_mul_residual hA hsimple hv_unit hv_eig hu_unit).trans
      ((mul_le_mul_of_nonneg_left hres_le hC_nonneg).trans_eq (by ring))
  have hrhs_sq : (v ⬝ᵥ ((B - A) *ᵥ w)) ^ 2 ≤ 4 * C * ‖B - A‖ ^ 4 := by
    have h1 := sq_dotProduct_le v ((B - A) *ᵥ w); rw [hv_unit, one_mul] at h1
    exact (h1.trans (mulVec_dotProduct_self_le_frobenius_norm_sq (B - A) w)).trans
      ((mul_le_mul_of_nonneg_left hw_le (sq_nonneg _)).trans_eq (by ring))
  have hlhs_sq :
      ((hB.eigenvalues₀ k - hA.eigenvalues₀ k) - v ⬝ᵥ ((B - A) *ᵥ v)) ^ 2 * (v ⬝ᵥ u) ^ 2 =
        (v ⬝ᵥ ((B - A) *ᵥ w)) ^ 2 := by rw [← mul_pow, hident]
  nlinarith [sq_nonneg ((hB.eigenvalues₀ k - hA.eigenvalues₀ k) - v ⬝ᵥ ((B - A) *ᵥ v))]

private theorem frobenius_norm_gramMatrix_sub_le (W W' : Matrix m n ℝ) (h : ‖W' - W‖ ≤ 1) :
    ‖gramMatrix W' - gramMatrix W‖ ≤ (2 * ‖W‖ + 1) * ‖W' - W‖ := by
  let H := W' - W
  have hgram : gramMatrix W' - gramMatrix W = Wᵀ * H + Hᵀ * W + Hᵀ * H := by
    rw [(add_sub_cancel W W').symm, gramMatrix_def, gramMatrix_def, transpose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add]; abel
  have h1 : ‖Wᵀ * H‖ ≤ ‖W‖ * ‖H‖ :=
    (Matrix.frobenius_norm_mul Wᵀ H).trans_eq (by rw [Matrix.frobenius_norm_transpose])
  have h2 : ‖Hᵀ * W‖ ≤ ‖H‖ * ‖W‖ :=
    (Matrix.frobenius_norm_mul Hᵀ W).trans_eq (by rw [Matrix.frobenius_norm_transpose])
  have h3 : ‖Hᵀ * H‖ ≤ ‖H‖ * ‖H‖ :=
    (Matrix.frobenius_norm_mul Hᵀ H).trans_eq (by rw [Matrix.frobenius_norm_transpose])
  have h4 : ‖H‖ * ‖H‖ ≤ 1 * ‖H‖ := mul_le_mul_of_nonneg_right h (norm_nonneg H)
  rw [hgram]; linarith [norm_add_le (Wᵀ * H + Hᵀ * W) (Hᵀ * H), norm_add_le (Wᵀ * H) (Hᵀ * W)]

/-- Every sorted eigenvalue `W ↦ λ_k(Wᵀ * W)` is continuous on `Matrix m n ℝ`. -/
theorem continuous_gramEigenvalue (k : Fin (Fintype.card n)) :
    Continuous (fun W : Matrix m n ℝ ↦ (isHermitian_gramMatrix W).eigenvalues₀ k) := by
  rw [continuous_iff_continuousAt]
  intro W
  refine (@Metric.continuousAt_iff (Matrix m n ℝ) ℝ
    Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace _
    (fun W' ↦ (isHermitian_gramMatrix W').eigenvalues₀ k) W).mpr fun η hη ↦ ?_
  refine ⟨min 1 (η / (2 * ‖W‖ + 1)), lt_min zero_lt_one (by positivity), fun {W'} hW' ↦ ?_⟩
  change @dist (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toDist
    W' W < _ at hW'
  rw [@dist_eq_norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup] at hW'
  have hW'_one : ‖W' - W‖ ≤ 1 := hW'.le.trans (min_le_left _ _)
  have h1 := abs_eigenvalues₀_sub_le_frobenius_norm
    (isHermitian_gramMatrix W') (isHermitian_gramMatrix W) k
  have h2 := frobenius_norm_gramMatrix_sub_le W W' hW'_one
  have hL_pos : 0 < 2 * ‖W‖ + 1 := by positivity
  have h3 : (2 * ‖W‖ + 1) * ‖W' - W‖ < η :=
    (mul_lt_mul_of_pos_left (hW'.trans_le (min_le_right _ _)) hL_pos).trans_eq
      (mul_div_cancel₀ η hL_pos.ne')
  exact (h1.trans h2).trans_lt h3

/-- `gramMaxEigenvalue` is continuous on `Matrix m n ℝ`. -/
theorem continuous_gramMaxEigenvalue [Nonempty n] :
    Continuous (gramMaxEigenvalue (m := m) (n := n)) := by
  have hfun : (gramMaxEigenvalue : Matrix m n ℝ → ℝ) =
      fun W ↦ (isHermitian_gramMatrix W).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    funext fun W ↦ (gramMaxEigenvalue_def W).trans (isHermitian_gramMatrix W).maxEigenvalue_def
  rw [hfun]
  exact continuous_gramEigenvalue ⟨0, Fintype.card_pos⟩

/-- `gramMinEigenvalue` is continuous on `Matrix m n ℝ`. -/
theorem continuous_gramMinEigenvalue [Nonempty n] :
    Continuous (gramMinEigenvalue (m := m) (n := n)) := by
  have hfun : (gramMinEigenvalue : Matrix m n ℝ → ℝ) =
      fun W ↦ (isHermitian_gramMatrix W).eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    funext fun W ↦ (gramMinEigenvalue_def W).trans
      (isHermitian_gramMatrix W).minEigenvalue_eq_eigenvalues₀_last
  rw [hfun]
  exact continuous_gramEigenvalue _

private theorem isLittleO_sub_of_eventually_le_mul_sq {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {x : E} {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (hbound : ∀ y : E, ‖y - x‖ < r → |f y| ≤ K * ‖y - x‖ ^ 2) :
    f =o[𝓝 x] fun y ↦ y - x := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hK1 : 0 < K + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds x (lt_min hr (div_pos hc hK1))] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 : (K + 1) * ‖y - x‖ ≤ c := (le_div_iff₀' hK1).mp (hy.le.trans (min_le_right _ _))
  rw [Real.norm_eq_abs]
  calc |f y| ≤ K * ‖y - x‖ ^ 2 := hbound y (hy.trans_le (min_le_left _ _))
    _ ≤ (K + 1) * ‖y - x‖ * ‖y - x‖ := by nlinarith [sq_nonneg ‖y - x‖]
    _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-! ### Fréchet Differentiability and Frobenius Gradients of Simple Gram Eigenvalues -/

/-- When the `k`-th sorted eigenvalue `(isHermitian_gramMatrix W).eigenvalues₀ k` of `G = Wᵀ * W`
is simple and `v` is a corresponding unit eigenvector of `G`, `W' ↦ λ_k(W'ᵀ * W')` has Frobenius
gradient `2 W v vᵀ` at `W` (Appendix B.1 Lemma). -/
theorem hasGradientAt_gramEigenvalue_of_simple {W : Matrix m n ℝ} {k : Fin (Fintype.card n)}
    (hsimple : IsSimpleGramEigenvalue W k) {v : n → ℝ} (hv_unit : v ⬝ᵥ v = 1)
    (hv_eig : gramMatrix W *ᵥ v = (isHermitian_gramMatrix W).eigenvalues₀ k • v) :
    HasGradientAt (fun W' : Matrix m n ℝ ↦ (isHermitian_gramMatrix W').eigenvalues₀ k)
      ((2 : ℝ) • (W * vecMulVec v v)) W := by
  rw [hasGradientAt_iff_isLittleO]
  set hA := isHermitian_gramMatrix W
  set C := ∑ j ∈ Finset.univ.erase k, (1 / (hA.eigenvalues₀ j - hA.eigenvalues₀ k) ^ 2)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by positivity
  set L := 2 * ‖W‖ + 1
  have hL_pos : 0 < L := by positivity
  set r := min 1 (1 / (8 * (C + 1) * L ^ 2))
  set K := Real.sqrt (8 * C) * L ^ 2 + 1
  refine isLittleO_sub_of_eventually_le_mul_sq (by positivity : 0 ≤ K)
    (lt_min zero_lt_one (by positivity) : 0 < r) fun W' hW' ↦ ?_
  set hB := isHermitian_gramMatrix W'
  have hW'_one : ‖W' - W‖ ≤ 1 := hW'.le.trans (min_le_left _ _)
  have hW'_r : ‖W' - W‖ ≤ 1 / (8 * (C + 1) * L ^ 2) := hW'.le.trans (min_le_right _ _)
  have hBA_le : ‖gramMatrix W' - gramMatrix W‖ ≤ L * ‖W' - W‖ :=
    frobenius_norm_gramMatrix_sub_le W W' hW'_one
  have hBA_sq_le : ‖gramMatrix W' - gramMatrix W‖ ^ 2 ≤ L ^ 2 * ‖W' - W‖ ^ 2 := by
    nlinarith [hBA_le, norm_nonneg (gramMatrix W' - gramMatrix W), norm_nonneg (W' - W)]
  have hsmall : 4 * C * ‖gramMatrix W' - gramMatrix W‖ ^ 2 ≤ 1 / 2 := by
    have h1 : ‖W' - W‖ ^ 2 ≤ ‖W' - W‖ := by nlinarith [hW'_one, norm_nonneg (W' - W)]
    have h2 : 8 * (C + 1) * L ^ 2 * ‖W' - W‖ ≤ 1 :=
      (le_div_iff₀' (by positivity : 0 < 8 * (C + 1) * L ^ 2)).mp hW'_r
    have hL1 : L ^ 2 * ‖W' - W‖ ^ 2 ≤ L ^ 2 * ‖W' - W‖ :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
    have hCL : C * (L ^ 2 * ‖W' - W‖) ≤ (C + 1) * (L ^ 2 * ‖W' - W‖) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (hBA_sq_le.trans hL1) (by positivity : 0 ≤ 4 * C)]
  have heig_sq := eigenvalue_perturbation_quadratic_bound hA hB hsimple hv_unit hv_eig hsmall
  have heig_abs : |(hB.eigenvalues₀ k - hA.eigenvalues₀ k) -
      v ⬝ᵥ ((gramMatrix W' - gramMatrix W) *ᵥ v)| ≤ Real.sqrt (8 * C) * L ^ 2 * ‖W' - W‖ ^ 2 := by
    have hrhs_eq : 8 * C * ‖gramMatrix W' - gramMatrix W‖ ^ 4 =
        (Real.sqrt (8 * C) * ‖gramMatrix W' - gramMatrix W‖ ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    rw [hrhs_eq] at heig_sq
    have habs := (sq_le_sq.mp heig_sq).trans_eq (abs_of_nonneg (by positivity))
    exact habs.trans ((mul_le_mul_of_nonneg_left hBA_sq_le (Real.sqrt_nonneg _)).trans_eq (by ring))
  have hquad_abs : |v ⬝ᵥ ((gramMatrix W' - gramMatrix W) *ᵥ v) -
      ⟪(2 : ℝ) • (W * vecMulVec v v), W' - W⟫_ℝ| ≤ ‖W' - W‖ ^ 2 := by
    rw [gramMatrix_sub_quad_identity, abs_of_nonneg (dotProduct_self_nonneg ((W' - W) *ᵥ v))]
    simpa only [hv_unit, mul_one] using mulVec_dotProduct_self_le_frobenius_norm_sq (W' - W) v
  have hsplit : hB.eigenvalues₀ k - hA.eigenvalues₀ k - ⟪(2 : ℝ) • (W * vecMulVec v v), W' - W⟫_ℝ =
      ((hB.eigenvalues₀ k - hA.eigenvalues₀ k) - v ⬝ᵥ ((gramMatrix W' - gramMatrix W) *ᵥ v)) +
      (v ⬝ᵥ ((gramMatrix W' - gramMatrix W) *ᵥ v) -
        ⟪(2 : ℝ) • (W * vecMulVec v v), W' - W⟫_ℝ) := by ring
  change |hB.eigenvalues₀ k - hA.eigenvalues₀ k -
    ⟪(2 : ℝ) • (W * vecMulVec v v), W' - W⟫_ℝ| ≤ K * ‖W' - W‖ ^ 2
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add heig_abs hquad_abs).trans_eq (by dsimp [K]; ring))

/-- When `λ_max(Wᵀ * W)` is simple and `v₁` is a corresponding unit eigenvector of `G = Wᵀ * W`,
`gramMaxEigenvalue` has Frobenius gradient `2 W v₁ v₁ᵀ` at `W`. -/
theorem hasGradientAt_gramMaxEigenvalue_of_simple [Nonempty n] {W : Matrix m n ℝ}
    (hsimple : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩) {v₁ : n → ℝ}
    (hv_unit : v₁ ⬝ᵥ v₁ = 1) (hv_eig : gramMatrix W *ᵥ v₁ = gramMaxEigenvalue W • v₁) :
    HasGradientAt gramMaxEigenvalue ((2 : ℝ) • (W * vecMulVec v₁ v₁)) W := by
  have hfun : (gramMaxEigenvalue : Matrix m n ℝ → ℝ) =
      fun W' ↦ (isHermitian_gramMatrix W').eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    funext fun W' ↦ (gramMaxEigenvalue_def W').trans (isHermitian_gramMatrix W').maxEigenvalue_def
  rw [hfun] at hv_eig ⊢; exact hasGradientAt_gramEigenvalue_of_simple hsimple hv_unit hv_eig

/-- When `λ_min(Wᵀ * W)` is simple and `v_r` is a corresponding unit eigenvector of `G = Wᵀ * W`,
`gramMinEigenvalue` has Frobenius gradient `2 W v_r v_rᵀ` at `W`. -/
theorem hasGradientAt_gramMinEigenvalue_of_simple [Nonempty n] {W : Matrix m n ℝ}
    (hsimple : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {v_r : n → ℝ} (hv_unit : v_r ⬝ᵥ v_r = 1)
    (hv_eig : gramMatrix W *ᵥ v_r = gramMinEigenvalue W • v_r) :
    HasGradientAt gramMinEigenvalue ((2 : ℝ) • (W * vecMulVec v_r v_r)) W := by
  have hfun : (gramMinEigenvalue : Matrix m n ℝ → ℝ) =
      fun W' ↦ (isHermitian_gramMatrix W').eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    funext fun W' ↦ (gramMinEigenvalue_def W').trans
      (isHermitian_gramMatrix W').minEigenvalue_eq_eigenvalues₀_last
  rw [hfun] at hv_eig ⊢; exact hasGradientAt_gramEigenvalue_of_simple hsimple hv_unit hv_eig

/-- When `W.spectralNorm > 0` is simple and `(u₁, v₁)` is a unit singular vector pair for
`W.spectralNorm`, `Matrix.spectralNorm` has Frobenius gradient `u₁ v₁ᵀ` at `W`
(Appendix B.1, line 388). -/
theorem hasGradientAt_spectralNorm_of_simple [Nonempty n] {W : Matrix m n ℝ}
    (hpos : 0 < W.spectralNorm) (hsimple : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    {u₁ : m → ℝ} {v₁ : n → ℝ} (hpair : IsSingularVectorPair W W.spectralNorm u₁ v₁) :
    HasGradientAt Matrix.spectralNorm (vecMulVec u₁ v₁) W := by
  have hgram_pos : 0 < gramMaxEigenvalue W := by
    rw [← spectralNorm_sq_eq_gramMaxEigenvalue]; exact sq_pos_of_pos hpos
  have heig : gramMatrix W *ᵥ v₁ = gramMaxEigenvalue W • v₁ := by
    simpa only [spectralNorm_sq_eq_gramMaxEigenvalue] using
      IsSingularVectorPair.gramMatrix_mulVec hpair
  have hgrad_gram := hasGradientAt_gramMaxEigenvalue_of_simple hsimple hpair.2.1 heig
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * W.spectralNorm)) (gramMaxEigenvalue W) := by
    simpa only [spectralNorm_eq_sqrt_gramMaxEigenvalue] using Real.hasDerivAt_sqrt hgram_pos.ne'
  have hcomp := hasGradientAt_comp_hasDerivAt hsqrt hgrad_gram
  have hsmul :
      (1 / (2 * W.spectralNorm)) • ((2 : ℝ) • (W * vecMulVec v₁ v₁)) = vecMulVec u₁ v₁ := by
    rw [IsSingularVectorPair.mul_vecMulVec hpair, smul_smul, smul_smul]
    have hcoeff : 1 / (2 * W.spectralNorm) * 2 * W.spectralNorm = 1 := by field_simp [hpos.ne']
    rw [hcoeff, one_smul]
  have hfun : (Matrix.spectralNorm : Matrix m n ℝ → ℝ) =
      fun W' ↦ Real.sqrt (gramMaxEigenvalue W') :=
    funext spectralNorm_eq_sqrt_gramMaxEigenvalue
  simpa only [← hfun, hsmul] using hcomp

/-- When `W.minSingularValue > 0` is simple and `(u_r, v_r)` is a unit singular vector pair for
`W.minSingularValue`, `Matrix.minSingularValue` has Frobenius gradient `u_r v_rᵀ` at `W`
(Appendix B.1, line 388). -/
theorem hasGradientAt_minSingularValue_of_simple [Nonempty n] {W : Matrix m n ℝ}
    (hpos : 0 < W.minSingularValue)
    (hsimple : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {u_r : m → ℝ} {v_r : n → ℝ} (hpair : IsSingularVectorPair W W.minSingularValue u_r v_r) :
    HasGradientAt Matrix.minSingularValue (vecMulVec u_r v_r) W := by
  have hgram_pos : 0 < gramMinEigenvalue W := by
    rw [← minSingularValue_sq_eq_gramMinEigenvalue]; exact sq_pos_of_pos hpos
  have heig : gramMatrix W *ᵥ v_r = gramMinEigenvalue W • v_r := by
    simpa only [minSingularValue_sq_eq_gramMinEigenvalue] using
      IsSingularVectorPair.gramMatrix_mulVec hpair
  have hgrad_gram := hasGradientAt_gramMinEigenvalue_of_simple hsimple hpair.2.1 heig
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * W.minSingularValue)) (gramMinEigenvalue W) := by
    simpa only [minSingularValue_eq_sqrt_gramMinEigenvalue] using Real.hasDerivAt_sqrt hgram_pos.ne'
  have hcomp := hasGradientAt_comp_hasDerivAt hsqrt hgrad_gram
  have hsmul : (1 / (2 * W.minSingularValue)) • ((2 : ℝ) • (W * vecMulVec v_r v_r)) =
      vecMulVec u_r v_r := by
    rw [IsSingularVectorPair.mul_vecMulVec hpair, smul_smul, smul_smul]
    have hcoeff : 1 / (2 * W.minSingularValue) * 2 * W.minSingularValue = 1 := by
      field_simp [hpos.ne']
    rw [hcoeff, one_smul]
  have hfun : (Matrix.minSingularValue : Matrix m n ℝ → ℝ) =
      fun W' ↦ Real.sqrt (gramMinEigenvalue W') :=
    funext minSingularValue_eq_sqrt_gramMinEigenvalue
  simpa only [← hfun, hsmul] using hcomp

/-! ### Appendix B.1 Lemma: Gradient of the Condition Proxy -/

private theorem hasGradientAt_condProxy_log_max_of_simple [Nonempty n] {W : Matrix m n ℝ}
    (hmax_pos : 0 < W.spectralNorm) (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    {u₁ : m → ℝ} {v₁ : n → ℝ} (hpair_max : IsSingularVectorPair W W.spectralNorm u₁ v₁) :
    HasGradientAt (fun W' : Matrix m n ℝ ↦ Real.log W'.spectralNorm)
      (W.spectralNorm⁻¹ • vecMulVec u₁ v₁) W :=
  hasGradientAt_comp_hasDerivAt (Real.hasDerivAt_log hmax_pos.ne')
    (hasGradientAt_spectralNorm_of_simple hmax_pos hsimple_max hpair_max)

private theorem hasGradientAt_condProxy_log_min_of_eigenvector [Nonempty n] {W : Matrix m n ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {v_r : n → ℝ} (hv_unit : v_r ⬝ᵥ v_r = 1)
    (hv_eig : gramMatrix W *ᵥ v_r = gramMinEigenvalue W • v_r) :
    HasGradientAt (fun W' : Matrix m n ℝ ↦ (1 / 2 : ℝ) * Real.log (W'.minSingularValue ^ 2 + ε))
      (((1 / 2 : ℝ) * (gramMinEigenvalue W + ε)⁻¹) • ((2 : ℝ) • (W * vecMulVec v_r v_r))) W := by
  have hgrad_gram_min := hasGradientAt_gramMinEigenvalue_of_simple hsimple_min hv_unit hv_eig
  have hden_pos : 0 < gramMinEigenvalue W + ε := by
    linarith [gramMinEigenvalue_nonneg W]
  have hderiv_log : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (x + ε))
      ((1 / 2 : ℝ) * (gramMinEigenvalue W + ε)⁻¹) (gramMinEigenvalue W) := by
    have hshift : HasDerivAt (fun x : ℝ ↦ x + ε) 1 (gramMinEigenvalue W) :=
      (hasDerivAt_id (gramMinEigenvalue W)).add_const ε
    have hlog := (Real.hasDerivAt_log hden_pos.ne').comp (gramMinEigenvalue W) hshift
    simpa only [Function.comp_def, mul_one] using hlog.const_mul (1 / 2 : ℝ)
  have hraw := hasGradientAt_comp_hasDerivAt hderiv_log hgrad_gram_min
  have hfun : (fun W' : Matrix m n ℝ ↦ (1 / 2 : ℝ) * Real.log (W'.minSingularValue ^ 2 + ε)) =
      fun W' : Matrix m n ℝ ↦ (1 / 2 : ℝ) * Real.log (gramMinEigenvalue W' + ε) := by
    ext W'; rw [minSingularValue_sq_eq_gramMinEigenvalue]
  simpa only [← hfun] using hraw

/-- **Appendix B.1 Lemma, Part 1**:
Under simplicity of `σ_max(W) > 0` and `σ_min(W)` (with `ε > 0`) and corresponding unit singular
vector pairs `(u₁, v₁)` and `(u_r, v_r)`, `ρ_cond(W)` has Frobenius gradient
`(σ_max(W))⁻¹ • (u₁ v₁ᵀ) - (σ_min(W) / (σ_min(W)^2 + ε)) • (u_r v_rᵀ)` at `W`. -/
theorem hasGradientAt_condProxy_of_simple [Nonempty n] {W : Matrix m n ℝ} {ε : ℝ}
    (hε : 0 < ε) (hmax_pos : 0 < W.spectralNorm)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {u₁ u_r : m → ℝ} {v₁ v_r : n → ℝ}
    (hpair_max : IsSingularVectorPair W W.spectralNorm u₁ v₁)
    (hpair_min : IsSingularVectorPair W W.minSingularValue u_r v_r) :
    HasGradientAt (condProxy ε)
      ((W.spectralNorm)⁻¹ • vecMulVec u₁ v₁ -
        (W.minSingularValue / (W.minSingularValue ^ 2 + ε)) • vecMulVec u_r v_r) W := by
  have hgrad_max := hasGradientAt_condProxy_log_max_of_simple hmax_pos hsimple_max hpair_max
  have heig_min : gramMatrix W *ᵥ v_r = gramMinEigenvalue W • v_r := by
    simpa only [minSingularValue_sq_eq_gramMinEigenvalue] using
      IsSingularVectorPair.gramMatrix_mulVec hpair_min
  have hgrad_min_raw :=
    hasGradientAt_condProxy_log_min_of_eigenvector hε hsimple_min hpair_min.2.1 heig_min
  have hmin_smul :
      ((1 / 2 : ℝ) * (gramMinEigenvalue W + ε)⁻¹) • ((2 : ℝ) • (W * vecMulVec v_r v_r)) =
        (W.minSingularValue / (W.minSingularValue ^ 2 + ε)) • vecMulVec u_r v_r := by
    rw [IsSingularVectorPair.mul_vecMulVec hpair_min, ← minSingularValue_sq_eq_gramMinEigenvalue,
      smul_smul, smul_smul]
    congr 1; ring
  have hgrad_min :
      HasGradientAt (fun W' : Matrix m n ℝ ↦ (1 / 2 : ℝ) * Real.log (W'.minSingularValue ^ 2 + ε))
        ((W.minSingularValue / (W.minSingularValue ^ 2 + ε)) • vecMulVec u_r v_r) W := by
    rwa [hmin_smul] at hgrad_min_raw
  have hfun : condProxy ε = fun W' : Matrix m n ℝ ↦
      Real.log W'.spectralNorm - (1 / 2 : ℝ) * Real.log (W'.minSingularValue ^ 2 + ε) :=
    funext (condProxy_def ε)
  rw [hfun]
  exact hasGradientAt_matrix_sub hgrad_max hgrad_min

/-- Rank-deficient counterpart of Appendix B.1 Lemma (`\label{lem:grad_form_app}`,
`W.minSingularValue = 0`): when `σ_min(W) = 0` is simple and `σ_max(W) > 0` is simple with unit
singular vector pair `(u₁, v₁)`, the `σ_min` term in `∇ (condProxy ε) W` vanishes identically,
giving `HasGradientAt (condProxy ε) (σ_max⁻¹ • u₁ v₁ᵀ) W`. -/
theorem hasGradientAt_condProxy_of_simple_minSingularValue_zero [Nonempty n] {W : Matrix m n ℝ}
    {ε : ℝ} (hε : 0 < ε) (hmax_pos : 0 < W.spectralNorm) (hmin_zero : W.minSingularValue = 0)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {u₁ : m → ℝ} {v₁ : n → ℝ} (hpair_max : IsSingularVectorPair W W.spectralNorm u₁ v₁) :
    HasGradientAt (condProxy ε) ((W.spectralNorm)⁻¹ • vecMulVec u₁ v₁) W := by
  have hgrad_max := hasGradientAt_condProxy_log_max_of_simple hmax_pos hsimple_max hpair_max
  obtain ⟨v_r, hv_unit, hv_eig⟩ := exists_unit_eigenvector_gramMatrix W
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [← (isHermitian_gramMatrix W).minEigenvalue_eq_eigenvalues₀_last, ← gramMinEigenvalue_def]
    at hv_eig
  have hgrad_min_raw := hasGradientAt_condProxy_log_min_of_eigenvector hε hsimple_min hv_unit hv_eig
  have hmin_gram : gramMinEigenvalue W = 0 := by
    rw [← minSingularValue_sq_eq_gramMinEigenvalue, hmin_zero, zero_pow (by norm_num)]
  have hWv_dot : (W *ᵥ v_r) ⬝ᵥ (W *ᵥ v_r) = 0 := by
    calc (W *ᵥ v_r) ⬝ᵥ (W *ᵥ v_r) = (v_r ᵥ* Wᵀ) ⬝ᵥ (W *ᵥ v_r) := by
          rw [← vecMul_transpose]
      _ = v_r ⬝ᵥ (Wᵀ *ᵥ (W *ᵥ v_r)) := (dotProduct_mulVec v_r Wᵀ (W *ᵥ v_r)).symm
      _ = v_r ⬝ᵥ (gramMatrix W *ᵥ v_r) := by rw [gramMatrix_def, mulVec_mulVec]
      _ = v_r ⬝ᵥ (gramMinEigenvalue W • v_r) := by rw [hv_eig]
      _ = 0 := by rw [hmin_gram, zero_smul, dotProduct_zero]
  have hWv_zero : W *ᵥ v_r = 0 := by
    ext i
    have hle : 0 ≤ (W *ᵥ v_r) i * (W *ᵥ v_r) i := mul_self_nonneg _
    have hzero := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg ((W *ᵥ v_r) j))
      |>.mp hWv_dot i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hzero
  have hmin_grad_zero :
      ((1 / 2 : ℝ) * (gramMinEigenvalue W + ε)⁻¹) • ((2 : ℝ) • (W * vecMulVec v_r v_r)) = 0 := by
    rw [mul_vecMulVec_self, hWv_zero]
    ext i j; simp
  rw [hmin_grad_zero] at hgrad_min_raw
  have hfun : condProxy ε = fun W' : Matrix m n ℝ ↦
      Real.log W'.spectralNorm - (1 / 2 : ℝ) * Real.log (W'.minSingularValue ^ 2 + ε) :=
    funext (condProxy_def ε)
  rw [hfun]
  simpa only [sub_zero] using hasGradientAt_matrix_sub hgrad_max hgrad_min_raw

/-- **Generic Differentiability of `condProxy ε`**: whenever `σ_max(W) > 0` and both extremal Gram
eigenvalues are simple (regardless of whether `σ_min(W) > 0` or `σ_min(W) = 0`), `condProxy ε` is
Fréchet differentiable at `W`. -/
theorem differentiableAt_condProxy_of_simple [Nonempty n] {W : Matrix m n ℝ} {ε : ℝ}
    (hε : 0 < ε) (hmax_pos : 0 < W.spectralNorm)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    DifferentiableAt ℝ (condProxy ε) W := by
  obtain ⟨u₁, v₁, hpair_max⟩ := exists_singularVectorPair_spectralNorm W hmax_pos
  rcases eq_or_lt_of_le (Matrix.minSingularValue_nonneg W) with hmin_zero | hmin_pos
  · exact differentiableAt_of_hasGradientAt
      (hasGradientAt_condProxy_of_simple_minSingularValue_zero hε hmax_pos hmin_zero.symm
        hsimple_max hsimple_min hpair_max)
  · obtain ⟨u_r, v_r, hpair_min⟩ := exists_singularVectorPair_minSingularValue W hmin_pos
    exact differentiableAt_of_hasGradientAt
      (hasGradientAt_condProxy_of_simple hε hmax_pos hsimple_max hsimple_min
        hpair_max hpair_min)

/-- Explicit `∇ (condProxy ε) W` formula under simplicity of `σ_max(W) > 0` and `σ_min(W)`
(Appendix B.1 Lemma, Eq. (380)). -/
theorem gradient_condProxy_of_simple [Nonempty n] {W : Matrix m n ℝ} {ε : ℝ}
    (hε : 0 < ε) (hmax_pos : 0 < W.spectralNorm)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {u₁ u_r : m → ℝ} {v₁ v_r : n → ℝ}
    (hpair_max : IsSingularVectorPair W W.spectralNorm u₁ v₁)
    (hpair_min : IsSingularVectorPair W W.minSingularValue u_r v_r) :
    ∇ (condProxy ε) W =
      (W.spectralNorm)⁻¹ • vecMulVec u₁ v₁ -
        (W.minSingularValue / (W.minSingularValue ^ 2 + ε)) • vecMulVec u_r v_r :=
  (hasGradientAt_condProxy_of_simple hε hmax_pos hsimple_max hsimple_min hpair_max
    hpair_min).gradient

/-- **Appendix B.1 Lemma, Part 2 (`\label{lem:grad_form_app}`, Eq. (384))**:
When `σ_max(W) ≠ σ_min(W)` and the extremal singular values are simple,
`‖∇ (condProxy ε) W‖_F^2 = 1 / σ_max(W)^2 + (σ_min(W) / (σ_min(W)^2 + ε))^2`. -/
theorem norm_sq_gradient_condProxy_of_simple [Nonempty n] {W : Matrix m n ℝ} {ε : ℝ}
    (hε : 0 < ε) (hmax_pos : 0 < W.spectralNorm) (hne : W.spectralNorm ≠ W.minSingularValue)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {u₁ u_r : m → ℝ} {v₁ v_r : n → ℝ}
    (hpair_max : IsSingularVectorPair W W.spectralNorm u₁ v₁)
    (hpair_min : IsSingularVectorPair W W.minSingularValue u_r v_r) :
    ‖∇ (condProxy ε) W‖ ^ 2 =
      1 / W.spectralNorm ^ 2 + (W.minSingularValue / (W.minSingularValue ^ 2 + ε)) ^ 2 := by
  rw [gradient_condProxy_of_simple hε hmax_pos hsimple_max hsimple_min hpair_max hpair_min]
  have horth : ⟪vecMulVec u₁ v₁, vecMulVec u_r v_r⟫_ℝ = 0 :=
    (IsSingularVectorPair.orthogonal_of_ne hpair_max hpair_min (Matrix.spectralNorm_nonneg W)
      (Matrix.minSingularValue_nonneg W) hne).2
  have horth' : ⟪vecMulVec u_r v_r, vecMulVec u₁ v₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hnorm₁ : ⟪vecMulVec u₁ v₁, vecMulVec u₁ v₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, IsSingularVectorPair.frobenius_norm_vecMulVec hpair_max,
      one_pow]
  have hnorm₂ : ⟪vecMulVec u_r v_r, vecMulVec u_r v_r⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, IsSingularVectorPair.frobenius_norm_vecMulVec hpair_min,
      one_pow]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, frobenius_real_inner_smul_left,
    frobenius_real_inner_smul_right, horth, horth', hnorm₁, hnorm₂]; ring

/-- Helper: when `2 ≤ Fintype.card n` and `λ_max` is simple, `λ_min < λ_max` and `σ_max > 0`. -/
theorem gramMinEigenvalue_lt_gramMaxEigenvalue_of_simple [Nonempty n] (hn : 2 ≤ Fintype.card n)
    {W : Matrix m n ℝ} (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩) :
    gramMinEigenvalue W < gramMaxEigenvalue W ∧ 0 < W.spectralNorm := by
  let kMax : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let kMin : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hidx_ne : kMin ≠ kMax := fun h ↦ by
    have hval := congrArg Fin.val h
    dsimp [kMin, kMax] at hval
    omega
  have hne : gramMinEigenvalue W ≠ gramMaxEigenvalue W := by
    rw [gramMinEigenvalue_def, (isHermitian_gramMatrix W).minEigenvalue_eq_eigenvalues₀_last,
      gramMaxEigenvalue_def, (isHermitian_gramMatrix W).maxEigenvalue_def]
    exact hsimple_max kMin hidx_ne
  have hlt : gramMinEigenvalue W < gramMaxEigenvalue W :=
    lt_of_le_of_ne (gramMinEigenvalue_le_gramMaxEigenvalue W) hne
  have hsq_pos : 0 < W.spectralNorm ^ 2 := by
    rw [spectralNorm_sq_eq_gramMaxEigenvalue]
    exact (gramMinEigenvalue_nonneg W).trans_lt hlt
  have hmax_pos : 0 < W.spectralNorm :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg W) (sq_pos_iff.mp hsq_pos).symm
  exact ⟨hlt, hmax_pos⟩

/-- **Vector-Free Appendix B.1 Lemma, Part 2 (`\label{lem:grad_form_app}`, Eq. (384))**:
For `2 ≤ Fintype.card n`, `ε > 0`, and any matrix `W` whose largest and smallest Gram eigenvalues
are simple (including when `σ_min(W) = 0`),
`‖∇ (condProxy ε) W‖_F^2 = 1 / σ_max(W)^2 + (σ_min(W) / (σ_min(W)^2 + ε))^2`. -/
theorem norm_sq_gradient_condProxy_eq_of_simple [Nonempty n] (hn : 2 ≤ Fintype.card n)
    {W : Matrix m n ℝ} {ε : ℝ} (hε : 0 < ε)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    ‖∇ (condProxy ε) W‖ ^ 2 =
      1 / W.spectralNorm ^ 2 + (W.minSingularValue / (W.minSingularValue ^ 2 + ε)) ^ 2 := by
  obtain ⟨hgram_lt, hmax_pos⟩ := gramMinEigenvalue_lt_gramMaxEigenvalue_of_simple hn hsimple_max
  obtain ⟨u₁, v₁, hpair_max⟩ := exists_singularVectorPair_spectralNorm W hmax_pos
  have hne : W.spectralNorm ≠ W.minSingularValue := by
    intro heq
    have hsq : gramMaxEigenvalue W = gramMinEigenvalue W := by
      rw [← spectralNorm_sq_eq_gramMaxEigenvalue, ← minSingularValue_sq_eq_gramMinEigenvalue, heq]
    linarith
  rcases eq_or_lt_of_le (Matrix.minSingularValue_nonneg W) with hmin_zero | hmin_pos
  · have hgrad := hasGradientAt_condProxy_of_simple_minSingularValue_zero hε hmax_pos
      hmin_zero.symm hsimple_max hsimple_min hpair_max
    rw [hgrad.gradient, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
      (Matrix.spectralNorm_nonneg W)), IsSingularVectorPair.frobenius_norm_vecMulVec hpair_max,
      mul_one, ← hmin_zero, zero_div, zero_pow (by norm_num), add_zero, inv_pow, one_div]
  · obtain ⟨u_r, v_r, hpair_min⟩ := exists_singularVectorPair_minSingularValue W hmin_pos
    exact norm_sq_gradient_condProxy_of_simple hε hmax_pos hne hsimple_max hsimple_min
      hpair_max hpair_min

/-- Under the hypotheses of Appendix B.1 Lemma,
`∇ (condProxy ε) W ≠ 0`, confirming the generic strict-descent condition of Theorem 1
(Appendix B.2, line 411). -/
theorem gradient_condProxy_ne_zero_of_simple [Nonempty n] {W : Matrix m n ℝ} {ε : ℝ}
    (hε : 0 < ε) (hmax_pos : 0 < W.spectralNorm) (hne : W.spectralNorm ≠ W.minSingularValue)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {u₁ u_r : m → ℝ} {v₁ v_r : n → ℝ}
    (hpair_max : IsSingularVectorPair W W.spectralNorm u₁ v₁)
    (hpair_min : IsSingularVectorPair W W.minSingularValue u_r v_r) :
    ∇ (condProxy ε) W ≠ 0 := by
  intro hzero
  have hsq := norm_sq_gradient_condProxy_of_simple hε hmax_pos hne hsimple_max hsimple_min
    hpair_max hpair_min
  rw [hzero, norm_zero, sq, mul_zero] at hsq
  linarith [add_pos_of_pos_of_nonneg (by positivity : 0 < 1 / W.spectralNorm ^ 2)
    (sq_nonneg (W.minSingularValue / (W.minSingularValue ^ 2 + ε)))]

/-- Vector-free strict-descent nonvanishing (`∇ (condProxy ε) W ≠ 0`) for any `2 ≤ Fintype.card n`
and simple extremal Gram eigenvalues. -/
theorem gradient_condProxy_ne_zero_of_simple' [Nonempty n] (hn : 2 ≤ Fintype.card n)
    {W : Matrix m n ℝ} {ε : ℝ} (hε : 0 < ε)
    (hsimple_max : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩)
    (hsimple_min : IsSimpleGramEigenvalue W
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    ∇ (condProxy ε) W ≠ 0 := by
  intro hzero
  have hmax_pos := (gramMinEigenvalue_lt_gramMaxEigenvalue_of_simple hn hsimple_max).2
  have hsq := norm_sq_gradient_condProxy_eq_of_simple hn hε hsimple_max hsimple_min
  rw [hzero, norm_zero, sq, mul_zero] at hsq
  linarith [add_pos_of_pos_of_nonneg (by positivity : 0 < 1 / W.spectralNorm ^ 2)
    (sq_nonneg (W.minSingularValue / (W.minSingularValue ^ 2 + ε)))]

/-! ### Section 3 Theorem 1 (`\label{thm:descent}` & Appendix B.2): Monotone Gradient Flow -/

/-- **Theorem 1 (`\label{thm:descent}` & Appendix B.2, Exact Dissipation Identity)**:
If `W : ℝ → Matrix m n ℝ` evolves at time `t` under the gradient flow
`W'(t) = -η • ∇ (condProxy ε) (W t)`, then
`(d/dt) ρ_cond(W(t)) = -η ‖∇_W ρ_cond(W(t))‖_F^2`. -/
theorem hasDerivAt_condProxy_along_gradientFlow {W : ℝ → Matrix m n ℝ}
    {ε η t : ℝ} (hgrad : HasGradientAt (condProxy ε) (∇ (condProxy ε) (W t)) (W t))
    (hflow : HasDerivAt W (-η • ∇ (condProxy ε) (W t)) t) :
    HasDerivAt (fun s ↦ condProxy ε (W s)) (-η * ‖∇ (condProxy ε) (W t)‖ ^ 2) t := by
  have hcomp := hasDerivAt_comp_hasGradientAt hgrad hflow
  rwa [frobenius_real_inner_smul_right, real_inner_self_eq_norm_sq] at hcomp

/-- Pointwise `deriv` form of **Theorem 1**:
`deriv (fun s ↦ condProxy ε (W s)) t = -η * ‖∇ (condProxy ε) (W t)‖ ^ 2`. -/
theorem deriv_condProxy_along_gradientFlow_eq {W : ℝ → Matrix m n ℝ}
    {ε η t : ℝ} (hgrad : HasGradientAt (condProxy ε) (∇ (condProxy ε) (W t)) (W t))
    (hflow : HasDerivAt W (-η • ∇ (condProxy ε) (W t)) t) :
    deriv (fun s ↦ condProxy ε (W s)) t = -η * ‖∇ (condProxy ε) (W t)‖ ^ 2 :=
  (hasDerivAt_condProxy_along_gradientFlow hgrad hflow).deriv

/-- **Theorem 1, Non-Positive Time Derivative**:
For step rate `η ≥ 0`, `(d/dt) ρ_cond(W(t)) ≤ 0` along the gradient flow. -/
theorem deriv_condProxy_along_gradientFlow_nonpos {W : ℝ → Matrix m n ℝ}
    {ε η t : ℝ} (hη : 0 ≤ η)
    (hgrad : HasGradientAt (condProxy ε) (∇ (condProxy ε) (W t)) (W t))
    (hflow : HasDerivAt W (-η • ∇ (condProxy ε) (W t)) t) :
    deriv (fun s ↦ condProxy ε (W s)) t ≤ 0 := by
  rw [deriv_condProxy_along_gradientFlow_eq hgrad hflow]
  nlinarith [sq_nonneg ‖∇ (condProxy ε) (W t)‖]

/-- **Theorem 1, Strict Descent (`\label{thm:descent}` & Appendix B.2, line 411)**:
For `η > 0` and `∇ (condProxy ε) (W t) ≠ 0`, `(d/dt) ρ_cond(W(t)) < 0`. -/
theorem deriv_condProxy_along_gradientFlow_neg {W : ℝ → Matrix m n ℝ}
    {ε η t : ℝ} (hη : 0 < η)
    (hgrad : HasGradientAt (condProxy ε) (∇ (condProxy ε) (W t)) (W t))
    (hflow : HasDerivAt W (-η • ∇ (condProxy ε) (W t)) t)
    (hne : ∇ (condProxy ε) (W t) ≠ 0) :
    deriv (fun s ↦ condProxy ε (W s)) t < 0 := by
  rw [deriv_condProxy_along_gradientFlow_eq hgrad hflow]
  linarith [mul_pos hη (sq_pos_of_pos (norm_pos_iff.mpr hne))]

/-- **Theorem 1, Trajectory Monotonicity**:
Along any time interval `[a, b]` on which `t ↦ ρ_cond(W(t))` is continuous and `W` satisfies the
gradient-flow ODE on `(a, b)` with `η ≥ 0`, `t ↦ condProxy ε (W t)` is antitone. -/
theorem condProxy_antitoneOn_along_gradientFlow {W : ℝ → Matrix m n ℝ}
    {ε η a b : ℝ} (hη : 0 ≤ η)
    (hcont : ContinuousOn (fun s ↦ condProxy ε (W s)) (Set.Icc a b))
    (hgrad : ∀ t ∈ Set.Ioo a b, HasGradientAt (condProxy ε) (∇ (condProxy ε) (W t)) (W t))
    (hflow : ∀ t ∈ Set.Ioo a b, HasDerivAt W (-η • ∇ (condProxy ε) (W t)) t) :
    AntitoneOn (fun s ↦ condProxy ε (W s)) (Set.Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
  · intro t ht; rw [interior_Icc] at ht
    exact (hasDerivAt_condProxy_along_gradientFlow (hgrad t ht) (hflow t ht))
      |>.differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    exact deriv_condProxy_along_gradientFlow_nonpos hη (hgrad t ht) (hflow t ht)

/-- **Theorem 1, Strict Trajectory Descent**:
Along any interval `[a, b]` where `η > 0` and `∇ (condProxy ε) (W t) ≠ 0` on `(a, b)`,
`t ↦ condProxy ε (W t)` is strictly antitone on `[a, b]`. -/
theorem condProxy_strictAntiOn_along_gradientFlow {W : ℝ → Matrix m n ℝ}
    {ε η a b : ℝ} (hη : 0 < η)
    (hcont : ContinuousOn (fun s ↦ condProxy ε (W s)) (Set.Icc a b))
    (hgrad : ∀ t ∈ Set.Ioo a b, HasGradientAt (condProxy ε) (∇ (condProxy ε) (W t)) (W t))
    (hflow : ∀ t ∈ Set.Ioo a b, HasDerivAt W (-η • ∇ (condProxy ε) (W t)) t)
    (hne : ∀ t ∈ Set.Ioo a b, ∇ (condProxy ε) (W t) ≠ 0) :
    StrictAntiOn (fun s ↦ condProxy ε (W s)) (Set.Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) hcont
  intro t ht
  rw [interior_Icc] at ht
  exact deriv_condProxy_along_gradientFlow_neg hη (hgrad t ht) (hflow t ht) (hne t ht)

/-- Canonical `TauCeti` integral-curve bridge for **Theorem 1**:
any integral curve `W` of `-∇ (condProxy ε)` on a convex set `s` where `condProxy ε` is
differentiable has antitone `condProxy ε ∘ W` on `s`. -/
theorem condProxy_antitoneOn_of_isIntegralCurveOn {W : ℝ → Matrix m n ℝ}
    {s : Set ℝ} {ε : ℝ} (hW : IsIntegralCurveOn W (fun _ X ↦ -∇ (condProxy ε) X) s)
    (hs : Convex ℝ s) (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (condProxy ε) (W t)) :
    AntitoneOn (condProxy ε ∘ W) s :=
  (isIntegralCurveOn_to_frobenius hW).antitoneOn_comp_neg_gradient hs
    fun t ht ↦ differentiableAt_to_frobenius (hdiff t ht)

/-- Canonical `TauCeti` integral-curve strict-descent bridge under generic simplicity of the
extremal singular values on `interior s` (for `2 ≤ Fintype.card n`). -/
theorem condProxy_strictAntiOn_of_isIntegralCurveOn_of_simple [Nonempty n]
    (hn : 2 ≤ Fintype.card n) {W : ℝ → Matrix m n ℝ} {s : Set ℝ} {ε : ℝ} (hε : 0 < ε)
    (hW : IsIntegralCurveOn W (fun _ X ↦ -∇ (condProxy ε) X) s) (hs : Convex ℝ s)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ (condProxy ε) (W t))
    (hsimple_max : ∀ t ∈ interior s, IsSimpleGramEigenvalue (W t) ⟨0, Fintype.card_pos⟩)
    (hsimple_min : ∀ t ∈ interior s, IsSimpleGramEigenvalue (W t)
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    StrictAntiOn (condProxy ε ∘ W) s :=
  (isIntegralCurveOn_to_frobenius hW).strictAntiOn_comp_neg_gradient hs
    (fun t ht ↦ differentiableAt_to_frobenius (hdiff t ht))
    fun t ht ↦ gradient_condProxy_ne_zero_of_simple' hn hε (hsimple_max t ht) (hsimple_min t ht)

/-- Global `IsIntegralCurve` version of **Theorem 1**:
`condProxy ε ∘ W` is antitone on `ℝ` (and strictly antitone when `∇ (condProxy ε) (W t) ≠ 0`). -/
theorem condProxy_antitone_of_isIntegralCurve {W : ℝ → Matrix m n ℝ} {ε : ℝ}
    (hW : IsIntegralCurve W (fun _ X ↦ -∇ (condProxy ε) X))
    (hdiff : ∀ t : ℝ, DifferentiableAt ℝ (condProxy ε) (W t)) :
    Antitone (condProxy ε ∘ W) :=
  (isIntegralCurve_to_frobenius hW).antitone_comp_neg_gradient
    fun t ↦ differentiableAt_to_frobenius (hdiff t)

theorem condProxy_strictAnti_of_isIntegralCurve {W : ℝ → Matrix m n ℝ} {ε : ℝ}
    (hW : IsIntegralCurve W (fun _ X ↦ -∇ (condProxy ε) X))
    (hcrit : ∀ t : ℝ, ∇ (condProxy ε) (W t) ≠ 0) :
    StrictAnti (condProxy ε ∘ W) :=
  (isIntegralCurve_to_frobenius hW).strictAnti_comp_neg_gradient hcrit

/-- Canonical `TauCeti` `Flow.IsNegativeGradient` orbit monotonicity for `condProxy ε`. -/
theorem condProxy_orbit_antitone_of_flow
    {φ : _root_.Flow ℝ (Matrix m n ℝ)} {ε : ℝ}
    (hφ : Flow.IsNegativeGradient φ (condProxy ε)) (W₀ : Matrix m n ℝ)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℝ (condProxy ε) (φ t W₀)) :
    Antitone (fun t : ℝ ↦ condProxy ε (φ t W₀)) :=
  hφ.orbit_antitone W₀ fun t ↦ differentiableAt_to_frobenius (hdiff t)

/-! ### Section 3 Corollary 2 (`\label{cor:kappa_control}` & Appendix B.2): Log-Condition Control -/

/-- **Corollary 2 (`\label{cor:kappa_control}` & Appendix B.2, Exact Log-Condition Identity)**:
For any matrix `W` with `σ_min(W) > 0` and any `ε > 0`,
`log κ(W) = ρ_cond(W) + (1 / 2) log(1 + ε / σ_min(W)^2)`. -/
theorem log_pinvL2CondNumber_eq_condProxy_add [DecidableEq m] {W : Matrix m n ℝ}
    {ε : ℝ} (hmin : 0 < W.minSingularValue) (hε : 0 < ε) :
    Real.log W.pinvL2CondNumber =
      condProxy ε W + (1 / 2 : ℝ) * Real.log (1 + ε / W.minSingularValue ^ 2) := by
  have hmax : 0 < W.spectralNorm := hmin.trans_le (minSingularValue_le_spectralNorm W)
  have hmin_sq : 0 < W.minSingularValue ^ 2 := sq_pos_of_pos hmin
  have hsum_pos : 0 < W.minSingularValue ^ 2 + ε := by positivity
  have hratio : 1 + ε / W.minSingularValue ^ 2 =
      (W.minSingularValue ^ 2 + ε) / W.minSingularValue ^ 2 := by
    rw [add_div, div_self hmin_sq.ne']
  rw [pinvL2CondNumber_eq_spectralNorm_div_minSingularValue hmin, Real.log_div hmax.ne' hmin.ne',
    condProxy_def, hratio, Real.log_div hsum_pos.ne' hmin_sq.ne', Real.log_pow, Nat.cast_ofNat]
  ring

/-- Square nonsingular (`IsUnit`, `l2CondNumber`) form of **Corollary 2**: `log κ₂(W) =
ρ_cond(W) + (1 / 2) log(1 + ε / σ_min(W)^2)`. -/
theorem log_l2CondNumber_eq_condProxy_add {W : Matrix n n ℝ} {ε : ℝ}
    (hmin : 0 < W.minSingularValue) (hε : 0 < ε) :
    Real.log W.l2CondNumber =
      condProxy ε W + (1 / 2 : ℝ) * Real.log (1 + ε / W.minSingularValue ^ 2) := by
  rw [← Matrix.pinvL2CondNumber_eq_l2CondNumber_of_isUnit (isUnit_of_minSingularValue_pos hmin)]
  exact log_pinvL2CondNumber_eq_condProxy_add hmin hε

/-- For `σ_min(W) > 0` and `ε > 0`, `ρ_cond(W) < log κ(W)` (Appendix B.2, line 422). -/
theorem condProxy_lt_log_pinvL2CondNumber [DecidableEq m] {W : Matrix m n ℝ} {ε : ℝ}
    (hmin : 0 < W.minSingularValue) (hε : 0 < ε) :
    condProxy ε W < Real.log W.pinvL2CondNumber := by
  rw [log_pinvL2CondNumber_eq_condProxy_add hmin hε]
  have h1 : 1 < 1 + ε / W.minSingularValue ^ 2 := by linarith [div_pos hε (sq_pos_of_pos hmin)]
  linarith [Real.log_pos h1]

/-- Quantitative upper bound from **Corollary 2**:
for `σ_min(W) > 0` and `ε > 0`, `log κ(W) ≤ ρ_cond(W) + ε / (2 σ_min(W)^2)`. -/
theorem log_pinvL2CondNumber_le_condProxy_add_div [DecidableEq m] {W : Matrix m n ℝ}
    {ε : ℝ} (hmin : 0 < W.minSingularValue) (hε : 0 < ε) :
    Real.log W.pinvL2CondNumber ≤ condProxy ε W + ε / (2 * W.minSingularValue ^ 2) := by
  rw [log_pinvL2CondNumber_eq_condProxy_add hmin hε]
  have hratio_pos : 0 < 1 + ε / W.minSingularValue ^ 2 := by
    linarith [div_pos hε (sq_pos_of_pos hmin)]
  have hlog_le : Real.log (1 + ε / W.minSingularValue ^ 2) ≤ ε / W.minSingularValue ^ 2 := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hratio_pos
  linarith [show (1 / 2 : ℝ) * (ε / W.minSingularValue ^ 2) =
    ε / (2 * W.minSingularValue ^ 2) by ring]

/-- **Corollary 2, Monotone Descent Bound on `log κ`**:
Whenever `ρ_cond(W₂) ≤ ρ_cond(W₁)` (as guaranteed along the gradient flow by Theorem 1),
`log κ(W₂) ≤ log κ(W₁) + (1 / 2) log(1 + ε / σ_min(W₂)^2)`. -/
theorem log_pinvL2CondNumber_le_of_condProxy_le [DecidableEq m] {W₁ W₂ : Matrix m n ℝ}
    {ε : ℝ} (hε : 0 < ε) (hmin₁ : 0 < W₁.minSingularValue) (hmin₂ : 0 < W₂.minSingularValue)
    (hle : condProxy ε W₂ ≤ condProxy ε W₁) :
    Real.log W₂.pinvL2CondNumber ≤
      Real.log W₁.pinvL2CondNumber +
        (1 / 2 : ℝ) * Real.log (1 + ε / W₂.minSingularValue ^ 2) := by
  rw [log_pinvL2CondNumber_eq_condProxy_add hmin₂ hε]
  linarith [(condProxy_lt_log_pinvL2CondNumber hmin₁ hε).le]

/-- **Corollary 2, Gradient-Flow Trajectory Bound**:
Along any gradient flow trajectory of `condProxy ε` on `[a, b]` with `η ≥ 0` and
`a ≤ t₁ ≤ t₂ ≤ b`, whenever `W t₁` and `W t₂` have full column rank,
`log κ(W(t₂)) ≤ log κ(W(t₁)) + (1 / 2) log(1 + ε / σ_min(W(t₂))^2)`. -/
theorem log_pinvL2CondNumber_gradientFlow_le [DecidableEq m] {W : ℝ → Matrix m n ℝ}
    {ε η a b t₁ t₂ : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    (hcont : ContinuousOn (fun s ↦ condProxy ε (W s)) (Set.Icc a b))
    (hgrad : ∀ t ∈ Set.Ioo a b, HasGradientAt (condProxy ε) (∇ (condProxy ε) (W t)) (W t))
    (hflow : ∀ t ∈ Set.Ioo a b, HasDerivAt W (-η • ∇ (condProxy ε) (W t)) t)
    (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) (hle : t₁ ≤ t₂)
    (hmin₁ : 0 < (W t₁).minSingularValue) (hmin₂ : 0 < (W t₂).minSingularValue) :
    Real.log (W t₂).pinvL2CondNumber ≤
      Real.log (W t₁).pinvL2CondNumber +
        (1 / 2 : ℝ) * Real.log (1 + ε / (W t₂).minSingularValue ^ 2) :=
  log_pinvL2CondNumber_le_of_condProxy_le hε hmin₁ hmin₂
    (condProxy_antitoneOn_along_gradientFlow hη hcont hgrad hflow ht₁ ht₂ hle)

/-- **Corollary 2, Vanishing Gap as `ε → 0⁺`**:
For `σ_min(W) > 0`, `condProxy ε W → log κ(W)` as `ε → 0⁺`. -/
theorem tendsto_condProxy_nhdsGT_zero [DecidableEq m] {W : Matrix m n ℝ}
    (hmin : 0 < W.minSingularValue) :
    Tendsto (fun ε : ℝ ↦ condProxy ε W) (𝓝[>] 0) (𝓝 (Real.log W.pinvL2CondNumber)) := by
  have hmax : 0 < W.spectralNorm := hmin.trans_le (minSingularValue_le_spectralNorm W)
  have hmin_sq : 0 < W.minSingularValue ^ 2 := sq_pos_of_pos hmin
  have hcont : ContinuousAt (fun ε : ℝ ↦ condProxy ε W) 0 := by
    simp only [condProxy_def]
    exact continuousAt_const.sub (continuousAt_const.mul
      ((Real.continuousAt_log (by positivity)).comp (continuousAt_const.add continuousAt_id)))
  have hval : condProxy 0 W = Real.log W.pinvL2CondNumber := by
    rw [condProxy_def, add_zero, Real.log_pow, Nat.cast_ofNat,
      pinvL2CondNumber_eq_spectralNorm_div_minSingularValue hmin, Real.log_div hmax.ne' hmin.ne']
    ring
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

end Papers.arxiv_2510_21772
