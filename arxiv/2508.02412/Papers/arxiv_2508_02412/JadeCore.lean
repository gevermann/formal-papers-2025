module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.TobiCore

/-!
# Novel 3-JADE Estimator Foundations and Limiting Hessian

This module formalizes the optimization objective, Lagrangian critical-point fixed-point equation,
Algorithm 1, Fisher consistency, affine equivariance, and limiting Hessian of Section 6 (3-JADE)
of Una Radojičić, Klaus Nordhausen, and Joni Virta, *Unsupervised linear discrimination using
skewness*, `arXiv:2508.02412v1`.

## Main declarations

* `jadeObjective`, `IsJadeUnitMaximizer`, `jadePopEstimator`, `IsSampleJadeEstimator`,
  `jadeLagrangian`, `jadeLagrangianGrad`, `jade_critical_point_iff`, `jadeIterStep`, `jadeIter`:
  3-JADE objective, estimators, Lagrangian gradient, fixed-point characterization
  (`\eqref{eq:JADE1}`), and Algorithm 1.
* `jadePopEstimator_fisherConsistent`, `isSampleJadeEstimator_affineEquivariant`: Fisher
  consistency and affine equivariance of 3-JADE.
* `jadeHessianLimit`, `jadeHessianLimit_eq`, `jadeHessianLimit_eigenval_self`,
  `jadeHessianLimit_eigenval_orth`, `jadeHessianLimit_isUnit`, `jadeHessianLimit_inv_mulVec_orth`:
  limiting Hessian formula, spectrum, invertibility, and orthogonal inverse action.

## Source correspondence

Formalizes Section 6 (`\label{lemma:JADE1}`, `\eqref{eq:JADE1}`) of `main.tex`
(`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Matrix MeasureTheory Real WithLp ProbabilityTheory
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Elementwise NNReal RealInnerProductSpace

private lemma dotProduct_ofLp_eq_inner_local {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫ := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_self_local {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [dotProduct_ofLp_eq_inner_local, real_inner_self_eq_norm_sq]

private lemma norm_orthogonal_transpose_toEuclideanLin {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖Vᵀ.toEuclideanLin v‖ = ‖v‖ := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hsq : ‖Vᵀ.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← dotProduct_ofLp_self_local, ← dotProduct_ofLp_self_local]
    change (Vᵀ *ᵥ v.ofLp) ⬝ᵥ (Vᵀ *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_transpose,
      dotProduct_comm, Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma toEuclideanLin_orthogonal_cancel {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    Vᵀ.toEuclideanLin (V.toEuclideanLin v) = v ∧ V.toEuclideanLin (Vᵀ.toEuclideanLin v) = v := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  refine ⟨?_, ?_⟩ <;> ext i
  · change (Vᵀ *ᵥ (V *ᵥ v.ofLp)) i = v.ofLp i
    rw [Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
  · change (V *ᵥ (Vᵀ *ᵥ v.ofLp)) i = v.ofLp i
    rw [Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]

private lemma sampleThirdMomentSliceMatrix_orthogonal {p n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin p)) (V : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) :
    sampleThirdMomentSliceMatrix (fun i ↦ V.toEuclideanLin (z i)) k =
      V * (∑ a : Fin p, V k a • sampleThirdMomentSliceMatrix z a) * Vᵀ := by
  ext r s
  simp only [sampleThirdMomentSliceMatrix_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.transpose_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma posDef_sampleCovMatrix_ne_zero {p n : ℕ} [NeZero p]
    {x : Fin n → EuclideanSpace ℝ (Fin p)} (hC : (sampleCovMatrix x).PosDef) : 0 < n := by
  by_contra! h0; have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0; subst hn0
  have h0mat : sampleCovMatrix x = 0 := by simp [sampleCovMatrix_def]
  have hdet := hC.det_pos
  rw [h0mat, Matrix.det_zero] at hdet
  exact lt_irrefl 0 hdet

/-! ### 4. 3-JADE Objective, Critical-Point Equation (`\eqref{eq:JADE1}`),
Algorithm 1, Fisher Consistency, and Affine Equivariance -/

section JadeCore

/-- 3-JADE projection-pursuit objective
$f_{\mathrm{J}}(\mathbf{T}, \mathbf{v}) :=
\sum_{k=1}^p (\mathbf{v}^\top \mathbf{T}_k \mathbf{v})^2$. -/
@[expose] def jadeObjective {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ k : Fin p, (v.ofLp ⬝ᵥ (T k).mulVec v.ofLp) ^ 2

theorem jadeObjective_def {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    jadeObjective T v = ∑ k : Fin p, (v.ofLp ⬝ᵥ (T k).mulVec v.ofLp) ^ 2 := rfl

@[simp, grind =]
theorem jadeObjective_apply {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    jadeObjective T v = ∑ k : Fin p, (v.ofLp ⬝ᵥ (T k).mulVec v.ofLp) ^ 2 := rfl

theorem jadeObjective_nonneg {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : 0 ≤ jadeObjective T v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[grind =]
theorem jadeObjective_neg {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : jadeObjective T (-v) = jadeObjective T v := by
  simp only [jadeObjective_def, WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg,
    neg_dotProduct, neg_neg]

@[fun_prop]
theorem continuous_jadeObjective {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ) :
    Continuous (jadeObjective T) := by
  have hfun : jadeObjective T = fun v : EuclideanSpace ℝ (Fin p) ↦
      ∑ k : Fin p, (∑ i : Fin p, v.ofLp i * ∑ j : Fin p, T k i j * v.ofLp j) ^ 2 := by
    ext v; simp only [jadeObjective_def, dotProduct, Matrix.mulVec]
  rw [hfun]
  have hsum_cont : ∀ {f : Fin p → EuclideanSpace ℝ (Fin p) → ℝ},
      (∀ i, Continuous (f i)) → Continuous fun v ↦ ∑ i : Fin p, f i v := by
    intro f hf
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hsum_cont fun k ↦ (hsum_cont fun i ↦
    (EuclideanSpace.proj i).continuous.mul
      (hsum_cont fun j ↦ continuous_const.mul (EuclideanSpace.proj j).continuous)).pow 2

/-- Unit-sphere maximizer predicate for 3-JADE (`\eqref{eq:3JADE_optimization}`). -/
def IsJadeUnitMaximizer {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) : Prop :=
  IsUnitSphereMaximizer (jadeObjective T) u

theorem isJadeUnitMaximizer_def {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    IsJadeUnitMaximizer T u ↔ IsUnitSphereMaximizer (jadeObjective T) u := Iff.rfl

@[simp, grind =]
theorem isJadeUnitMaximizer_iff {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    IsJadeUnitMaximizer T u ↔
      ‖u‖ = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 →
        jadeObjective T v ≤ jadeObjective T u := by
  rw [isJadeUnitMaximizer_def, isUnitSphereMaximizer_iff]

/-- Population 3-JADE estimator
$\boldsymbol{\theta}_{\mathrm{J}}(\mu) = \mathbf{C}_2(\mu)^{-1/2} \mathbf{u}(\mu)$. -/
@[expose] noncomputable def jadePopEstimator {p : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    EuclideanSpace ℝ (Fin p) :=
  (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin
    (measurableUnitSphereMaximizer
      (fun _ : Unit ↦ jadeObjective (thirdMomentSliceMatrix (whitenMeasure μ))) ())

theorem jadePopEstimator_def {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    jadePopEstimator μ = (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin
      (measurableUnitSphereMaximizer
        (fun _ : Unit ↦ jadeObjective (thirdMomentSliceMatrix (whitenMeasure μ))) ()) :=
  rfl

/-- Set-valued sample 3-JADE estimator predicate. -/
def IsSampleJadeEstimator {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin p),
    IsJadeUnitMaximizer (sampleThirdMomentSliceMatrix (whitenSample x)) u ∧
      θ = (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin u

theorem isSampleJadeEstimator_def {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) :
    IsSampleJadeEstimator x θ ↔
      ∃ u : EuclideanSpace ℝ (Fin p),
        IsJadeUnitMaximizer (sampleThirdMomentSliceMatrix (whitenSample x)) u ∧
          θ = (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin u := Iff.rfl

@[simp, grind =]
theorem isSampleJadeEstimator_iff {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) :
    IsSampleJadeEstimator x θ ↔
      ∃ u : EuclideanSpace ℝ (Fin p),
        IsJadeUnitMaximizer (sampleThirdMomentSliceMatrix (whitenSample x)) u ∧
          θ = (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin u := Iff.rfl

/-- Lagrangian $\ell(\mathbf{u}, \lambda) = \sum_{k=1}^p (\mathbf{u}^\top \mathbf{T}_k \mathbf{u})^2
- \lambda (\mathbf{u}^\top \mathbf{u} - 1)$ of the 3-JADE unit-sphere maximization problem. -/
@[expose] def jadeLagrangian {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (lam : ℝ) : ℝ :=
  jadeObjective T u - lam * (u.ofLp ⬝ᵥ u.ofLp - 1)

theorem jadeLagrangian_def {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (lam : ℝ) :
    jadeLagrangian T u lam = jadeObjective T u - lam * (u.ofLp ⬝ᵥ u.ofLp - 1) := rfl

@[simp, grind =]
theorem jadeLagrangian_apply {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (lam : ℝ) :
    jadeLagrangian T u lam = jadeObjective T u - lam * (u.ofLp ⬝ᵥ u.ofLp - 1) := rfl

/-- Gradient $\nabla_{\mathbf{u}} \ell(\mathbf{u}, \lambda) = 4 \sum_{k=1}^p (\mathbf{u}^\top
\mathbf{T}_k \mathbf{u}) \mathbf{T}_k \mathbf{u} - 2\lambda \mathbf{u}$ of the 3-JADE Lagrangian. -/
@[expose] noncomputable def jadeLagrangianGrad {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (lam : ℝ) : EuclideanSpace ℝ (Fin p) :=
  (4 : ℝ) • ∑ k : Fin p, (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) • (T k).toEuclideanLin u -
    (2 * lam) • u

theorem jadeLagrangianGrad_def {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (lam : ℝ) :
    jadeLagrangianGrad T u lam =
      (4 : ℝ) • ∑ k : Fin p, (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) • (T k).toEuclideanLin u -
        (2 * lam) • u := rfl

@[simp, grind =]
theorem jadeLagrangianGrad_apply {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (lam : ℝ) :
    jadeLagrangianGrad T u lam =
      (4 : ℝ) • ∑ k : Fin p, (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) • (T k).toEuclideanLin u -
        (2 * lam) • u := rfl

/-- **Critical-point fixed-point characterization (`\eqref{eq:JADE1}`)**:
for $\|\mathbf{u}\| = 1$, $\nabla_{\mathbf{u}} \ell(\mathbf{u}, \lambda) = 0$ for some $\lambda$ iff
$\sum_{k=1}^p (\mathbf{u}^\top \mathbf{T}_k \mathbf{u}) \mathbf{T}_k \mathbf{u} =
f_{\mathrm{J}}(\mathbf{T}, \mathbf{u}) \mathbf{u}$. -/
theorem jade_critical_point_iff {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) :
    (∃ lam : ℝ, jadeLagrangianGrad T u lam = 0) ↔
      ∑ k : Fin p, (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) • (T k).toEuclideanLin u =
        (jadeObjective T u) • u := by
  have hu_dot : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  constructor
  · rintro ⟨lam, hgrad⟩
    have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ ⟪u, v⟫) hgrad
    rw [jadeLagrangianGrad_def, inner_zero_right, inner_sub_right, inner_smul_right,
      inner_smul_right, inner_sum, hu_dot, mul_one] at hinner
    have hsum_inner : ∑ k : Fin p, ⟪u, (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) • (T k).toEuclideanLin u⟫ =
        jadeObjective T u := by
      rw [jadeObjective_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, ← dotProduct_ofLp_eq_inner_local]
      change (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) * (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) = _; ring
    rw [hsum_inner] at hinner
    have hlam : 2 * lam = 4 * jadeObjective T u := by linarith
    rw [jadeLagrangianGrad_def, hlam, ← smul_smul, ← smul_sub, ← smul_zero (4 : ℝ)] at hgrad
    exact sub_eq_zero.mp (smul_right_injective _ (by norm_num : (4 : ℝ) ≠ 0) hgrad)
  · intro hfix
    refine ⟨2 * jadeObjective T u, ?_⟩
    rw [jadeLagrangianGrad_def, hfix, smul_smul]
    have h4 : (4 : ℝ) * jadeObjective T u = 2 * (2 * jadeObjective T u) := by ring
    rw [h4, sub_self]

/-- Unnormalized fixed-point update of Algorithm 1. -/
@[expose] noncomputable def jadeRawStep {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  ∑ k : Fin p, (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) • (T k).toEuclideanLin u

theorem jadeRawStep_def {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    jadeRawStep T u = ∑ k : Fin p, (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) • (T k).toEuclideanLin u := rfl

/-- Single normalized fixed-point iteration step of Algorithm 1. -/
@[expose] noncomputable def jadeIterStep {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  let w := jadeRawStep T u
  if w = 0 then u else ‖w‖⁻¹ • w

theorem jadeIterStep_def {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    jadeIterStep T u = let w := jadeRawStep T u; if w = 0 then u else ‖w‖⁻¹ • w := rfl

/-- Iteration sequence of Algorithm 1 starting from `u₀`. -/
@[expose] noncomputable def jadeIter {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) : ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => u₀
  | k + 1 => jadeIterStep T (jadeIter T u₀ k)

@[simp] theorem jadeIter_zero {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) : jadeIter T u₀ 0 = u₀ := rfl

@[simp] theorem jadeIter_succ {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    jadeIter T u₀ (k + 1) = jadeIterStep T (jadeIter T u₀ k) := rfl

theorem norm_jadeIterStep_eq_one {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) : ‖jadeIterStep T u‖ = 1 := by
  rw [jadeIterStep_def]; dsimp only
  split_ifs with hw
  · exact hu
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem norm_jadeIter_eq_one {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    {u₀ : EuclideanSpace ℝ (Fin p)} (hu₀ : ‖u₀‖ = 1) (k : ℕ) :
    ‖jadeIter T u₀ k‖ = 1 := by
  induction k with
  | zero => exact hu₀
  | succ k ih => exact norm_jadeIterStep_eq_one T ih

/-- Every unit critical point with nonzero objective value is a fixed point of `jadeIterStep`. -/
theorem jadeIterStep_eq_self_of_critical {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (hobj : jadeObjective T u ≠ 0)
    (hcrit : ∃ lam : ℝ, jadeLagrangianGrad T u lam = 0) :
    jadeIterStep T u = u := by
  have hfix : jadeRawStep T u = (jadeObjective T u) • u := (jade_critical_point_iff T hu).mp hcrit
  have hpos : 0 < jadeObjective T u := lt_of_le_of_ne (jadeObjective_nonneg T u) hobj.symm
  rw [jadeIterStep_def]; dsimp only
  rw [hfix, norm_smul, Real.norm_of_nonneg hpos.le, hu, mul_one]
  split_ifs with hw
  · rfl
  · rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

private lemma unit_eq_or_neg_of_inner_pow_four_eq_one {p : ℕ}
    {u u₀ : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (hu₀ : ‖u₀‖ = 1) (h4 : ⟪u, u₀⟫ ^ 4 = 1) :
    u = u₀ ∨ u = -u₀ := by
  have hsq : ⟪u, u₀⟫ ^ 2 = 1 := by
    have h4' : (⟪u, u₀⟫ ^ 2) ^ 2 = 1 ^ 2 := by linear_combination h4
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4' with hp2 | hn2
    · exact hp2
    · nlinarith [sq_nonneg ⟪u, u₀⟫]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left
    have hnsq : ‖u - u₀‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hu₀, h1]; norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))
  · right
    have hnsq : ‖u + u₀‖ ^ 2 = 0 := by rw [norm_add_sq_real, hu, hu₀, h1]; norm_num
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))

/-- **Fisher consistency of population 3-JADE**:
$\boldsymbol{\theta}_{\mathrm{J}}(\mu_{\mathrm{mix}}) =
s \{\tau(1 + \beta\tau)\}^{-1/2}\boldsymbol{\theta}$
for some sign $s \in \{-1, 1\}$. -/
theorem jadePopEstimator_fisherConsistent {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    let μ_mix := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
    let β := mixtureBeta α₁ α₂
    let τ := mahalanobisTau (μ₂ - μ₁) S
    ∃ s ∈ ({-1, 1} : Set ℝ),
      jadePopEstimator μ_mix =
        s • (τ * (1 + β * τ)) ^ (-(1 : ℝ) / 2) • discriminantDir (μ₂ - μ₁) S := by
  intro μ_mix β τ
  have : NeZero p := ⟨by rintro rfl; exact hμ (Subsingleton.elim _ _)⟩
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  obtain ⟨hw_norm_sq, hu₀_norm, hψ, hAu₀, _⟩ :=
    tobi_whitenMeasure_rankOne_params hα₂ hα hsum hμ hS
  have hsl := thirdMomentSliceMatrix_whitenMeasure_gaussianLocationMixture hα₁ hα₂.le hsum
    μ₁ μ₂ hS
  dsimp only at hw_norm_sq hu₀_norm hψ hAu₀ hsl
  set w := (posDefInvSqrt (popCovMatrix μ_mix)).toEuclideanLin (μ₂ - μ₁)
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, norm_zero, sq, zero_mul] at hw_norm_sq
    linarith [div_pos (mahalanobisTau_pos (sub_ne_zero.mpr hμ.symm) hS)
      (one_add_mixtureBeta_mul_mahalanobisTau_pos hα₂ hα (sub_ne_zero.mpr hμ.symm) hS)]
  set u₀ : EuclideanSpace ℝ (Fin p) := ‖w‖⁻¹ • w
  have hobj_formula (v : EuclideanSpace ℝ (Fin p)) :
      jadeObjective (thirdMomentSliceMatrix (whitenMeasure μ_mix)) v =
        (β ^ 2 * mixtureGamma α₁ α₂ ^ 2 * ‖w‖ ^ 6) * ⟪v, u₀⟫ ^ 4 := by
    rw [jadeObjective_def]
    have hterm (k : Fin p) :
        (v.ofLp ⬝ᵥ (thirdMomentSliceMatrix (whitenMeasure μ_mix) k).mulVec v.ofLp) ^ 2 =
          (β ^ 2 * mixtureGamma α₁ α₂ ^ 2 * ⟪v, w⟫ ^ 4) * w k ^ 2 := by
      rw [hsl k, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
        op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
      simp_rw [dotProduct_ofLp_eq_inner_local, real_inner_comm w v]
      dsimp only [β]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_w : ∑ k : Fin p, w k ^ 2 = ‖w‖ ^ 2 := by
      rw [← dotProduct_ofLp_self_local, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ sq (w k)
    have hinner_u₀ : ⟪v, w⟫ = ‖w‖ * ⟪v, u₀⟫ := by
      dsimp only [u₀]
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_mul]
    rw [hsum_w, hinner_u₀]; ring
  set u := measurableUnitSphereMaximizer
    (fun _ : Unit ↦ jadeObjective (thirdMomentSliceMatrix (whitenMeasure μ_mix))) ()
  have hu_max : IsUnitSphereMaximizer
      (jadeObjective (thirdMomentSliceMatrix (whitenMeasure μ_mix))) u :=
    isUnitSphereMaximizer_measurableUnitSphereMaximizer
      (fun _ : Unit ↦ continuous_jadeObjective _) ()
  have hmax_expanded := (isUnitSphereMaximizer_iff _ _).mp hu_max
  obtain ⟨hu_norm, hu_le⟩ := hmax_expanded
  have hge := hu_le u₀ hu₀_norm
  rw [hobj_formula u₀, hobj_formula u, real_inner_self_eq_norm_sq, hu₀_norm] at hge
  have hpow4_ge : 1 ≤ ⟪u, u₀⟫ ^ 4 := by nlinarith [show (1 : ℝ) ^ 2 ^ 4 = 1 by norm_num]
  have hcs : |⟪u, u₀⟫| ≤ 1 := by
    simpa only [hu_norm, hu₀_norm, mul_one] using abs_real_inner_le_norm u u₀
  have hpow4_le : ⟪u, u₀⟫ ^ 4 ≤ 1 := by
    calc ⟪u, u₀⟫ ^ 4 = (⟪u, u₀⟫ ^ 2) ^ 2 := by ring
      _ = (|⟪u, u₀⟫| ^ 2) ^ 2 := by rw [sq_abs]
      _ ≤ (1 ^ 2) ^ 2 := by gcongr
      _ = 1 := by norm_num
  rcases unit_eq_or_neg_of_inner_pow_four_eq_one hu_norm hu₀_norm
    (le_antisymm hpow4_le hpow4_ge) with hu_eq | hu_eq
  · exact ⟨1, by simp, by
      rw [jadePopEstimator_def]; change (posDefInvSqrt (popCovMatrix μ_mix)).toEuclideanLin u = _
      rw [hu_eq, hAu₀, one_smul]⟩
  · exact ⟨-1, by simp, by
      rw [jadePopEstimator_def]; change (posDefInvSqrt (popCovMatrix μ_mix)).toEuclideanLin u = _
      rw [hu_eq, map_neg, hAu₀, neg_one_smul]⟩

private lemma jadeObjective_sampleThirdMomentSliceMatrix_orthogonal {p n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin p)) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    jadeObjective (sampleThirdMomentSliceMatrix (fun i ↦ V.toEuclideanLin (z i))) v =
      jadeObjective (sampleThirdMomentSliceMatrix z) (Vᵀ.toEuclideanLin v) := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  have hV_delta (a b : Fin p) : ∑ k : Fin p, V k a * V k b = if a = b then 1 else 0 := by
    have hm := congrFun (congrFun hVtV a) b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hm
  have hVt_ofLp : (Vᵀ.toEuclideanLin v).ofLp = Vᵀ *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Vᵀ v
  have hquad_slice (a : Fin p) :
      v.ofLp ⬝ᵥ (V * sampleThirdMomentSliceMatrix z a * Vᵀ).mulVec v.ofLp =
        (Vᵀ.toEuclideanLin v).ofLp ⬝ᵥ (sampleThirdMomentSliceMatrix z a).mulVec
          (Vᵀ.toEuclideanLin v).ofLp := by
    rw [hVt_ofLp, Matrix.mul_assoc]
    change v.ofLp ⬝ᵥ ((V * (sampleThirdMomentSliceMatrix z a * Vᵀ)) *ᵥ v.ofLp) =
      (Vᵀ *ᵥ v.ofLp) ⬝ᵥ (sampleThirdMomentSliceMatrix z a *ᵥ (Vᵀ *ᵥ v.ofLp))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [jadeObjective_def, jadeObjective_def]
  simp_rw [sampleThirdMomentSliceMatrix_orthogonal, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.sum_mulVec, dotProduct_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_slice]
  let c : Fin p → ℝ := fun a ↦
    (Vᵀ.toEuclideanLin v).ofLp ⬝ᵥ
      (sampleThirdMomentSliceMatrix z a).mulVec (Vᵀ.toEuclideanLin v).ofLp
  change ∑ k : Fin p, (∑ a : Fin p, V k a * c a) ^ 2 = ∑ a : Fin p, c a ^ 2
  calc ∑ k : Fin p, (∑ a : Fin p, V k a * c a) ^ 2
      = ∑ a : Fin p, ∑ b : Fin p, (∑ k : Fin p, V k a * V k b) * (c a * c b) := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ a : Fin p, c a ^ 2 := by
        simp_rw [hV_delta]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp [sq]
        · intro b _ hb; simp [Ne.symm hb]
        · intro hmem; exact absurd (Finset.mem_univ a) hmem

/-- **Affine equivariance of sample 3-JADE**:
$\hat{\boldsymbol{\theta}} \in
\hat{\boldsymbol{\Theta}}_{\mathrm{J}}(\mathbf{A}^\top \mathbf{x}_i + \mathbf{b})
\iff \exists \hat{\boldsymbol{\theta}}_0 \in
\hat{\boldsymbol{\Theta}}_{\mathrm{J}}(\mathbf{x}_i), \;
\hat{\boldsymbol{\theta}} = \mathbf{A}^{-1} \hat{\boldsymbol{\theta}}_0$. -/
theorem isSampleJadeEstimator_affineEquivariant {p n : ℕ} [NeZero p]
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hC : (sampleCovMatrix x).PosDef)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) :
    IsSampleJadeEstimator (fun i ↦ Aᵀ.toEuclideanLin (x i) + b) θ ↔
      ∃ θ₀ : EuclideanSpace ℝ (Fin p), IsSampleJadeEstimator x θ₀ ∧ θ = A⁻¹.toEuclideanLin θ₀ := by
  let y : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦ Aᵀ.toEuclideanLin (x i) + b
  have hCy : sampleCovMatrix y = Aᵀ * sampleCovMatrix x * A := sampleCovMatrix_affine x A b
  obtain ⟨V, hV_orth, hWy_eq, hWyV⟩ := posDefInvSqrt_conj_affine hC hA
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV_orth
  have hwhiten : whitenSample y = fun i ↦ V.toEuclideanLin (whitenSample x i) :=
    whitenSample_affine (posDef_sampleCovMatrix_ne_zero hC) x hA hWy_eq b
  have hmax_iff (u : EuclideanSpace ℝ (Fin p)) :
      IsJadeUnitMaximizer (sampleThirdMomentSliceMatrix (whitenSample y)) u ↔
        IsJadeUnitMaximizer (sampleThirdMomentSliceMatrix (whitenSample x))
          (Vᵀ.toEuclideanLin u) := by
    rw [hwhiten, isJadeUnitMaximizer_iff, isJadeUnitMaximizer_iff]
    constructor
    · rintro ⟨hu, hmax⟩
      refine ⟨(norm_orthogonal_transpose_toEuclideanLin hV_orth u).trans hu, fun w hw ↦ ?_⟩
      have hw_orth : ‖V.toEuclideanLin w‖ = 1 := by
        rw [← norm_orthogonal_transpose_toEuclideanLin hV_orth (V.toEuclideanLin w),
          (toEuclideanLin_orthogonal_cancel hV_orth w).1, hw]
      have hmax' := hmax (V.toEuclideanLin w) hw_orth
      rw [jadeObjective_sampleThirdMomentSliceMatrix_orthogonal (whitenSample x) hV_orth,
        jadeObjective_sampleThirdMomentSliceMatrix_orthogonal (whitenSample x) hV_orth,
        (toEuclideanLin_orthogonal_cancel hV_orth w).1] at hmax'; exact hmax'
    · rintro ⟨hu, hmax⟩
      refine ⟨(norm_orthogonal_transpose_toEuclideanLin hV_orth u).symm.trans hu, fun w hw ↦ ?_⟩
      rw [jadeObjective_sampleThirdMomentSliceMatrix_orthogonal (whitenSample x) hV_orth w,
        jadeObjective_sampleThirdMomentSliceMatrix_orthogonal (whitenSample x) hV_orth u]
      exact hmax (Vᵀ.toEuclideanLin w)
        ((norm_orthogonal_transpose_toEuclideanLin hV_orth w).trans hw)
  have hWy_split : posDefInvSqrt (Aᵀ * sampleCovMatrix x * A) =
      (A⁻¹ * posDefInvSqrt (sampleCovMatrix x)) * Vᵀ := by
    calc posDefInvSqrt (Aᵀ * sampleCovMatrix x * A)
        = posDefInvSqrt (Aᵀ * sampleCovMatrix x * A) * (V * Vᵀ) := by
          rw [hVVt, Matrix.mul_one]
      _ = (posDefInvSqrt (Aᵀ * sampleCovMatrix x * A) * V) * Vᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (A⁻¹ * posDefInvSqrt (sampleCovMatrix x)) * Vᵀ := by rw [hWyV]
  constructor
  · rintro ⟨uy, huy_max, rfl⟩
    refine ⟨(posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin (Vᵀ.toEuclideanLin uy),
      ⟨Vᵀ.toEuclideanLin uy, (hmax_iff uy).mp huy_max, rfl⟩, ?_⟩
    ext r
    change (posDefInvSqrt (sampleCovMatrix y) *ᵥ uy.ofLp) r =
      (A⁻¹ *ᵥ (posDefInvSqrt (sampleCovMatrix x) *ᵥ (Vᵀ *ᵥ uy.ofLp))) r
    rw [hCy, hWy_split, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  · rintro ⟨_, ⟨ux, hux_max, rfl⟩, rfl⟩
    refine ⟨V.toEuclideanLin ux,
      (hmax_iff (V.toEuclideanLin ux)).mpr
        (by rwa [(toEuclideanLin_orthogonal_cancel hV_orth ux).1]), ?_⟩
    ext r
    change (A⁻¹ *ᵥ (posDefInvSqrt (sampleCovMatrix x) *ᵥ ux.ofLp)) r =
      (posDefInvSqrt (sampleCovMatrix y) *ᵥ (V *ᵥ ux.ofLp)) r
    rw [hCy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWyV]

end JadeCore

/-! ### 5. Limiting Hessian of 3-JADE -/

section JadeHessian

/-- Hessian matrix $\mathbf{H}(\mathbf{T}, \mathbf{u})$ of the 3-JADE Lagrangian gradient
with $\lambda(\mathbf{u}) = 2 f_{\mathrm{J}}(\mathbf{T}, \mathbf{u})$. -/
@[expose] noncomputable def jadeHessianMatrix {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (4 : ℝ) • ∑ k : Fin p,
    ((2 : ℝ) • Matrix.vecMulVec ((T k).mulVec u.ofLp) ((T k)ᵀ.mulVec u.ofLp) +
      (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) • T k -
      (4 * (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp)) • Matrix.vecMulVec ((T k).mulVec u.ofLp) u.ofLp -
      ((u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))

theorem jadeHessianMatrix_def {p : ℕ} (T : Fin p → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    jadeHessianMatrix T u =
      (4 : ℝ) • ∑ k : Fin p,
        ((2 : ℝ) • Matrix.vecMulVec ((T k).mulVec u.ofLp) ((T k)ᵀ.mulVec u.ofLp) +
          (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) • T k -
          (4 * (u.ofLp ⬝ᵥ (T k).mulVec u.ofLp)) • Matrix.vecMulVec ((T k).mulVec u.ofLp) u.ofLp -
          ((u.ofLp ⬝ᵥ (T k).mulVec u.ofLp) ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) := rfl

/-- Limiting Hessian $\mathbf{H}$ of the 3-JADE Lagrangian gradient at
$\mathbf{u} = \mathbf{m} / \tau^{1/2}$ under the standardized Gaussian location mixture. -/
@[expose] noncomputable def jadeHessianLimit {p : ℕ} (α₁ α₂ : ℝ) (m : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  jadeHessianMatrix
    (thirdMomentSliceMatrix (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)))
    ((‖m‖ ^ 2) ^ (-(1 : ℝ) / 2) • m)

theorem jadeHessianLimit_def {p : ℕ} (α₁ α₂ : ℝ) (m : EuclideanSpace ℝ (Fin p)) :
    jadeHessianLimit α₁ α₂ m =
      jadeHessianMatrix
        (thirdMomentSliceMatrix
          (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)))
        ((‖m‖ ^ 2) ^ (-(1 : ℝ) / 2) • m) := rfl

/-- **Closed-form limiting Hessian of 3-JADE**:
$\mathbf{H} = -4 \beta^2 \gamma^2 \Delta^6 \tau^3
\left(\mathbf{I}_p + \frac{\mathbf{m}\mathbf{m}^\top}{\|\mathbf{m}\|^2}\right)$. -/
theorem jadeHessianLimit_eq {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (1 + β * τ) ^ (-(1 : ℝ) / 2)
    jadeHessianLimit α₁ α₂ m =
      (-4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3) •
        ((1 : Matrix (Fin p) (Fin p) ℝ) + (‖m‖ ^ 2)⁻¹ • Matrix.vecMulVec m.ofLp m.ofLp) := by
  intro β γ τ Δ
  have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hτ_ne : τ ≠ 0 := hτ.ne'
  let Tk : Fin p → Matrix (Fin p) (Fin p) ℝ :=
    thirdMomentSliceMatrix (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
  let u : EuclideanSpace ℝ (Fin p) := τ ^ (-(1 : ℝ) / 2) • m
  have hTk := thirdMomentSliceMatrix_whitened_eq hα₁ hα₂ hsum m
  have hTku := thirdMomentSliceMatrix_whitened_mulVec hα₁ hα₂ hsum hm
  have huTku := thirdMomentSliceMatrix_whitened_quad hα₁ hα₂ hsum hm
  dsimp only at hTk hTku huTku
  have hTk_symm (k : Fin p) : (Tk k)ᵀ = Tk k := isSymm_thirdMomentSliceMatrix _ k
  have hsum_m : ∑ k : Fin p, m k ^ 2 = τ := by
    dsimp only [τ]; rw [← dotProduct_ofLp_self_local, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ sq (m k)
  have hrpow_half : τ ^ ((1 : ℝ) / 2) * τ ^ ((1 : ℝ) / 2) = τ := by
    rw [← Real.rpow_add hτ]; norm_num
  have hrpow_neg_half : τ ^ ((1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hτ]; norm_num
  ext i j
  change ((4 : ℝ) • ∑ k : Fin p,
    ((2 : ℝ) • Matrix.vecMulVec ((Tk k).mulVec u.ofLp) ((Tk k)ᵀ.mulVec u.ofLp) +
      (u.ofLp ⬝ᵥ (Tk k).mulVec u.ofLp) • Tk k -
      (4 * (u.ofLp ⬝ᵥ (Tk k).mulVec u.ofLp)) • Matrix.vecMulVec ((Tk k).mulVec u.ofLp) u.ofLp -
      ((u.ofLp ⬝ᵥ (Tk k).mulVec u.ofLp) ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))) i j = _
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  have hterm (k : Fin p) :
      2 * Matrix.vecMulVec ((Tk k).mulVec u.ofLp) ((Tk k)ᵀ.mulVec u.ofLp) i j +
        (u.ofLp ⬝ᵥ (Tk k).mulVec u.ofLp) * Tk k i j -
        4 * (u.ofLp ⬝ᵥ (Tk k).mulVec u.ofLp) *
          Matrix.vecMulVec ((Tk k).mulVec u.ofLp) u.ofLp i j -
        (u.ofLp ⬝ᵥ (Tk k).mulVec u.ofLp) ^ 2 * (if i = j then (1 : ℝ) else 0) =
      (-(β ^ 2 * γ ^ 2 * Δ ^ 6 * τ * (m.ofLp i * m.ofLp j)) -
        β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 2 * (if i = j then (1 : ℝ) else 0)) * m k ^ 2 := by
    rw [hTk_symm k]; dsimp only [Tk, u]; rw [huTku k, hTku k, hTk k]
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, PiLp.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    calc 2 * ((β * γ * Δ ^ 3 * τ ^ ((1 : ℝ) / 2) * m k * m.ofLp i) *
            (β * γ * Δ ^ 3 * τ ^ ((1 : ℝ) / 2) * m k * m.ofLp j)) +
          (β * γ * Δ ^ 3 * τ * m k) * (β * γ * Δ ^ 3 * m k * (m.ofLp i * m.ofLp j)) -
          4 * (β * γ * Δ ^ 3 * τ * m k) *
            ((β * γ * Δ ^ 3 * τ ^ ((1 : ℝ) / 2) * m k * m.ofLp i) *
              (τ ^ (-(1 : ℝ) / 2) * m.ofLp j)) -
          (β * γ * Δ ^ 3 * τ * m k) ^ 2 * (if i = j then (1 : ℝ) else 0)
        = (2 * (τ ^ ((1 : ℝ) / 2) * τ ^ ((1 : ℝ) / 2)) + τ -
            4 * τ * (τ ^ ((1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 2))) *
            (β ^ 2 * γ ^ 2 * Δ ^ 6 * (m.ofLp i * m.ofLp j)) * m k ^ 2 -
            β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 2 * (if i = j then (1 : ℝ) else 0) * m k ^ 2 := by ring
      _ = _ := by rw [hrpow_half, hrpow_neg_half]; ring
  simp_rw [hterm, ← Finset.mul_sum, hsum_m]
  have hinv : τ * (‖m‖ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hτ_ne
  simp only [Matrix.vecMulVec_apply]
  have hmain :
      4 * ((-(β ^ 2 * γ ^ 2 * Δ ^ 6 * τ * (m.ofLp i * m.ofLp j)) -
          β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 2 * (if i = j then (1 : ℝ) else 0)) * τ) =
      -4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 *
        ((if i = j then (1 : ℝ) else 0) + (‖m‖ ^ 2)⁻¹ * (m.ofLp i * m.ofLp j)) := by
    have hpow : -4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 *
        ((if i = j then (1 : ℝ) else 0) + (‖m‖ ^ 2)⁻¹ * (m.ofLp i * m.ofLp j)) =
      -4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 * (if i = j then (1 : ℝ) else 0) -
        4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 2 * (τ * (‖m‖ ^ 2)⁻¹) * (m.ofLp i * m.ofLp j) := by ring
    rw [hpow, hinv]; ring
  rw [hmain]

/-- Leading eigenvector relation
$\mathbf{H} \mathbf{m} = -8 \beta^2 \gamma^2 \Delta^6 \tau^3 \mathbf{m}$
of the limiting 3-JADE Hessian. -/
theorem jadeHessianLimit_eigenval_self {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (1 + β * τ) ^ (-(1 : ℝ) / 2)
    jadeHessianLimit α₁ α₂ m *ᵥ m.ofLp = (-8 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3) • m.ofLp := by
  intro β γ τ Δ
  have hτ_ne : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  rw [jadeHessianLimit_eq hα₁ hα₂ hsum hm, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_ofLp_self_local, op_smul_eq_smul,
    smul_smul, inv_mul_cancel₀ hτ_ne, one_smul, ← two_smul ℝ m.ofLp, smul_smul]
  congr 1; ring

/-- Orthogonal eigenspace relation
$\mathbf{H} \mathbf{t} = -4 \beta^2 \gamma^2 \Delta^6 \tau^3 \mathbf{t}$
for $\mathbf{t} \perp \mathbf{m}$. -/
theorem jadeHessianLimit_eigenval_orth {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {m t : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) (hmt : ⟪m, t⟫ = 0) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (1 + β * τ) ^ (-(1 : ℝ) / 2)
    jadeHessianLimit α₁ α₂ m *ᵥ t.ofLp = (-4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3) • t.ofLp := by
  intro β γ τ Δ
  rw [jadeHessianLimit_eq hα₁ hα₂ hsum hm, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_ofLp_eq_inner_local, hmt,
    op_smul_eq_smul, zero_smul, smul_zero, add_zero]

/-- Invertibility (`IsUnit`) of the limiting 3-JADE Hessian $\mathbf{H}$. -/
theorem jadeHessianLimit_isUnit {p : ℕ} {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    IsUnit (jadeHessianLimit α₁ α₂ m) := by
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  rw [jadeHessianLimit_eq hα₁ hα₂.le hsum hm]
  have hβ : 0 < mixtureBeta α₁ α₂ := mixtureBeta_pos hα₂ hα
  have hγ : 0 < mixtureGamma α₁ α₂ := mixtureGamma_pos hα
  have hτ : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have h1βτ : 0 < 1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2 := by positivity
  have hΔ : 0 < (1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos h1βτ _
  set c : ℝ := -4 * mixtureBeta α₁ α₂ ^ 2 * mixtureGamma α₁ α₂ ^ 2 *
    ((1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 6 * (‖m‖ ^ 2) ^ 3
  have hc_ne : c ≠ 0 := by dsimp only [c]; positivity
  have hpd : ((1 : Matrix (Fin p) (Fin p) ℝ) +
      (‖m‖ ^ 2)⁻¹ • Matrix.vecMulVec m.ofLp m.ofLp).PosDef :=
    posDef_one_add_smul_vecMulVec m (inv_nonneg.mpr (sq_nonneg ‖m‖))
  have hdet : IsUnit ((1 : Matrix (Fin p) (Fin p) ℝ) +
      (‖m‖ ^ 2)⁻¹ • Matrix.vecMulVec m.ofLp m.ofLp).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  refine IsUnit.of_mul_eq_one (c⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) +
      (‖m‖ ^ 2)⁻¹ • Matrix.vecMulVec m.ofLp m.ofLp)⁻¹) ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul,
    Matrix.mul_nonsing_inv _ hdet]

/-- Right-inverse action
$\mathbf{H}^{-1} \mathbf{t} = (-4 \beta^2 \gamma^2 \Delta^6 \tau^3)^{-1} \mathbf{t}$
for $\mathbf{t} \perp \mathbf{m}$. -/
theorem jadeHessianLimit_inv_mulVec_orth {p : ℕ} {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {m t : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) (hmt : ⟪m, t⟫ = 0) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (1 + β * τ) ^ (-(1 : ℝ) / 2)
    (jadeHessianLimit α₁ α₂ m)⁻¹ *ᵥ t.ofLp = (-4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3)⁻¹ • t.ofLp := by
  intro β γ τ Δ
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  have hdet : IsUnit (jadeHessianLimit α₁ α₂ m).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (jadeHessianLimit_isUnit hα₂ hα hsum hm)
  have heig : jadeHessianLimit α₁ α₂ m *ᵥ t.ofLp = (-4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3) • t.ofLp :=
    jadeHessianLimit_eigenval_orth hα₁ hα₂.le hsum hm hmt
  have hc : -4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 ≠ 0 := by
    have hβ : 0 < β := mixtureBeta_pos hα₂ hα
    have hγ : 0 < γ := mixtureGamma_pos hα
    have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
    have hΔ : 0 < Δ := Real.rpow_pos_of_pos (by positivity) _
    positivity
  calc (jadeHessianLimit α₁ α₂ m)⁻¹ *ᵥ t.ofLp
      = (jadeHessianLimit α₁ α₂ m)⁻¹ *ᵥ
          ((-4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3)⁻¹ •
            (jadeHessianLimit α₁ α₂ m *ᵥ t.ofLp)) := by
        rw [heig, smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (-4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3)⁻¹ •
          (((jadeHessianLimit α₁ α₂ m)⁻¹ * jadeHessianLimit α₁ α₂ m) *ᵥ t.ofLp) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = (-4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3)⁻¹ • t.ofLp := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Left-inverse action
$\mathbf{t}^\top \mathbf{H}^{-1} = (-4 \beta^2 \gamma^2 \Delta^6 \tau^3)^{-1} \mathbf{t}^\top$
for $\mathbf{t} \perp \mathbf{m}$. -/
theorem jadeHessianLimit_vecMul_inv_orth {p : ℕ} {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {m t : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) (hmt : ⟪m, t⟫ = 0) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (1 + β * τ) ^ (-(1 : ℝ) / 2)
    t.ofLp ᵥ* (jadeHessianLimit α₁ α₂ m)⁻¹ = (-4 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3)⁻¹ • t.ofLp := by
  intro β γ τ Δ
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  have hsymm : (jadeHessianLimit α₁ α₂ m)ᵀ = jadeHessianLimit α₁ α₂ m := by
    rw [jadeHessianLimit_eq hα₁ hα₂.le hsum hm, transpose_smul, transpose_add, transpose_one,
      transpose_smul, transpose_vecMulVec]
  rw [← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, hsymm]
  exact jadeHessianLimit_inv_mulVec_orth hα₂ hα hsum hm hmt

end JadeHessian

end Papers.arxiv_2508_02412
