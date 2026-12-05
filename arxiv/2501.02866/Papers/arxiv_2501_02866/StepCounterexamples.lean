module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_02866.StepHelperPolicy
public import Papers.arxiv_2501_02866.StepAuxSdp

/-!
# Theorem 4 Counterexamples for Step-Cost Bilinear Program and Auxiliary Per-Step SDP

Explicit controllable, positive-definite counterexamples refuting unguarded tightness and
uniqueness claims in Section 5.D of Balci and Bakolas,
*Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory*
(`arXiv:2501.02866v1`) under standard Lean axioms:

1. **`theorem4_untight_stepBilinear_minimizer_singleIntegrator2D`**: On the controllable 2D single
   integrator (`N = 1`, `dt = 1`, `Q = 0`, `κ = 2`) steering `N(0, I_2)` to `N(0, 2 I_2)`, the
   convexified step-cost bilinear program `\eqref{eq:stepBilinear}` admits a global minimizer with
   `stepBilinearObj S = 0` and strictly positive Schur slack `stepSchurSlack ≠ 0`, so the naive
   deterministic gain `L = Y (Σ_0)⁻¹ = 0` fails covariance steering and terminal density steering,
   while the randomized helper policy `\eqref{eq:theorem-stepBilinear-helper-policy}`
   (`gmmNoisyPolicyKernel`) succeeds.
2. **`theorem4_singular_stepStateCov_singleIntegrator2D`**: On `singleIntegrator2D 2 1` steering
   `N(0, I_2)` to `N(0, I_2)`, an optimal feasible solution of `\eqref{eq:stepBilinear}` can have
   a vanishing intermediate state covariance `stepStateCov S 0 0 1 = 0` (so `(\Sigma_{i,j}^k)⁻¹`
   in `\eqref{eq:state-initial2}` is non-invertible) and a unique feasible point `(1, 0)` of
   `\eqref{eq:stepBilinear-correction}` violating tightness
   (`M_k ≠ Y_k (\Sigma_{i,j}^k)⁻¹ Y_kᵀ`).
3. **`theorem4_non_tight_auxSdp_minimizer_singularA`**: Even when `sys.IsControllable`, every
   `sys.B k` is invertible, and every `stepStateCov S 0 0 k` is strictly positive definite
   (`= I_2`), if `sys.A 0 = 0` is singular, then `\eqref{eq:stepBilinear-correction}` at `k = 0`
   admits multiple global minimizers `(1, 0)` and `(1, 1)` where `(1, 0)` fails tightness
   (`stepSchurSlack ≠ 0`) and plugging `K = Y (\Sigma_{0,0}^0)⁻¹ = 0` fails to steer
   `stepStateCov S 0 0 0` to `stepStateCov S 0 0 1`.

## Main declarations

- `Papers.arxiv_2501_02866.theorem4_untight_stepBilinear_minimizer_singleIntegrator2D`
- `Papers.arxiv_2501_02866.theorem4_singular_stepStateCov_singleIntegrator2D`
- `Papers.arxiv_2501_02866.theorem4_non_tight_auxSdp_minimizer_singularA`

## Source correspondence

- `\label{theorem:stepBilinear}`, `\eqref{eq:stepBilinear}`,
  `\eqref{eq:theorem-stepBilinear-helper-policy}`:
  `theorem4_untight_stepBilinear_minimizer_singleIntegrator2D`.
- `\label{theorem:stepBilinear}`, `\eqref{eq:state-initial0}`–`\eqref{eq:state-initial2}`,
  `\eqref{eq:stepBilinear-correction}`, `\cite[Theorem 3]{p:balci2022exact}`:
  `theorem4_singular_stepStateCov_singleIntegrator2D`,
  `theorem4_non_tight_auxSdp_minimizer_singularA`.

## Formalization notes

- **Statement discrepancies in Theorem 4 (`\label{theorem:stepBilinear}`, `arXiv:2501.02866v1`)**:
  (1) Global minimizers of `\eqref{eq:stepBilinear}` need not satisfy the rank-`n` / zero-slack
  condition `\boldsymbol{\mathcal{W}}_{i,j} = 0`, so the deterministic gain
  `Y_{i,j} (\Sigma_i^0)⁻¹` can fail while the randomized helper policy
  `\eqref{eq:theorem-stepBilinear-helper-policy}` remains valid
  (`theorem4_untight_stepBilinear_minimizer_singleIntegrator2D`).
  (2) Controllability of `(A_k, B_k)` alone does not guarantee invertibility of intermediate
  state covariances `\Sigma_{i,j}^k`, nor does it force tightness of
  `\eqref{eq:stepBilinear-correction}` (`theorem4_singular_stepStateCov_singleIntegrator2D`).
  (3) Even when `sys` is controllable, every `B_k` is invertible, and every `\Sigma_{i,j}^k` is
  strictly positive definite, singularity of `A_k` allows non-unique, non-tight global minimizers
  in `\eqref{eq:stepBilinear-correction}` (`theorem4_non_tight_auxSdp_minimizer_singularA`). The
  repaired deterministic auxiliary-SDP reconstruction requires invertible `A_k` and `B_k` together
  with positive-definite `\Sigma_{i,j}^k` (`exists_tight_isMinOn_stepAuxSdp_of_isUnit_det`).
-/

public section
noncomputable section

open Convexity MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2501_02866

section CounterexampleHelpers

private def mkSingleGmm {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) : GaussianMixture 1 n where
  weights :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ ⟨1, zero_le_one⟩
      nonneg := fun _ ↦ by simp
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_one]
        rfl }
  means := fun _ ↦ μ
  covs := fun _ ↦ C
  posSemidef := fun _ ↦ hC

private lemma mkSingleGmm_realWeights {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) (i : Fin 1) :
    (mkSingleGmm μ C hC).realWeights i = 1 := by
  rw [GaussianMixture.realWeights_apply]; rfl

private lemma mkSingleGmm_means {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) (i : Fin 1) :
    (mkSingleGmm μ C hC).means i = μ := rfl

private lemma mkSingleGmm_covs {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) (i : Fin 1) :
    (mkSingleGmm μ C hC).covs i = C := rfl

private lemma mkSingleGmm_isPosDef {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    (mkSingleGmm μ C hC.posSemidef).IsPosDef :=
  GaussianMixture.isPosDef_iff.mpr fun _ ↦ hC

private lemma mkSingleGmm_isPosWeights {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) :
    (mkSingleGmm μ C hC).IsPosWeights :=
  GaussianMixture.isPosWeights_iff.mpr fun i ↦ by rw [mkSingleGmm_realWeights]; exact zero_lt_one

private lemma mkSingleGmm_toMeasure {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) :
    (mkSingleGmm μ C hC).toMeasure = multivariateGaussian μ C := by
  rw [GaussianMixture.toMeasure_def]
  exact TauCeti.Probability.multivariateGaussianMixtureMeasure_const _ μ C

private lemma one_mem_transportPolytope_left {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈
      transportPolytope (mkSingleGmm μ C hC).realWeights (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  rw [mem_transportPolytope_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj; simp
  · have hi : i = 0 := Subsingleton.elim _ _; subst hi; simp
  · have hj : j = 0 := Subsingleton.elim _ _; subst hj; simp

private lemma one_mem_transportPolytope_right {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈
      transportPolytope (fun _ : Fin 1 ↦ (1 : ℝ)) (mkSingleGmm μ C hC).realWeights := by
  rw [mem_transportPolytope_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj; simp
  · have hi : i = 0 := Subsingleton.elim _ _; subst hi; simp
  · have hj : j = 0 := Subsingleton.elim _ _; subst hj; simp

private lemma projState_mul_apply {N n : ℕ} {α : Type*}
    (k : Fin (N + 1)) (M : Matrix (Fin (N + 1) × Fin n) α ℝ) (i : Fin n) (q : α) :
    (projState N n k * M) i q = M (k, i) q := by
  rw [Matrix.mul_apply]; simp [projState_apply]

private lemma projControl_mul_apply {N m : ℕ} {α : Type*}
    (k : Fin N) (M : Matrix (Fin N × Fin m) α ℝ) (j : Fin m) (q : α) :
    (projControl N m k * M) j q = M (k, j) q := by
  rw [Matrix.mul_apply]; simp [projControl_apply]

private lemma posSemidef_fromBlocks_self_neg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) : (Matrix.fromBlocks C (-C) (-C)ᵀ C).PosSemidef := by
  have hC_symm : C.IsSymm := isHermitian_iff_isSymm.mp hC.isHermitian
  have hC_unit : IsUnit C.det := (isUnit_iff_isUnit_det _).mp hC.isUnit
  rw [posSemidef_fromBlocks_iff_stepSchurSlack hC]
  refine ⟨hC_symm, ?_⟩
  simp only [stepSchurSlack_def, Matrix.transpose_neg, hC_symm.eq, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.mul_assoc, nonsing_inv_mul _ hC_unit, Matrix.mul_one, sub_self]
  exact Matrix.PosSemidef.zero

private lemma stepBilinear_isMinOn_of_obj_eq_zero {N n m r q t : ℕ}
    {sys : LinearDynamics N n m} {cost : QuadraticCost N n m} {κ : Fin N → ℝ}
    {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {S : StepBilinearVars N n m r q t} (hobj : stepBilinearObj S = 0) :
    IsMinOn stepBilinearObj {S' | IsStepBilinearFeasible sys cost κ g₀ gd S'} S :=
  fun _ hS' ↦ hobj.le.trans
    ((gmmWassersteinSq_nonneg (stepTerminalGmm hS') gd).trans
      (gmmWassersteinSq_le_stepBilinearObj hS'))

private lemma stepTerminalGmm_eq_mkSingleGmm {N n m : ℕ} {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : Fin N → ℝ} {g₀ : GaussianMixture 1 n}
    {μ : EuclideanSpace ℝ (Fin n)} {C : Matrix (Fin n) (Fin n) ℝ} {hC : C.PosSemidef}
    {S : StepBilinearVars N n m 1 1 1}
    (hS : IsStepBilinearFeasible sys cost κ g₀ (mkSingleGmm μ C hC) S)
    (hp : S.pN = fun _ ↦ 1) (hμ : S.b1.muN = fun _ ↦ μ)
    (hSig : S.b1.SigmaN = fun _ ↦ C) :
    stepTerminalGmm hS = mkSingleGmm μ C hC := by
  refine GaussianMixture.ext ?_ (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
  · have hw : (stepTerminalGmm hS).weights.weights = (mkSingleGmm μ C hC).weights.weights :=
      Finsupp.ext fun i ↦ NNReal.coe_injective <| by
        rw [← GaussianMixture.realWeights_apply, ← GaussianMixture.realWeights_apply,
          stepTerminalGmm_realWeights hS, hp, mkSingleGmm_realWeights]
    generalize (stepTerminalGmm hS).weights = w1 at hw ⊢
    generalize (mkSingleGmm μ C hC).weights = w2 at hw ⊢
    cases w1; cases w2; simp only at hw; subst hw; rfl
  · simp [stepTerminalGmm_means, hμ, mkSingleGmm_means]
  · simp [stepTerminalGmm_covs, hSig, mkSingleGmm_covs]

private lemma eq_zero_of_posSemidef_fromBlocks_zero_right {ι κ : Type*} [Finite ι] [Finite κ]
    {M : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (h : (Matrix.fromBlocks M Y Yᵀ (0 : Matrix κ κ ℝ)).PosSemidef) : Y = 0 := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; classical
  ext i j
  by_contra hne
  change Y i j ≠ 0 at hne
  let t : ℝ := -(M i i + 1) / (2 * Y i j)
  let v : ι ⊕ κ → ℝ := Sum.elim (Pi.single i 1) (t • Pi.single j 1)
  have hv := h.dotProduct_mulVec_nonneg v
  rw [star_trivial] at hv
  have hval : v ⬝ᵥ (Matrix.fromBlocks M Y Yᵀ (0 : Matrix κ κ ℝ) *ᵥ v) =
      M i i + 2 * t * Y i j := by
    simp only [v, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.zero_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', add_zero]
    ring
  have h2 : 2 * t * Y i j = -(M i i + 1) := by
    dsimp only [t]; field_simp [hne]
  linarith

end CounterexampleHelpers

/-! ### 1. Untight Global Minimizer of the Step-Cost Bilinear Program -/

section Counterexample1

private def ce1Sys : LinearDynamics 1 2 2 := singleIntegrator2D 1 1
private def ce1Cost : QuadraticCost 1 2 2 := singleIntegrator2DCost 1 0 le_rfl
private def ce1Kappa : Fin 1 → ℝ := fun _ ↦ 2
private def ce1G0 : GaussianMixture 1 2 := mkSingleGmm 0 1 Matrix.PosDef.one.posSemidef
private def ce1Gd : GaussianMixture 1 2 :=
  mkSingleGmm 0 ((2 : ℝ) • 1) (Matrix.PosDef.one.smul (by norm_num)).posSemidef

private def ce1Vars : StepBilinearVars 1 2 2 1 1 1 where
  b1 :=
    { T := 0
      muN := 0
      SigmaN := fun _ ↦ (2 : ℝ) • 1
      Ybures := fun _ _ ↦ -((2 : ℝ) • 1)
      uBar := 0
      Mctrl := fun _ _ ↦ 1
      Yctrl := 0
      SigmaTraj := fun _ _ ↦
        gammaMat ce1Sys * (gammaMat ce1Sys)ᵀ + huMat ce1Sys * (huMat ce1Sys)ᵀ }
  lamTilde := 1
  beta := 1
  pN := fun _ ↦ 1

private lemma ce1_bnMat_mul_transpose :
    bnMat ce1Sys * (bnMat ce1Sys)ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [bnMat_mul_transpose, ce1Sys, controllabilityGramian_singleIntegrator2D]
  norm_num

private lemma ce1_projControl_mul_transpose :
    projControl 1 2 0 * (projControl 1 2 0)ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [projControl_apply, Matrix.transpose_apply, Fin.sum_univ_one, Fin.sum_univ_two,
    Prod.mk.injEq, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma ce1_feasible :
    IsStepBilinearFeasible ce1Sys ce1Cost ce1Kappa ce1G0 ce1Gd ce1Vars := by
  have h2_posDef : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  rw [isStepBilinearFeasible_iff]
  refine ⟨one_mem_transportPolytope_left _ _ _, one_mem_transportPolytope_right _ _ _,
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
    fun k ↦ ?_⟩
  · simp [ce1Vars, ce1G0, mkSingleGmm_means]
  · simp [ce1Vars, ce1Gd, mkSingleGmm_means, mkSingleGmm_covs]
  · simpa [ce1Vars, ce1Gd, mkSingleGmm_covs] using posSemidef_fromBlocks_self_neg h2_posDef
  · simp only [ce1Vars, ce1G0, mkSingleGmm_covs, Pi.zero_apply, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero]
    rw [show stateTransition ce1Sys 1 0 = 1 from stateTransition_singleIntegrator2D 1 1 1 0,
      Matrix.transpose_one, Matrix.mul_one, ce1_bnMat_mul_transpose]
    ext a b; simp [two_mul]
  · simp [ce1Vars, ce1G0, mkSingleGmm_covs]
  · simpa [ce1Vars, ce1G0, mkSingleGmm_covs] using
      posSemidef_fromBlocks_diag Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef
  · have hk0 : k = 0 := Subsingleton.elim _ _; subst hk0
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [ce1Vars, Matrix.one_apply_eq, one_mul, stepConvexStageCost_def, ce1Kappa, ce1Cost,
      singleIntegrator2DCost_def, ce1G0, mkSingleGmm_means, Pi.zero_apply, map_zero, add_zero,
      sub_self, weightedNormSq_zero_right, zero_add, zero_smul, smul_zero, Matrix.zero_mul,
      Matrix.trace_zero]
    rw [Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
      ce1_projControl_mul_transpose, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
    norm_num

/-- Genuine-carrier counterexample showing that a global minimizer of the step-cost bilinear
program on the controllable 2D single integrator can have strictly positive Schur slack, so naive
deterministic extraction fails covariance steering and terminal law matching while the randomized
Gaussian-branch helper policy remains feasible and attains zero GMM-Wasserstein error. -/
theorem theorem4_untight_stepBilinear_minimizer_singleIntegrator2D :
    ∃ (sys : LinearDynamics 1 2 2) (cost : QuadraticCost 1 2 2) (κ : Fin 1 → ℝ)
      (g₀ gd : GaussianMixture 1 2) (S : StepBilinearVars 1 2 2 1 1 1)
      (hS : IsStepBilinearFeasible sys cost κ g₀ gd S),
      sys = singleIntegrator2D 1 1 ∧ sys.IsControllable ∧ (∀ k, 0 < κ k) ∧
      g₀.IsPosDef ∧ g₀.IsPosWeights ∧ gd.IsPosDef ∧
      IsMinOn stepBilinearObj {S' | IsStepBilinearFeasible sys cost κ g₀ gd S'} S ∧
      stepBilinearObj S = 0 ∧
      stepSchurSlack (g₀.covs 0) (S.b1.Mctrl 0 0) (S.b1.Yctrl 0 0) ≠ 0 ∧
      let lam := extractModeTransition g₀ S.lamTilde
      let L := fun i j ↦ S.b1.Yctrl i j * (g₀.covs i)⁻¹
      let W := fun i j ↦ stepSchurSlack (g₀.covs i) (S.b1.Mctrl i j) (S.b1.Yctrl i j)
      L 0 0 ∉ covSteeringFeasible sys (g₀.covs 0) (gd.covs 0) ∧
      terminalStateLaw sys g₀.toMeasure (gmmPolicyKernel g₀ lam S.b1.uBar L) ≠ gd.toMeasure ∧
      IsStepCostGmmPolicyFeasible sys cost κ g₀ (stepTerminalGmm hS)
        (gmmNoisyPolicyKernel g₀ lam S.b1.uBar L W) ∧
      stepTerminalGmm hS = gd := by
  have hobj : stepBilinearObj ce1Vars = 0 := by simp [stepBilinearObj_def, ce1Vars]
  have hmin : IsMinOn stepBilinearObj
      {S' | IsStepBilinearFeasible ce1Sys ce1Cost ce1Kappa ce1G0 ce1Gd S'} ce1Vars :=
    stepBilinear_isMinOn_of_obj_eq_zero hobj
  have hslack : stepSchurSlack (ce1G0.covs 0) (ce1Vars.b1.Mctrl 0 0) (ce1Vars.b1.Yctrl 0 0) ≠ 0 :=
    by
      intro h0
      have h1 := congrArg (fun M ↦ M (0, 0) (0, 0)) h0
      simp [ce1Vars, ce1G0, mkSingleGmm_covs] at h1
  have hctrl : ce1Sys.IsControllable := isControllable_singleIntegrator2D (by decide) one_ne_zero
  have hg₀ : ce1G0.IsPosDef := mkSingleGmm_isPosDef 0 Matrix.PosDef.one
  have hgd : ce1Gd.IsPosDef := mkSingleGmm_isPosDef 0 (Matrix.PosDef.one.smul (by norm_num))
  have hκ : ∀ k, 0 < ce1Kappa k := fun _ ↦ by simp [ce1Kappa]
  have hterm_eq : stepTerminalGmm ce1_feasible = ce1Gd :=
    stepTerminalGmm_eq_mkSingleGmm ce1_feasible rfl rfl rfl
  have hnot_cov : (ce1Vars.b1.Yctrl 0 0 * (ce1G0.covs 0)⁻¹) ∉
      covSteeringFeasible ce1Sys (ce1G0.covs 0) (ce1Gd.covs 0) := by
    intro hmem
    rw [mem_covSteeringFeasible_iff] at hmem
    have h00 := congrArg (fun M ↦ M 0 0) hmem
    simp [ce1Vars, ce1G0, ce1Gd, ce1Sys, mkSingleGmm_covs] at h00
  have hnot_law : terminalStateLaw ce1Sys ce1G0.toMeasure
      (gmmPolicyKernel ce1G0 (extractModeTransition ce1G0 ce1Vars.lamTilde) ce1Vars.b1.uBar
        (fun i j ↦ ce1Vars.b1.Yctrl i j * (ce1G0.covs i)⁻¹)) ≠ ce1Gd.toMeasure := by
    have hlamT : ce1Vars.lamTilde ∈ transportPolytope ce1G0.realWeights ce1Vars.pN :=
      (isStepBilinearFeasible_iff.mp ce1_feasible).1
    obtain ⟨hlam, hlam_mul⟩ := isRowStochastic_extractModeTransition hlamT
    have hlaw_g0 : terminalStateLaw ce1Sys ce1G0.toMeasure
        (gmmPolicyKernel ce1G0 (extractModeTransition ce1G0 ce1Vars.lamTilde) ce1Vars.b1.uBar
          (fun i j ↦ ce1Vars.b1.Yctrl i j * (ce1G0.covs i)⁻¹)) = ce1G0.toMeasure := by
      refine terminalStateLaw_gmmPolicyKernel ce1Sys hg₀ hlam ce1Vars.b1.uBar _
        (fun j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
      · simp_rw [hlam_mul]
        simpa [ce1Vars] using ((mem_transportPolytope_iff.mp hlamT).2.2 j).symm
      · simp [ce1Vars, ce1G0, mkSingleGmm_means]
      · simp [ce1Vars, ce1G0, ce1Sys, mkSingleGmm_covs, gmmClosedLoopMat_def]
    intro heq
    rw [hlaw_g0, ce1G0, ce1Gd, mkSingleGmm_toMeasure, mkSingleGmm_toMeasure] at heq
    have hcov := congrArg TauCeti.covMatrix heq
    rw [TauCeti.Probability.covMatrix_multivariateGaussian _ Matrix.PosDef.one.posSemidef,
      TauCeti.Probability.covMatrix_multivariateGaussian _
        (Matrix.PosDef.one.smul (by norm_num)).posSemidef] at hcov
    have h00 := congrArg (fun M ↦ M 0 0) hcov
    simp at h00
  refine ⟨ce1Sys, ce1Cost, ce1Kappa, ce1G0, ce1Gd, ce1Vars, ce1_feasible, rfl, hctrl, hκ, hg₀,
    mkSingleGmm_isPosWeights _ _ _, hgd, hmin, hobj, hslack, hnot_cov, hnot_law,
    (isStepCostGmmPolicyFeasible_gmmNoisyPolicyKernel hκ hg₀ ce1_feasible).1, hterm_eq⟩

end Counterexample1

/-! ### 2. Vanishing Intermediate State Covariance on the 2D Single Integrator -/

section Counterexample2

private def ce2Sys : LinearDynamics 2 2 2 := singleIntegrator2D 2 1
private def ce2Cost : QuadraticCost 2 2 2 := singleIntegrator2DCost 2 0 le_rfl
private def ce2Kappa : Fin 2 → ℝ := fun _ ↦ 2
private def ce2G0 : GaussianMixture 1 2 := mkSingleGmm 0 1 Matrix.PosDef.one.posSemidef
private def ce2Gd : GaussianMixture 1 2 := mkSingleGmm 0 1 Matrix.PosDef.one.posSemidef

private def ce2L : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p j ↦
    if p.1.val = 0 then (if p.2 = j then -1 else 0) else (if p.2 = j then 1 else 0)

private def ce2Vars : StepBilinearVars 2 2 2 1 1 1 where
  b1 :=
    { T := 0
      muN := 0
      SigmaN := fun _ ↦ 1
      Ybures := fun _ _ ↦ -1
      uBar := 0
      Mctrl := fun _ _ ↦ ce2L * ce2Lᵀ
      Yctrl := fun _ _ ↦ ce2L
      SigmaTraj := fun _ _ ↦
        (gammaMat ce2Sys + huMat ce2Sys * ce2L) * (gammaMat ce2Sys + huMat ce2Sys * ce2L)ᵀ }
  lamTilde := 1
  beta := 1
  pN := fun _ ↦ 1

private lemma ce2_bnMat_mul_L : bnMat ce2Sys * ce2L = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [bnMat_apply, ce2Sys, stateTransition_singleIntegrator2D, singleIntegrator2D_B,
    Matrix.one_mul, one_smul, ce2L, Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_one,
    Fin.sum_univ_two, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma ce2_projControl_mul_L (k : Fin 2) :
    projControl 2 2 k * ce2L = if k.val = 0 then (-1 : Matrix (Fin 2) (Fin 2) ℝ) else 1 := by
  ext i j
  rw [projControl_mul_apply]
  simp only [ce2L, Matrix.of_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp

private lemma ce2_projState_one_mul_G :
    projState 2 2 1 * (gammaMat ce2Sys + huMat ce2Sys * ce2L) = 0 := by
  have hHu : projState 2 2 1 * huMat ce2Sys = projControl 2 2 0 := by
    ext i ⟨k', b⟩
    rw [projState_mul_apply, huMat_apply, projControl_apply]
    fin_cases k'
    · simp [ce2Sys, stateTransition_self, Matrix.one_apply, eq_comm]
    · simp
  rw [Matrix.mul_add, projState_mul_gammaMat, Fin.val_one, ce2Sys,
    stateTransition_singleIntegrator2D, ← Matrix.mul_assoc]
  change (1 : Matrix (Fin 2) (Fin 2) ℝ) + (projState 2 2 1 * huMat ce2Sys) * ce2L = 0
  rw [hHu, ce2_projControl_mul_L 0]
  simp

private lemma ce2_feasible :
    IsStepBilinearFeasible ce2Sys ce2Cost ce2Kappa ce2G0 ce2Gd ce2Vars := by
  rw [isStepBilinearFeasible_iff]
  refine ⟨one_mem_transportPolytope_left _ _ _, one_mem_transportPolytope_right _ _ _,
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
    fun k ↦ ?_⟩
  · simp [ce2Vars, ce2G0, mkSingleGmm_means]
  · simp [ce2Vars, ce2Gd, mkSingleGmm_means, mkSingleGmm_covs]
  · simpa [ce2Vars, ce2Gd, mkSingleGmm_covs] using
      posSemidef_fromBlocks_self_neg Matrix.PosDef.one
  · have hexp : stateTransition ce2Sys 2 0 * 1 * (stateTransition ce2Sys 2 0)ᵀ +
        stateTransition ce2Sys 2 0 * ce2Lᵀ * (bnMat ce2Sys)ᵀ +
        bnMat ce2Sys * ce2L * (stateTransition ce2Sys 2 0)ᵀ +
        bnMat ce2Sys * (ce2L * ce2Lᵀ) * (bnMat ce2Sys)ᵀ =
        (stateTransition ce2Sys 2 0 + bnMat ce2Sys * ce2L) *
          (stateTransition ce2Sys 2 0 + bnMat ce2Sys * ce2L)ᵀ := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc, Matrix.mul_one]
      abel
    simp only [ce2Vars, ce2G0, mkSingleGmm_covs]
    rw [hexp, ce2_bnMat_mul_L, add_zero, ce2Sys, stateTransition_singleIntegrator2D,
      Matrix.transpose_one, Matrix.mul_one]
  · simp only [ce2Vars, ce2G0, mkSingleGmm_covs]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, Matrix.mul_one]
    abel
  · simp only [ce2Vars, ce2G0, mkSingleGmm_covs]
    rw [posSemidef_fromBlocks_iff_stepSchurSlack Matrix.PosDef.one]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    · rw [stepSchurSlack_def, inv_one, Matrix.mul_one, sub_self]
      exact Matrix.PosSemidef.zero
  · have hP (k' : Fin 2) : projControl 2 2 k' * (ce2L * ce2Lᵀ) * (projControl 2 2 k')ᵀ = 1 := by
      calc projControl 2 2 k' * (ce2L * ce2Lᵀ) * (projControl 2 2 k')ᵀ
          = (projControl 2 2 k' * ce2L) * (projControl 2 2 k' * ce2L)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by
              rw [ce2_projControl_mul_L k']
              fin_cases k' <;> simp
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [ce2Vars, Matrix.one_apply_eq, one_mul, stepConvexStageCost_def, ce2Kappa, ce2Cost,
      singleIntegrator2DCost_def, ce2G0, mkSingleGmm_means, Pi.zero_apply, map_zero, add_zero,
      sub_self, weightedNormSq_zero_right, zero_add, zero_smul, smul_zero, Matrix.zero_mul,
      Matrix.trace_zero]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, hP k,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num

/-- Genuine-carrier counterexample on the controllable 2D single integrator (`N = 2`) where a
global minimizer of the step-cost bilinear program produces a vanishing intermediate covariance
`stepStateCov S 0 0 1 = 0`, and every feasible point of the auxiliary SDP at `k = 1` equals
`(1, 0)` while failing tightness `M_k = Y_k (Σ_{0,0}^1)⁻¹ Y_kᵀ`. -/
theorem theorem4_singular_stepStateCov_singleIntegrator2D :
    ∃ (sys : LinearDynamics 2 2 2) (cost : QuadraticCost 2 2 2) (κ : Fin 2 → ℝ)
      (g₀ gd : GaussianMixture 1 2) (S : StepBilinearVars 2 2 2 1 1 1)
      (hS : IsStepBilinearFeasible sys cost κ g₀ gd S),
      sys = singleIntegrator2D 2 1 ∧ sys.IsControllable ∧ (∀ k, 0 < κ k) ∧
      g₀.IsPosDef ∧ g₀.IsPosWeights ∧ gd.IsPosDef ∧
      IsMinOn stepBilinearObj {S' | IsStepBilinearFeasible sys cost κ g₀ gd S'} S ∧
      stepBilinearObj S = 0 ∧ stepTerminalGmm hS = gd ∧
      stepStateCov S 0 0 1 = 0 ∧ ¬ (stepStateCov S 0 0 1).PosDef ∧
      (1, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
        stepAuxSdpFeasible sys 1 (stepStateCov S 0 0 1) (stepStateCov S 0 0 2) ∧
      ∀ p ∈ stepAuxSdpFeasible sys 1 (stepStateCov S 0 0 1) (stepStateCov S 0 0 2),
        p = (1, 0) ∧ p.1 ≠ p.2 * (stepStateCov S 0 0 1)⁻¹ * p.2ᵀ := by
  have hobj : stepBilinearObj ce2Vars = 0 := by simp [stepBilinearObj_def, ce2Vars]
  have hmin : IsMinOn stepBilinearObj
      {S' | IsStepBilinearFeasible ce2Sys ce2Cost ce2Kappa ce2G0 ce2Gd S'} ce2Vars :=
    stepBilinear_isMinOn_of_obj_eq_zero hobj
  have hctrl : ce2Sys.IsControllable := isControllable_singleIntegrator2D (by decide) one_ne_zero
  have hg₀ : ce2G0.IsPosDef := mkSingleGmm_isPosDef 0 Matrix.PosDef.one
  have hgd : ce2Gd.IsPosDef := mkSingleGmm_isPosDef 0 Matrix.PosDef.one
  have hκ : ∀ k, 0 < ce2Kappa k := fun _ ↦ by simp [ce2Kappa]
  have hterm_eq : stepTerminalGmm ce2_feasible = ce2Gd :=
    stepTerminalGmm_eq_mkSingleGmm ce2_feasible rfl rfl rfl
  have hcov1 : stepStateCov ce2Vars 0 0 1 = 0 := by
    rw [stepStateCov_def]
    calc projState 2 2 1 * ce2Vars.b1.SigmaTraj 0 0 * (projState 2 2 1)ᵀ
        = (projState 2 2 1 * (gammaMat ce2Sys + huMat ce2Sys * ce2L)) *
            (projState 2 2 1 * (gammaMat ce2Sys + huMat ce2Sys * ce2L))ᵀ := by
            simp only [ce2Vars, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [ce2_projState_one_mul_G, Matrix.zero_mul]
  have hcov1_not_pd : ¬ (stepStateCov ce2Vars 0 0 1).PosDef := by
    rw [hcov1]
    intro h
    have hdet := h.det_pos
    simp at hdet
  have hcov2 : stepStateCov ce2Vars 0 0 2 = 1 := by
    simpa [ce2Vars] using stepStateCov_last ce2_feasible 0 0
  have h10_mem : (1, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      stepAuxSdpFeasible ce2Sys 1 (stepStateCov ce2Vars 0 0 1) (stepStateCov ce2Vars 0 0 2) := by
    rw [hcov1, hcov2, mem_stepAuxSdpFeasible_iff]
    refine ⟨by simp [ce2Sys],
      posSemidef_fromBlocks_diag Matrix.PosDef.one.posSemidef Matrix.PosSemidef.zero⟩
  have hall : ∀ p ∈ stepAuxSdpFeasible ce2Sys 1 (stepStateCov ce2Vars 0 0 1)
      (stepStateCov ce2Vars 0 0 2), p = (1, 0) ∧ p.1 ≠ p.2 * (stepStateCov ce2Vars 0 0 1)⁻¹ *
      p.2ᵀ := by
    rintro ⟨MBar, YBar⟩ hp
    rw [hcov1, hcov2, mem_stepAuxSdpFeasible_iff] at hp
    have hY0 : YBar = 0 := eq_zero_of_posSemidef_fromBlocks_zero_right hp.2
    have hM1 : MBar = 1 := by
      have h1 := hp.1
      rw [hY0] at h1
      simpa [ce2Sys] using h1.symm
    refine ⟨Prod.ext hM1 hY0, ?_⟩
    rw [hM1, hY0, hcov1, Matrix.zero_mul, Matrix.zero_mul]
    exact one_ne_zero
  refine ⟨ce2Sys, ce2Cost, ce2Kappa, ce2G0, ce2Gd, ce2Vars, ce2_feasible, rfl, hctrl, hκ, hg₀,
    mkSingleGmm_isPosWeights _ _ _, hgd, hmin, hobj, hterm_eq, hcov1, hcov1_not_pd, h10_mem, hall⟩

end Counterexample2

/-! ### 3. Non-Unique and Non-Tight Auxiliary SDP Minimizers when `A₀` Is Singular -/

section Counterexample3

private def ce3Sys : LinearDynamics 2 2 2 where
  A := fun k ↦ if k.val = 0 then 0 else 1
  B := fun _ ↦ 1

private def ce3Cost : QuadraticCost 2 2 2 := singleIntegrator2DCost 2 0 le_rfl
private def ce3Kappa : Fin 2 → ℝ := fun _ ↦ 2
private def ce3G0 : GaussianMixture 1 2 := mkSingleGmm 0 1 Matrix.PosDef.one.posSemidef
private def ce3Gd : GaussianMixture 1 2 := mkSingleGmm 0 1 Matrix.PosDef.one.posSemidef

private def ce3M0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 0 ∧ p.2 = q.2 then 1 else 0

private def ce3Vars : StepBilinearVars 2 2 2 1 1 1 where
  b1 :=
    { T := 0
      muN := 0
      SigmaN := fun _ ↦ 1
      Ybures := fun _ _ ↦ -1
      uBar := 0
      Mctrl := fun _ _ ↦ ce3M0
      Yctrl := 0
      SigmaTraj := fun _ _ ↦
        gammaMat ce3Sys * (gammaMat ce3Sys)ᵀ + huMat ce3Sys * ce3M0 * (huMat ce3Sys)ᵀ }
  lamTilde := 1
  beta := 1
  pN := fun _ ↦ 1

private lemma ce3_stateTransition_2_1 : stateTransition ce3Sys 2 1 = 1 := by
  rw [stateTransition_succ_of_le ce3Sys (le_refl 1) (by decide), stateTransition_self,
    Matrix.mul_one]
  simp [ce3Sys]

private lemma ce3_stateTransition_1_0 : stateTransition ce3Sys 1 0 = 0 := by
  rw [stateTransition_succ_of_le ce3Sys (Nat.zero_le 0) (by decide), stateTransition_self,
    Matrix.mul_one]
  simp [ce3Sys]

private lemma ce3_stateTransition_2_0 : stateTransition ce3Sys 2 0 = 0 := by
  rw [stateTransition_succ_of_le ce3Sys (Nat.zero_le 1) (by decide), ce3_stateTransition_1_0,
    Matrix.mul_zero]

private lemma ce3_gram : controllabilityGramian ce3Sys = (2 : ℝ) • 1 := by
  rw [controllabilityGramian_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_add, Fin.val_one, ce3_stateTransition_2_1, stateTransition_self,
    Matrix.one_mul]
  simp only [ce3Sys, Matrix.transpose_one, Matrix.mul_one]
  ext i j; simp [two_mul]

private lemma ce3M0_eq_diagonal :
    ce3M0 = Matrix.diagonal fun p : Fin 2 × Fin 2 ↦ if p.1 = 0 then (1 : ℝ) else 0 := by
  ext p q
  simp only [ce3M0, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hnot : ¬ (p.1 = 0 ∧ q.1 = 0 ∧ p.2 = q.2) := fun ⟨h1, h2, h3⟩ ↦
      hpq (Prod.ext (h1.trans h2.symm) h3)
    simp [hpq, hnot]

private lemma ce3M0_posSemidef : ce3M0.PosSemidef := by
  rw [ce3M0_eq_diagonal]
  refine Matrix.PosSemidef.diagonal fun p ↦ ?_
  split_ifs <;> norm_num

private lemma ce3_projControl_mul_M0_mul_transpose (k : Fin 2) :
    projControl 2 2 k * ce3M0 * (projControl 2 2 k)ᵀ = if k = 0 then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [projControl_mul_apply, Fin.sum_univ_two]
  simp only [ce3M0, Matrix.of_apply, Matrix.transpose_apply, projControl_apply, Prod.mk.injEq]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp

private lemma ce3_bnMat_mul_M0_mul_transpose : bnMat ce3Sys * ce3M0 * (bnMat ce3Sys)ᵀ = 1 := by
  ext i j
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [bnMat_apply, Fin.val_zero, zero_add, Fin.val_one, ce3_stateTransition_2_1,
    stateTransition_self, Matrix.one_mul, ce3M0, Matrix.of_apply, Matrix.transpose_apply]
  simp only [ce3Sys, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma ce3_feasible :
    IsStepBilinearFeasible ce3Sys ce3Cost ce3Kappa ce3G0 ce3Gd ce3Vars := by
  rw [isStepBilinearFeasible_iff]
  refine ⟨one_mem_transportPolytope_left _ _ _, one_mem_transportPolytope_right _ _ _,
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
    fun k ↦ ?_⟩
  · simp [ce3Vars, ce3G0, mkSingleGmm_means]
  · simp [ce3Vars, ce3Gd, mkSingleGmm_means, mkSingleGmm_covs]
  · simpa [ce3Vars, ce3Gd, mkSingleGmm_covs] using
      posSemidef_fromBlocks_self_neg Matrix.PosDef.one
  · simp only [ce3Vars, ce3G0, mkSingleGmm_covs, ce3_stateTransition_2_0, Matrix.zero_mul,
      Matrix.transpose_zero, Matrix.mul_zero, Pi.zero_apply, zero_add]
    exact ce3_bnMat_mul_M0_mul_transpose.symm
  · simp [ce3Vars, ce3G0, mkSingleGmm_covs]
  · simpa [ce3Vars, ce3G0, mkSingleGmm_covs] using
      posSemidef_fromBlocks_diag ce3M0_posSemidef Matrix.PosDef.one.posSemidef
  · rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [ce3Vars, Matrix.one_apply_eq, one_mul, stepConvexStageCost_def, ce3Kappa, ce3Cost,
      singleIntegrator2DCost_def, ce3G0, mkSingleGmm_means, Pi.zero_apply, map_zero, add_zero,
      sub_self, weightedNormSq_zero_right, zero_add, zero_smul, smul_zero, Matrix.zero_mul,
      Matrix.trace_zero]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
      ce3_projControl_mul_M0_mul_transpose k]
    fin_cases k <;> norm_num [Matrix.trace_smul, Matrix.trace_one]

private lemma ce3_stepStateCov_one : stepStateCov ce3Vars 0 0 1 = 1 := by
  have hG1 : projState 2 2 1 * gammaMat ce3Sys = 0 := by
    rw [projState_mul_gammaMat, Fin.val_one, ce3_stateTransition_1_0]
  have hHu : projState 2 2 1 * huMat ce3Sys = projControl 2 2 0 := by
    ext i ⟨k', b⟩
    rw [projState_mul_apply, huMat_apply, projControl_apply]
    fin_cases k'
    · simp [stateTransition_self, ce3Sys, Matrix.one_apply, eq_comm]
    · simp
  have hH1 : projState 2 2 1 * huMat ce3Sys * ce3M0 * (projState 2 2 1 * huMat ce3Sys)ᵀ = 1 := by
    rw [hHu, ce3_projControl_mul_M0_mul_transpose 0]
    simp
  rw [stepStateCov_def]
  calc projState 2 2 1 * ce3Vars.b1.SigmaTraj 0 0 * (projState 2 2 1)ᵀ
      = (projState 2 2 1 * gammaMat ce3Sys) * (projState 2 2 1 * gammaMat ce3Sys)ᵀ +
          projState 2 2 1 * huMat ce3Sys * ce3M0 * (projState 2 2 1 * huMat ce3Sys)ᵀ := by
          simp only [ce3Vars, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
    _ = 1 := by rw [hG1, Matrix.zero_mul, zero_add, hH1]

/-- Genuine-carrier counterexample showing that even when `sys.IsControllable`, every `sys.B k` is
invertible, and every intermediate covariance `stepStateCov S 0 0 k` is strictly positive
definite, singularity of `sys.A 0` permits non-unique and non-tight global minimizers of the
auxiliary per-step SDP whose extracted gain fails to propagate `stepStateCov S 0 0 0` to
`stepStateCov S 0 0 1`. -/
theorem theorem4_non_tight_auxSdp_minimizer_singularA :
    ∃ (sys : LinearDynamics 2 2 2) (cost : QuadraticCost 2 2 2) (κ : Fin 2 → ℝ)
      (g₀ gd : GaussianMixture 1 2) (S : StepBilinearVars 2 2 2 1 1 1)
      (hS : IsStepBilinearFeasible sys cost κ g₀ gd S),
      sys.IsControllable ∧ (∀ k, IsUnit (sys.B k).det) ∧ ¬ IsUnit (sys.A 0).det ∧
      (∀ k, 0 < κ k) ∧ g₀.IsPosDef ∧ g₀.IsPosWeights ∧ gd.IsPosDef ∧
      IsMinOn stepBilinearObj {S' | IsStepBilinearFeasible sys cost κ g₀ gd S'} S ∧
      stepBilinearObj S = 0 ∧ stepTerminalGmm hS = gd ∧
      (∀ k : Fin 3, stepStateCov S 0 0 k = 1 ∧ (stepStateCov S 0 0 k).PosDef) ∧
      (1, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
        stepAuxSdpFeasible sys 0 (stepStateCov S 0 0 0) (stepStateCov S 0 0 1) ∧
      (1, (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
        stepAuxSdpFeasible sys 0 (stepStateCov S 0 0 0) (stepStateCov S 0 0 1) ∧
      ((1, 0) : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ≠ (1, 1) ∧
      IsMinOn (fun q ↦ (cost.R 0 * q.1).trace)
        (stepAuxSdpFeasible sys 0 (stepStateCov S 0 0 0) (stepStateCov S 0 0 1)) (1, 0) ∧
      stepSchurSlack (stepStateCov S 0 0 0) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ≠ 0 ∧
      let K := (0 : Matrix (Fin 2) (Fin 2) ℝ) * (stepStateCov S 0 0 0)⁻¹
      (sys.A 0 + sys.B 0 * K) * stepStateCov S 0 0 0 * (sys.A 0 + sys.B 0 * K)ᵀ ≠
        stepStateCov S 0 0 1 := by
  have hobj : stepBilinearObj ce3Vars = 0 := by simp [stepBilinearObj_def, ce3Vars]
  have hmin : IsMinOn stepBilinearObj
      {S' | IsStepBilinearFeasible ce3Sys ce3Cost ce3Kappa ce3G0 ce3Gd S'} ce3Vars :=
    stepBilinear_isMinOn_of_obj_eq_zero hobj
  have hctrl : ce3Sys.IsControllable := by
    rw [isControllable_iff_posDef, ce3_gram]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hBunit : ∀ k, IsUnit (ce3Sys.B k).det := fun _ ↦ by simp [ce3Sys]
  have hA0not : ¬ IsUnit (ce3Sys.A 0).det := by simp [ce3Sys]
  have hg₀ : ce3G0.IsPosDef := mkSingleGmm_isPosDef 0 Matrix.PosDef.one
  have hgd : ce3Gd.IsPosDef := mkSingleGmm_isPosDef 0 Matrix.PosDef.one
  have hκ : ∀ k, 0 < ce3Kappa k := fun _ ↦ by simp [ce3Kappa]
  have hterm_eq : stepTerminalGmm ce3_feasible = ce3Gd :=
    stepTerminalGmm_eq_mkSingleGmm ce3_feasible rfl rfl rfl
  have hcov : ∀ k : Fin 3, stepStateCov ce3Vars 0 0 k = 1 ∧ (stepStateCov ce3Vars 0 0 k).PosDef :=
    fun k ↦ by
      have heq : stepStateCov ce3Vars 0 0 k = 1 := by
        fin_cases k
        · simpa [ce3G0, mkSingleGmm_covs] using stepStateCov_zero ce3_feasible 0 0
        · exact ce3_stepStateCov_one
        · simpa [ce3Vars] using stepStateCov_last ce3_feasible 0 0
      exact ⟨heq, heq ▸ Matrix.PosDef.one⟩
  have hcov0 : stepStateCov ce3Vars 0 0 0 = 1 := (hcov 0).1
  have hcov1 : stepStateCov ce3Vars 0 0 1 = 1 := (hcov 1).1
  have h10_mem : (1, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      stepAuxSdpFeasible ce3Sys 0 (stepStateCov ce3Vars 0 0 0) (stepStateCov ce3Vars 0 0 1) := by
    rw [hcov0, hcov1, mem_stepAuxSdpFeasible_iff]
    refine ⟨by simp [ce3Sys],
      posSemidef_fromBlocks_diag Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef⟩
  have h11_mem : (1, (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      stepAuxSdpFeasible ce3Sys 0 (stepStateCov ce3Vars 0 0 0) (stepStateCov ce3Vars 0 0 1) := by
    rw [hcov0, hcov1, mem_stepAuxSdpFeasible_iff]
    refine ⟨by simp [ce3Sys], ?_⟩
    rw [posSemidef_fromBlocks_iff_stepSchurSlack Matrix.PosDef.one]
    refine ⟨isSymm_one, ?_⟩
    simp only [stepSchurSlack_def, inv_one, Matrix.transpose_one, Matrix.mul_one, sub_self]
    exact Matrix.PosSemidef.zero
  have h10_min : IsMinOn (fun q ↦ (ce3Cost.R 0 * q.1).trace)
      (stepAuxSdpFeasible ce3Sys 0 (stepStateCov ce3Vars 0 0 0) (stepStateCov ce3Vars 0 0 1))
      (1, 0) := by
    rintro ⟨MBar, YBar⟩ hp
    rw [hcov0, hcov1, mem_stepAuxSdpFeasible_iff] at hp
    have hM1 : MBar = 1 := by simpa [ce3Sys] using hp.1.symm
    change (ce3Cost.R 0 * 1).trace ≤ (ce3Cost.R 0 * MBar).trace
    rw [hM1]
  have hslack :
      stepSchurSlack (stepStateCov ce3Vars 0 0 0) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ≠ 0 := by
    rw [hcov0, stepSchurSlack_zero_right]
    exact one_ne_zero
  have hfail : ((ce3Sys.A 0 + ce3Sys.B 0 *
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) * (stepStateCov ce3Vars 0 0 0)⁻¹)) *
      stepStateCov ce3Vars 0 0 0 *
      (ce3Sys.A 0 + ce3Sys.B 0 *
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) * (stepStateCov ce3Vars 0 0 0)⁻¹))ᵀ) ≠
      stepStateCov ce3Vars 0 0 1 := by
    rw [hcov0, hcov1]
    simp [ce3Sys, zero_ne_one]
  refine ⟨ce3Sys, ce3Cost, ce3Kappa, ce3G0, ce3Gd, ce3Vars, ce3_feasible, hctrl, hBunit, hA0not,
    hκ, hg₀, mkSingleGmm_isPosWeights _ _ _, hgd, hmin, hobj, hterm_eq, hcov, h10_mem, h11_mem,
    by simp, h10_min, hslack, hfail⟩

end Counterexample3

end Papers.arxiv_2501_02866

end
end
