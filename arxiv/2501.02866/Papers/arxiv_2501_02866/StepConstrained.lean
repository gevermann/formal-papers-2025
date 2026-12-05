module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_02866.CovarianceSteering
public import Papers.arxiv_2501_02866.GmmPolicy

import Mathlib.Analysis.Convex.Function

/-!
# Step-Cost-Constrained Density Steering NLP and Bilinear Convexification

Formalization of the finite-dimensional step-cost-constrained NLP, stage-cost convexity, Schur
slack characterization, convexified step-cost bilinear program (`\eqref{eq:stepBilinear}`), and
forward policy lift from Section 5.D of Balci and Bakolas, *Constrained Multi-Modal Density Control
of Linear Systems via Covariance Steering Theory* (`arXiv:2501.02866v1`) under standard Lean
axioms.

## Main declarations

- **Stage-cost expectations, convexity, and NLP**:
  `expectedStepCost_gmmPolicyKernel_eq_stepExpectedAffineCost`, `convexOn_stepExpectedAffineCost`,
  `IsStepNlpFeasible`, `stepNlpObj`, `isStepCostGmmPolicyFeasible_of_isStepNlpFeasible`.
- **Schur slack and block PSD characterization**:
  `posSemidef_fromBlocks_diag`, `stepSchurSlack`, `posSemidef_stepSchurSlack_of_fromBlocks`,
  `posSemidef_fromBlocks_iff_stepSchurSlack`.
- **Convexified step-cost bilinear program**: `StepBlock1`, `StepBilinearVars`,
  `stepConvexStageCost`, `IsStepBilinearFeasible`, `stepBilinearObj`,
  `stepBilinear_of_stepPolicy`, `extractModeTransition`, `isRowStochastic_extractModeTransition`,
  `stepTerminalGmm`, `gmmWassersteinSq_le_stepBilinearObj`,
  `gmmWassersteinSq_eq_stepBilinearObj_of_isMinOn`.

## Source correspondence

- `\eqref{eq:h_func_def}`, `\eqref{eq:nlp-step-cost-GMM-density-steering}`,
  `\eqref{eq:stepBilinear}`, `\label{theorem:stepBilinear}`: Stage-cost expectations,
  `IsStepNlpFeasible`, `StepBlock1`, `StepBilinearVars`, `stepConvexStageCost`,
  `IsStepBilinearFeasible`, `stepBilinear_of_stepPolicy`, `extractModeTransition`,
  `stepTerminalGmm`.
- Minor typographical slips resolved directly: line 807 cites
  `\eqref{eq:nlp-hard-GMM-density-steering-constr-2}` for
  `\eqref{eq:nlp-hard-GMM-density-steering-constr-0}`; line 824 writes `\Phi_{0:N}^\top` for
  `\Phi_{N:0}^\top`.
-/

public section
noncomputable section

open Convexity MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2501_02866

section LocalHelpers

private lemma toEuclideanLin_mul_eq {ι κ τ : Type*} [Fintype κ] [Fintype τ]
    [DecidableEq κ] [DecidableEq τ] (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ)
    (x : EuclideanSpace ℝ τ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [toLpLin_mul 2 2 2, LinearMap.comp_apply]

private lemma weightedNormSq_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (W : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq (c • W) v = c * weightedNormSq W v := by
  rw [weightedNormSq_def, weightedNormSq_def, toEuclideanLin, map_smul, LinearMap.smul_apply,
    inner_smul_right]

private lemma inner_toEuclideanLin_left_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ ι) : ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]

private lemma inner_toEuclideanLin_symm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪x, W.toEuclideanLin y⟫_ℝ = ⟪W.toEuclideanLin x, y⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_left_eq, hW.eq, real_inner_comm]

private lemma weightedNormSq_convex_comb_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) (x y : EuclideanSpace ℝ ι)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    weightedNormSq W (a • x + b • y) ≤ a * weightedNormSq W x + b * weightedNormSq W y := by
  have hsymm : W.IsSymm := isHermitian_iff_isSymm.mp hW.isHermitian
  have hexp (u v : EuclideanSpace ℝ ι) : weightedNormSq W (u + v) =
      weightedNormSq W u + 2 * ⟪v, W.toEuclideanLin u⟫_ℝ + weightedNormSq W v := by
    simp only [weightedNormSq_def, map_add, inner_add_left, inner_add_right]
    rw [inner_toEuclideanLin_symm_eq hsymm u v, real_inner_comm (W.toEuclideanLin u) v]; ring
  have hdiff : a * weightedNormSq W x + b * weightedNormSq W y -
      weightedNormSq W (a • x + b • y) = a * b * weightedNormSq W (x - y) := by
    have hxy : x - y = x + (-1 : ℝ) • y := by ext i; simp [sub_eq_add_neg]
    rw [hexp (a • x) (b • y), hxy, hexp x ((-1 : ℝ) • y)]
    simp only [weightedNormSq_def, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    rw [show b = 1 - a by linarith]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (weightedNormSq_nonneg hW (x - y))]

private lemma trace_quad_nonneg_of_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (X : Matrix ι κ ℝ) : 0 ≤ (W * X * S * Xᵀ).trace := by
  classical
  let A := X * CFC.sqrt S
  have hpsd : (Aᵀ * W * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hW.mul_mul_conjTranspose_same Aᵀ
  have htr : (W * X * S * Xᵀ).trace = (Aᵀ * W * A).trace := by
    rw [← PosSemidef.sqrt_mul_transpose_sqrt hS]
    calc (W * X * (CFC.sqrt S * (CFC.sqrt S)ᵀ) * Xᵀ).trace = ((W * A) * Aᵀ).trace := by
          simp only [A, transpose_mul, Matrix.mul_assoc]
      _ = (Aᵀ * W * A).trace := by rw [trace_mul_comm (W * A) Aᵀ, ← Matrix.mul_assoc]
  rw [htr]; exact hpsd.trace_nonneg

private lemma trace_quad_convex_comb_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (X Y : Matrix ι κ ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (W * (a • X + b • Y) * S * (a • X + b • Y)ᵀ).trace ≤
      a * (W * X * S * Xᵀ).trace + b * (W * Y * S * Yᵀ).trace := by
  have hcomb : W * (a • X + b • Y) * S * (a • X + b • Y)ᵀ =
      (a * a) • (W * X * S * Xᵀ) + (a * b) • (W * X * S * Yᵀ) +
        (a * b) • (W * Y * S * Xᵀ) + (b * b) • (W * Y * S * Yᵀ) := by
    ext i j; simp only [transpose_add, transpose_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hsub : W * (X - Y) * S * (X - Y)ᵀ =
      W * X * S * Xᵀ - W * X * S * Yᵀ - W * Y * S * Xᵀ + W * Y * S * Yᵀ := by
    simp only [transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hdiff : a * (W * X * S * Xᵀ).trace + b * (W * Y * S * Yᵀ).trace -
      (W * (a • X + b • Y) * S * (a • X + b • Y)ᵀ).trace =
      a * b * (W * (X - Y) * S * (X - Y)ᵀ).trace := by
    rw [hcomb, hsub]; simp only [trace_add, trace_sub, trace_smul, smul_eq_mul]
    rw [show b = 1 - a by linarith]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (trace_quad_nonneg_of_posSemidef hW hS (X - Y))]

end LocalHelpers

/-- Block diagonal of two positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {S : Matrix κ κ ℝ} (hS : S.PosSemidef) :
    (Matrix.fromBlocks W 0 0 S).PosSemidef := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; classical
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
      transpose_zero, (isHermitian_iff_isSymm.mp hW.isHermitian).eq,
      (isHermitian_iff_isSymm.mp hS.isHermitian).eq]
  · rw [star_trivial, show v ⬝ᵥ (Matrix.fromBlocks W 0 0 S *ᵥ v) =
        (v ∘ Sum.inl) ⬝ᵥ (W *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inr) ⬝ᵥ (S *ᵥ (v ∘ Sum.inr)) by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]]
    exact add_nonneg (by simpa using hW.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
      (by simpa using hS.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

/-! ### 1. Iterated Stage-Cost Expectations, Joint Convexity, and Step-Constrained NLP -/

section StageCostAndNlp

variable {N n m r q t : ℕ}

/-- Under `g₀.IsPosDef` and `IsRowStochastic lam`, `expectedStepCost` under `gmmPolicyKernel`
equals the `(p_i^0 * lam_{i,j})`-weighted sum of `stepExpectedAffineCost`. -/
theorem expectedStepCost_gmmPolicyKernel_eq_stepExpectedAffineCost
    (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin q) ℝ}
    (hlam : IsRowStochastic lam) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) (k : Fin N) :
    expectedStepCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) k =
      ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
        stepExpectedAffineCost sys cost k (g₀.means i) (g₀.covs i) (uBar i j) (L i j) := by
  rw [expectedStepCost_gmmPolicyKernel_eq_sum_kernel sys cost hg₀ hlam uBar L
    (fun i j ↦ affineFeedbackKernel (g₀.means i) (uBar i j) (L i j))
    (fun i j x₀ ↦ affineFeedbackKernel_apply (g₀.means i) (uBar i j) (L i j) x₀) k]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expectedStepCost_affineFeedbackKernel sys cost k (g₀.means i) (g₀.posSemidef i)]

/-- For every `k : Fin N`, `μ₀`, and `S₀.PosSemidef`, `(uBar, L) ↦ stepExpectedAffineCost` is
jointly convex on `Set.univ`. -/
theorem convexOn_stepExpectedAffineCost (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (k : Fin N) (μ₀ : EuclideanSpace ℝ (Fin n))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin N × Fin m) × Matrix (Fin N × Fin m) (Fin n) ℝ ↦
        stepExpectedAffineCost sys cost k μ₀ S₀ p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  let Pu := projControl N m k; let Px := projState N n k.castSucc
  have hu_lin : Pu.toEuclideanLin (a • p₁.1 + b • p₂.1) =
      a • Pu.toEuclideanLin p₁.1 + b • Pu.toEuclideanLin p₂.1 := by rw [map_add, map_smul, map_smul]
  let xMean (u : EuclideanSpace ℝ (Fin N × Fin m)) :=
    Px.toEuclideanLin ((gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin u) -
      cost.xRef k.castSucc
  have hx_aff : xMean (a • p₁.1 + b • p₂.1) = a • xMean p₁.1 + b • xMean p₂.1 := by
    dsimp only [xMean]; rw [map_add (huMat sys).toEuclideanLin, map_smul, map_smul]; ext idx
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show b = 1 - a by linarith]; ring
  have hL_lin : Pu * (a • p₁.2 + b • p₂.2) = a • (Pu * p₁.2) + b • (Pu * p₂.2) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  let GX (L : Matrix (Fin N × Fin m) (Fin n) ℝ) := Px * (gammaMat sys + huMat sys * L)
  have hG_aff : GX (a • p₁.2 + b • p₂.2) = a • GX p₁.2 + b • GX p₂.2 := by
    ext idx j; simp only [GX, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; rw [show b = 1 - a by linarith]; ring
  have h1 := weightedNormSq_convex_comb_le (cost.posDef_R k).posSemidef
    (Pu.toEuclideanLin p₁.1) (Pu.toEuclideanLin p₂.1) ha hb hab
  have h2 := trace_quad_convex_comb_le (cost.posDef_R k).posSemidef hS₀
    (Pu * p₁.2) (Pu * p₂.2) ha hb hab
  have h3 := weightedNormSq_convex_comb_le (cost.posSemidef_Q k.castSucc)
    (xMean p₁.1) (xMean p₂.1) ha hb hab
  have h4 := trace_quad_convex_comb_le (cost.posSemidef_Q k.castSucc) hS₀
    (GX p₁.2) (GX p₂.2) ha hb hab
  have hassoc_u (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
      cost.R k * Pu * L * S₀ * Lᵀ * Puᵀ = cost.R k * (Pu * L) * S₀ * (Pu * L)ᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
  have hassoc_x (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
      cost.Q k.castSucc * Px * (gammaMat sys + huMat sys * L) * S₀ *
        (gammaMat sys + huMat sys * L)ᵀ * Pxᵀ = cost.Q k.castSucc * GX L * S₀ * (GX L)ᵀ := by
    simp only [GX, transpose_mul, Matrix.mul_assoc]
  simp only [stepExpectedAffineCost_def]
  dsimp only [Pu, Px, xMean] at hu_lin hx_aff hassoc_u hassoc_x h1 h2 h3 h4 ⊢
  rw [hassoc_u, hassoc_u, hassoc_u, hassoc_x, hassoc_x, hassoc_x, hu_lin, hx_aff, hL_lin, hG_aff]
  linarith [h1, h2, h3, h4]

/-- Finite-dimensional NLP objective evaluating discrete OMT cost between `gN` and `gd`. -/
def stepNlpObj (gN : GaussianMixture q n) (gd : GaussianMixture t n)
    (beta : Matrix (Fin q) (Fin t) ℝ) : ℝ := discreteOMTObj (gmmCostMatrix gN gd) beta

theorem stepNlpObj_def (gN : GaussianMixture q n) (gd : GaussianMixture t n)
    (beta : Matrix (Fin q) (Fin t) ℝ) :
    stepNlpObj gN gd beta = discreteOMTObj (gmmCostMatrix gN gd) beta := by rfl

/-- Feasibility predicate for the unconvexified step-cost-constrained finite-dimensional NLP over
deterministic-branch GMM policy parameters `(gN, beta, lam, uBar, L)`. -/
def IsStepNlpFeasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : Fin N → ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (gN : GaussianMixture q n) (beta : Matrix (Fin q) (Fin t) ℝ) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) : Prop :=
  IsRowStochastic lam ∧ (∀ j, gN.realWeights j = ∑ i, g₀.realWeights i * lam i j) ∧
    (∀ i j, gN.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
      (bnMat sys).toEuclideanLin (uBar i j)) ∧
    (∀ i j, gN.covs j =
      gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ) ∧
    beta ∈ transportPolytope gN.realWeights gd.realWeights ∧
    ∀ k, ∑ i, ∑ j, g₀.realWeights i * lam i j *
      stepExpectedAffineCost sys cost k (g₀.means i) (g₀.covs i) (uBar i j) (L i j) ≤ κ k

theorem isStepNlpFeasible_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : Fin N → ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (gN : GaussianMixture q n) (beta : Matrix (Fin q) (Fin t) ℝ) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    IsStepNlpFeasible sys cost κ g₀ gd gN beta lam uBar L =
      (IsRowStochastic lam ∧ (∀ j, gN.realWeights j = ∑ i, g₀.realWeights i * lam i j) ∧
        (∀ i j, gN.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
          (bnMat sys).toEuclideanLin (uBar i j)) ∧
        (∀ i j, gN.covs j =
          gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ) ∧
        beta ∈ transportPolytope gN.realWeights gd.realWeights ∧
        ∀ k, ∑ i, ∑ j, g₀.realWeights i * lam i j *
          stepExpectedAffineCost sys cost k (g₀.means i) (g₀.covs i) (uBar i j) (L i j) ≤ κ k) := by
  rfl

@[simp, grind =]
theorem isStepNlpFeasible_iff {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
    {κ : Fin N → ℝ} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {gN : GaussianMixture q n} {beta : Matrix (Fin q) (Fin t) ℝ} {lam : Matrix (Fin r) (Fin q) ℝ}
    {uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m)}
    {L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ} :
    IsStepNlpFeasible sys cost κ g₀ gd gN beta lam uBar L ↔
      IsRowStochastic lam ∧ (∀ j, gN.realWeights j = ∑ i, g₀.realWeights i * lam i j) ∧
        (∀ i j, gN.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
          (bnMat sys).toEuclideanLin (uBar i j)) ∧
        (∀ i j, gN.covs j =
          gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ) ∧
        beta ∈ transportPolytope gN.realWeights gd.realWeights ∧
        ∀ k, ∑ i, ∑ j, g₀.realWeights i * lam i j *
          stepExpectedAffineCost sys cost k (g₀.means i) (g₀.covs i) (uBar i j) (L i j) ≤ κ k := by
  rfl

/-- Every feasible tuple of `IsStepNlpFeasible` induces a feasible `gmmPolicyKernel` for
`IsStepCostGmmPolicyFeasible` whose `gmmWassersteinSq` distance is bounded by `stepNlpObj`. -/
theorem isStepCostGmmPolicyFeasible_of_isStepNlpFeasible
    {sys : LinearDynamics N n m} {cost : QuadraticCost N n m} {κ : Fin N → ℝ}
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gd : GaussianMixture t n}
    {gN : GaussianMixture q n} {beta : Matrix (Fin q) (Fin t) ℝ} {lam : Matrix (Fin r) (Fin q) ℝ}
    {uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m)}
    {L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ}
    (hfeas : IsStepNlpFeasible sys cost κ g₀ gd gN beta lam uBar L) :
    IsStepCostGmmPolicyFeasible sys cost κ g₀ gN (gmmPolicyKernel g₀ lam uBar L) ∧
      gmmWassersteinSq gN gd ≤ stepNlpObj gN gd beta := by
  rcases hfeas with ⟨hlam, hw, hm, hc, hbeta, hstep⟩
  refine ⟨⟨isMarkovKernel_gmmPolicyKernel hg₀ hlam uBar L,
    memLp_two_jointPolicyMeasure_gmmPolicyKernel hg₀ hlam uBar L,
    terminalStateLaw_gmmPolicyKernel sys hg₀ hlam uBar L hw hm hc, fun k ↦ ?_⟩,
    by rw [stepNlpObj_def]; exact discreteOMTVal_le_of_mem hbeta⟩
  rw [expectedStepCost_gmmPolicyKernel_eq_stepExpectedAffineCost sys cost hg₀ hlam uBar L k]
  exact hstep k

end StageCostAndNlp

/-! ### 2. Schur Slack, Convexified Step-Cost Bilinear Program, and Forward Policy Lift -/

section SchurSlack

/-- Schur-complement covariance slack $\mathcal{W} = M - Y S^{-1} Y^\top$. -/
def stepSchurSlack {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (M : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : Matrix ι ι ℝ := M - Y * S⁻¹ * Yᵀ

theorem stepSchurSlack_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (M : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    stepSchurSlack S M Y = M - Y * S⁻¹ * Yᵀ := by rfl

@[simp, grind =] theorem stepSchurSlack_zero_right {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (M : Matrix ι ι ℝ) : stepSchurSlack S M 0 = M := by simp [stepSchurSlack_def]

/-- Congruence identity proving `(stepSchurSlack S M Y).PosSemidef` whenever `S.PosDef` and
`(Matrix.fromBlocks M Y Yᵀ S).PosSemidef`. -/
theorem posSemidef_stepSchurSlack_of_fromBlocks {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] {S : Matrix κ κ ℝ} (hS : S.PosDef) {M : Matrix ι ι ℝ} {Y : Matrix ι κ ℝ}
    (hblk : (Matrix.fromBlocks M Y Yᵀ S).PosSemidef) : (stepSchurSlack S M Y).PosSemidef := by
  have := Fintype.ofFinite ι; classical
  have hS_unit : IsUnit S.det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hSinv : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS_symm.eq]
  have hYS : Y * (S⁻¹ * S) = Y := by rw [nonsing_inv_mul S hS_unit, Matrix.mul_one]
  have hSYt : S * (S⁻¹ * Yᵀ) = Yᵀ := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv S hS_unit, Matrix.one_mul]
  let C : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 (-(Y * S⁻¹)) 0 1
  have hconj := hblk.mul_mul_conjTranspose_same C
  have hblocks : C * Matrix.fromBlocks M Y Yᵀ S * Cᴴ =
      Matrix.fromBlocks (stepSchurSlack S M Y) 0 0 S := by
    simp only [C, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_one,
      transpose_zero, transpose_neg, transpose_mul, hSinv, fromBlocks_multiply, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
      Matrix.mul_neg, neg_zero, Matrix.mul_assoc, hYS, hSYt, add_neg_cancel, stepSchurSlack_def,
      sub_eq_add_neg]
  rw [hblocks] at hconj; exact hconj.submatrix Sum.inl

/-- Schur-complement equivalence for `(Matrix.fromBlocks M Y Yᵀ S).PosSemidef` when `S.PosDef`. -/
theorem posSemidef_fromBlocks_iff_stepSchurSlack {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] {S : Matrix κ κ ℝ} (hS : S.PosDef) (M : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    (Matrix.fromBlocks M Y Yᵀ S).PosSemidef ↔ M.IsSymm ∧ (stepSchurSlack S M Y).PosSemidef := by
  refine ⟨fun h ↦ ⟨isHermitian_iff_isSymm.mp (h.submatrix Sum.inl).isHermitian,
    posSemidef_stepSchurSlack_of_fromBlocks hS h⟩, fun ⟨_, hW⟩ ↦ ?_⟩
  have := Fintype.ofFinite ι; classical
  have hS_unit : IsUnit S.det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hSinv : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS_symm.eq]
  have hYS : Y * (S⁻¹ * S) = Y := by rw [nonsing_inv_mul S hS_unit, Matrix.mul_one]
  have hSYt : S * (S⁻¹ * Yᵀ) = Yᵀ := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv S hS_unit, Matrix.one_mul]
  have hM : stepSchurSlack S M Y + Y * (S⁻¹ * Yᵀ) = M := by
    rw [stepSchurSlack_def, ← Matrix.mul_assoc, sub_add_cancel]
  let Cinv : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 (Y * S⁻¹) 0 1
  have hconj := (posSemidef_fromBlocks_diag hW hS.posSemidef).mul_mul_conjTranspose_same Cinv
  have hblocks : Cinv * Matrix.fromBlocks (stepSchurSlack S M Y) 0 0 S * Cinvᴴ =
      Matrix.fromBlocks M Y Yᵀ S := by
    simp only [Cinv, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_one,
      transpose_zero, transpose_mul, hSinv, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc, hYS, hSYt, hM]
  rwa [hblocks] at hconj

end SchurSlack

section StepBilinearProgram

/-- First coordinate-descent variable block of the convexified step-cost bilinear program. -/
@[ext]
structure StepBlock1 (N n m r q t : ℕ) where
  /-- Epigraph upper-bound matrix $T \in \mathbb{R}^{q \times t}$ for pairwise Bures costs. -/
  T : Matrix (Fin q) (Fin t) ℝ
  /-- Terminal mixture component mean vectors $\mu_i^N \in \mathbb{R}^n$. -/
  muN : Fin q → EuclideanSpace ℝ (Fin n)
  /-- Terminal mixture component covariance matrices $\Sigma_i^N \in \mathbb{R}^{n \times n}$. -/
  SigmaN : Fin q → Matrix (Fin n) (Fin n) ℝ
  /-- Auxiliary cross-covariance matrices $Y_{i,j} \in \mathbb{R}^{n \times n}$ for Bures SDPs. -/
  Ybures : Fin q → Fin t → Matrix (Fin n) (Fin n) ℝ
  /-- Stacked feedforward control vectors $\bar{\mathbf{U}}_{i,j} \in \mathbb{R}^{Nm}$. -/
  uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m)
  /-- Convexified control second-moment matrices $\mathbf{M}_{i,j}$ on stacked controls. -/
  Mctrl : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ
  /-- Convexified gain-covariance matrices $\mathbf{Y}_{i,j} \in \mathbb{R}^{Nm \times n}$. -/
  Yctrl : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ
  /-- Concatenated state-trajectory covariance matrices $\mathbf{\Sigma}_{i,j}$. -/
  SigmaTraj : Fin r → Fin q → Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ

section StepBlock1Algebra
variable {N n m r q t : ℕ} (c : ℝ) (x y : StepBlock1 N n m r q t)

/-- Componentwise zero on `StepBlock1`. -/
instance instZeroStepBlock1 : Zero (StepBlock1 N n m r q t) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- Componentwise addition on `StepBlock1`. -/
instance instAddStepBlock1 : Add (StepBlock1 N n m r q t) :=
  ⟨fun x y ↦ ⟨x.T + y.T, x.muN + y.muN, x.SigmaN + y.SigmaN, x.Ybures + y.Ybures,
    x.uBar + y.uBar, x.Mctrl + y.Mctrl, x.Yctrl + y.Yctrl, x.SigmaTraj + y.SigmaTraj⟩⟩
/-- Componentwise negation on `StepBlock1`. -/
instance instNegStepBlock1 : Neg (StepBlock1 N n m r q t) :=
  ⟨fun x ↦ ⟨-x.T, -x.muN, -x.SigmaN, -x.Ybures, -x.uBar, -x.Mctrl, -x.Yctrl, -x.SigmaTraj⟩⟩
/-- Componentwise subtraction on `StepBlock1`. -/
instance instSubStepBlock1 : Sub (StepBlock1 N n m r q t) :=
  ⟨fun x y ↦ ⟨x.T - y.T, x.muN - y.muN, x.SigmaN - y.SigmaN, x.Ybures - y.Ybures,
    x.uBar - y.uBar, x.Mctrl - y.Mctrl, x.Yctrl - y.Yctrl, x.SigmaTraj - y.SigmaTraj⟩⟩
/-- Componentwise real scalar multiplication on `StepBlock1`. -/
instance instSMulRealStepBlock1 : SMul ℝ (StepBlock1 N n m r q t) :=
  ⟨fun c x ↦ ⟨c • x.T, c • x.muN, c • x.SigmaN, c • x.Ybures,
    c • x.uBar, c • x.Mctrl, c • x.Yctrl, c • x.SigmaTraj⟩⟩

@[simp, grind =] theorem StepBlock1.zero_T : (0 : StepBlock1 N n m r q t).T = 0 := rfl
@[simp, grind =] theorem StepBlock1.zero_muN : (0 : StepBlock1 N n m r q t).muN = 0 := rfl
@[simp, grind =] theorem StepBlock1.zero_SigmaN : (0 : StepBlock1 N n m r q t).SigmaN = 0 := rfl
@[simp, grind =] theorem StepBlock1.zero_Ybures : (0 : StepBlock1 N n m r q t).Ybures = 0 := rfl
@[simp, grind =] theorem StepBlock1.zero_uBar : (0 : StepBlock1 N n m r q t).uBar = 0 := rfl
@[simp, grind =] theorem StepBlock1.zero_Mctrl : (0 : StepBlock1 N n m r q t).Mctrl = 0 := rfl
@[simp, grind =] theorem StepBlock1.zero_Yctrl : (0 : StepBlock1 N n m r q t).Yctrl = 0 := rfl
@[simp, grind =] theorem StepBlock1.zero_SigmaTraj :
    (0 : StepBlock1 N n m r q t).SigmaTraj = 0 := rfl
@[simp, grind =] theorem StepBlock1.add_T : (x + y).T = x.T + y.T := rfl
@[simp, grind =] theorem StepBlock1.add_muN : (x + y).muN = x.muN + y.muN := rfl
@[simp, grind =] theorem StepBlock1.add_SigmaN : (x + y).SigmaN = x.SigmaN + y.SigmaN := rfl
@[simp, grind =] theorem StepBlock1.add_Ybures : (x + y).Ybures = x.Ybures + y.Ybures := rfl
@[simp, grind =] theorem StepBlock1.add_uBar : (x + y).uBar = x.uBar + y.uBar := rfl
@[simp, grind =] theorem StepBlock1.add_Mctrl : (x + y).Mctrl = x.Mctrl + y.Mctrl := rfl
@[simp, grind =] theorem StepBlock1.add_Yctrl : (x + y).Yctrl = x.Yctrl + y.Yctrl := rfl
@[simp, grind =] theorem StepBlock1.add_SigmaTraj : (x + y).SigmaTraj = x.SigmaTraj + y.SigmaTraj :=
  rfl
@[simp, grind =] theorem StepBlock1.neg_T : (-x).T = -x.T := rfl
@[simp, grind =] theorem StepBlock1.neg_muN : (-x).muN = -x.muN := rfl
@[simp, grind =] theorem StepBlock1.neg_SigmaN : (-x).SigmaN = -x.SigmaN := rfl
@[simp, grind =] theorem StepBlock1.neg_Ybures : (-x).Ybures = -x.Ybures := rfl
@[simp, grind =] theorem StepBlock1.neg_uBar : (-x).uBar = -x.uBar := rfl
@[simp, grind =] theorem StepBlock1.neg_Mctrl : (-x).Mctrl = -x.Mctrl := rfl
@[simp, grind =] theorem StepBlock1.neg_Yctrl : (-x).Yctrl = -x.Yctrl := rfl
@[simp, grind =] theorem StepBlock1.neg_SigmaTraj : (-x).SigmaTraj = -x.SigmaTraj := rfl
@[simp, grind =] theorem StepBlock1.sub_T : (x - y).T = x.T - y.T := rfl
@[simp, grind =] theorem StepBlock1.sub_muN : (x - y).muN = x.muN - y.muN := rfl
@[simp, grind =] theorem StepBlock1.sub_SigmaN : (x - y).SigmaN = x.SigmaN - y.SigmaN := rfl
@[simp, grind =] theorem StepBlock1.sub_Ybures : (x - y).Ybures = x.Ybures - y.Ybures := rfl
@[simp, grind =] theorem StepBlock1.sub_uBar : (x - y).uBar = x.uBar - y.uBar := rfl
@[simp, grind =] theorem StepBlock1.sub_Mctrl : (x - y).Mctrl = x.Mctrl - y.Mctrl := rfl
@[simp, grind =] theorem StepBlock1.sub_Yctrl : (x - y).Yctrl = x.Yctrl - y.Yctrl := rfl
@[simp, grind =] theorem StepBlock1.sub_SigmaTraj : (x - y).SigmaTraj = x.SigmaTraj - y.SigmaTraj :=
  rfl
@[simp, grind =] theorem StepBlock1.smul_T : (c • x).T = c • x.T := rfl
@[simp, grind =] theorem StepBlock1.smul_muN : (c • x).muN = c • x.muN := rfl
@[simp, grind =] theorem StepBlock1.smul_SigmaN : (c • x).SigmaN = c • x.SigmaN := rfl
@[simp, grind =] theorem StepBlock1.smul_Ybures : (c • x).Ybures = c • x.Ybures := rfl
@[simp, grind =] theorem StepBlock1.smul_uBar : (c • x).uBar = c • x.uBar := rfl
@[simp, grind =] theorem StepBlock1.smul_Mctrl : (c • x).Mctrl = c • x.Mctrl := rfl
@[simp, grind =] theorem StepBlock1.smul_Yctrl : (c • x).Yctrl = c • x.Yctrl := rfl
@[simp, grind =] theorem StepBlock1.smul_SigmaTraj : (c • x).SigmaTraj = c • x.SigmaTraj := rfl

/-- Componentwise `AddCommGroup` structure on `StepBlock1`. -/
instance instAddCommGroupStepBlock1 : AddCommGroup (StepBlock1 N n m r q t) where
  add_assoc a b d := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Componentwise real vector space `Module ℝ` structure on `StepBlock1`. -/
instance instModuleRealStepBlock1 : Module ℝ (StepBlock1 N n m r q t) where
  one_smul a := by ext <;> simp
  mul_smul c₁ c₂ a := by ext <;> simp [mul_assoc]
  smul_zero c₁ := by ext <;> simp
  smul_add c₁ a b := by ext <;> simp [mul_add]
  add_smul c₁ c₂ a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

end StepBlock1Algebra

/-- Full decision-variable tuple of the convexified step-cost bilinear program. -/
@[ext]
structure StepBilinearVars (N n m r q t : ℕ) where
  /-- First variable block $\mathcal{S}_{\mathrm{step}}^1$. -/
  b1 : StepBlock1 N n m r q t
  /-- Joint initial-to-terminal mode coupling matrix $\tilde{\boldsymbol{\lambda}}$. -/
  lamTilde : Matrix (Fin r) (Fin q) ℝ
  /-- Terminal-to-desired discrete OMT coupling matrix $\boldsymbol{\beta}$. -/
  beta : Matrix (Fin q) (Fin t) ℝ
  /-- Terminal mixture weight vector $\mathbf{p}_N \in \mathbb{R}^q$. -/
  pN : Fin q → ℝ

section StepBilinearDefs

variable {N n m r q t : ℕ}

/-- Normalized convexified stage cost summand at step `k : Fin N` with rescaled weights
$\tilde{R}_k = (1 / \kappa_k) R_k$ and $\tilde{Q}_k = (1 / \kappa_k) Q_k$. -/
def stepConvexStageCost (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : Fin N → ℝ) (k : Fin N) (μ₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (Mctrl : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)
    (SigmaTraj : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ) : ℝ :=
  let Rtilde := (1 / κ k) • cost.R k; let Qtilde := (1 / κ k) • cost.Q k.castSucc
  weightedNormSq Rtilde ((projControl N m k).toEuclideanLin uBar) +
    (Rtilde * projControl N m k * Mctrl * (projControl N m k)ᵀ).trace +
    weightedNormSq Qtilde ((projState N n k.castSucc).toEuclideanLin
      ((gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin uBar) - cost.xRef k.castSucc) +
    (Qtilde * projState N n k.castSucc * SigmaTraj * (projState N n k.castSucc)ᵀ).trace

theorem stepConvexStageCost_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : Fin N → ℝ) (k : Fin N) (μ₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (Mctrl : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)
    (SigmaTraj : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ) :
    stepConvexStageCost sys cost κ k μ₀ uBar Mctrl SigmaTraj =
      let Rtilde := (1 / κ k) • cost.R k; let Qtilde := (1 / κ k) • cost.Q k.castSucc
      weightedNormSq Rtilde ((projControl N m k).toEuclideanLin uBar) +
        (Rtilde * projControl N m k * Mctrl * (projControl N m k)ᵀ).trace +
        weightedNormSq Qtilde ((projState N n k.castSucc).toEuclideanLin
          ((gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin uBar) -
            cost.xRef k.castSucc) +
        (Qtilde * projState N n k.castSucc * SigmaTraj * (projState N n k.castSucc)ᵀ).trace := by
  rfl

/-- Under the tight change of variables, `stepConvexStageCost` equals
`(1 / κ k) * stepExpectedAffineCost`. -/
theorem stepConvexStageCost_eq_one_div_mul_stepExpectedAffineCost
    (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : Fin N → ℝ) (k : Fin N)
    (μ₀ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    stepConvexStageCost sys cost κ k μ₀ uBar (L * S₀ * Lᵀ)
        ((gammaMat sys + huMat sys * L) * S₀ * (gammaMat sys + huMat sys * L)ᵀ) =
      (1 / κ k) * stepExpectedAffineCost sys cost k μ₀ S₀ uBar L := by
  rw [stepConvexStageCost_def, stepExpectedAffineCost_def]; dsimp only
  simp only [weightedNormSq_smul_left, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  ring

/-- Bilinear objective $\mathrm{tr}(\boldsymbol{\beta}^\top \mathbf{T})$ of the convexified
step-cost bilinear program. -/
def stepBilinearObj (S : StepBilinearVars N n m r q t) : ℝ := (S.betaᵀ * S.b1.T).trace

theorem stepBilinearObj_def (S : StepBilinearVars N n m r q t) :
    stepBilinearObj S = (S.betaᵀ * S.b1.T).trace := by rfl

/-- Equivalence between `stepBilinearObj S` and `discreteOMTObj S.b1.T S.beta`. -/
theorem stepBilinearObj_eq_discreteOMTObj (S : StepBilinearVars N n m r q t) :
    stepBilinearObj S = discreteOMTObj S.b1.T S.beta := by
  rw [stepBilinearObj_def, discreteOMTObj_eq_trace_transpose_mul, ← trace_transpose (S.betaᵀ * _),
    transpose_mul, transpose_transpose]

/-- Feasibility predicate for the convexified step-cost bilinear program over
`S : StepBilinearVars N n m r q t`. -/
def IsStepBilinearFeasible (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : Fin N → ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (S : StepBilinearVars N n m r q t) : Prop :=
  S.lamTilde ∈ transportPolytope g₀.realWeights S.pN ∧
    S.beta ∈ transportPolytope S.pN gd.realWeights ∧
    (∀ i j, S.b1.muN j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
      (bnMat sys).toEuclideanLin (S.b1.uBar i j)) ∧
    (∀ i j, ‖gd.means j - S.b1.muN i‖ ^ 2 + (S.b1.SigmaN i).trace + (gd.covs j).trace +
      (S.b1.Ybures i j + (S.b1.Ybures i j)ᵀ).trace ≤ S.b1.T i j) ∧
    (∀ i j, (Matrix.fromBlocks (S.b1.SigmaN i) (S.b1.Ybures i j)
      (S.b1.Ybures i j)ᵀ (gd.covs j)).PosSemidef) ∧
    (∀ i j, S.b1.SigmaN j = stateTransition sys N 0 * g₀.covs i * (stateTransition sys N 0)ᵀ +
      stateTransition sys N 0 * (S.b1.Yctrl i j)ᵀ * (bnMat sys)ᵀ +
      bnMat sys * S.b1.Yctrl i j * (stateTransition sys N 0)ᵀ +
      bnMat sys * S.b1.Mctrl i j * (bnMat sys)ᵀ) ∧
    (∀ i j, S.b1.SigmaTraj i j = gammaMat sys * g₀.covs i * (gammaMat sys)ᵀ +
      gammaMat sys * (S.b1.Yctrl i j)ᵀ * (huMat sys)ᵀ +
      huMat sys * S.b1.Yctrl i j * (gammaMat sys)ᵀ +
      huMat sys * S.b1.Mctrl i j * (huMat sys)ᵀ) ∧
    (∀ i j, (Matrix.fromBlocks (S.b1.Mctrl i j) (S.b1.Yctrl i j)
      (S.b1.Yctrl i j)ᵀ (g₀.covs i)).PosSemidef) ∧
    ∀ k, ∑ i, ∑ j, S.lamTilde i j * stepConvexStageCost sys cost κ k (g₀.means i) (S.b1.uBar i j)
      (S.b1.Mctrl i j) (S.b1.SigmaTraj i j) ≤ 1

theorem isStepBilinearFeasible_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (κ : Fin N → ℝ) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (S : StepBilinearVars N n m r q t) :
    IsStepBilinearFeasible sys cost κ g₀ gd S =
      (S.lamTilde ∈ transportPolytope g₀.realWeights S.pN ∧
        S.beta ∈ transportPolytope S.pN gd.realWeights ∧
        (∀ i j, S.b1.muN j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
          (bnMat sys).toEuclideanLin (S.b1.uBar i j)) ∧
        (∀ i j, ‖gd.means j - S.b1.muN i‖ ^ 2 + (S.b1.SigmaN i).trace + (gd.covs j).trace +
          (S.b1.Ybures i j + (S.b1.Ybures i j)ᵀ).trace ≤ S.b1.T i j) ∧
        (∀ i j, (Matrix.fromBlocks (S.b1.SigmaN i) (S.b1.Ybures i j)
          (S.b1.Ybures i j)ᵀ (gd.covs j)).PosSemidef) ∧
        (∀ i j, S.b1.SigmaN j = stateTransition sys N 0 * g₀.covs i * (stateTransition sys N 0)ᵀ +
          stateTransition sys N 0 * (S.b1.Yctrl i j)ᵀ * (bnMat sys)ᵀ +
          bnMat sys * S.b1.Yctrl i j * (stateTransition sys N 0)ᵀ +
          bnMat sys * S.b1.Mctrl i j * (bnMat sys)ᵀ) ∧
        (∀ i j, S.b1.SigmaTraj i j = gammaMat sys * g₀.covs i * (gammaMat sys)ᵀ +
          gammaMat sys * (S.b1.Yctrl i j)ᵀ * (huMat sys)ᵀ +
          huMat sys * S.b1.Yctrl i j * (gammaMat sys)ᵀ +
          huMat sys * S.b1.Mctrl i j * (huMat sys)ᵀ) ∧
        (∀ i j, (Matrix.fromBlocks (S.b1.Mctrl i j) (S.b1.Yctrl i j)
          (S.b1.Yctrl i j)ᵀ (g₀.covs i)).PosSemidef) ∧
        ∀ k, ∑ i, ∑ j, S.lamTilde i j * stepConvexStageCost sys cost κ k (g₀.means i)
          (S.b1.uBar i j) (S.b1.Mctrl i j) (S.b1.SigmaTraj i j) ≤ 1) := by rfl

@[simp, grind =]
theorem isStepBilinearFeasible_iff {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
    {κ : Fin N → ℝ} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {S : StepBilinearVars N n m r q t} :
    IsStepBilinearFeasible sys cost κ g₀ gd S ↔
      S.lamTilde ∈ transportPolytope g₀.realWeights S.pN ∧
        S.beta ∈ transportPolytope S.pN gd.realWeights ∧
        (∀ i j, S.b1.muN j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
          (bnMat sys).toEuclideanLin (S.b1.uBar i j)) ∧
        (∀ i j, ‖gd.means j - S.b1.muN i‖ ^ 2 + (S.b1.SigmaN i).trace + (gd.covs j).trace +
          (S.b1.Ybures i j + (S.b1.Ybures i j)ᵀ).trace ≤ S.b1.T i j) ∧
        (∀ i j, (Matrix.fromBlocks (S.b1.SigmaN i) (S.b1.Ybures i j)
          (S.b1.Ybures i j)ᵀ (gd.covs j)).PosSemidef) ∧
        (∀ i j, S.b1.SigmaN j = stateTransition sys N 0 * g₀.covs i * (stateTransition sys N 0)ᵀ +
          stateTransition sys N 0 * (S.b1.Yctrl i j)ᵀ * (bnMat sys)ᵀ +
          bnMat sys * S.b1.Yctrl i j * (stateTransition sys N 0)ᵀ +
          bnMat sys * S.b1.Mctrl i j * (bnMat sys)ᵀ) ∧
        (∀ i j, S.b1.SigmaTraj i j = gammaMat sys * g₀.covs i * (gammaMat sys)ᵀ +
          gammaMat sys * (S.b1.Yctrl i j)ᵀ * (huMat sys)ᵀ +
          huMat sys * S.b1.Yctrl i j * (gammaMat sys)ᵀ +
          huMat sys * S.b1.Mctrl i j * (huMat sys)ᵀ) ∧
        (∀ i j, (Matrix.fromBlocks (S.b1.Mctrl i j) (S.b1.Yctrl i j)
          (S.b1.Yctrl i j)ᵀ (g₀.covs i)).PosSemidef) ∧
        ∀ k, ∑ i, ∑ j, S.lamTilde i j * stepConvexStageCost sys cost κ k (g₀.means i)
          (S.b1.uBar i j) (S.b1.Mctrl i j) (S.b1.SigmaTraj i j) ≤ 1 := by rfl

/-- **Forward Lift to the Step-Cost Bilinear Program**: any deterministic-branch GMM policy
`(gN, lam, uBar, L)` satisfying the steering equations and `expectedStepCost ≤ κ k` (`0 < κ k`)
lifts to a feasible `S : StepBilinearVars N n m r q t` attaining
`stepBilinearObj S = gmmWassersteinSq gN gd`. -/
theorem stepBilinear_of_stepPolicy (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    {κ : Fin N → ℝ} (hκ : ∀ k, 0 < κ k) {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    (gd : GaussianMixture t n) (gN : GaussianMixture q n)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hweights : ∀ j : Fin q, gN.realWeights j = ∑ i : Fin r, g₀.realWeights i * lam i j)
    (hmeans : ∀ i j, gN.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
      (bnMat sys).toEuclideanLin (uBar i j))
    (hcovs : ∀ i j, gN.covs j =
      gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ)
    (hstep : ∀ k, expectedStepCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) k ≤ κ k) :
    ∃ S : StepBilinearVars N n m r q t,
      S.b1.muN = gN.means ∧ S.b1.SigmaN = gN.covs ∧ S.b1.uBar = uBar ∧
      (∀ i j, S.b1.Yctrl i j = L i j * g₀.covs i) ∧
      (∀ i j, S.b1.Mctrl i j = L i j * g₀.covs i * (L i j)ᵀ) ∧
      IsStepBilinearFeasible sys cost κ g₀ gd S ∧
      stepBilinearObj S = gmmWassersteinSq gN gd := by
  obtain ⟨beta, hbeta, -, hval_beta⟩ := exists_isMinOn_gmmWassersteinSq gN gd
  choose Ybures hYbures_psd hYbures_eq using fun (i : Fin q) (j : Fin t) ↦
    (isLeast_bures_sdp_epigraph (gN.means i) (gd.means j) (gN.posSemidef i) (gd.posSemidef j)).1
  let S : StepBilinearVars N n m r q t :=
    { b1 := { T := gmmCostMatrix gN gd, muN := gN.means, SigmaN := gN.covs, Ybures := Ybures,
              uBar := uBar, Mctrl := fun i j ↦ L i j * g₀.covs i * (L i j)ᵀ,
              Yctrl := fun i j ↦ L i j * g₀.covs i,
              SigmaTraj := fun i j ↦ (gammaMat sys + huMat sys * L i j) * g₀.covs i *
                (gammaMat sys + huMat sys * L i j)ᵀ }
      lamTilde := Matrix.of fun i j ↦ g₀.realWeights i * lam i j, beta := beta,
      pN := gN.realWeights }
  refine ⟨S, rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_⟩
  · rw [isStepBilinearFeasible_iff]
    refine ⟨?_, hbeta, hmeans, fun i j ↦ (hYbures_eq i j).le, hYbures_psd,
      fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun k ↦ ?_⟩
    · rw [mem_transportPolytope_iff]
      refine ⟨fun i j ↦ mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (hlam.1 i j),
        fun i ↦ ?_, fun j ↦ (hweights j).symm⟩
      simp only [S, Matrix.of_apply, ← Finset.mul_sum, hlam.2 i, mul_one]
    · have hS0_symm : (g₀.covs i).IsSymm := isHermitian_iff_isSymm.mp (hg₀ i).isHermitian
      dsimp only [S]; rw [hcovs i j, gmmClosedLoopMat_def]
      simp only [transpose_add, transpose_mul, hS0_symm.eq, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc]; abel
    · have hS0_symm : (g₀.covs i).IsSymm := isHermitian_iff_isSymm.mp (hg₀ i).isHermitian
      dsimp only [S]
      simp only [transpose_add, transpose_mul, hS0_symm.eq, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc]; abel
    · have hS0_symm : (g₀.covs i).IsSymm := isHermitian_iff_isSymm.mp (hg₀ i).isHermitian
      have hS0_unit : IsUnit (g₀.covs i).det := (isUnit_iff_isUnit_det _).mp (hg₀ i).isUnit
      rw [posSemidef_fromBlocks_iff_stepSchurSlack (hg₀ i)]
      refine ⟨by dsimp only [S]; rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
        hS0_symm.eq, Matrix.mul_assoc], ?_⟩
      dsimp only [S]
      have h1 : (L i j * g₀.covs i) * (g₀.covs i)⁻¹ * (L i j * g₀.covs i)ᵀ =
          L i j * g₀.covs i * (L i j)ᵀ := by
        rw [transpose_mul, hS0_symm.eq, Matrix.mul_assoc (L i j) (g₀.covs i) (g₀.covs i)⁻¹,
          mul_nonsing_inv _ hS0_unit, Matrix.mul_one, Matrix.mul_assoc]
      rw [stepSchurSlack_def, h1, sub_self]; exact PosSemidef.zero
    · have hcost := hstep k
      rw [expectedStepCost_gmmPolicyKernel_eq_stepExpectedAffineCost sys cost hg₀ hlam uBar L k]
        at hcost
      have hsum : (∑ i, ∑ j, S.lamTilde i j * stepConvexStageCost sys cost κ k (g₀.means i)
          (S.b1.uBar i j) (S.b1.Mctrl i j) (S.b1.SigmaTraj i j)) =
          (1 / κ k) * ∑ i, ∑ j, g₀.realWeights i * lam i j *
            stepExpectedAffineCost sys cost k (g₀.means i) (g₀.covs i) (uBar i j) (L i j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [S]
        rw [Matrix.of_apply, stepConvexStageCost_eq_one_div_mul_stepExpectedAffineCost]
        ring
      rw [hsum, one_div_mul_eq_div, div_le_one (hκ k)]; exact hcost
  · rw [stepBilinearObj_eq_discreteOMTObj, hval_beta]

end StepBilinearDefs

end StepBilinearProgram

/-! ### 3. Mode Transition Recovery and Terminal Mixture Extraction -/

section TerminalExtraction

variable {N n m r q t : ℕ}

/-- Extraction of a row-stochastic mode transition matrix $\lambda_{i,j}$ from a joint coupling
`lamTilde` via $\lambda_{i,j} = \tilde{\lambda}_{i,j} / p_i^0$ with uniform fallback on zero rows.
-/
def extractModeTransition (g₀ : GaussianMixture r n) (lamTilde : Matrix (Fin r) (Fin q) ℝ) :
    Matrix (Fin r) (Fin q) ℝ :=
  Matrix.of fun i j ↦
    if g₀.realWeights i = 0 then (1 : ℝ) / q else lamTilde i j / g₀.realWeights i

theorem extractModeTransition_def (g₀ : GaussianMixture r n)
    (lamTilde : Matrix (Fin r) (Fin q) ℝ) :
    extractModeTransition g₀ lamTilde = Matrix.of (fun i j ↦
      if g₀.realWeights i = 0 then (1 : ℝ) / q else lamTilde i j / g₀.realWeights i) := by rfl

@[grind =]
theorem extractModeTransition_apply_of_pos {g₀ : GaussianMixture r n}
    (lamTilde : Matrix (Fin r) (Fin q) ℝ) {i : Fin r} (hi : 0 < g₀.realWeights i) (j : Fin q) :
    extractModeTransition g₀ lamTilde i j = lamTilde i j / g₀.realWeights i := by
  rw [extractModeTransition_def, Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hi.ne'

/-- Whenever `lamTilde ∈ transportPolytope g₀.realWeights pN`, `extractModeTransition g₀ lamTilde`
is row-stochastic and satisfies `g₀.realWeights i * extractModeTransition g₀ lamTilde i j =
lamTilde i j`. -/
theorem isRowStochastic_extractModeTransition {g₀ : GaussianMixture r n} {pN : Fin q → ℝ}
    {lamTilde : Matrix (Fin r) (Fin q) ℝ}
    (hlamTilde : lamTilde ∈ transportPolytope g₀.realWeights pN) :
    IsRowStochastic (extractModeTransition g₀ lamTilde) ∧
      ∀ i j, g₀.realWeights i * extractModeTransition g₀ lamTilde i j = lamTilde i j := by
  rw [mem_transportPolytope_iff] at hlamTilde
  have hq_pos : 0 < q := by
    by_contra hq0; have hq_eq : q = 0 := by omega
    subst hq_eq; have h1 := g₀.isWeightVec_realWeights.sum_eq_one
    have h0 : ∑ i : Fin r, g₀.realWeights i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simpa using (hlamTilde.2.1 i).symm
    linarith
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i j ↦ ?_⟩
  · simp only [extractModeTransition_def, Matrix.of_apply]
    split_ifs with hi0
    · positivity
    · exact div_nonneg (hlamTilde.1 i j) (g₀.isWeightVec_realWeights.nonneg i)
  · simp only [extractModeTransition_def, Matrix.of_apply]
    split_ifs with hi0
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [(Nat.cast_pos.mpr hq_pos).ne']
    · rw [← Finset.sum_div, hlamTilde.2.1 i, div_self hi0]
  · simp only [extractModeTransition_def, Matrix.of_apply]
    split_ifs with hi0
    · rw [hi0, zero_mul]
      have hle := Finset.single_le_sum (fun j' _ ↦ hlamTilde.1 i j') (Finset.mem_univ j)
      linarith [hlamTilde.1 i j, hlamTilde.2.1 i, hi0]
    · exact mul_div_cancel₀ (lamTilde i j) hi0

/-- Canonical terminal `GaussianMixture q n` extracted from any feasible `S` of
`IsStepBilinearFeasible`. -/
def stepTerminalGmm {sys : LinearDynamics N n m} {cost : QuadraticCost N n m} {κ : Fin N → ℝ}
    {g₀ : GaussianMixture r n} {gd : GaussianMixture t n} {S : StepBilinearVars N n m r q t}
    (hS : IsStepBilinearFeasible sys cost κ g₀ gd S) : GaussianMixture q n where
  weights :=
    { weights := Finsupp.equivFunOnFinite.symm fun j ↦ ⟨S.pN j, by
        have hp := mem_transportPolytope_iff.mp hS.1
        rw [← hp.2.2 j]; exact Finset.sum_nonneg fun i _ ↦ hp.1 i j⟩
      nonneg := fun _ ↦ by simp
      total := by
        have hp := mem_transportPolytope_iff.mp hS.1
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, ← NNReal.coe_inj]; push_cast
        change ∑ j : Fin q, S.pN j = 1; simp_rw [← hp.2.2]; rw [Finset.sum_comm]; simp_rw [hp.2.1]
        exact g₀.isWeightVec_realWeights.sum_eq_one }
  means := S.b1.muN
  covs := S.b1.SigmaN
  posSemidef := fun i ↦ (hS.2.2.2.2.1 i ⟨0, gd.r_pos⟩).submatrix Sum.inl

theorem stepTerminalGmm_def {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
    {κ : Fin N → ℝ} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {S : StepBilinearVars N n m r q t} (hS : IsStepBilinearFeasible sys cost κ g₀ gd S) :
    (stepTerminalGmm hS).means = S.b1.muN ∧ (stepTerminalGmm hS).covs = S.b1.SigmaN := ⟨rfl, rfl⟩

@[grind =] theorem stepTerminalGmm_realWeights {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : Fin N → ℝ} {g₀ : GaussianMixture r n}
    {gd : GaussianMixture t n} {S : StepBilinearVars N n m r q t}
    (hS : IsStepBilinearFeasible sys cost κ g₀ gd S) (j : Fin q) :
    (stepTerminalGmm hS).realWeights j = S.pN j := by
  rw [GaussianMixture.realWeights_apply]; rfl

@[simp, grind =] theorem stepTerminalGmm_means {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : Fin N → ℝ} {g₀ : GaussianMixture r n}
    {gd : GaussianMixture t n} {S : StepBilinearVars N n m r q t}
    (hS : IsStepBilinearFeasible sys cost κ g₀ gd S) :
    (stepTerminalGmm hS).means = S.b1.muN := by rfl

@[simp, grind =] theorem stepTerminalGmm_covs {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : Fin N → ℝ} {g₀ : GaussianMixture r n}
    {gd : GaussianMixture t n} {S : StepBilinearVars N n m r q t}
    (hS : IsStepBilinearFeasible sys cost κ g₀ gd S) :
    (stepTerminalGmm hS).covs = S.b1.SigmaN := by rfl

/-- For every feasible `S`, `gmmWassersteinSq (stepTerminalGmm hS) gd ≤ stepBilinearObj S`. -/
theorem gmmWassersteinSq_le_stepBilinearObj {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : Fin N → ℝ} {g₀ : GaussianMixture r n}
    {gd : GaussianMixture t n} {S : StepBilinearVars N n m r q t}
    (hS : IsStepBilinearFeasible sys cost κ g₀ gd S) :
    gmmWassersteinSq (stepTerminalGmm hS) gd ≤ stepBilinearObj S := by
  have hrw : (stepTerminalGmm hS).realWeights = S.pN := funext (stepTerminalGmm_realWeights hS)
  have hbeta : S.beta ∈ transportPolytope (stepTerminalGmm hS).realWeights gd.realWeights := by
    rw [hrw]; exact hS.2.1
  refine (discreteOMTVal_le_of_mem hbeta).trans ?_
  rw [stepBilinearObj_eq_discreteOMTObj, discreteOMTObj_def, discreteOMTObj_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ ((mem_transportPolytope_iff.mp hbeta).1 i j)
  have hleast := isLeast_bures_sdp_epigraph (S.b1.muN i) (gd.means j)
    ((stepTerminalGmm hS).posSemidef i) (gd.posSemidef j)
  simpa using (hleast.2 ⟨S.b1.Ybures i j, hS.2.2.2.2.1 i j, rfl⟩).trans (hS.2.2.2.1 i j)

/-- At any minimizer `S` of `stepBilinearObj` over `IsStepBilinearFeasible`,
`gmmWassersteinSq (stepTerminalGmm hS) gd = stepBilinearObj S`. -/
theorem gmmWassersteinSq_eq_stepBilinearObj_of_isMinOn {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : Fin N → ℝ} {g₀ : GaussianMixture r n}
    {gd : GaussianMixture t n} {S : StepBilinearVars N n m r q t}
    (hS : IsStepBilinearFeasible sys cost κ g₀ gd S)
    (hmin : IsMinOn stepBilinearObj {S' | IsStepBilinearFeasible sys cost κ g₀ gd S'} S) :
    gmmWassersteinSq (stepTerminalGmm hS) gd = stepBilinearObj S := by
  refine le_antisymm (gmmWassersteinSq_le_stepBilinearObj hS) ?_
  let gN := stepTerminalGmm hS
  have hrw : gN.realWeights = S.pN := funext (stepTerminalGmm_realWeights hS)
  obtain ⟨beta', hbeta', -, hval_beta'⟩ := exists_isMinOn_gmmWassersteinSq gN gd
  choose Ybures' hYbures'_psd hYbures'_eq using fun (i : Fin q) (j : Fin t) ↦
    (isLeast_bures_sdp_epigraph (S.b1.muN i) (gd.means j) (gN.posSemidef i) (gd.posSemidef j)).1
  let S' : StepBilinearVars N n m r q t :=
    { b1 := { S.b1 with T := gmmCostMatrix gN gd, Ybures := Ybures' }
      lamTilde := S.lamTilde, beta := beta', pN := S.pN }
  have hS' : IsStepBilinearFeasible sys cost κ g₀ gd S' := by
    rcases hS with ⟨h1, _, h3, _, _, h6, h7, h8, h9⟩
    have hbeta'' : beta' ∈ transportPolytope S.pN gd.realWeights := by rwa [← hrw]
    exact ⟨h1, hbeta'', h3, fun i j ↦ le_of_eq (hYbures'_eq i j),
      hYbures'_psd, h6, h7, h8, h9⟩
  exact (hmin hS').trans_eq (by rw [stepBilinearObj_eq_discreteOMTObj, hval_beta'])

end TerminalExtraction

end Papers.arxiv_2501_02866

end
end
