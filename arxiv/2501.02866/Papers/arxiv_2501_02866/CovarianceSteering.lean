module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_02866.DensitySteering
public import Papers.arxiv_2501_02866.SdpLemmas

import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Probability.Distributions.Gaussian.Fernique
/-!
# Optimal Gaussian Mean and Covariance Steering for Linear Systems
Formalization of Section 3 (Problem 5, Gaussian decoupling, Propositions 1–2, Corollary 1, and
Remark 2) and Section 5.D stage-cost expectations of Balci and Bakolas, *Constrained Multi-Modal
Density Control of Linear Systems via Covariance Steering Theory* (`arXiv:2501.02866v1`) under
standard Lean axioms.
## Main declarations
- **Affine policies and Gaussian decoupling**: `affineFeedbackKernel`,
  `memLp_two_jointPolicyMeasure_affineFeedbackKernel`, `terminalStateLaw_affineFeedbackKernel`,
  `isGaussianCovSteeringFeasible_affineFeedbackKernel_iff`, `meanSteeringObj`, `covSteeringObj`,
  `expectedTotalCost_affineFeedbackKernel`, `stepExpectedAffineCost`,
  `expectedStepCost_affineFeedbackKernel`, `expectedTerminalCost_affineFeedbackKernel`,
  `meanSteeringObj_add_covSteeringObj_eq_terminal_add_sum`.
- **Optimal mean steering**: `meanCovWeightMat`, `meanSteeringFeasible`, `optMeanDual`,
  `optMeanControl`, `optMeanVal`, `isLeast_meanSteeringObj`, `existsUnique_meanSteeringObj`,
  `continuous_optMeanVal`, `convexOn_optMeanVal`.
- **Optimal covariance steering and SDP**: `IsNullSpaceBasis`, `exists_isNullSpaceBasis`,
  `nullProjMat`, `mul_inv_transpose_eq_nullProjMat`, `theta1Mat`–`theta8Mat`, `zCovMat`, `omegaMat`,
  `optCovVal`, `covSteeringFeasible`, `covParticularGain`, `optCovGainOfOrthogonal`,
  `optCovGain_mem_and_isMinOn_of_svd`, `isLeast_covSteeringObj`, `covSteeringSdpObj`,
  `isLeast_covSteeringSdpObj`, `sInf_covSteeringSdpObj`, `convexOn_optCovVal`,
  `isLeast_expectedTotalCost_affineFeedbackKernel`, `optCovGainOfOrthogonal_of_Q_eq_zero`,
  `omegaMat_of_Q_eq_zero`.
## Source correspondence
- `\label{prob:covariance-steering}`, `\eqref{eq:Gaussian-Cov-Steer-Finite-Dim}`,
  `\eqref{eq:Gaussian-CS-constr-mean}`, `\eqref{eq:Gaussian-CS-constr-cov}`,
  `\eqref{eq:h_func_def}`: `affineFeedbackKernel`, `terminalStateLaw_affineFeedbackKernel`,
  `isGaussianCovSteeringFeasible_affineFeedbackKernel_iff`,
  `expectedTotalCost_affineFeedbackKernel`, `stepExpectedAffineCost`,
  `expectedStepCost_affineFeedbackKernel`, `isLeast_expectedTotalCost_affineFeedbackKernel`.
- `\eqref{eq:Mean-Steering-Problem}`,
  `\eqref{eq:optimal-mean-steer-expr1}`: `meanSteeringObj`, `meanCovWeightMat`, `optMeanDual`,
  `optMeanControl`, `optMeanVal`, `isLeast_meanSteeringObj`, `existsUnique_meanSteeringObj`,
  `convexOn_optMeanVal`.
- `\eqref{eq:Cov-Steering-Problem}`,
  `\eqref{eq:omega-def}`, `\eqref{eq:optimal-cov-steer-expr1}`: `covSteeringObj`,
  `IsNullSpaceBasis`, `exists_isNullSpaceBasis`, `nullProjMat`, `mul_inv_transpose_eq_nullProjMat`,
  `theta1Mat`–`theta5Mat`, `zCovMat`, `omegaMat`, `optCovVal`, `optCovGainOfOrthogonal`,
  `optCovGain_mem_and_isMinOn_of_svd`, `isLeast_covSteeringObj`.
- `\label{corrolary:alternative-cov-steer-expr}`, `\eqref{eq:alternative-cov-steer-expr}`, Remark 2:
  `theta6Mat`–`theta8Mat`, `covSteeringSdpObj`, `isLeast_covSteeringSdpObj`, `convexOn_optCovVal`,
  `optCovGainOfOrthogonal_of_Q_eq_zero`, `omegaMat_of_Q_eq_zero`.
## Formalization notes
- Minor matrix-transpose slips in `arXiv:2501.02866v1` are resolved using the dimensionally unique
  expressions elsewhere in the same section: lines 361/491 write $\mathbf{R} + \mathbf{H_u}
  \mathbf{Q} \mathbf{H_u}^\top$ for $M = \mathbf{R} + \mathbf{H_u}^\top \mathbf{Q} \mathbf{H_u}$
  (line 396, `meanCovWeightMat`); line 491 omits the transpose on $\Theta_5$ in $\Theta_8$ present
  in `\eqref{eq:omega-def}` (`theta8Mat`); line 799 omits the transpose on the second
  $\mathbf{G}_{i,j}$ in `\eqref{eq:h_func_def}` (`stepExpectedAffineCost`).
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace MatrixOrder ComplexOrder
namespace Papers.arxiv_2501_02866
/-! ### Local Euclidean and Matrix Trace Helpers -/
section LocalHelpers
@[fun_prop] private lemma continuous_toEuclideanLin {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ) : Continuous A.toEuclideanLin :=
  have := Fintype.ofFinite ι; A.toEuclideanLin.toContinuousLinearMap.continuous
private lemma toEuclideanLin_add {ι κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ κ) : (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x :=
  by rw [toEuclideanLin, map_add, LinearMap.add_apply]
private lemma toEuclideanLin_mul {ι κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ]
    [DecidableEq τ] (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) (x : EuclideanSpace ℝ τ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [toLpLin_mul 2 2 2, LinearMap.comp_apply]
private lemma inner_toEuclideanLin_left {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]
private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪x, W.toEuclideanLin y⟫_ℝ = ⟪W.toEuclideanLin x, y⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_left, hW.eq, real_inner_comm]
private lemma weightedNormSq_add_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) (x y : EuclideanSpace ℝ ι) : weightedNormSq W (x + y) =
    weightedNormSq W x + 2 * ⟪y, W.toEuclideanLin x⟫_ℝ + weightedNormSq W y := by
  rw [weightedNormSq_def, weightedNormSq_def, weightedNormSq_def, map_add, inner_add_left,
    inner_add_right, inner_add_right, inner_toEuclideanLin_symm hW x y,
    real_inner_comm (W.toEuclideanLin x) y]; ring
private lemma integrable_weightedNormSq_of_memLp {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) {f : α → EuclideanSpace ℝ ι} (hf : MemLp f 2 ν) :
    Integrable (fun z ↦ weightedNormSq W (f z)) ν := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := W.toEuclideanLin.toContinuousLinearMap
  refine Integrable.mono' ((hf.integrable_norm_pow two_ne_zero).const_mul ‖T‖)
    ((continuous_weightedNormSq W).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  calc ‖weightedNormSq W (f z)‖ = |⟪f z, T (f z)⟫_ℝ| := rfl
    _ ≤ ‖f z‖ * (‖T‖ * ‖f z‖) := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm (f z)) (norm_nonneg _))
    _ = ‖T‖ * ‖f z‖ ^ 2 := by ring
private lemma trace_quad_add {ι κ : Type*} [Fintype ι] [Fintype κ] {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) {S : Matrix κ κ ℝ} (hS : S.IsSymm) (X Y : Matrix ι κ ℝ) :
    (W * (X + Y) * S * (X + Y)ᵀ).trace =
      (W * X * S * Xᵀ).trace + (W * Y * S * Yᵀ).trace + 2 * (Yᵀ * W * X * S).trace := by
  have hexp : W * (X + Y) * S * (X + Y)ᵀ =
      W * X * S * Xᵀ + W * Y * S * Yᵀ + W * X * S * Yᵀ + W * Y * S * Xᵀ := by
    simp only [transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  have hc1 : (W * X * S * Yᵀ).trace = (Yᵀ * W * X * S).trace := by
    rw [trace_mul_comm (W * X * S) Yᵀ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hc2 : (W * Y * S * Xᵀ).trace = (Yᵀ * W * X * S).trace := by
    have ht : (W * Y * S * Xᵀ)ᵀ = (X * S) * (Yᵀ * W) := by
      simp only [transpose_mul, transpose_transpose, hW.eq, hS.eq, Matrix.mul_assoc]
    rw [← trace_transpose (W * Y * S * Xᵀ), ht, trace_mul_comm (X * S) (Yᵀ * W), ← Matrix.mul_assoc]
  rw [hexp, trace_add, trace_add, trace_add, hc1, hc2]; ring
private lemma trace_mul_add_gram {ι κ : Type*} [Fintype ι] [Fintype κ] {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) (X Y : Matrix ι κ ℝ) : (W * (X + Y) * (X + Y)ᵀ).trace =
    (W * (X * Xᵀ)).trace + (W * (Y * Yᵀ)).trace + 2 * (Yᵀ * W * X).trace := by
  classical
  simpa only [Matrix.mul_one, Matrix.mul_assoc] using trace_quad_add hW isSymm_one X Y
private lemma trace_mul_sub_gram {ι κ : Type*} [Fintype ι] [Fintype κ] {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) (X Y : Matrix ι κ ℝ) : (W * (X - Y) * (X - Y)ᵀ).trace =
    (W * (X * Xᵀ)).trace + (W * (Y * Yᵀ)).trace - 2 * (Yᵀ * W * X).trace := by
  have h := trace_mul_add_gram hW X (-Y)
  simp only [← sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_mul, transpose_neg, neg_neg,
    trace_neg] at h; linarith
private lemma trace_quad_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (X : Matrix ι κ ℝ) :
    0 ≤ (W * X * S * Xᵀ).trace := by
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
end LocalHelpers
/-! ### 1. Initial-State Affine Feedback Policies and Gaussian Expectation Decoupling -/
section AffineFeedback
variable {N n m : ℕ}
/-- Continuity of the initial-state affine feedback map `x₀ ↦ uBar + L.toEuclideanLin (x₀ - μ₀)`. -/
@[fun_prop] theorem continuous_affineFeedbackMap (μ₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦ uBar + L.toEuclideanLin (x₀ - μ₀)) := by
  fun_prop
/-- Deterministic initial-state affine feedback policy kernel at
$\bar{\mathbf{U}} + \mathbf{L}(x_0 - \mu_0)$. -/
def affineFeedbackKernel (μ₀ : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin N × Fin m))
    (L : Matrix (Fin N × Fin m) (Fin n) ℝ) : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin N × Fin m)) :=
  ProbabilityTheory.Kernel.deterministic (fun x₀ ↦ uBar + L.toEuclideanLin (x₀ - μ₀))
    (continuous_affineFeedbackMap μ₀ uBar L).measurable
theorem affineFeedbackKernel_def (μ₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    affineFeedbackKernel μ₀ uBar L = ProbabilityTheory.Kernel.deterministic
      (fun x₀ ↦ uBar + L.toEuclideanLin (x₀ - μ₀))
      (continuous_affineFeedbackMap μ₀ uBar L).measurable := rfl
@[simp, grind =] theorem affineFeedbackKernel_apply (μ₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    affineFeedbackKernel μ₀ uBar L x₀ = Measure.dirac (uBar + L.toEuclideanLin (x₀ - μ₀)) :=
  ProbabilityTheory.Kernel.deterministic_apply _ x₀
/-- Every `affineFeedbackKernel` is a Markov policy kernel. -/
instance instIsMarkovKernelAffineFeedbackKernel (μ₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    ProbabilityTheory.IsMarkovKernel (affineFeedbackKernel μ₀ uBar L) := by
  rw [affineFeedbackKernel_def]; infer_instance
/-- Pushforward characterization of `jointPolicyMeasure` under `affineFeedbackKernel`. -/
theorem jointPolicyMeasure_affineFeedbackKernel (ν : Measure (EuclideanSpace ℝ (Fin n))) [SFinite ν]
    (μ₀ : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin N × Fin m))
    (L : Matrix (Fin N × Fin m) (Fin n) ℝ) : jointPolicyMeasure ν (affineFeedbackKernel μ₀ uBar L) =
    ν.map (fun x₀ ↦ (x₀, uBar + L.toEuclideanLin (x₀ - μ₀))) := by
  let g := fun x₀ : EuclideanSpace ℝ (Fin n) ↦ (x₀, uBar + L.toEuclideanLin (x₀ - μ₀))
  have hg : Measurable g :=
    (continuous_id.prodMk (continuous_affineFeedbackMap μ₀ uBar L)).measurable
  ext s hs; rw [jointPolicyMeasure_def, Measure.compProd_apply hs, Measure.map_apply hg hs]
  simp_rw [affineFeedbackKernel_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
  exact lintegral_indicator_one (hg hs)
/-- Finite second joint moment `MemLp id 2` for Gaussian `ν` and `affineFeedbackKernel`. -/
theorem memLp_two_jointPolicyMeasure_affineFeedbackKernel (μ₀' : EuclideanSpace ℝ (Fin n))
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (μ₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) : MemLp id 2
    (jointPolicyMeasure (multivariateGaussian μ₀' S₀) (affineFeedbackKernel μ₀ uBar L)) := by
  let g := fun x₀ : EuclideanSpace ℝ (Fin n) ↦ (x₀, uBar + L.toEuclideanLin (x₀ - μ₀))
  have hg : Continuous g := continuous_id.prodMk (continuous_affineFeedbackMap μ₀ uBar L)
  rw [jointPolicyMeasure_affineFeedbackKernel,
    memLp_map_measure_iff aestronglyMeasurable_id hg.measurable.aemeasurable]
  let T := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
    L.toEuclideanLin.toContinuousLinearMap
  have hg_eq : (id ∘ g) = fun x₀ ↦ (0, uBar - L.toEuclideanLin μ₀) + T x₀ := by
    ext x₀ i <;> simp [g, T, map_sub]; abel
  rw [hg_eq]; exact (memLp_const _).add (T.comp_memLp' IsGaussian.memLp_two_id)
/-- Exact Gaussian pushforward of the terminal state law under `affineFeedbackKernel`. -/
theorem terminalStateLaw_affineFeedbackKernel (sys : LinearDynamics N n m)
    (μ₀ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    terminalStateLaw sys (multivariateGaussian μ₀ S₀) (affineFeedbackKernel μ₀ uBar L) =
      multivariateGaussian
        ((stateTransition sys N 0).toEuclideanLin μ₀ + (bnMat sys).toEuclideanLin uBar)
        ((stateTransition sys N 0 + bnMat sys * L) * S₀ *
          (stateTransition sys N 0 + bnMat sys * L)ᵀ) := by
  let H := stateTransition sys N 0 + bnMat sys * L
  let c := (bnMat sys).toEuclideanLin uBar - (bnMat sys * L).toEuclideanLin μ₀
  have hg : Measurable (fun x₀ : EuclideanSpace ℝ (Fin n) ↦
      (x₀, uBar + L.toEuclideanLin (x₀ - μ₀))) := by fun_prop
  have hf : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
      (stateTransition sys N 0).toEuclideanLin p.1 + (bnMat sys).toEuclideanLin p.2) := by fun_prop
  rw [stateLawAt_last_eq, jointPolicyMeasure_affineFeedbackKernel, Measure.map_map hf hg]
  have hcomp : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
        (stateTransition sys N 0).toEuclideanLin p.1 + (bnMat sys).toEuclideanLin p.2) ∘
      fun x₀ ↦ (x₀, uBar + L.toEuclideanLin (x₀ - μ₀))) = fun x₀ ↦ H.toEuclideanLin x₀ + c := by
    ext x₀ i; simp only [Function.comp_apply, H, c]
    rw [map_add, ← toEuclideanLin_mul (bnMat sys) L, map_sub, toEuclideanLin_add]; abel_nf
  rw [hcomp, TauCeti.Probability.map_affine_multivariateGaussian μ₀ hS₀ H c]
  congr 1; dsimp only [H, c]; rw [toEuclideanLin_add]; abel
private lemma multivariateGaussian_eq_iff {μ₁ μ₂ : EuclideanSpace ℝ (Fin n)}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    multivariateGaussian μ₁ S₁ = multivariateGaussian μ₂ S₂ ↔ μ₁ = μ₂ ∧ S₁ = S₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hμ, hS⟩ ↦ by rw [hμ, hS]⟩
  · ext i; rw [← TauCeti.Probability.integral_eval_multivariateGaussian μ₁ S₁ i, h,
      TauCeti.Probability.integral_eval_multivariateGaussian]
  · rw [← TauCeti.Probability.covMatrix_multivariateGaussian μ₁ hS₁, h,
      TauCeti.Probability.covMatrix_multivariateGaussian μ₂ hS₂]
/-- Exact characterization of `IsGaussianCovSteeringFeasible` for `affineFeedbackKernel`. -/
theorem isGaussianCovSteeringFeasible_affineFeedbackKernel_iff (sys : LinearDynamics N n m)
    (μ₀ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (μd : EuclideanSpace ℝ (Fin n)) {Sd : Matrix (Fin n) (Fin n) ℝ} (hSd : Sd.PosSemidef)
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    IsGaussianCovSteeringFeasible sys μ₀ S₀ μd Sd (affineFeedbackKernel μ₀ uBar L) ↔
      μd = (stateTransition sys N 0).toEuclideanLin μ₀ + (bnMat sys).toEuclideanLin uBar ∧
      Sd = (stateTransition sys N 0 + bnMat sys * L) * S₀ *
        (stateTransition sys N 0 + bnMat sys * L)ᵀ := by
  have hH : ((stateTransition sys N 0 + bnMat sys * L) * S₀ *
      (stateTransition sys N 0 + bnMat sys * L)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hS₀.mul_mul_conjTranspose_same (stateTransition sys N 0 + bnMat sys * L)
  rw [isGaussianCovSteeringFeasible_iff, terminalStateLaw_affineFeedbackKernel sys μ₀ hS₀ uBar L,
    multivariateGaussian_eq_iff hH hSd]
  exact ⟨fun ⟨_, _, hμ, hS⟩ ↦ ⟨hμ.symm, hS.symm⟩, fun ⟨hμ, hS⟩ ↦
    ⟨inferInstance, memLp_two_jointPolicyMeasure_affineFeedbackKernel μ₀ S₀ μ₀ uBar L, hμ.symm,
      hS.symm⟩⟩
private lemma integral_weightedNormSq_affine_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W.IsSymm) (μ₀ : EuclideanSpace ℝ (Fin n))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) (c : EuclideanSpace ℝ ι)
    (A : Matrix ι (Fin n) ℝ) :
    ∫ x₀, weightedNormSq W (c + A.toEuclideanLin (x₀ - μ₀)) ∂multivariateGaussian μ₀ S₀ =
      weightedNormSq W c + (W * A * S₀ * Aᵀ).trace := by
  let ν := stdGaussian (EuclideanSpace ℝ (Fin n)); let B : Matrix ι (Fin n) ℝ := A * CFC.sqrt S₀
  have hmap1 : multivariateGaussian μ₀ S₀ =
      ν.map (fun g ↦ (CFC.sqrt S₀).toEuclideanLin g + μ₀) := by
    have h0 := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S₀
    have h1 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hS₀ (1 : Matrix (Fin n) (Fin n) ℝ) μ₀
    simp only [map_zero, zero_add, Matrix.one_mul, transpose_one, Matrix.mul_one] at h1
    have hf1 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x + μ₀) := by fun_prop
    rw [← h1, h0, Measure.map_map hf1 (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)).continuous.measurable]
    congr 1; ext g i; simp
  have hmeas_aff : Measurable (fun g ↦ (CFC.sqrt S₀).toEuclideanLin g + μ₀) := by fun_prop
  have hf_meas : AEStronglyMeasurable (fun x₀ ↦ weightedNormSq W (c + A.toEuclideanLin (x₀ - μ₀)))
      (multivariateGaussian μ₀ S₀) := Continuous.aestronglyMeasurable (by fun_prop)
  rw [hmap1] at hf_meas ⊢; rw [integral_map hmeas_aff.aemeasurable hf_meas]
  let Llin := (innerSL ℝ (W.toEuclideanLin c)).comp B.toEuclideanLin.toContinuousLinearMap
  let f1 : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ weightedNormSq W c
  let f2 : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ 2 * Llin g
  let f3 : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ ⟪g, (Bᵀ * W * B).toEuclideanLin g⟫_ℝ
  have hfun : (fun g ↦ weightedNormSq W
        (c + A.toEuclideanLin ((CFC.sqrt S₀).toEuclideanLin g + μ₀ - μ₀))) =
      fun g ↦ (f1 + f2) g + f3 g := by
    ext g; dsimp only [Pi.add_apply, f1, f2, f3, Llin]
    rw [add_sub_cancel_right, ← toEuclideanLin_mul A (CFC.sqrt S₀),
      weightedNormSq_add_symm hW c (B.toEuclideanLin g)]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      innerSL_apply_apply, real_inner_comm (W.toEuclideanLin c)]
    congr 1; rw [weightedNormSq_def, inner_toEuclideanLin_left, ← toEuclideanLin_mul Bᵀ W,
      ← toEuclideanLin_mul (Bᵀ * W) B]
  have hint2 : Integrable f2 ν :=
    ((Llin.comp_memLp' IsGaussian.memLp_two_id).integrable one_le_two).const_mul 2
  have hint3 : Integrable f3 ν := integrable_weightedNormSq_of_memLp _ IsGaussian.memLp_two_id
  rw [hfun, integral_add ((integrable_const _).add hint2) hint3]
  dsimp only [Pi.add_apply]; rw [integral_add (integrable_const _) hint2]
  rw [integral_const, probReal_univ, one_smul]
  have hmean : ∫ g, g ∂ν = 0 := by
    have hstd := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt
      (1 : Matrix (Fin n) (Fin n) ℝ)
    have hid1 : (⇑(toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))) = id := by ext g i; simp
    rw [CFC.sqrt_one, hid1, Measure.map_id] at hstd; dsimp only [ν]; rw [← hstd]
    exact TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
      (X := id) (P := multivariateGaussian 0 1) ⟨aemeasurable_id, Measure.map_id⟩
  have hval2 : ∫ g, f2 g ∂ν = 0 := by
    dsimp only [f2]; rw [integral_const_mul]
    change 2 * ∫ g, Llin (id g) ∂ν = 0
    rw [Llin.integral_comp_comm ((IsGaussian.memLp_two_id (μ := ν)).integrable one_le_two)]
    dsimp only [id_eq]; rw [hmean, map_zero, mul_zero]
  have hval3 : ∫ g, f3 g ∂ν = (W * A * S₀ * Aᵀ).trace := by
    dsimp only [f3, ν]; rw [ProbabilityTheory.integral_quadraticForm_stdGaussian,
      Matrix.mul_assoc Bᵀ W B, trace_mul_comm Bᵀ (W * B), ← Matrix.mul_assoc]
    simp only [B, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt S₀), PosSemidef.sqrt_mul_transpose_sqrt hS₀]
  rw [hval2, hval3, add_zero]
private lemma integrable_weightedNormSq_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (μ₀ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ ι) (A : Matrix ι (Fin n) ℝ) :
    Integrable (fun x₀ ↦ weightedNormSq W (c + A.toEuclideanLin (x₀ - μ₀)))
      (multivariateGaussian μ₀ S₀) :=
  integrable_weightedNormSq_of_memLp W ((memLp_const c).add
    (A.toEuclideanLin.toContinuousLinearMap.comp_memLp'
      (IsGaussian.memLp_two_id.sub (memLp_const μ₀))))
private lemma integral_jointPolicyMeasure_affineFeedbackKernel (μ₀ : EuclideanSpace ℝ (Fin n))
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (uBar : EuclideanSpace ℝ (Fin N × Fin m))
    (L : Matrix (Fin N × Fin m) (Fin n) ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) → ℝ}
    (hf : Integrable f (jointPolicyMeasure (multivariateGaussian μ₀ S₀)
      (affineFeedbackKernel μ₀ uBar L))) :
    ∫ p, f p ∂jointPolicyMeasure (multivariateGaussian μ₀ S₀) (affineFeedbackKernel μ₀ uBar L) =
      ∫ x₀, f (x₀, uBar + L.toEuclideanLin (x₀ - μ₀)) ∂multivariateGaussian μ₀ S₀ := by
  have hg : Measurable (fun x₀ ↦ (x₀, uBar + L.toEuclideanLin (x₀ - μ₀))) := by fun_prop
  rw [jointPolicyMeasure_affineFeedbackKernel] at hf ⊢
  exact integral_map hg.aemeasurable hf.aestronglyMeasurable
section AffineCostAPI
variable (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
/-- Finite-dimensional mean steering objective $J_{\mathrm{mean}}(\bar{\mathbf{U}}; \mu_0)$. -/
def meanSteeringObj (μ₀ : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin N × Fin m)) : ℝ :=
  weightedNormSq (rStack cost) uBar + weightedNormSq (qStack cost)
    ((gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin uBar - xRefStack cost)
theorem meanSteeringObj_def (μ₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) : meanSteeringObj sys cost μ₀ uBar =
    weightedNormSq (rStack cost) uBar + weightedNormSq (qStack cost)
      ((gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin uBar - xRefStack cost) := rfl
/-- Nonnegativity of `meanSteeringObj`. -/
theorem meanSteeringObj_nonneg (μ₀ : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) : 0 ≤ meanSteeringObj sys cost μ₀ uBar :=
  add_nonneg (weightedNormSq_nonneg (posDef_rStack cost).posSemidef uBar)
    (weightedNormSq_nonneg (posSemidef_qStack cost) _)
/-- Finite-dimensional covariance steering objective $J_{\mathrm{cov}}(\mathbf{L}; \Sigma_0)$. -/
def covSteeringObj (S₀ : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) : ℝ :=
  (rStack cost * L * S₀ * Lᵀ).trace +
    (qStack cost * (gammaMat sys + huMat sys * L) * S₀ * (gammaMat sys + huMat sys * L)ᵀ).trace
theorem covSteeringObj_def (S₀ : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    covSteeringObj sys cost S₀ L = (rStack cost * L * S₀ * Lᵀ).trace +
      (qStack cost * (gammaMat sys + huMat sys * L) * S₀ * (gammaMat sys + huMat sys * L)ᵀ).trace :=
  rfl
/-- Expected stage quadratic cost $h_k(\bar{\mathbf{U}}, \mathbf{L}; \mu_0, \Sigma_0)$ at `k`. -/
def stepExpectedAffineCost (k : Fin N) (μ₀ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n)
    ℝ) (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) : ℝ :=
  let G := gammaMat sys + huMat sys * L
  weightedNormSq (cost.R k) ((projControl N m k).toEuclideanLin uBar) +
    (cost.R k * projControl N m k * L * S₀ * Lᵀ * (projControl N m k)ᵀ).trace +
    weightedNormSq (cost.Q k.castSucc) ((projState N n k.castSucc).toEuclideanLin
      ((gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin uBar) - cost.xRef k.castSucc) +
    (cost.Q k.castSucc * projState N n k.castSucc * G * S₀ * Gᵀ * (projState N n k.castSucc)ᵀ).trace
theorem stepExpectedAffineCost_def (k : Fin N) (μ₀ : EuclideanSpace ℝ (Fin n))
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (uBar : EuclideanSpace ℝ (Fin N × Fin m))
    (L : Matrix (Fin N × Fin m) (Fin n) ℝ) : stepExpectedAffineCost sys cost k μ₀ S₀ uBar L =
      let G := gammaMat sys + huMat sys * L
      weightedNormSq (cost.R k) ((projControl N m k).toEuclideanLin uBar) +
        (cost.R k * projControl N m k * L * S₀ * Lᵀ * (projControl N m k)ᵀ).trace +
        weightedNormSq (cost.Q k.castSucc) ((projState N n k.castSucc).toEuclideanLin
          ((gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin uBar) -
            cost.xRef k.castSucc) +
        (cost.Q k.castSucc * projState N n k.castSucc * G * S₀ * Gᵀ *
          (projState N n k.castSucc)ᵀ).trace := rfl
/-- Exact Gaussian expectation decoupling identity under `affineFeedbackKernel`. -/
theorem expectedTotalCost_affineFeedbackKernel (μ₀ : EuclideanSpace ℝ (Fin n))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    expectedTotalCost sys cost (multivariateGaussian μ₀ S₀) (affineFeedbackKernel μ₀ uBar L) =
      meanSteeringObj sys cost μ₀ uBar + covSteeringObj sys cost S₀ L := by
  rw [expectedTotalCost_def, integral_jointPolicyMeasure_affineFeedbackKernel μ₀ S₀ uBar L
    (integrable_totalCost_of_memLp_two sys cost _ _
      (memLp_two_jointPolicyMeasure_affineFeedbackKernel μ₀ S₀ μ₀ uBar L))]
  let cX := (gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin uBar - xRefStack cost
  let G := gammaMat sys + huMat sys * L
  have hfun : (fun x₀ ↦
        totalCost cost (stateTraj sys x₀ (unstackControl (uBar + L.toEuclideanLin (x₀ - μ₀))))
          (unstackControl (uBar + L.toEuclideanLin (x₀ - μ₀)))) =
      fun x₀ ↦ weightedNormSq (rStack cost) (uBar + L.toEuclideanLin (x₀ - μ₀)) +
        weightedNormSq (qStack cost) (cX + G.toEuclideanLin (x₀ - μ₀)) := by
    ext x₀; rw [totalCost_eq_stacked, stackState_stateTraj, stackControl_unstackControl]
    congr 2; dsimp only [cX, G]
    rw [map_add, ← toEuclideanLin_mul (huMat sys) L, toEuclideanLin_add, map_sub, map_sub]; abel
  rw [hfun, integral_add (integrable_weightedNormSq_affine (rStack cost) μ₀ S₀ uBar L)
      (integrable_weightedNormSq_affine (qStack cost) μ₀ S₀ cX G),
    integral_weightedNormSq_affine_multivariateGaussian (isSymm_rStack cost) μ₀ hS₀ uBar L,
    integral_weightedNormSq_affine_multivariateGaussian (isSymm_qStack cost) μ₀ hS₀ cX G,
    meanSteeringObj_def, covSteeringObj_def]; dsimp only [cX, G]; ring
/-- Exact stage-cost expectation formula under `affineFeedbackKernel`. -/
theorem expectedStepCost_affineFeedbackKernel (k : Fin N) (μ₀ : EuclideanSpace ℝ (Fin n))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    expectedStepCost sys cost (multivariateGaussian μ₀ S₀) (affineFeedbackKernel μ₀ uBar L) k =
      stepExpectedAffineCost sys cost k μ₀ S₀ uBar L := by
  rw [expectedStepCost_def, integral_jointPolicyMeasure_affineFeedbackKernel μ₀ S₀ uBar L
    (integrable_stepCost_of_memLp_two sys cost _ _
      (memLp_two_jointPolicyMeasure_affineFeedbackKernel μ₀ S₀ μ₀ uBar L) k)]
  let cU := (projControl N m k).toEuclideanLin uBar; let AU := projControl N m k * L
  let G := gammaMat sys + huMat sys * L; let AX := projState N n k.castSucc * G
  let cX := (projState N n k.castSucc).toEuclideanLin
    ((gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin uBar) - cost.xRef k.castSucc
  have hfun : (fun x₀ ↦ stepCost cost k
        (stateTraj sys x₀ (unstackControl (uBar + L.toEuclideanLin (x₀ - μ₀))) k.castSucc)
        (unstackControl (uBar + L.toEuclideanLin (x₀ - μ₀)) k)) =
      fun x₀ ↦ weightedNormSq (cost.R k) (cU + AU.toEuclideanLin (x₀ - μ₀)) +
        weightedNormSq (cost.Q k.castSucc) (cX + AX.toEuclideanLin (x₀ - μ₀)) := by
    ext x₀; rw [stepCost_eq_proj]; congr 1
    · congr 1; dsimp only [cU, AU]; rw [map_add, ← toEuclideanLin_mul (projControl N m k) L]
    · congr 1; dsimp only [cX, AX, G]
      rw [toEuclideanLin_mul (projState N n k.castSucc) (gammaMat sys + huMat sys * L),
        toEuclideanLin_add, map_add (huMat sys).toEuclideanLin, ← toEuclideanLin_mul (huMat sys) L]
      simp only [map_add, map_sub]; abel
  have hR_symm : (cost.R k).IsSymm := isHermitian_iff_isSymm.mp (cost.posDef_R k).isHermitian
  have hQ_symm : (cost.Q k.castSucc).IsSymm :=
    isHermitian_iff_isSymm.mp (cost.posSemidef_Q k.castSucc).isHermitian
  rw [hfun, integral_add (integrable_weightedNormSq_affine (cost.R k) μ₀ S₀ cU AU)
      (integrable_weightedNormSq_affine (cost.Q k.castSucc) μ₀ S₀ cX AX),
    integral_weightedNormSq_affine_multivariateGaussian hR_symm μ₀ hS₀ cU AU,
    integral_weightedNormSq_affine_multivariateGaussian hQ_symm μ₀ hS₀ cX AX,
    stepExpectedAffineCost_def]
  simp only [cU, AU, cX, AX, G, transpose_mul, Matrix.mul_assoc]; ring
/-- Exact terminal-cost expectation formula under `affineFeedbackKernel`. -/
theorem expectedTerminalCost_affineFeedbackKernel (μ₀ : EuclideanSpace ℝ (Fin n))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    expectedTerminalCost sys cost (multivariateGaussian μ₀ S₀) (affineFeedbackKernel μ₀ uBar L) =
      weightedNormSq (cost.Q (Fin.last N)) ((stateTransition sys N 0).toEuclideanLin μ₀ +
        (bnMat sys).toEuclideanLin uBar - cost.xRef (Fin.last N)) +
      (cost.Q (Fin.last N) * (stateTransition sys N 0 + bnMat sys * L) * S₀ *
        (stateTransition sys N 0 + bnMat sys * L)ᵀ).trace := by
  rw [expectedTerminalCost_def, integral_jointPolicyMeasure_affineFeedbackKernel μ₀ S₀ uBar L
    (integrable_terminalCost_of_memLp_two sys cost _ _
      (memLp_two_jointPolicyMeasure_affineFeedbackKernel μ₀ S₀ μ₀ uBar L))]
  let cN := (stateTransition sys N 0).toEuclideanLin μ₀ +
    (bnMat sys).toEuclideanLin uBar - cost.xRef (Fin.last N)
  let AN := stateTransition sys N 0 + bnMat sys * L
  have hfun : (fun x₀ ↦ terminalCost cost
        (stateTraj sys x₀ (unstackControl (uBar + L.toEuclideanLin (x₀ - μ₀))) (Fin.last N))) =
      fun x₀ ↦ weightedNormSq (cost.Q (Fin.last N)) (cN + AN.toEuclideanLin (x₀ - μ₀)) := by
    ext x₀; rw [terminalCost_def, stateTraj_last, stackControl_unstackControl]; congr 1
    dsimp only [cN, AN]; rw [toEuclideanLin_add, map_add (bnMat sys).toEuclideanLin,
      ← toEuclideanLin_mul (bnMat sys) L]; simp only [map_sub]; abel
  rw [hfun, integral_weightedNormSq_affine_multivariateGaussian
    (isHermitian_iff_isSymm.mp (cost.posSemidef_Q (Fin.last N)).isHermitian) μ₀ hS₀ cN AN]
/-- Stagewise decomposition of `meanSteeringObj + covSteeringObj` into expected terminal cost plus
the sum of `stepExpectedAffineCost`. -/
theorem meanSteeringObj_add_covSteeringObj_eq_terminal_add_sum (μ₀ : EuclideanSpace ℝ (Fin n))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (uBar : EuclideanSpace ℝ (Fin N × Fin m)) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    meanSteeringObj sys cost μ₀ uBar + covSteeringObj sys cost S₀ L =
      expectedTerminalCost sys cost (multivariateGaussian μ₀ S₀) (affineFeedbackKernel μ₀ uBar L) +
      ∑ k : Fin N, stepExpectedAffineCost sys cost k μ₀ S₀ uBar L := by
  rw [← expectedTotalCost_affineFeedbackKernel sys cost μ₀ hS₀ uBar L,
    expectedTotalCost_eq_add_sum sys cost _ _
      (memLp_two_jointPolicyMeasure_affineFeedbackKernel μ₀ S₀ μ₀ uBar L)]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦
    expectedStepCost_affineFeedbackKernel sys cost k μ₀ hS₀ uBar L
end AffineCostAPI
end AffineFeedback
/-! ### 2. Optimal Mean Steering -/
section OptimalMeanSteering
variable {N n m : ℕ}
section MeanDefs
variable (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
/-- Combined Hessian $M = \mathbf{R} + \mathbf{H_u}^\top \mathbf{Q} \mathbf{H_u}$. -/
def meanCovWeightMat : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  rStack cost + (huMat sys)ᵀ * qStack cost * huMat sys
theorem meanCovWeightMat_def : meanCovWeightMat sys cost =
    rStack cost + (huMat sys)ᵀ * qStack cost * huMat sys := rfl
/-- Symmetry of `meanCovWeightMat sys cost`. -/
theorem isSymm_meanCovWeightMat : (meanCovWeightMat sys cost).IsSymm := by
  rw [IsSymm, meanCovWeightMat_def, transpose_add, (isSymm_rStack cost).eq, transpose_mul,
    transpose_mul, transpose_transpose, (isSymm_qStack cost).eq, Matrix.mul_assoc]
/-- Hermitian symmetry of `meanCovWeightMat sys cost`. -/
theorem isHermitian_meanCovWeightMat : (meanCovWeightMat sys cost).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_meanCovWeightMat sys cost)
/-- Strict positive definiteness of `meanCovWeightMat sys cost`. -/
theorem posDef_meanCovWeightMat : (meanCovWeightMat sys cost).PosDef := by
  rw [meanCovWeightMat_def]; refine (posDef_rStack cost).add_posSemidef ?_
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    (posSemidef_qStack cost).mul_mul_conjTranspose_same (huMat sys)ᵀ
/-- Nonsingularity (`IsUnit det`) of `meanCovWeightMat sys cost`. -/
theorem isUnit_det_meanCovWeightMat : IsUnit (meanCovWeightMat sys cost).det :=
  (isUnit_iff_isUnit_det _).mp (posDef_meanCovWeightMat sys cost).isUnit
/-- Strict positive definiteness of `(meanCovWeightMat sys cost)⁻¹`. -/
theorem posDef_inv_meanCovWeightMat : (meanCovWeightMat sys cost)⁻¹.PosDef :=
  (posDef_meanCovWeightMat sys cost).inv
/-- Symmetry of `(meanCovWeightMat sys cost)⁻¹`. -/
theorem isSymm_inv_meanCovWeightMat : (meanCovWeightMat sys cost)⁻¹.IsSymm :=
  isHermitian_iff_isSymm.mp (posDef_inv_meanCovWeightMat sys cost).isHermitian
/-- Affine feasible set $\{\bar{\mathbf{U}} \mid \mu_d = \Phi_{N,0}\mu_0 +
\mathbf{B_N}\bar{\mathbf{U}}\}$. -/
def meanSteeringFeasible (μ₀ μd : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin N × Fin m)) :=
  {uBar | μd = (stateTransition sys N 0).toEuclideanLin μ₀ + (bnMat sys).toEuclideanLin uBar}
theorem meanSteeringFeasible_def (μ₀ μd : EuclideanSpace ℝ (Fin n)) :
    meanSteeringFeasible sys μ₀ μd =
      {uBar | μd = (stateTransition sys N 0).toEuclideanLin μ₀ + (bnMat sys).toEuclideanLin uBar} :=
  rfl
/-- Optimal KKT multiplier $\Lambda^\star(\mu_0, \mu_d)$ for the mean steering problem. -/
def optMeanDual (μ₀ μd : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let M := meanCovWeightMat sys cost; let Y := (gammaMat sys).toEuclideanLin μ₀ - xRefStack cost
  (2 : ℝ) • (bnMat sys * M⁻¹ * (bnMat sys)ᵀ)⁻¹.toEuclideanLin
    ((bnMat sys * M⁻¹ * (huMat sys)ᵀ * qStack cost).toEuclideanLin Y +
      (μd - (stateTransition sys N 0).toEuclideanLin μ₀))
theorem optMeanDual_def (μ₀ μd : EuclideanSpace ℝ (Fin n)) : optMeanDual sys cost μ₀ μd =
    let M := meanCovWeightMat sys cost; let Y := (gammaMat sys).toEuclideanLin μ₀ - xRefStack cost
    (2 : ℝ) • (bnMat sys * M⁻¹ * (bnMat sys)ᵀ)⁻¹.toEuclideanLin
      ((bnMat sys * M⁻¹ * (huMat sys)ᵀ * qStack cost).toEuclideanLin Y +
        (μd - (stateTransition sys N 0).toEuclideanLin μ₀)) := rfl
/-- Optimal feedforward control sequence $\bar{\mathbf{U}}^\star(\mu_0, \mu_d)$. -/
def optMeanControl (μ₀ μd : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin N × Fin m) :=
  let M := meanCovWeightMat sys cost; let Y := (gammaMat sys).toEuclideanLin μ₀ - xRefStack cost
  (1 / 2 : ℝ) • M⁻¹.toEuclideanLin ((bnMat sys)ᵀ.toEuclideanLin (optMeanDual sys cost μ₀ μd) -
    (2 : ℝ) • ((huMat sys)ᵀ * qStack cost).toEuclideanLin Y)
theorem optMeanControl_def (μ₀ μd : EuclideanSpace ℝ (Fin n)) : optMeanControl sys cost μ₀ μd =
    let M := meanCovWeightMat sys cost; let Y := (gammaMat sys).toEuclideanLin μ₀ - xRefStack cost
    (1 / 2 : ℝ) • M⁻¹.toEuclideanLin ((bnMat sys)ᵀ.toEuclideanLin (optMeanDual sys cost μ₀ μd) -
      (2 : ℝ) • ((huMat sys)ᵀ * qStack cost).toEuclideanLin Y) := rfl
/-- Optimal mean steering value $J_{\mathrm{mean}}^\star(\mu_0, \mu_d)$. -/
def optMeanVal (μ₀ μd : EuclideanSpace ℝ (Fin n)) : ℝ :=
  meanSteeringObj sys cost μ₀ (optMeanControl sys cost μ₀ μd)
theorem optMeanVal_def (μ₀ μd : EuclideanSpace ℝ (Fin n)) : optMeanVal sys cost μ₀ μd =
    meanSteeringObj sys cost μ₀ (optMeanControl sys cost μ₀ μd) := rfl
/-- Continuity of `(μ₀, μd) ↦ optMeanDual sys cost μ₀ μd`. -/
@[fun_prop] theorem continuous_optMeanDual :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      optMeanDual sys cost p.1 p.2) := by unfold optMeanDual; fun_prop
/-- Continuity of `(μ₀, μd) ↦ optMeanControl sys cost μ₀ μd`. -/
@[fun_prop] theorem continuous_optMeanControl :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      optMeanControl sys cost p.1 p.2) := by unfold optMeanControl; fun_prop
/-- Continuity of `(μ₀, μd) ↦ optMeanVal sys cost μ₀ μd`. -/
@[fun_prop] theorem continuous_optMeanVal :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      optMeanVal sys cost p.1 p.2) := by unfold optMeanVal meanSteeringObj; fun_prop
end MeanDefs
@[simp, grind =] theorem mem_meanSteeringFeasible_iff {sys : LinearDynamics N n m}
    {μ₀ μd : EuclideanSpace ℝ (Fin n)} {uBar : EuclideanSpace ℝ (Fin N × Fin m)} :
    uBar ∈ meanSteeringFeasible sys μ₀ μd ↔
      μd = (stateTransition sys N 0).toEuclideanLin μ₀ + (bnMat sys).toEuclideanLin uBar := Iff.rfl
/-- Under controllability, $\mathbf{B_N} M^{-1} \mathbf{B_N}^\top$ is strictly positive definite. -/
theorem posDef_bnMat_mul_inv_meanCovWeightMat_mul_transpose {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) :
    (bnMat sys * (meanCovWeightMat sys cost)⁻¹ * (bnMat sys)ᵀ).PosDef := by
  have hMinv := posDef_inv_meanCovWeightMat sys cost
  have hpsd : (bnMat sys * (meanCovWeightMat sys cost)⁻¹ * (bnMat sys)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hMinv.posSemidef.mul_mul_conjTranspose_same (bnMat sys)
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  have hBv : (bnMat sys)ᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <|
    (isControllable_iff_posDef.mp hctrl).mulVec_injective <| by
      rw [← bnMat_mul_transpose, ← mulVec_mulVec, h0, mulVec_zero, mulVec_zero]
  rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simpa only [star_trivial] using hMinv.dotProduct_mulVec_pos hBv
/-- Under controllability, $\mathbf{B_N} M^{-1} \mathbf{B_N}^\top$ has unit determinant. -/
theorem isUnit_det_bnMat_mul_inv_meanCovWeightMat_mul_transpose {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) :
    IsUnit (bnMat sys * (meanCovWeightMat sys cost)⁻¹ * (bnMat sys)ᵀ).det :=
  (isUnit_iff_isUnit_det _).mp
    (posDef_bnMat_mul_inv_meanCovWeightMat_mul_transpose hctrl cost).isUnit
/-- Under controllability, `optMeanControl` satisfies the terminal mean equality constraint. -/
theorem optMeanControl_mem_meanSteeringFeasible {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) (μ₀ μd : EuclideanSpace ℝ (Fin n)) :
    optMeanControl sys cost μ₀ μd ∈ meanSteeringFeasible sys μ₀ μd := by
  have hSB := mul_nonsing_inv (bnMat sys * (meanCovWeightMat sys cost)⁻¹ * (bnMat sys)ᵀ)
    (isUnit_det_bnMat_mul_inv_meanCovWeightMat_mul_transpose hctrl cost)
  rw [mem_meanSteeringFeasible_iff, optMeanControl_def, optMeanDual_def]; dsimp only
  rw [map_smul, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, map_smul,
    ← toEuclideanLin_mul (bnMat sys) (meanCovWeightMat sys cost)⁻¹,
    ← toEuclideanLin_mul (bnMat sys) (meanCovWeightMat sys cost)⁻¹,
    ← toEuclideanLin_mul (bnMat sys * (meanCovWeightMat sys cost)⁻¹) (bnMat sys)ᵀ,
    ← toEuclideanLin_mul (bnMat sys * (meanCovWeightMat sys cost)⁻¹ * (bnMat sys)ᵀ) _, hSB,
    toLpLin_one, LinearMap.id_apply,
    ← toEuclideanLin_mul (bnMat sys * (meanCovWeightMat sys cost)⁻¹) ((huMat sys)ᵀ * qStack cost)]
  simp only [Matrix.mul_assoc]; ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Quadratic completion-of-squares identity for `meanSteeringObj` over `meanSteeringFeasible`. -/
theorem meanSteeringObj_eq_optMeanVal_add_weightedNormSq {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) {μ₀ μd : EuclideanSpace ℝ (Fin n)}
    {uBar : EuclideanSpace ℝ (Fin N × Fin m)} (hu : uBar ∈ meanSteeringFeasible sys μ₀ μd) :
    meanSteeringObj sys cost μ₀ uBar = optMeanVal sys cost μ₀ μd +
      weightedNormSq (meanCovWeightMat sys cost) (uBar - optMeanControl sys cost μ₀ μd) := by
  let uStar := optMeanControl sys cost μ₀ μd; let δ := uBar - uStar
  let M := meanCovWeightMat sys cost; let Y := (gammaMat sys).toEuclideanLin μ₀ - xRefStack cost
  have huStar := mem_meanSteeringFeasible_iff.mp
    (optMeanControl_mem_meanSteeringFeasible hctrl cost μ₀ μd)
  rw [mem_meanSteeringFeasible_iff] at hu
  have hBδ : (bnMat sys).toEuclideanLin δ = 0 := by
    dsimp only [δ]; rw [map_sub]; ext i
    have hi := congrArg (fun v ↦ v.ofLp i) (hu.symm.trans huStar)
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, WithLp.ofLp_zero,
      Pi.zero_apply] at hi ⊢; linarith
  have hM_uStar : M.toEuclideanLin uStar + ((huMat sys)ᵀ * qStack cost).toEuclideanLin Y =
      (1 / 2 : ℝ) • (bnMat sys)ᵀ.toEuclideanLin (optMeanDual sys cost μ₀ μd) := by
    have hMM := mul_nonsing_inv M (isUnit_det_meanCovWeightMat sys cost)
    dsimp only [uStar]; rw [optMeanControl_def]; dsimp only
    rw [map_smul, ← toEuclideanLin_mul M M⁻¹, hMM, toLpLin_one, LinearMap.id_apply, smul_sub,
      smul_smul]; ext p
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have horth : ⟪δ, M.toEuclideanLin uStar + ((huMat sys)ᵀ * qStack cost).toEuclideanLin Y⟫_ℝ = 0 :=
    by rw [hM_uStar, inner_smul_right, ← inner_toEuclideanLin_left, hBδ, inner_zero_left, mul_zero]
  have hu_split : uBar = uStar + δ := by simp [δ]
  have hX_split : (gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin uBar -
      xRefStack cost = (Y + (huMat sys).toEuclideanLin uStar) + (huMat sys).toEuclideanLin δ := by
    rw [hu_split, map_add]; dsimp only [Y]; abel
  have hadjQ : ∀ z, ⟪(huMat sys).toEuclideanLin δ, (qStack cost).toEuclideanLin z⟫_ℝ =
      ⟪δ, ((huMat sys)ᵀ * qStack cost).toEuclideanLin z⟫_ℝ := fun z ↦ by
    rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul (huMat sys)ᵀ (qStack cost)]
  have hQδ : weightedNormSq (qStack cost) ((huMat sys).toEuclideanLin δ) =
      weightedNormSq ((huMat sys)ᵀ * qStack cost * huMat sys) δ := by
    rw [weightedNormSq_def, hadjQ, ← toEuclideanLin_mul ((huMat sys)ᵀ * qStack cost) (huMat sys),
      ← weightedNormSq_def]
  have hMδ : weightedNormSq (rStack cost) δ +
      weightedNormSq ((huMat sys)ᵀ * qStack cost * huMat sys) δ = weightedNormSq M δ := by
    simp only [weightedNormSq_def, M, meanCovWeightMat_def]
    rw [toEuclideanLin_add, inner_add_right]
  have hcross : ⟪δ, (rStack cost).toEuclideanLin uStar⟫_ℝ +
      ⟪(huMat sys).toEuclideanLin δ,
        (qStack cost).toEuclideanLin (Y + (huMat sys).toEuclideanLin uStar)⟫_ℝ =
      ⟪δ, M.toEuclideanLin uStar + ((huMat sys)ᵀ * qStack cost).toEuclideanLin Y⟫_ℝ := by
    rw [hadjQ, map_add, ← toEuclideanLin_mul ((huMat sys)ᵀ * qStack cost) (huMat sys),
      ← inner_add_right]; congr 1; dsimp only [M]
    rw [meanCovWeightMat_def, toEuclideanLin_add]; abel
  have hY_uStar : (gammaMat sys).toEuclideanLin μ₀ + (huMat sys).toEuclideanLin uStar -
      xRefStack cost = Y + (huMat sys).toEuclideanLin uStar := by dsimp only [Y]; abel
  have hR_exp : weightedNormSq (rStack cost) uBar = weightedNormSq (rStack cost) uStar +
      2 * ⟪δ, (rStack cost).toEuclideanLin uStar⟫_ℝ + weightedNormSq (rStack cost) δ := by
    rw [hu_split, weightedNormSq_add_symm (isSymm_rStack cost)]
  rw [meanSteeringObj_def, optMeanVal_def, meanSteeringObj_def, hR_exp, hX_split, hY_uStar,
    weightedNormSq_add_symm (isSymm_qStack cost), hQδ]
  dsimp only [uStar, M, δ] at hMδ hcross horth ⊢
  linarith [hMδ, hcross, horth]
/-- Under controllability, `optMeanVal` is the minimum of `meanSteeringObj` over
`meanSteeringFeasible`. -/
theorem isLeast_meanSteeringObj {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) (μ₀ μd : EuclideanSpace ℝ (Fin n)) :
    IsLeast (meanSteeringObj sys cost μ₀ '' meanSteeringFeasible sys μ₀ μd)
      (optMeanVal sys cost μ₀ μd) := by
  refine ⟨⟨optMeanControl sys cost μ₀ μd,
    optMeanControl_mem_meanSteeringFeasible hctrl cost μ₀ μd, rfl⟩, ?_⟩
  rintro _ ⟨uBar, hu, rfl⟩; rw [meanSteeringObj_eq_optMeanVal_add_weightedNormSq hctrl cost hu]
  linarith [weightedNormSq_nonneg (posDef_meanCovWeightMat sys cost).posSemidef
    (uBar - optMeanControl sys cost μ₀ μd)]
/-- Under controllability, `optMeanControl` is the unique global minimizer of `meanSteeringObj`
over `meanSteeringFeasible`. -/
theorem existsUnique_meanSteeringObj {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) (μ₀ μd : EuclideanSpace ℝ (Fin n)) :
    ∃! uBar : EuclideanSpace ℝ (Fin N × Fin m), uBar ∈ meanSteeringFeasible sys μ₀ μd ∧
      IsMinOn (meanSteeringObj sys cost μ₀) (meanSteeringFeasible sys μ₀ μd) uBar := by
  refine ⟨optMeanControl sys cost μ₀ μd,
    ⟨optMeanControl_mem_meanSteeringFeasible hctrl cost μ₀ μd, fun uBar hu ↦
      (isLeast_meanSteeringObj hctrl cost μ₀ μd).2 ⟨uBar, hu, rfl⟩⟩, fun uBar ⟨hu, hmin⟩ ↦ ?_⟩
  have hle : meanSteeringObj sys cost μ₀ uBar ≤ optMeanVal sys cost μ₀ μd :=
    hmin (optMeanControl_mem_meanSteeringFeasible hctrl cost μ₀ μd)
  rw [meanSteeringObj_eq_optMeanVal_add_weightedNormSq hctrl cost hu] at hle; by_contra hne
  linarith [weightedNormSq_pos (posDef_meanCovWeightMat sys cost) (sub_ne_zero.mpr hne)]
private lemma convexOn_weightedNormSq {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : ConvexOn ℝ Set.univ (weightedNormSq W) := by
  have hsymm : W.IsSymm := isHermitian_iff_isSymm.mp hW.isHermitian
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hdiff : a * weightedNormSq W x + b * weightedNormSq W y -
      weightedNormSq W (a • x + b • y) = a * b * weightedNormSq W (x - y) := by
    have hxy : x - y = x + (-1 : ℝ) • y := by ext i; simp [sub_eq_add_neg]
    rw [weightedNormSq_add_symm hsymm (a • x) (b • y), hxy,
      weightedNormSq_add_symm hsymm x ((-1 : ℝ) • y)]
    simp only [weightedNormSq_def, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    rw [show b = 1 - a by linarith]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (weightedNormSq_nonneg hW (x - y))]
/-- Joint convexity of `(μ₀, μd) ↦ optMeanVal sys cost μ₀ μd`. -/
theorem convexOn_optMeanVal {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) : ConvexOn ℝ Set.univ (fun p :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ optMeanVal sys cost p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  let u₁ := optMeanControl sys cost p₁.1 p₁.2; let u₂ := optMeanControl sys cost p₂.1 p₂.2
  have hu₁ := mem_meanSteeringFeasible_iff.mp
    (optMeanControl_mem_meanSteeringFeasible hctrl cost p₁.1 p₁.2)
  have hu₂ := mem_meanSteeringFeasible_iff.mp
    (optMeanControl_mem_meanSteeringFeasible hctrl cost p₂.1 p₂.2)
  have hfeas : a • u₁ + b • u₂ ∈
      meanSteeringFeasible sys (a • p₁.1 + b • p₂.1) (a • p₁.2 + b • p₂.2) := by
    rw [mem_meanSteeringFeasible_iff, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      hu₁, hu₂, smul_add, smul_add]; dsimp only [u₁, u₂]; abel
  have hmin := (isLeast_meanSteeringObj hctrl cost (a • p₁.1 + b • p₂.1)
    (a • p₁.2 + b • p₂.2)).2 ⟨a • u₁ + b • u₂, hfeas, rfl⟩
  let z₁ := (gammaMat sys).toEuclideanLin p₁.1 + (huMat sys).toEuclideanLin u₁ - xRefStack cost
  let z₂ := (gammaMat sys).toEuclideanLin p₂.1 + (huMat sys).toEuclideanLin u₂ - xRefStack cost
  have hz_comb : (gammaMat sys).toEuclideanLin (a • p₁.1 + b • p₂.1) +
      (huMat sys).toEuclideanLin (a • u₁ + b • u₂) - xRefStack cost = a • z₁ + b • z₂ := by
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]; ext q
    simp only [z₁, z₂, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (xRefStack cost).ofLp q * hab
  have hU_cvx := (convexOn_weightedNormSq (posDef_rStack cost).posSemidef).2
    (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab
  have hQ_cvx := (convexOn_weightedNormSq (posSemidef_qStack cost)).2
    (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  simp only [smul_eq_mul] at hU_cvx hQ_cvx; rw [meanSteeringObj_def, hz_comb] at hmin
  have hsum : (a * weightedNormSq (rStack cost) u₁ + b * weightedNormSq (rStack cost) u₂) +
      (a * weightedNormSq (qStack cost) z₁ + b * weightedNormSq (qStack cost) z₂) =
      a * optMeanVal sys cost p₁.1 p₁.2 + b * optMeanVal sys cost p₂.1 p₂.2 := by
    simp only [optMeanVal_def, meanSteeringObj_def, u₁, u₂, z₁, z₂]; ring
  linarith [hmin, hU_cvx, hQ_cvx, hsum]
end OptimalMeanSteering

/-! ### 3. Null-Space Basis Invariance and Covariance Steering Operator Matrices -/
section NullSpaceAndOperators
variable {N n m : ℕ}
/-- Full-column-rank null-space basis $\mathbf{D}$ whose columns injectively span $\ker
\mathbf{B_N}$. -/
def IsNullSpaceBasis (sys : LinearDynamics N n m) {d : ℕ} (D : Matrix (Fin N × Fin m) (Fin d) ℝ) :
    Prop :=
  Function.Injective D.mulVecLin ∧ LinearMap.range D.mulVecLin = LinearMap.ker (bnMat sys).mulVecLin
theorem isNullSpaceBasis_def (sys : LinearDynamics N n m) {d : ℕ}
    (D : Matrix (Fin N × Fin m) (Fin d) ℝ) : IsNullSpaceBasis sys D =
    (Function.Injective D.mulVecLin ∧
      LinearMap.range D.mulVecLin = LinearMap.ker (bnMat sys).mulVecLin) := rfl
@[simp, grind =]
theorem isNullSpaceBasis_iff {sys : LinearDynamics N n m} {d : ℕ}
    {D : Matrix (Fin N × Fin m) (Fin d) ℝ} : IsNullSpaceBasis sys D ↔
    Function.Injective D.mulVecLin ∧
      LinearMap.range D.mulVecLin = LinearMap.ker (bnMat sys).mulVecLin := Iff.rfl
/-- Every `IsNullSpaceBasis sys D` satisfies $\mathbf{B_N} \mathbf{D} = 0$. -/
theorem bnMat_mul_eq_zero_of_isNullSpaceBasis {sys : LinearDynamics N n m} {d : ℕ}
    {D : Matrix (Fin N × Fin m) (Fin d) ℝ} (hD : IsNullSpaceBasis sys D) : bnMat sys * D = 0 := by
  ext i j
  have hmem : D.mulVecLin (Pi.single j 1) ∈ LinearMap.ker (bnMat sys).mulVecLin :=
    hD.2 ▸ ⟨Pi.single j 1, rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec] at hmem
  simpa only [mulVec_single_one, col_apply, Matrix.zero_apply, Pi.zero_apply] using congrFun hmem i
/-- Under controllability, there exists `D : Matrix (Fin N × Fin m) (Fin (N * m - n)) ℝ`
satisfying `IsNullSpaceBasis sys D`. -/
theorem exists_isNullSpaceBasis {sys : LinearDynamics N n m} (hctrl : sys.IsControllable) :
    ∃ D : Matrix (Fin N × Fin m) (Fin (N * m - n)) ℝ, IsNullSpaceBasis sys D := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin N × Fin m)) := LinearMap.ker (bnMat sys).toEuclideanLin
  have hsurj : Function.Surjective (bnMat sys).toEuclideanLin := fun y ↦ by
    obtain ⟨x, hx⟩ := surjective_bnMat_mulVecLin_of_isControllable hctrl y.ofLp
    exact ⟨WithLp.toLp 2 x, by ext i; exact congrFun hx i⟩
  have hK : Module.finrank ℝ K = N * m - n := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (bnMat sys).toEuclideanLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace,
      finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at hsum
    change n + Module.finrank ℝ K = N * m at hsum; omega
  let b := (stdOrthonormalBasis ℝ K).toBasis.reindex (finCongr hK)
  let D : Matrix (Fin N × Fin m) (Fin (N * m - n)) ℝ :=
    of fun p j ↦ (b j : EuclideanSpace ℝ (Fin N × Fin m)).ofLp p
  have hD_vec : ∀ w, D *ᵥ w = ((b.equivFun.symm w : K) : EuclideanSpace ℝ (Fin N × Fin m)).ofLp :=
    fun w ↦ by
      ext p; rw [mulVec, dotProduct, Module.Basis.equivFun_symm_apply, Submodule.coe_sum,
        WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [D, of_apply, Submodule.coe_smul_of_tower, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, mul_comm]
  refine ⟨D, fun w₁ w₂ hw ↦ ?_, ?_⟩
  · change D *ᵥ w₁ = D *ᵥ w₂ at hw; rw [hD_vec, hD_vec] at hw
    exact b.equivFun.symm.injective (Subtype.ext ((WithLp.ofLp_injective 2) hw))
  · ext v; simp only [LinearMap.mem_range, mulVecLin_apply, LinearMap.mem_ker]
    refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ hD_vec w ▸
      congrArg WithLp.ofLp (LinearMap.mem_ker.mp (b.equivFun.symm w).2), fun hv ↦
      ⟨b.equivFun ⟨WithLp.toLp 2 v, LinearMap.mem_ker.mpr ((WithLp.ofLp_injective 2) hv)⟩, ?_⟩⟩
    rw [hD_vec, LinearEquiv.symm_apply_apply]
/-- Strict positive definiteness of $\mathbf{D}^\top M \mathbf{D}$ for column-injective `D`. -/
theorem posDef_transpose_mul_meanCovWeightMat_mul (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) {d : ℕ} {D : Matrix (Fin N × Fin m) (Fin d) ℝ}
    (hD_inj : Function.Injective D.mulVecLin) : (Dᵀ * meanCovWeightMat sys cost * D).PosDef := by
  have hM := posDef_meanCovWeightMat sys cost
  have hpsd : (Dᵀ * meanCovWeightMat sys cost * D).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hM.posSemidef.mul_mul_conjTranspose_same Dᵀ
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun w hw ↦ ?_
  rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos fun h0 ↦ hw (hD_inj (by simpa using h0))
/-- Nonsingularity (`IsUnit det`) of $\mathbf{D}^\top M \mathbf{D}$ for column-injective `D`. -/
theorem isUnit_det_transpose_mul_meanCovWeightMat_mul (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) {d : ℕ} {D : Matrix (Fin N × Fin m) (Fin d) ℝ}
    (hD_inj : Function.Injective D.mulVecLin) : IsUnit (Dᵀ * meanCovWeightMat sys cost * D).det :=
  (isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_meanCovWeightMat_mul sys cost hD_inj).isUnit
section OperatorDefs
variable (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
/-- Canonical null-space metric operator $P = M^{-1} -
M^{-1}\mathbf{B_N}^\top(\mathbf{B_N}M^{-1}\mathbf{B_N}^\top)^{-1}\mathbf{B_N}M^{-1}$. -/
def nullProjMat : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  let M := meanCovWeightMat sys cost; let B := bnMat sys
  M⁻¹ - M⁻¹ * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹
theorem nullProjMat_def : nullProjMat sys cost =
    let M := meanCovWeightMat sys cost; let B := bnMat sys
    M⁻¹ - M⁻¹ * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹ := rfl
/-- Symmetry of `nullProjMat sys cost`. -/
theorem isSymm_nullProjMat : (nullProjMat sys cost).IsSymm := by
  have hMinv : ((meanCovWeightMat sys cost)⁻¹)ᵀ = (meanCovWeightMat sys cost)⁻¹ :=
    (isSymm_inv_meanCovWeightMat sys cost).eq
  have hSBinv : ((bnMat sys * (meanCovWeightMat sys cost)⁻¹ * (bnMat sys)ᵀ)⁻¹)ᵀ =
      (bnMat sys * (meanCovWeightMat sys cost)⁻¹ * (bnMat sys)ᵀ)⁻¹ := by
    rw [transpose_nonsing_inv]
    simp only [transpose_mul, transpose_transpose, hMinv, Matrix.mul_assoc]
  rw [IsSymm, nullProjMat_def]; dsimp only
  simp only [transpose_sub, transpose_mul, transpose_transpose, hMinv, Matrix.mul_assoc] at hSBinv ⊢
  rw [hSBinv]
/-- Covariance steering projection matrix $\Theta_1 = I_{Nm} - P M$. -/
def theta1Mat : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  1 - nullProjMat sys cost * meanCovWeightMat sys cost
theorem theta1Mat_def : theta1Mat sys cost = 1 - nullProjMat sys cost * meanCovWeightMat sys cost :=
  rfl
/-- Null-space drift offset matrix $\Theta_2 = P \mathbf{H_u}^\top \mathbf{Q} \mathbf{\Gamma}$. -/
def theta2Mat : Matrix (Fin N × Fin m) (Fin n) ℝ :=
  nullProjMat sys cost * (huMat sys)ᵀ * qStack cost * gammaMat sys
theorem theta2Mat_def : theta2Mat sys cost =
    nullProjMat sys cost * (huMat sys)ᵀ * qStack cost * gammaMat sys := rfl
/-- Minimum-norm autonomous compensation gain $\Theta_3 = \mathbf{B_N}^\top \mathcal{G}_{N:0}^{-1}
\Phi_{N,0}$. -/
def theta3Mat : Matrix (Fin N × Fin m) (Fin n) ℝ :=
  (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹ * stateTransition sys N 0
theorem theta3Mat_def : theta3Mat sys =
    (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹ * stateTransition sys N 0 := rfl
/-- Combined autonomous feedback matrix $\Theta_4 = \Theta_1 \Theta_3 + \Theta_2$. -/
def theta4Mat : Matrix (Fin N × Fin m) (Fin n) ℝ :=
  theta1Mat sys cost * theta3Mat sys + theta2Mat sys cost
theorem theta4Mat_def : theta4Mat sys cost =
    theta1Mat sys cost * theta3Mat sys + theta2Mat sys cost := rfl
/-- Residual stacked state-transition matrix $\Theta_5 = \mathbf{\Gamma} - \mathbf{H_u}\Theta_4$. -/
def theta5Mat : Matrix (Fin (N + 1) × Fin n) (Fin n) ℝ :=
  gammaMat sys - huMat sys * theta4Mat sys cost
theorem theta5Mat_def : theta5Mat sys cost = gammaMat sys - huMat sys * theta4Mat sys cost := rfl
/-- Terminal-covariance lifted matrix $\mathcal{Z}(\Sigma_d)$. -/
def zCovMat (Sd : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹ * Sd * (controllabilityGramian sys)⁻¹ * bnMat sys
theorem zCovMat_def (Sd : Matrix (Fin n) (Fin n) ℝ) : zCovMat sys Sd = (bnMat sys)ᵀ *
    (controllabilityGramian sys)⁻¹ * Sd * (controllabilityGramian sys)⁻¹ * bnMat sys := rfl
/-- Cross-term matrix $\Omega(\Sigma_0, \Sigma_d)$. -/
def omegaMat (S₀ Sd : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt S₀ *
    ((theta5Mat sys cost)ᵀ * qStack cost * huMat sys - (theta4Mat sys cost)ᵀ * rStack cost) *
    theta1Mat sys cost * (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹ * CFC.sqrt Sd
theorem omegaMat_def (S₀ Sd : Matrix (Fin n) (Fin n) ℝ) : omegaMat sys cost S₀ Sd = CFC.sqrt S₀ *
    ((theta5Mat sys cost)ᵀ * qStack cost * huMat sys - (theta4Mat sys cost)ᵀ * rStack cost) *
    theta1Mat sys cost * (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹ * CFC.sqrt Sd := rfl
/-- Optimal covariance steering value $J_{\mathrm{cov}}^\star(\Sigma_0, \Sigma_d)$. -/
def optCovVal (S₀ Sd : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (rStack cost * (theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ +
      theta4Mat sys cost * S₀ * (theta4Mat sys cost)ᵀ)).trace +
    (qStack cost *
      (huMat sys * theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ * (huMat sys)ᵀ +
        theta5Mat sys cost * S₀ * (theta5Mat sys cost)ᵀ)).trace -
    2 * nuclearNorm (omegaMat sys cost S₀ Sd)
theorem optCovVal_def (S₀ Sd : Matrix (Fin n) (Fin n) ℝ) : optCovVal sys cost S₀ Sd =
    (rStack cost * (theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ +
      theta4Mat sys cost * S₀ * (theta4Mat sys cost)ᵀ)).trace +
    (qStack cost *
      (huMat sys * theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ * (huMat sys)ᵀ +
        theta5Mat sys cost * S₀ * (theta5Mat sys cost)ᵀ)).trace -
    2 * nuclearNorm (omegaMat sys cost S₀ Sd) := rfl
/-- Terminal covariance SDP weight matrix $\Theta_6$. -/
def theta6Mat : Matrix (Fin n) (Fin n) ℝ :=
  (controllabilityGramian sys)⁻¹ * bnMat sys * (theta1Mat sys cost)ᵀ * meanCovWeightMat sys cost *
    theta1Mat sys cost * (bnMat sys)ᵀ * ((controllabilityGramian sys)⁻¹)ᵀ
theorem theta6Mat_def : theta6Mat sys cost = (controllabilityGramian sys)⁻¹ * bnMat sys *
    (theta1Mat sys cost)ᵀ * meanCovWeightMat sys cost * theta1Mat sys cost * (bnMat sys)ᵀ *
    ((controllabilityGramian sys)⁻¹)ᵀ := rfl
/-- Initial covariance SDP weight matrix $\Theta_7 = \Theta_4^\top \mathbf{R} \Theta_4 +
\Theta_5^\top \mathbf{Q} \Theta_5$. -/
def theta7Mat : Matrix (Fin n) (Fin n) ℝ :=
  (theta4Mat sys cost)ᵀ * rStack cost * theta4Mat sys cost +
    (theta5Mat sys cost)ᵀ * qStack cost * theta5Mat sys cost
theorem theta7Mat_def : theta7Mat sys cost =
    (theta4Mat sys cost)ᵀ * rStack cost * theta4Mat sys cost +
      (theta5Mat sys cost)ᵀ * qStack cost * theta5Mat sys cost := rfl
/-- Cross-term SDP operator matrix $\Theta_8 = (\Theta_5^\top \mathbf{Q} \mathbf{H_u} -
\Theta_4^\top \mathbf{R}) \Theta_1 \mathbf{B_N}^\top \mathcal{G}_{N:0}^{-1}$. -/
def theta8Mat : Matrix (Fin n) (Fin n) ℝ :=
  ((theta5Mat sys cost)ᵀ * qStack cost * huMat sys - (theta4Mat sys cost)ᵀ * rStack cost) *
    theta1Mat sys cost * (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹
theorem theta8Mat_def : theta8Mat sys cost = ((theta5Mat sys cost)ᵀ * qStack cost * huMat sys -
    (theta4Mat sys cost)ᵀ * rStack cost) * theta1Mat sys cost * (bnMat sys)ᵀ *
    (controllabilityGramian sys)⁻¹ := rfl
/-- Explicit inverse-weighted formula $\Theta_1 = M^{-1} \mathbf{B_N}^\top (\mathbf{B_N} M^{-1}
\mathbf{B_N}^\top)^{-1} \mathbf{B_N}$. -/
theorem theta1Mat_eq_inv_mul : theta1Mat sys cost = (meanCovWeightMat sys cost)⁻¹ * (bnMat sys)ᵀ *
    (bnMat sys * (meanCovWeightMat sys cost)⁻¹ * (bnMat sys)ᵀ)⁻¹ * bnMat sys := by
  have hMinvM := nonsing_inv_mul (meanCovWeightMat sys cost) (isUnit_det_meanCovWeightMat sys cost)
  rw [theta1Mat_def, nullProjMat_def]; dsimp only
  simp only [Matrix.sub_mul, Matrix.mul_assoc, hMinvM, Matrix.mul_one, sub_sub_cancel]
/-- Factorization $\Omega(\Sigma_0, \Sigma_d) = \Sigma_0^{1/2} \Theta_8 \Sigma_d^{1/2}$. -/
theorem omegaMat_eq_sqrt_mul_theta8Mat_mul_sqrt (S₀ Sd : Matrix (Fin n) (Fin n) ℝ) :
    omegaMat sys cost S₀ Sd = CFC.sqrt S₀ * theta8Mat sys cost * CFC.sqrt Sd := by
  simp only [omegaMat_def, theta8Mat_def, Matrix.mul_assoc]
end OperatorDefs

/-- Under controllability, $\mathbf{B_N} P = 0$. -/
theorem bnMat_mul_nullProjMat {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) : bnMat sys * nullProjMat sys cost = 0 := by
  let M := meanCovWeightMat sys cost; let B := bnMat sys
  have hSB := mul_nonsing_inv (B * M⁻¹ * Bᵀ)
    (isUnit_det_bnMat_mul_inv_meanCovWeightMat_mul_transpose hctrl cost)
  rw [nullProjMat_def]; change B * (M⁻¹ - M⁻¹ * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹) = 0
  have hcancel : B * (M⁻¹ * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹) = B * M⁻¹ := by
    calc B * (M⁻¹ * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹)
        = ((B * M⁻¹ * Bᵀ) * (B * M⁻¹ * Bᵀ)⁻¹) * (B * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B * M⁻¹ := by rw [hSB, Matrix.one_mul]
  rw [Matrix.mul_sub, hcancel, sub_self]
/-- Basis-invariance identity: $\mathbf{D}(\mathbf{D}^\top M \mathbf{D})^{-1}\mathbf{D}^\top =
\mathrm{nullProjMat}(\mathrm{sys}, \mathrm{cost})$ for every `IsNullSpaceBasis sys D`. -/
theorem mul_inv_transpose_eq_nullProjMat {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) {d : ℕ} {D : Matrix (Fin N × Fin m) (Fin d) ℝ}
    (hD : IsNullSpaceBasis sys D) :
    D * (Dᵀ * meanCovWeightMat sys cost * D)⁻¹ * Dᵀ = nullProjMat sys cost := by
  let M := meanCovWeightMat sys cost; let B := bnMat sys
  let P := nullProjMat sys cost; let DMD := Dᵀ * M * D
  have hMM := mul_nonsing_inv M (isUnit_det_meanCovWeightMat sys cost)
  have hDtBt : Dᵀ * Bᵀ = 0 := by
    rw [← transpose_mul, bnMat_mul_eq_zero_of_isNullSpaceBasis hD, transpose_zero]
  have hDMD := nonsing_inv_mul DMD (isUnit_det_transpose_mul_meanCovWeightMat_mul sys cost hD.1)
  have hMP : M * P = 1 - Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹ := by
    dsimp only [P]; rw [nullProjMat_def]; dsimp only; rw [Matrix.mul_sub, hMM]; congr 1
    calc M * (M⁻¹ * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹)
        = (M * M⁻¹) * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹ := by rw [hMM, Matrix.one_mul]
  have hDtMP : Dᵀ * M * P = Dᵀ := by
    rw [Matrix.mul_assoc Dᵀ M P, hMP, Matrix.mul_sub, Matrix.mul_one]
    have h0 : Dᵀ * (Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹) = 0 := by
      calc Dᵀ * (Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹)
          = (Dᵀ * Bᵀ) * ((B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hDtBt, Matrix.zero_mul]
    rw [h0, sub_zero]
  ext p q
  have hv_ker : P *ᵥ Pi.single q 1 ∈ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, bnMat_mul_nullProjMat hctrl cost,
      zero_mulVec]
  rw [← hD.2, LinearMap.mem_range] at hv_ker; obtain ⟨w, hw⟩ := hv_ker
  change D *ᵥ w = P *ᵥ Pi.single q 1 at hw
  have hDMD_w : DMD *ᵥ w = Dᵀ *ᵥ Pi.single q 1 := by
    dsimp only [DMD]
    rw [← mulVec_mulVec w (Dᵀ * M) D, hw, mulVec_mulVec (Pi.single q 1) (Dᵀ * M) P, hDtMP]
  have hw_eq : w = DMD⁻¹ *ᵥ (Dᵀ *ᵥ Pi.single q 1) := by
    rw [← hDMD_w, mulVec_mulVec w DMD⁻¹ DMD, hDMD, one_mulVec]
  have hvec : (D * DMD⁻¹ * Dᵀ) *ᵥ Pi.single q 1 = P *ᵥ Pi.single q 1 := by
    rw [← hw, hw_eq, ← mulVec_mulVec, ← mulVec_mulVec]
  simpa only [mulVec_single_one, col_apply] using congrFun hvec p
/-- Null-space basis formula for `theta1Mat sys cost` matching the explicit `D`-expression. -/
theorem theta1Mat_eq_of_isNullSpaceBasis {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) {d : ℕ} {D : Matrix (Fin N × Fin m) (Fin d) ℝ}
    (hD : IsNullSpaceBasis sys D) :
    theta1Mat sys cost = 1 - D * (Dᵀ * meanCovWeightMat sys cost * D)⁻¹ * Dᵀ *
      meanCovWeightMat sys cost := by
  rw [theta1Mat_def, ← mul_inv_transpose_eq_nullProjMat hctrl cost hD]
/-- Null-space basis formula for `theta2Mat sys cost` matching the explicit `D`-expression. -/
theorem theta2Mat_eq_of_isNullSpaceBasis {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) {d : ℕ} {D : Matrix (Fin N × Fin m) (Fin d) ℝ}
    (hD : IsNullSpaceBasis sys D) :
    theta2Mat sys cost = D * (Dᵀ * meanCovWeightMat sys cost * D)⁻¹ * Dᵀ *
      (huMat sys)ᵀ * qStack cost * gammaMat sys := by
  rw [theta2Mat_def, ← mul_inv_transpose_eq_nullProjMat hctrl cost hD]
/-- Under controllability, $\mathbf{B_N} \Theta_1 = \mathbf{B_N}$. -/
theorem bnMat_mul_theta1Mat {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) : bnMat sys * theta1Mat sys cost = bnMat sys := by
  rw [theta1Mat_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    bnMat_mul_nullProjMat hctrl cost, Matrix.zero_mul, sub_zero]
/-- Under controllability, $\mathbf{B_N} \Theta_2 = 0$. -/
theorem bnMat_mul_theta2Mat {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) : bnMat sys * theta2Mat sys cost = 0 := by
  rw [theta2Mat_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    bnMat_mul_nullProjMat hctrl cost, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
end NullSpaceAndOperators

/-! ### 4. Optimal Covariance Steering, SDP Equivalence, and Pure-Input Specialization -/
section OptimalCovarianceSteering
variable {N n m : ℕ}
section CovDefs
variable (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
/-- Non-convex quadratic feasible set of the covariance steering problem. -/
def covSteeringFeasible (S₀ Sd : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin N × Fin m) (Fin n) ℝ) :=
  {L | Sd = (stateTransition sys N 0 + bnMat sys * L) * S₀ *
    (stateTransition sys N 0 + bnMat sys * L)ᵀ}
theorem covSteeringFeasible_def (S₀ Sd : Matrix (Fin n) (Fin n) ℝ) : covSteeringFeasible sys S₀ Sd =
    {L | Sd = (stateTransition sys N 0 + bnMat sys * L) * S₀ *
      (stateTransition sys N 0 + bnMat sys * L)ᵀ} := rfl
/-- Minimum-norm particular feedback gain $\mathbf{h}(T)$. -/
def covParticularGain (S₀ Sd T : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin N × Fin m) (Fin n) ℝ :=
  (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹ *
    (CFC.sqrt Sd * T * (CFC.sqrt S₀)⁻¹ - stateTransition sys N 0)
theorem covParticularGain_def (S₀ Sd T : Matrix (Fin n) (Fin n) ℝ) : covParticularGain sys S₀ Sd T =
    (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹ *
      (CFC.sqrt Sd * T * (CFC.sqrt S₀)⁻¹ - stateTransition sys N 0) := rfl
/-- Canonical optimal feedback gain $\mathbf{L}^\star(T) = \Theta_1 \mathbf{h}(T) - \Theta_2$. -/
def optCovGainOfOrthogonal (S₀ Sd T : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin N × Fin m) (Fin n) ℝ :=
  theta1Mat sys cost * covParticularGain sys S₀ Sd T - theta2Mat sys cost
theorem optCovGainOfOrthogonal_def (S₀ Sd T : Matrix (Fin n) (Fin n) ℝ) :
    optCovGainOfOrthogonal sys cost S₀ Sd T =
      theta1Mat sys cost * covParticularGain sys S₀ Sd T - theta2Mat sys cost := rfl
/-- Semidefinite programming objective for the optimal covariance steering value. -/
def covSteeringSdpObj (S₀ Sd L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (theta6Mat sys cost * Sd).trace + (theta7Mat sys cost * S₀).trace + (L + Lᵀ).trace
theorem covSteeringSdpObj_def (S₀ Sd L : Matrix (Fin n) (Fin n) ℝ) :
    covSteeringSdpObj sys cost S₀ Sd L =
      (theta6Mat sys cost * Sd).trace + (theta7Mat sys cost * S₀).trace + (L + Lᵀ).trace := rfl
end CovDefs

@[simp, grind =]
theorem mem_covSteeringFeasible_iff {sys : LinearDynamics N n m} {S₀ Sd : Matrix (Fin n) (Fin n) ℝ}
    {L : Matrix (Fin N × Fin m) (Fin n) ℝ} : L ∈ covSteeringFeasible sys S₀ Sd ↔
    Sd = (stateTransition sys N 0 + bnMat sys * L) * S₀ *
      (stateTransition sys N 0 + bnMat sys * L)ᵀ := Iff.rfl
/-- For any `IsNullSpaceBasis sys D`, `optCovGainOfOrthogonal` equals $\mathbf{h}(T) + \mathbf{D}
Z^\star(T)$. -/
theorem optCovGainOfOrthogonal_eq_of_isNullSpaceBasis {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) {d : ℕ}
    {D : Matrix (Fin N × Fin m) (Fin d) ℝ} (hD : IsNullSpaceBasis sys D)
    (S₀ Sd T : Matrix (Fin n) (Fin n) ℝ) :
    let h := covParticularGain sys S₀ Sd T; let M := meanCovWeightMat sys cost
    let Z := -(Dᵀ * M * D)⁻¹ * Dᵀ * (M * h + (huMat sys)ᵀ * qStack cost * gammaMat sys)
    optCovGainOfOrthogonal sys cost S₀ Sd T = h + D * Z := by
  intro h M Z; rw [optCovGainOfOrthogonal_def, theta1Mat_eq_of_isNullSpaceBasis hctrl cost hD,
    theta2Mat_eq_of_isNullSpaceBasis hctrl cost hD]; dsimp only [h, M, Z]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]; abel
private lemma sqrt_transpose_eq' (S : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
private lemma isUnit_det_sqrt_of_posDef {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S).det := by
  have hprod : (CFC.sqrt S).det * ((CFC.sqrt S)ᵀ).det = S.det := by
    rw [← det_mul, PosSemidef.sqrt_mul_transpose_sqrt hS.posSemidef]
  have hdet_ne : S.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hS.isUnit).ne_zero
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ hdet_ne (by rw [← hprod, h0, zero_mul])
private lemma bnMat_mul_optCovGainOfOrthogonal {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m)
    (S₀ Sd T : Matrix (Fin n) (Fin n) ℝ) : bnMat sys * optCovGainOfOrthogonal sys cost S₀ Sd T =
    CFC.sqrt Sd * T * (CFC.sqrt S₀)⁻¹ - stateTransition sys N 0 := by
  rw [optCovGainOfOrthogonal_def, Matrix.mul_sub, ← Matrix.mul_assoc,
    bnMat_mul_theta1Mat hctrl cost, bnMat_mul_theta2Mat hctrl cost, sub_zero, covParticularGain_def,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, bnMat_mul_transpose,
    mul_nonsing_inv _ (isControllable_iff.mp hctrl), Matrix.one_mul]
/-- Orthogonal parameterization of `covSteeringFeasible`: `L` is feasible iff there exists `T`
with `T * Tᵀ = 1` and $\mathbf{B_N} \mathbf{L} = \mathbf{B_N} \mathbf{L}^\star(T)$. -/
theorem mem_covSteeringFeasible_iff_exists_orthogonal {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m)
    {S₀ Sd : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) (hSd : Sd.PosSemidef)
    (L : Matrix (Fin N × Fin m) (Fin n) ℝ) : L ∈ covSteeringFeasible sys S₀ Sd ↔
    ∃ T : Matrix (Fin n) (Fin n) ℝ,
      T * Tᵀ = 1 ∧ bnMat sys * L = bnMat sys * optCovGainOfOrthogonal sys cost S₀ Sd T := by
  have hS₀_unit := isUnit_det_sqrt_of_posDef hS₀
  have hL_eq : (stateTransition sys N 0 + bnMat sys * L) * S₀ *
        (stateTransition sys N 0 + bnMat sys * L)ᵀ =
      ((stateTransition sys N 0 + bnMat sys * L) * CFC.sqrt S₀) *
        ((stateTransition sys N 0 + bnMat sys * L) * CFC.sqrt S₀)ᵀ := by
    conv_lhs => rw [← PosSemidef.sqrt_mul_transpose_sqrt hS₀.posSemidef]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [mem_covSteeringFeasible_iff, hL_eq]
  conv_lhs => rw [eq_comm, ← PosSemidef.sqrt_mul_transpose_sqrt hSd,
    mul_transpose_eq_iff_exists_orthogonal_mul]
  refine ⟨fun ⟨T, hT, hF⟩ ↦ ⟨T, hT, ?_⟩, fun ⟨T, hT, hBL⟩ ↦ ⟨T, hT, ?_⟩⟩
  · rw [bnMat_mul_optCovGainOfOrthogonal hctrl cost]
    have hmul := congrArg (· * (CFC.sqrt S₀)⁻¹) hF
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hS₀_unit, Matrix.mul_one] at hmul
    rw [← hmul, add_sub_cancel_left]
  · rw [bnMat_mul_optCovGainOfOrthogonal hctrl cost] at hBL
    rw [show stateTransition sys N 0 + bnMat sys * L = CFC.sqrt Sd * T * (CFC.sqrt S₀)⁻¹ by
      rw [hBL, add_sub_cancel], Matrix.mul_assoc, nonsing_inv_mul _ hS₀_unit, Matrix.mul_one]
section CovTraceAndSdp
variable (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
private lemma covSteeringObj_eq_trace_meanCovWeightMat {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.IsSymm) (L : Matrix (Fin N × Fin m) (Fin n) ℝ) : covSteeringObj sys cost S₀ L =
    (meanCovWeightMat sys cost * L * S₀ * Lᵀ).trace +
      2 * (((huMat sys)ᵀ * qStack cost * gammaMat sys)ᵀ * L * S₀).trace +
      (qStack cost * gammaMat sys * S₀ * (gammaMat sys)ᵀ).trace := by
  have h1 := trace_quad_add (isSymm_qStack cost) hS₀ (gammaMat sys) (huMat sys * L)
  have htr : (qStack cost * (huMat sys * L) * S₀ * (huMat sys * L)ᵀ).trace =
      ((huMat sys)ᵀ * qStack cost * huMat sys * L * S₀ * Lᵀ).trace := by
    have ha : qStack cost * (huMat sys * L) * S₀ * (huMat sys * L)ᵀ =
        (qStack cost * huMat sys * L * S₀ * Lᵀ) * (huMat sys)ᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [ha, trace_mul_comm _ (huMat sys)ᵀ]; simp only [Matrix.mul_assoc]
  have h2 : (rStack cost * L * S₀ * Lᵀ).trace +
      (qStack cost * (huMat sys * L) * S₀ * (huMat sys * L)ᵀ).trace =
      (meanCovWeightMat sys cost * L * S₀ * Lᵀ).trace := by
    rw [htr, meanCovWeightMat_def, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, trace_add]
  have h3 : ((huMat sys * L)ᵀ * qStack cost * gammaMat sys * S₀).trace =
      (((huMat sys)ᵀ * qStack cost * gammaMat sys)ᵀ * L * S₀).trace := by
    rw [← trace_transpose ((huMat sys * L)ᵀ * qStack cost * gammaMat sys * S₀)]
    have ht : ((huMat sys * L)ᵀ * qStack cost * gammaMat sys * S₀)ᵀ =
        S₀ * (((huMat sys)ᵀ * qStack cost * gammaMat sys)ᵀ * L) := by
      simp only [transpose_mul, transpose_transpose, (isSymm_qStack cost).eq, hS₀.eq,
        Matrix.mul_assoc]
    rw [ht, trace_mul_comm S₀]
  rw [covSteeringObj_def, h1, h3, ← h2]; ring
/-- Matrix completion of squares for `covSteeringObj` along fibers of $\mathbf{B_N} \mathbf{L}$. -/
theorem covSteeringObj_eq_optCovGain_add_trace {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsSymm)
    (Sd T : Matrix (Fin n) (Fin n) ℝ) {L : Matrix (Fin N × Fin m) (Fin n) ℝ}
    (hBL : bnMat sys * L = bnMat sys * optCovGainOfOrthogonal sys cost S₀ Sd T) :
    let L0 := optCovGainOfOrthogonal sys cost S₀ Sd T
    covSteeringObj sys cost S₀ L = covSteeringObj sys cost S₀ L0 +
      (meanCovWeightMat sys cost * (L - L0) * S₀ * (L - L0)ᵀ).trace := by
  intro L0
  let Δ := L - L0; let M := meanCovWeightMat sys cost; let B := bnMat sys
  let K := (huMat sys)ᵀ * qStack cost * gammaMat sys
  have hBΔ : B * Δ = 0 := by dsimp only [B, Δ]; rw [Matrix.mul_sub, hBL, sub_self]
  have hMM := mul_nonsing_inv M (isUnit_det_meanCovWeightMat sys cost)
  have hMΘ1 : M * theta1Mat sys cost = Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B := by
    rw [theta1Mat_eq_inv_mul]
    calc M * (M⁻¹ * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B)
        = (M * M⁻¹) * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B := by rw [hMM, Matrix.one_mul]
  have hMP : M * nullProjMat sys cost = 1 - Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹ := by
    rw [nullProjMat_def]; dsimp only; rw [Matrix.mul_sub, hMM]; congr 1
    calc M * (M⁻¹ * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹)
        = (M * M⁻¹) * Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹ := by rw [hMM, Matrix.one_mul]
  have hM_L0 : M * L0 + K =
      Bᵀ * ((B * M⁻¹ * Bᵀ)⁻¹ * (B * covParticularGain sys S₀ Sd T + B * M⁻¹ * K)) := by
    dsimp only [L0]; rw [optCovGainOfOrthogonal_def, Matrix.mul_sub, ← Matrix.mul_assoc, hMΘ1,
      theta2Mat_def]
    have hMΘ2 : M * (nullProjMat sys cost * (huMat sys)ᵀ * qStack cost * gammaMat sys) =
        K - Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹ * K := by
      calc M * (nullProjMat sys cost * (huMat sys)ᵀ * qStack cost * gammaMat sys)
          = (M * nullProjMat sys cost) * K := by simp only [K, Matrix.mul_assoc]
        _ = K - Bᵀ * (B * M⁻¹ * Bᵀ)⁻¹ * B * M⁻¹ * K := by rw [hMP, Matrix.sub_mul, Matrix.one_mul]
    rw [hMΘ2]; simp only [Matrix.mul_add, Matrix.mul_assoc]; abel
  have hzero_mat : (M * L0 + K)ᵀ * Δ = 0 := by
    rw [hM_L0, transpose_mul, transpose_transpose, Matrix.mul_assoc, hBΔ, Matrix.mul_zero]
  have hL_split : L = L0 + Δ := by simp [Δ]
  rw [covSteeringObj_eq_trace_meanCovWeightMat sys cost hS₀ L,
    covSteeringObj_eq_trace_meanCovWeightMat sys cost hS₀ L0]
  have hquad := trace_quad_add (isSymm_meanCovWeightMat sys cost) hS₀ L0 Δ
  have hcross_eq : (Δᵀ * M * L0 * S₀).trace = ((M * L0)ᵀ * Δ * S₀).trace := by
    have ht : (Δᵀ * M * L0 * S₀)ᵀ = S₀ * ((M * L0)ᵀ * Δ) := by
      simp only [transpose_mul, transpose_transpose, hS₀.eq, Matrix.mul_assoc]
    rw [← trace_transpose (Δᵀ * M * L0 * S₀), ht, trace_mul_comm S₀]
  have hlin : (Kᵀ * (L0 + Δ) * S₀).trace = (Kᵀ * L0 * S₀).trace + (Kᵀ * Δ * S₀).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, trace_add]
  have hcross0 : ((M * L0)ᵀ * Δ * S₀).trace + (Kᵀ * Δ * S₀).trace = 0 := by
    rw [← trace_add, ← Matrix.add_mul, ← Matrix.add_mul, ← transpose_add, hzero_mat,
      Matrix.zero_mul, trace_zero]
  dsimp only [M, K, Δ] at hL_split hquad hcross_eq hlin hcross0 ⊢
  rw [hL_split, hquad, hcross_eq, hlin]; simp only [add_sub_cancel_left]; linarith [hcross0]
private lemma trace_cong_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (W : Matrix ι ι ℝ)
    (A : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) : (W * (A * S * Aᵀ)).trace = ((Aᵀ * W * A) * S).trace :=
  by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm (W * A * S) Aᵀ]
    simp only [Matrix.mul_assoc]
private lemma trace_optCovVal_const_eq_theta6_add_theta7 (S₀ Sd : Matrix (Fin n) (Fin n) ℝ) :
    (rStack cost * (theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ +
      theta4Mat sys cost * S₀ * (theta4Mat sys cost)ᵀ)).trace +
    (qStack cost *
      (huMat sys * theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ * (huMat sys)ᵀ +
        theta5Mat sys cost * S₀ * (theta5Mat sys cost)ᵀ)).trace =
    (theta6Mat sys cost * Sd).trace + (theta7Mat sys cost * S₀).trace := by
  have hGinv_symm : ((controllabilityGramian sys)⁻¹)ᵀ = (controllabilityGramian sys)⁻¹ := by
    rw [transpose_nonsing_inv, (isSymm_controllabilityGramian sys).eq]
  let A1 := theta1Mat sys cost * (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹
  have hZ_eq : theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ = A1 * Sd * A1ᵀ := by
    simp only [A1, zCovMat_def, transpose_mul, transpose_transpose, hGinv_symm, Matrix.mul_assoc]
  have hHuZ : huMat sys * theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ *
      (huMat sys)ᵀ = (huMat sys * A1) * Sd * (huMat sys * A1)ᵀ := by
    rw [Matrix.mul_assoc (huMat sys), Matrix.mul_assoc (huMat sys), hZ_eq]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [Matrix.mul_add, trace_add, Matrix.mul_add, trace_add, hZ_eq, hHuZ,
    trace_cong_eq (rStack cost) A1 Sd, trace_cong_eq (rStack cost) (theta4Mat sys cost) S₀,
    trace_cong_eq (qStack cost) (huMat sys * A1) Sd,
    trace_cong_eq (qStack cost) (theta5Mat sys cost) S₀]
  have h6 : A1ᵀ * rStack cost * A1 + (huMat sys * A1)ᵀ * qStack cost * (huMat sys * A1) =
      theta6Mat sys cost := by
    simp only [A1, theta6Mat_def, meanCovWeightMat_def, transpose_mul, transpose_transpose,
      hGinv_symm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hsum6 : (A1ᵀ * rStack cost * A1 * Sd).trace +
      ((huMat sys * A1)ᵀ * qStack cost * (huMat sys * A1) * Sd).trace =
      (theta6Mat sys cost * Sd).trace := by rw [← trace_add, ← Matrix.add_mul, h6]
  have hsum7 : ((theta4Mat sys cost)ᵀ * rStack cost * theta4Mat sys cost * S₀).trace +
      ((theta5Mat sys cost)ᵀ * qStack cost * theta5Mat sys cost * S₀).trace =
      (theta7Mat sys cost * S₀).trace := by rw [← trace_add, ← Matrix.add_mul, ← theta7Mat_def]
  linarith [hsum6, hsum7]
/-- SDP reformulation of `optCovVal`: minimum of `covSteeringSdpObj` over `twoSidedSdpFeasible`. -/
theorem isLeast_covSteeringSdpObj {S₀ Sd : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (hSd : Sd.PosSemidef) :
    IsLeast (covSteeringSdpObj sys cost S₀ Sd '' twoSidedSdpFeasible (theta8Mat sys cost) Sd S₀)
      (optCovVal sys cost S₀ Sd) := by
  have hbase := isLeast_trace_add_transpose_twoSidedSdpFeasible (theta8Mat sys cost) hS₀ hSd
  rw [← omegaMat_eq_sqrt_mul_theta8Mat_mul_sqrt] at hbase
  have hconst := trace_optCovVal_const_eq_theta6_add_theta7 sys cost S₀ Sd
  refine ⟨?_, ?_⟩
  · obtain ⟨L₀, hL₀, htr₀⟩ := hbase.1; refine ⟨L₀, hL₀, ?_⟩
    dsimp only at htr₀ ⊢; rw [covSteeringSdpObj_def, optCovVal_def, hconst, htr₀]; ring
  · rintro _ ⟨L, hL, rfl⟩; have hle := hbase.2 ⟨L, hL, rfl⟩
    dsimp only at hle; rw [covSteeringSdpObj_def, optCovVal_def, hconst]; linarith
/-- Infimum equality form of the covariance steering SDP equivalence. -/
theorem sInf_covSteeringSdpObj {S₀ Sd : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (hSd : Sd.PosSemidef) :
    sInf (covSteeringSdpObj sys cost S₀ Sd '' twoSidedSdpFeasible (theta8Mat sys cost) Sd S₀) =
      optCovVal sys cost S₀ Sd :=
  (isLeast_covSteeringSdpObj sys cost hS₀ hSd).csInf_eq
/-- Joint convexity of `(S₀, Sd) ↦ optCovVal sys cost S₀ Sd` on PSD covariance pairs. -/
theorem convexOn_optCovVal : ConvexOn ℝ
    {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ | p.1.PosSemidef ∧ p.2.PosSemidef}
    (fun p ↦ optCovVal sys cost p.1 p.2) := by
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb _ ↦
    ⟨(hp₁.1.smul ha).add (hp₂.1.smul hb), (hp₁.2.smul ha).add (hp₂.2.smul hb)⟩,
    fun p₁ hp₁ p₂ hp₂ a b ha hb _ ↦ ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  obtain ⟨L₁, hL₁, hval₁⟩ := (isLeast_covSteeringSdpObj sys cost hp₁.1 hp₁.2).1
  obtain ⟨L₂, hL₂, hval₂⟩ := (isLeast_covSteeringSdpObj sys cost hp₂.1 hp₂.2).1
  rw [mem_twoSidedSdpFeasible_iff] at hL₁ hL₂
  have hL_feas : a • L₁ + b • L₂ ∈
      twoSidedSdpFeasible (theta8Mat sys cost) (a • p₁.2 + b • p₂.2) (a • p₁.1 + b • p₂.1) := by
    rw [mem_twoSidedSdpFeasible_iff]
    have hblk : fromBlocks (theta8Mat sys cost * (a • p₁.2 + b • p₂.2) * (theta8Mat sys cost)ᵀ)
          (a • L₁ + b • L₂) (a • L₁ + b • L₂)ᵀ (a • p₁.1 + b • p₂.1) =
        a • fromBlocks (theta8Mat sys cost * p₁.2 * (theta8Mat sys cost)ᵀ) L₁ L₁ᵀ p₁.1 +
          b • fromBlocks (theta8Mat sys cost * p₂.2 * (theta8Mat sys cost)ᵀ) L₂ L₂ᵀ p₂.1 := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_add,
        transpose_smul, fromBlocks_smul, fromBlocks_add]
    rw [hblk]; exact (hL₁.smul ha).add (hL₂.smul hb)
  have hmin := (isLeast_covSteeringSdpObj sys cost
    ((hp₁.1.smul ha).add (hp₂.1.smul hb)) ((hp₁.2.smul ha).add (hp₂.2.smul hb))).2
    ⟨a • L₁ + b • L₂, hL_feas, rfl⟩
  have hlin : covSteeringSdpObj sys cost (a • p₁.1 + b • p₂.1) (a • p₁.2 + b • p₂.2)
      (a • L₁ + b • L₂) = a * covSteeringSdpObj sys cost p₁.1 p₁.2 L₁ +
        b * covSteeringSdpObj sys cost p₂.1 p₂.2 L₂ := by
    simp only [covSteeringSdpObj_def, Matrix.mul_add, Matrix.mul_smul, transpose_add,
      transpose_smul, trace_add, trace_smul, smul_eq_mul]; ring
  rw [hval₁, hval₂] at hlin; linarith [hmin, hlin]
end CovTraceAndSdp

/-- Trace expansion of `covSteeringObj` along `optCovGainOfOrthogonal` for orthogonal `T`
(`T * Tᵀ = 1`). -/
theorem covSteeringObj_optCovGainOfOrthogonal (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) {S₀ Sd T : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (hSd : Sd.PosSemidef) (hT : T * Tᵀ = 1) :
    covSteeringObj sys cost S₀ (optCovGainOfOrthogonal sys cost S₀ Sd T) = optCovVal sys cost S₀ Sd
      + 2 * nuclearNorm (omegaMat sys cost S₀ Sd) + 2 * (omegaMat sys cost S₀ Sd * T).trace := by
  let S0s := CFC.sqrt S₀; let Sds := CFC.sqrt Sd; let G := controllabilityGramian sys
  let A1 := theta1Mat sys cost * (bnMat sys)ᵀ * G⁻¹ * Sds
  have hS0_inv_mul : S0s⁻¹ * S0s = 1 := nonsing_inv_mul _ (isUnit_det_sqrt_of_posDef hS₀)
  have hS0_sq : S0s * S0sᵀ = S₀ := PosSemidef.sqrt_mul_transpose_sqrt hS₀.posSemidef
  have hSd_sq : Sds * Sdsᵀ = Sd := PosSemidef.sqrt_mul_transpose_sqrt hSd
  have hGinv_symm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [transpose_nonsing_inv, (isSymm_controllabilityGramian sys).eq]
  let L0 := optCovGainOfOrthogonal sys cost S₀ Sd T
  have hL0_sqrt : L0 * S0s = A1 * T - theta4Mat sys cost * S0s := by
    dsimp only [L0]; rw [optCovGainOfOrthogonal_def, covParticularGain_def, Matrix.sub_mul]
    have ha : theta1Mat sys cost * ((bnMat sys)ᵀ * G⁻¹ * (Sds * T * S0s⁻¹)) * S0s = A1 * T := by
      simp only [A1, Matrix.mul_assoc, hS0_inv_mul, Matrix.mul_one]
    have hb : theta1Mat sys cost * ((bnMat sys)ᵀ * G⁻¹ * stateTransition sys N 0) * S0s =
        theta1Mat sys cost * theta3Mat sys * S0s := by
      simp only [theta3Mat_def, G, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, ha, hb, theta4Mat_def, Matrix.add_mul]; abel
  have hState_sqrt : (gammaMat sys + huMat sys * L0) * S0s =
      huMat sys * A1 * T + theta5Mat sys cost * S0s := by
    rw [Matrix.add_mul, Matrix.mul_assoc, hL0_sqrt, Matrix.mul_sub, theta5Mat_def, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]; abel
  have hA1_gram : (A1 * T) * (A1 * T)ᵀ =
      theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ := by
    have h1 : (A1 * T) * (A1 * T)ᵀ = A1 * (T * Tᵀ) * A1ᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [h1, hT, Matrix.mul_one]
    simp only [A1, zCovMat_def, G, transpose_mul, transpose_transpose, hGinv_symm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Sds, hSd_sq]
  have hgram_eq : ∀ {ι : Type} [Fintype ι] (W : Matrix ι ι ℝ) (B : Matrix ι (Fin n) ℝ),
      (W * B * S₀ * Bᵀ).trace = (W * (B * S0s) * (B * S0s)ᵀ).trace := fun W B ↦ by
    congr 1; rw [← hS0_sq]; simp only [transpose_mul, Matrix.mul_assoc]
  have hmul_sq : ∀ {ι : Type} [Fintype ι] (X : Matrix ι (Fin n) ℝ),
      (X * S0s) * (X * S0s)ᵀ = X * S₀ * Xᵀ := fun X ↦ by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S0s, hS0_sq]
    simp only [Matrix.mul_assoc]
  have hHuA1 : (huMat sys * A1 * T) * (huMat sys * A1 * T)ᵀ =
      huMat sys * theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ * (huMat sys)ᵀ := by
    have h1 : (huMat sys * A1 * T) * (huMat sys * A1 * T)ᵀ =
        huMat sys * ((A1 * T) * (A1 * T)ᵀ) * (huMat sys)ᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [h1, hA1_gram]; simp only [Matrix.mul_assoc]
  have htrR : (rStack cost * L0 * S₀ * L0ᵀ).trace =
      (rStack cost * (theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ +
          theta4Mat sys cost * S₀ * (theta4Mat sys cost)ᵀ)).trace -
        2 * (S0s * (theta4Mat sys cost)ᵀ * rStack cost * A1 * T).trace := by
    rw [hgram_eq (rStack cost) L0, hL0_sqrt,
      trace_mul_sub_gram (isSymm_rStack cost) (A1 * T) (theta4Mat sys cost * S0s),
      hA1_gram, hmul_sq, Matrix.mul_add, trace_add]
    congr 2; simp only [transpose_mul, sqrt_transpose_eq' S₀, S0s, Matrix.mul_assoc]
  have htrQ : (qStack cost * (gammaMat sys + huMat sys * L0) * S₀ *
        (gammaMat sys + huMat sys * L0)ᵀ).trace =
      (qStack cost *
          (huMat sys * theta1Mat sys cost * zCovMat sys Sd * (theta1Mat sys cost)ᵀ * (huMat sys)ᵀ +
            theta5Mat sys cost * S₀ * (theta5Mat sys cost)ᵀ)).trace +
        2 * (S0s * (theta5Mat sys cost)ᵀ * qStack cost * huMat sys * A1 * T).trace := by
    rw [hgram_eq (qStack cost) (gammaMat sys + huMat sys * L0), hState_sqrt,
      trace_mul_add_gram (isSymm_qStack cost) (huMat sys * A1 * T) (theta5Mat sys cost * S0s),
      hHuA1, hmul_sq, Matrix.mul_add, trace_add]
    congr 2; simp only [transpose_mul, sqrt_transpose_eq' S₀, S0s, Matrix.mul_assoc]
  have hΩ_tr : (S0s * (theta5Mat sys cost)ᵀ * qStack cost * huMat sys * A1 * T).trace -
      (S0s * (theta4Mat sys cost)ᵀ * rStack cost * A1 * T).trace =
      (omegaMat sys cost S₀ Sd * T).trace := by
    rw [← trace_sub, omegaMat_def]; congr 1
    simp only [A1, S0s, Sds, G, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [covSteeringObj_def]; dsimp only [L0] at htrR htrQ
  rw [htrR, htrQ, optCovVal_def]; linarith [hΩ_tr]
/-- For any SVD $\Omega = U_\Omega \mathrm{diag}(\sigma) V_\Omega^\top$ and null-space basis `D`,
$\mathbf{L}^\star = \mathbf{h} + \mathbf{D} Z$ with $T = -V_\Omega U_\Omega^\top$ is feasible,
achieves `optCovVal`, and globally minimizes `covSteeringObj` over `covSteeringFeasible`. -/
theorem optCovGain_mem_and_isMinOn_of_svd {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m)
    {S₀ Sd : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) (hSd : Sd.PosSemidef)
    {d : ℕ} {D : Matrix (Fin N × Fin m) (Fin d) ℝ} (hD : IsNullSpaceBasis sys D)
    {UΩ VΩ : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hU : UΩᵀ * UΩ = 1) (hV : VΩᵀ * VΩ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hΩ : omegaMat sys cost S₀ Sd = UΩ * diagonal σ * VΩᵀ) :
    let T := -VΩ * UΩᵀ; let h := covParticularGain sys S₀ Sd T
    let M := meanCovWeightMat sys cost
    let Z := -(Dᵀ * M * D)⁻¹ * Dᵀ * (M * h + (huMat sys)ᵀ * qStack cost * gammaMat sys)
    let LStar := h + D * Z
    LStar ∈ covSteeringFeasible sys S₀ Sd ∧
      covSteeringObj sys cost S₀ LStar = optCovVal sys cost S₀ Sd ∧
      IsMinOn (covSteeringObj sys cost S₀) (covSteeringFeasible sys S₀ Sd) LStar := by
  intro T h M Z LStar
  have hLStar_eq : LStar = optCovGainOfOrthogonal sys cost S₀ Sd T :=
    (optCovGainOfOrthogonal_eq_of_isNullSpaceBasis hctrl cost hD S₀ Sd T).symm
  have hT_orth : T * Tᵀ = 1 := by
    have h1 : (-VΩ * UΩᵀ) * (-VΩ * UΩᵀ)ᵀ = VΩ * (UΩᵀ * UΩ) * VΩᵀ := by
      simp only [transpose_mul, transpose_neg, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, Matrix.mul_assoc]
    dsimp only [T]; rw [h1, hU, Matrix.mul_one, mul_eq_one_comm.mp hV]
  have hfeas : LStar ∈ covSteeringFeasible sys S₀ Sd := by
    rw [hLStar_eq, mem_covSteeringFeasible_iff_exists_orthogonal hctrl cost hS₀ hSd]
    exact ⟨T, hT_orth, rfl⟩
  have hmax := mem_traceMaximizerSet_iff.mp (mul_transpose_mem_traceMaximizerSet_of_svd hU hV hσ hΩ)
  have htrT : (omegaMat sys cost S₀ Sd * T).trace = -nuclearNorm (omegaMat sys cost S₀ Sd) := by
    rw [show T = -(VΩ * UΩᵀ) by simp [T], Matrix.mul_neg, trace_neg, hmax.2]
  have hval : covSteeringObj sys cost S₀ LStar = optCovVal sys cost S₀ Sd := by
    rw [hLStar_eq, covSteeringObj_optCovGainOfOrthogonal sys cost hS₀ hSd hT_orth, htrT]; ring
  refine ⟨hfeas, hval, fun L hL ↦ ?_⟩
  change covSteeringObj sys cost S₀ LStar ≤ covSteeringObj sys cost S₀ L; rw [hval]
  obtain ⟨T', hT'_orth, hBL'⟩ :=
    (mem_covSteeringFeasible_iff_exists_orthogonal hctrl cost hS₀ hSd L).mp hL
  rw [covSteeringObj_eq_optCovGain_add_trace sys cost (isHermitian_iff_isSymm.mp hS₀.isHermitian)
      Sd T' hBL', covSteeringObj_optCovGainOfOrthogonal sys cost hS₀ hSd hT'_orth]
  have hpsd_diff := trace_quad_nonneg (posDef_meanCovWeightMat sys cost).posSemidef hS₀.posSemidef
    (L - optCovGainOfOrthogonal sys cost S₀ Sd T')
  have hnormT' : |(omegaMat sys cost S₀ Sd * T').trace| ≤ nuclearNorm (omegaMat sys cost S₀ Sd) :=
    by
    open scoped Matrix.Norms.L2Operator in
    have hop : ‖T'‖ ≤ 1 := by
      rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
        conjTranspose_eq_transpose_of_trivial, mul_eq_one_comm.mp hT'_orth, sub_self]
      exact PosSemidef.zero
    exact abs_trace_mul_le_nuclearNorm_of_opNorm_le_one hop
  linarith [(abs_le.mp hnormT').1, hpsd_diff]
/-- Under controllability, `optCovVal` is the global minimum of `covSteeringObj` over
`covSteeringFeasible`. -/
theorem isLeast_covSteeringObj {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    (cost : QuadraticCost N n m) {S₀ Sd : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef)
    (hSd : Sd.PosSemidef) :
    IsLeast (covSteeringObj sys cost S₀ '' covSteeringFeasible sys S₀ Sd)
      (optCovVal sys cost S₀ Sd) := by
  obtain ⟨D, hD⟩ := exists_isNullSpaceBasis hctrl
  obtain ⟨UΩ, VΩ, σ, hU, hV, hσ, hΩ⟩ := exists_real_svd (omegaMat sys cost S₀ Sd)
  obtain ⟨hfeas, hval, hmin⟩ := optCovGain_mem_and_isMinOn_of_svd hctrl cost hS₀ hSd hD hU hV hσ hΩ
  refine ⟨⟨_, hfeas, hval⟩, ?_⟩; rintro _ ⟨L, hL, rfl⟩; rw [← hval]; exact hmin hL
/-- Combined finite-dimensional optimality of `optMeanVal + optCovVal` over feasible initial-state
affine feedback policies. -/
theorem isLeast_expectedTotalCost_affineFeedbackKernel {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) (cost : QuadraticCost N n m) (μ₀ μd : EuclideanSpace ℝ (Fin n))
    {S₀ Sd : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) (hSd : Sd.PosSemidef) :
    IsLeast ((fun p : EuclideanSpace ℝ (Fin N × Fin m) × Matrix (Fin N × Fin m) (Fin n) ℝ ↦
      expectedTotalCost sys cost (multivariateGaussian μ₀ S₀) (affineFeedbackKernel μ₀ p.1 p.2)) ''
      {p | IsGaussianCovSteeringFeasible sys μ₀ S₀ μd Sd (affineFeedbackKernel μ₀ p.1 p.2)})
      (optMeanVal sys cost μ₀ μd + optCovVal sys cost S₀ Sd) := by
  obtain ⟨uStar, huStar, hvalU⟩ := (isLeast_meanSteeringObj hctrl cost μ₀ μd).1
  obtain ⟨LStar, hLStar, hvalL⟩ := (isLeast_covSteeringObj hctrl cost hS₀ hSd).1
  refine ⟨⟨(uStar, LStar), ?_, ?_⟩, ?_⟩
  · rw [Set.mem_ofPred_eq,
      isGaussianCovSteeringFeasible_affineFeedbackKernel_iff sys μ₀ hS₀.posSemidef μd hSd]
    exact ⟨huStar, hLStar⟩
  · dsimp only; rw [expectedTotalCost_affineFeedbackKernel sys cost μ₀ hS₀.posSemidef, hvalU, hvalL]
  · rintro _ ⟨⟨uBar, L⟩, hp, rfl⟩
    rw [Set.mem_ofPred_eq,
      isGaussianCovSteeringFeasible_affineFeedbackKernel_iff sys μ₀ hS₀.posSemidef μd hSd] at hp
    dsimp only; rw [expectedTotalCost_affineFeedbackKernel sys cost μ₀ hS₀.posSemidef]
    exact add_le_add ((isLeast_meanSteeringObj hctrl cost μ₀ μd).2 ⟨uBar, hp.1, rfl⟩)
      ((isLeast_covSteeringObj hctrl cost hS₀ hSd).2 ⟨L, hp.2, rfl⟩)
private lemma theta1Mat_mul_bnMat_transpose_mul_inv_gramian_of_Q_eq_zero
    {sys : LinearDynamics N n m} (hctrl : sys.IsControllable) {cost : QuadraticCost N n m}
    (hQ : cost.Q = 0) : theta1Mat sys cost * (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹ =
    (rStack cost)⁻¹ * (bnMat sys)ᵀ * (bnMat sys * (rStack cost)⁻¹ * (bnMat sys)ᵀ)⁻¹ := by
  have hq0 : qStack cost = 0 := by ext p q; simp [qStack_apply, hQ]
  have hM : meanCovWeightMat sys cost = rStack cost := by simp [meanCovWeightMat_def, hq0]
  rw [theta1Mat_eq_inv_mul, hM]
  calc (rStack cost)⁻¹ * (bnMat sys)ᵀ * (bnMat sys * (rStack cost)⁻¹ * (bnMat sys)ᵀ)⁻¹ *
          bnMat sys * (bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹
      = (rStack cost)⁻¹ * (bnMat sys)ᵀ * (bnMat sys * (rStack cost)⁻¹ * (bnMat sys)ᵀ)⁻¹ *
          ((bnMat sys * (bnMat sys)ᵀ) * (controllabilityGramian sys)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (rStack cost)⁻¹ * (bnMat sys)ᵀ * (bnMat sys * (rStack cost)⁻¹ * (bnMat sys)ᵀ)⁻¹ := by
        rw [bnMat_mul_transpose, mul_nonsing_inv _ (isControllable_iff.mp hctrl), Matrix.mul_one]
/-- Pure control-energy specialization (`cost.Q = 0`) of `optCovGainOfOrthogonal`. -/
theorem optCovGainOfOrthogonal_of_Q_eq_zero {sys : LinearDynamics N n m}
    (hctrl : sys.IsControllable) {cost : QuadraticCost N n m} (hQ : cost.Q = 0)
    (S₀ Sd T : Matrix (Fin n) (Fin n) ℝ) : optCovGainOfOrthogonal sys cost S₀ Sd T =
    (rStack cost)⁻¹ * (bnMat sys)ᵀ * (bnMat sys * (rStack cost)⁻¹ * (bnMat sys)ᵀ)⁻¹ *
      (CFC.sqrt Sd * T * (CFC.sqrt S₀)⁻¹ - stateTransition sys N 0) := by
  have hq0 : qStack cost = 0 := by ext p q; simp [qStack_apply, hQ]
  have hΘ2 : theta2Mat sys cost = 0 := by simp [theta2Mat_def, hq0]
  rw [optCovGainOfOrthogonal_def, hΘ2, sub_zero, covParticularGain_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, theta1Mat_mul_bnMat_transpose_mul_inv_gramian_of_Q_eq_zero hctrl hQ]
/-- Pure control-energy specialization (`cost.Q = 0`) of `omegaMat`. -/
theorem omegaMat_of_Q_eq_zero {sys : LinearDynamics N n m} (hctrl : sys.IsControllable)
    {cost : QuadraticCost N n m} (hQ : cost.Q = 0) (S₀ Sd : Matrix (Fin n) (Fin n) ℝ) :
    omegaMat sys cost S₀ Sd =
      -(CFC.sqrt S₀ * (stateTransition sys N 0)ᵀ *
        (bnMat sys * (rStack cost)⁻¹ * (bnMat sys)ᵀ)⁻¹ * CFC.sqrt Sd) := by
  have hq0 : qStack cost = 0 := by ext p q; simp [qStack_apply, hQ]
  have hM : meanCovWeightMat sys cost = rStack cost := by simp [meanCovWeightMat_def, hq0]
  have hΘ2 : theta2Mat sys cost = 0 := by simp [theta2Mat_def, hq0]
  let R := rStack cost; let B := bnMat sys; let SR := B * R⁻¹ * Bᵀ
  have hSR : SR⁻¹ * SR = 1 := nonsing_inv_mul _ (by
    simpa only [SR, B, R, hM] using
      isUnit_det_bnMat_mul_inv_meanCovWeightMat_mul_transpose hctrl cost)
  have hR_symm : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, (isSymm_rStack cost).eq]
  have hSR_symm : (SR⁻¹)ᵀ = SR⁻¹ := by
    rw [transpose_nonsing_inv]
    simp only [SR, transpose_mul, transpose_transpose, hR_symm, Matrix.mul_assoc]
  have hΘ1BG := theta1Mat_mul_bnMat_transpose_mul_inv_gramian_of_Q_eq_zero hctrl hQ
  have hΘ4 : theta4Mat sys cost = R⁻¹ * Bᵀ * SR⁻¹ * stateTransition sys N 0 := by
    rw [theta4Mat_def, hΘ2, add_zero, theta3Mat_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΘ1BG]
  have hΘ4tR : (theta4Mat sys cost)ᵀ * R = (stateTransition sys N 0)ᵀ * SR⁻¹ * B := by
    have hRR := nonsing_inv_mul R ((isUnit_iff_isUnit_det _).mp (posDef_rStack cost).isUnit)
    rw [hΘ4]; simp only [transpose_mul, transpose_transpose, hR_symm, hSR_symm, Matrix.mul_assoc,
      hRR, Matrix.mul_one]
  rw [omegaMat_def, hq0, Matrix.mul_zero, Matrix.zero_mul, zero_sub, hΘ4tR]
  have htail : B * (theta1Mat sys cost * Bᵀ * (controllabilityGramian sys)⁻¹) = 1 := by
    rw [hΘ1BG]
    calc B * ((rStack cost)⁻¹ * Bᵀ * (B * (rStack cost)⁻¹ * Bᵀ)⁻¹)
        = SR * SR⁻¹ := by simp only [SR, R, B, Matrix.mul_assoc]
      _ = 1 := mul_eq_one_comm.mp hSR
  calc CFC.sqrt S₀ * -((stateTransition sys N 0)ᵀ * SR⁻¹ * B) * theta1Mat sys cost * Bᵀ *
          (controllabilityGramian sys)⁻¹ * CFC.sqrt Sd
      = -(CFC.sqrt S₀ * (stateTransition sys N 0)ᵀ * SR⁻¹ *
          (B * (theta1Mat sys cost * Bᵀ * (controllabilityGramian sys)⁻¹)) * CFC.sqrt Sd) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(CFC.sqrt S₀ * (stateTransition sys N 0)ᵀ * SR⁻¹ * CFC.sqrt Sd) := by
        rw [htail, Matrix.mul_one]
end OptimalCovarianceSteering
end Papers.arxiv_2501_02866
end
end
