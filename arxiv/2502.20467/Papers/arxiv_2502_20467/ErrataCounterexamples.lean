module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María González-Calderón, María Jaenada,
   Leandro Pardo, "Robust statistical inference for accelerated life-tests with one-shot devices
   under log-logistic distributions", arXiv:2502.20467, https://arxiv.org/abs/2502.20467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20467.InfluenceFunctions
public import Papers.arxiv_2502_20467.WaldConsistency
public import Papers.arxiv_2502_20467.RaoConsistency

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Intended-Domain Joint Non-Vacuity Witness and Statement Discrepancy Counterexamples

For González-Calderón, Jaenada, and Pardo (`arXiv:2502.20467v1`), this module establishes:
1. `exists_intendedDomain_joint_alt_witness`: a non-degenerate `J = 1`, `I = 4` log-logistic
   accelerated life-test design (`x_1 ∈ {0, 1}`, `τ ∈ {1, 2}`, mirroring Section 6.1) satisfying
   all standing regularity, identifiability, `J_γ` / `K_γ` / `I_F` positive-definiteness, and
   rank-`2` constraint hypotheses while jointly instantiating Theorem 3,
   Corollary 4, Wald, Section 5.2 RWMDPDE/MLE, and
   Rao limits.
2. Genuine-carrier counterexamples for every statement discrepancy in Sections 2, 3, 4
(`\label{eq:ecuacionesIF}`, Theorems 5–7), 5.1 (`\label{def:Wald}`,
   Fraser consistency, stress-factor Example), and 5.2 (Restricted MLE Corollary, Proposition
   `\label{result:rao}`, Definition `\label{def:Rao}`).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace Papers.arxiv_2502_20467

/-! ### 1. Concrete Intended-Domain Joint Non-Vacuity Witness (`J = 1`, `I = 4`) -/

section JointNonVacuityWitness

/-- Four-stratum single-factor (`J = 1`) design matrix with `x_{i,0} = 1`, `x_{i,1} ∈ {0, 1}`. -/
def altWitnessX : Fin 4 → Fin 2 → ℝ
  | 0 | 1 => ![1, 0]
  | 2 | 3 => ![1, 1]

/-- Inspection times `τ = (1, 2, 1, 2)` across the four testing strata. -/
def altWitnessTau : Fin 4 → ℝ := ![1, 2, 1, 2]

/-- Balanced asymptotic stratum allocation weights `w_i = 1 / 4`. -/
def altWitnessW : Fin 4 → ℝ := fun _ ↦ 1 / 4

/-- Balanced sample allocation sequence `K_m(i) = m + 1` per stratum. -/
def altWitnessK : ℕ → Fin 4 → ℕ := fun m _ ↦ m + 1

/-- Reference log-linear parameter `θ₀ = 0` (`α_i = 1`, `β_i = 1` across all strata). -/
def altWitnessTheta0 : ParamSpace 1 := 0

/-- Compact parameter domain `closedBall 0 1` containing `altWitnessTheta0` in its interior. -/
def altWitnessParamSet : Set (ParamSpace 1) := Metric.closedBall 0 1

/-- Composite null constraint `m(θ) = (a_1, b_1)` testing zero stress effect on scale and shape. -/
def altWitnessConstraint (θ : ParamSpace 1) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![aParam θ 1, bParam θ 1]

/-- Constant transposed Jacobian `M(θ)` of size `4 × 2` for `altWitnessConstraint`. -/
def altWitnessJacobianT : ParamSpace 1 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := fun _ ↦
  Matrix.of fun s k ↦
    if k = 0 then (if s = Sum.inl 1 then 1 else 0) else (if s = Sum.inr 1 then 1 else 0)

/-- Positivity of every inspection time in `altWitnessTau`. -/
theorem altWitnessTau_pos (i : Fin 4) : 0 < altWitnessTau i := by
  fin_cases i <;> norm_num [altWitnessTau]

/-- True Bernoulli product sampling measure at `altWitnessTheta0` for allocation `K`. -/
def altWitnessSampleMeasure (K : Fin 4 → ℕ) : Measure (DeviceSample K) :=
  altSampleMeasure (fun i ↦ ⟨modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i,
    (modelFailureProb_pos altWitnessTheta0 (altWitnessTau_pos i)).le,
    (modelFailureProb_lt_one altWitnessTheta0 (altWitnessTau_pos i)).le⟩) K

/-- Unfolding lemma for `altWitnessSampleMeasure`. -/
theorem altWitnessSampleMeasure_def (K : Fin 4 → ℕ) :
    altWitnessSampleMeasure K = altSampleMeasure (fun i ↦
      ⟨modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i,
        (modelFailureProb_pos altWitnessTheta0 (altWitnessTau_pos i)).le,
        (modelFailureProb_lt_one altWitnessTheta0 (altWitnessTau_pos i)).le⟩) K := rfl

instance isProbabilityMeasure_altWitnessSampleMeasure (K : Fin 4 → ℕ) :
    IsProbabilityMeasure (altWitnessSampleMeasure K) := by
  rw [altWitnessSampleMeasure_def]; infer_instance

/-- Positivity of every stratum weight in `altWitnessW`. -/
theorem altWitnessW_pos (i : Fin 4) : 0 < altWitnessW i := by norm_num [altWitnessW]

/-- Nonnegativity of every stratum weight in `altWitnessW`. -/
theorem altWitnessW_nonneg (i : Fin 4) : 0 ≤ altWitnessW i := (altWitnessW_pos i).le

/-- Compactness of `altWitnessParamSet`. -/
theorem isCompact_altWitnessParamSet : IsCompact altWitnessParamSet :=
  isCompact_closedBall (0 : ParamSpace 1) 1

/-- Interior membership `altWitnessTheta0 ∈ interior altWitnessParamSet`. -/
theorem altWitnessTheta0_mem_interior : altWitnessTheta0 ∈ interior altWitnessParamSet :=
  Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)

private lemma quad_pos_of_posDef {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ}
    (hA : A.PosDef) {v : κ → ℝ} (hv : v ≠ 0) : 0 < star v ⬝ᵥ (A *ᵥ v) :=
  (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv

private lemma logLinearAlpha_altWitnessTheta0 (x : Fin 2 → ℝ) :
    logLinearAlpha x altWitnessTheta0 = 1 := by
  simp [logLinearAlpha_def, altWitnessTheta0, aParam_def]

private lemma logLinearBeta_altWitnessTheta0 (x : Fin 2 → ℝ) :
    logLinearBeta x altWitnessTheta0 = 1 := by
  simp [logLinearBeta_def, altWitnessTheta0, bParam_def]

private lemma modelFailureProb_altWitnessTheta0 (i : Fin 4) :
    modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i =
      altWitnessTau i / (altWitnessTau i + 1) := by
  rw [modelFailureProb_eq altWitnessTheta0 (altWitnessTau_pos i),
    logLinearAlpha_altWitnessTheta0, logLinearBeta_altWitnessTheta0, Real.rpow_one, Real.one_rpow]

private lemma log_eq_of_modelFailureProb_eq_theta0 {θ : ParamSpace 1} {i : Fin 4}
    (hi : modelFailureProb altWitnessX altWitnessTau θ i =
      modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i) :
    logLinearBeta (altWitnessX i) θ * Real.log (altWitnessTau i) = Real.log (altWitnessTau i) +
      logLinearBeta (altWitnessX i) θ * Real.log (logLinearAlpha (altWitnessX i) θ) := by
  have hτ := altWitnessTau_pos i; have hα := logLinearAlpha_pos (altWitnessX i) θ
  set α := logLinearAlpha (altWitnessX i) θ; set β := logLinearBeta (altWitnessX i) θ
  rw [modelFailureProb_eq θ hτ, modelFailureProb_altWitnessTheta0] at hi
  have htβ : 0 < (altWitnessTau i) ^ β := Real.rpow_pos_of_pos hτ β
  have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  have hcross := (div_eq_div_iff (by positivity) (by positivity)).mp hi
  have hlog := congrArg Real.log (by linarith : (altWitnessTau i) ^ β = altWitnessTau i * α ^ β)
  rwa [Real.log_rpow hτ, Real.log_mul hτ.ne' hαβ.ne', Real.log_rpow hα] at hlog

/-- Global identifiability of `altWitnessTheta0` across `ParamSpace 1` under `altWitness`. -/
theorem altWitness_identifiable (θ : ParamSpace 1)
    (h : ∀ i, 0 < altWitnessW i → modelFailureProb altWitnessX altWitnessTau θ i =
      modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i) :
    θ = altWitnessTheta0 := by
  have hi (i : Fin 4) := log_eq_of_modelFailureProb_eq_theta0 (h i (altWitnessW_pos i))
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hα_zero (i : Fin 4) (hτ : altWitnessTau i = 1) :
      Real.log (logLinearAlpha (altWitnessX i) θ) = 0 := by
    have h_i := hi i; rw [hτ, Real.log_one, mul_zero, zero_add] at h_i
    exact (mul_eq_zero.mp h_i.symm).resolve_left (logLinearBeta_pos _ _).ne'
  have hβ_zero (i : Fin 4) (hτ : altWitnessTau i = 2)
      (hα : Real.log (logLinearAlpha (altWitnessX i) θ) = 0) :
      Real.log (logLinearBeta (altWitnessX i) θ) = 0 := by
    have h_i := hi i; rw [hτ, hα, mul_zero, add_zero] at h_i
    simp [show logLinearBeta (altWitnessX i) θ = 1 from mul_right_cancel₀ hlog2 (by linarith)]
  have ha0 : aParam θ 0 = 0 := by
    simpa [log_logLinearAlpha, Fin.sum_univ_two, altWitnessX] using hα_zero 0 rfl
  have hb0 : bParam θ 0 = 0 := by
    simpa [log_logLinearBeta, Fin.sum_univ_two, altWitnessX] using hβ_zero 1 rfl
      (by simp [log_logLinearAlpha, Fin.sum_univ_two, altWitnessX, ha0])
  have ha1 : aParam θ 1 = 0 := by
    simpa [log_logLinearAlpha, Fin.sum_univ_two, altWitnessX, ha0] using hα_zero 2 rfl
  have hb1 : bParam θ 1 = 0 := by
    simpa [log_logLinearBeta, Fin.sum_univ_two, altWitnessX, hb0] using hβ_zero 3 rfl
      (by simp [log_logLinearAlpha, Fin.sum_univ_two, altWitnessX, ha0, ha1])
  ext s; rcases s with j | j <;> fin_cases j
  · simpa [aParam_def, altWitnessTheta0] using ha0
  · simpa [aParam_def, altWitnessTheta0] using ha1
  · simpa [bParam_def, altWitnessTheta0] using hb0
  · simpa [bParam_def, altWitnessTheta0] using hb1

private lemma scoreUnit_dot_eq_zero_imp {v : Fin 2 ⊕ Fin 2 → ℝ}
    (h : ∀ i : Fin 4, ∑ s : Fin 2 ⊕ Fin 2,
      (logLogisticScoreUnit altWitnessX altWitnessTau altWitnessTheta0 i).ofLp s * v s = 0) :
    v = 0 := by
  have heval (i : Fin 4) : -(altWitnessX i 0 * v (Sum.inl 0) + altWitnessX i 1 * v (Sum.inl 1)) +
      Real.log (altWitnessTau i) *
        (altWitnessX i 0 * v (Sum.inr 0) + altWitnessX i 1 * v (Sum.inr 1)) = 0 := by
    have hi := h i; simp only [logLogisticScoreUnit_def, logLinearAlpha_altWitnessTheta0,
      logLinearBeta_altWitnessTheta0, div_one, one_mul, mkParam_def, WithLp.ofLp_toLp,
      Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr] at hi; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h0 := heval 0; have h1 := heval 1; have h2 := heval 2; have h3 := heval 3
  change -(1 * v (Sum.inl 0) + 0 * v (Sum.inl 1)) + Real.log 1 * _ = 0 at h0
  change -(1 * v (Sum.inl 0) + 0 * v (Sum.inl 1)) +
    Real.log 2 * (1 * v (Sum.inr 0) + 0 * v (Sum.inr 1)) = 0 at h1
  change -(1 * v (Sum.inl 0) + 1 * v (Sum.inl 1)) + Real.log 1 * _ = 0 at h2
  change -(1 * v (Sum.inl 0) + 1 * v (Sum.inl 1)) +
    Real.log 2 * (1 * v (Sum.inr 0) + 1 * v (Sum.inr 1)) = 0 at h3
  rw [Real.log_one] at h0 h2
  have hinl0 : v (Sum.inl 0) = 0 := by linarith
  have hinl1 : v (Sum.inl 1) = 0 := by linarith
  have hinr0 : v (Sum.inr 0) = 0 := by nlinarith
  have hinr1 : v (Sum.inr 1) = 0 := by nlinarith
  ext s; rcases s with j | j <;> fin_cases j
  · exact hinl0
  · exact hinl1
  · exact hinr0
  · exact hinr1

/-- Positive definiteness of `logLogisticJMatrix` on the witness design for every `γ : ℝ`. -/
theorem posDef_altWitness_JMatrix (γ : ℝ) :
    (logLogisticJMatrix altWitnessX altWitnessTau altWitnessW γ altWitnessTheta0).PosDef := by
  have hpsd := posSemidef_logLogisticJMatrix altWitnessX altWitnessTau altWitnessW_nonneg
    altWitnessTau_pos γ altWitnessTheta0
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hpsd.isHermitian, fun v hv ↦ ?_⟩
  rw [logLogisticJMatrix_def]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  let c (i : Fin 4) : ℝ := altWitnessW i *
    (modelSurvivalProb altWitnessX altWitnessTau altWitnessTheta0 i *
      modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i) ^ 2 *
    ((modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i) ^ (γ - 1) +
      (modelSurvivalProb altWitnessX altWitnessTau altWitnessTheta0 i) ^ (γ - 1))
  have hquad (i : Fin 4) :
      star v ⬝ᵥ (infoBlockMatrix altWitnessX altWitnessTau altWitnessTheta0 i).mulVec v =
        (∑ s, (logLogisticScoreUnit altWitnessX altWitnessTau altWitnessTheta0 i).ofLp s *
          v s) ^ 2 := by
    simp only [infoBlockMatrix_def, star_trivial, dotProduct, Matrix.mulVec,
      Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, sq]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc_pos (i : Fin 4) : 0 < c i := by
    have hF := modelFailureProb_pos (x := altWitnessX) altWitnessTheta0 (altWitnessTau_pos i)
    have hR := modelSurvivalProb_pos (x := altWitnessX) altWitnessTheta0 (altWitnessTau_pos i)
    have := Real.rpow_pos_of_pos hF (γ - 1); have := Real.rpow_pos_of_pos hR (γ - 1)
    have := altWitnessW_pos i; dsimp only [c]; positivity
  have hnn (j : Fin 4) : 0 ≤ c j *
      (star v ⬝ᵥ (infoBlockMatrix altWitnessX altWitnessTau altWitnessTheta0 j).mulVec v) := by
    rw [hquad j]; exact mul_nonneg (hc_pos j).le (sq_nonneg _)
  by_contra hle; push Not at hle
  have hsum0 := le_antisymm hle (Finset.sum_nonneg fun j _ ↦ hnn j)
  refine hv (scoreUnit_dot_eq_zero_imp fun i ↦ ?_)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum0 i (Finset.mem_univ i)
  rw [hquad i] at hi; exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hc_pos i).ne')

/-- Nonsingularity (`IsUnit det`) of `logLogisticJMatrix` on the witness design for all `γ`. -/
theorem isUnit_det_altWitness_JMatrix (γ : ℝ) :
    IsUnit (logLogisticJMatrix altWitnessX altWitnessTau altWitnessW γ altWitnessTheta0).det :=
  (posDef_logLogisticJMatrix_iff_isUnit_det altWitnessX altWitnessTau altWitnessW_nonneg
    altWitnessTau_pos γ altWitnessTheta0).mp (posDef_altWitness_JMatrix γ)

/-- Positive definiteness of `logLogisticKMatrix` on the witness design for every `γ : ℝ`. -/
theorem posDef_altWitness_KMatrix (γ : ℝ) :
    (logLogisticKMatrix altWitnessX altWitnessTau altWitnessW γ altWitnessTheta0).PosDef :=
  (posDef_logLogisticKMatrix_iff_posDef_logLogisticJMatrix altWitnessX altWitnessTau
    altWitnessW_nonneg altWitnessTau_pos γ altWitnessTheta0).mpr (posDef_altWitness_JMatrix γ)

/-- Positive definiteness of `logLogisticFisherMatrix` on the witness design. -/
theorem posDef_altWitness_FisherMatrix :
    (logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0).PosDef := by
  rw [← logLogisticJMatrix_zero_eq_fisher]; exact posDef_altWitness_JMatrix 0

/-- Nonsingularity (`IsUnit det`) of `logLogisticFisherMatrix` on the witness design. -/
theorem isUnit_det_altWitness_FisherMatrix :
    IsUnit (logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0).det :=
  by rw [← logLogisticJMatrix_zero_eq_fisher]; exact isUnit_det_altWitness_JMatrix 0

/-- The null constraint `altWitnessConstraint` vanishes at `altWitnessTheta0`. -/
theorem altWitnessConstraint_theta0 : altWitnessConstraint altWitnessTheta0 = 0 := by
  ext k; fin_cases k <;> simp [altWitnessConstraint, altWitnessTheta0, aParam_def, bParam_def]

private lemma altWitnessConstraint_eq_lin : altWitnessConstraint = LinearMap.toContinuousLinearMap
    (altWitnessJacobianT altWitnessTheta0).transpose.toEuclideanLin := by
  ext θ k; simp only [altWitnessConstraint, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, altWitnessJacobianT,
    Matrix.of_apply, Fintype.sum_sum_type, aParam_def, bParam_def]
  fin_cases k <;> simp

/-- Exact Fréchet derivative of `altWitnessConstraint` everywhere on `ParamSpace 1`. -/
theorem hasFDerivAt_altWitnessConstraint (θ : ParamSpace 1) :
    HasFDerivAt altWitnessConstraint
      (LinearMap.toContinuousLinearMap (altWitnessJacobianT θ).transpose.toEuclideanLin) θ := by
  change HasFDerivAt altWitnessConstraint (LinearMap.toContinuousLinearMap
    (altWitnessJacobianT altWitnessTheta0).transpose.toEuclideanLin) θ
  rw [altWitnessConstraint_eq_lin]; exact ContinuousLinearMap.hasFDerivAt _

/-- Continuity of `altWitnessConstraint`. -/
theorem continuous_altWitnessConstraint : Continuous altWitnessConstraint := by
  rw [altWitnessConstraint_eq_lin]; exact ContinuousLinearMap.continuous _

/-- Full column rank (`mulVec` injectivity) of `altWitnessJacobianT θ`. -/
theorem mulVec_altWitnessJacobianT_eq_zero (θ : ParamSpace 1) (v : Fin 2 → ℝ)
    (hv : altWitnessJacobianT θ *ᵥ v = 0) : v = 0 := by
  have h0 : v 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, altWitnessJacobianT] using
      congrFun hv (Sum.inl 1)
  have h1 : v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, altWitnessJacobianT] using
      congrFun hv (Sum.inr 1)
  ext k; fin_cases k <;> assumption

/-- Positivity of `altWitnessK m i` for every stage `m` and stratum `i`. -/
theorem altWitnessK_pos (m : ℕ) (i : Fin 4) : 0 < altWitnessK m i := Nat.succ_pos m

/-- Explicit total device count `totalDevices (altWitnessK m) = 4 * (m + 1)`. -/
theorem totalDevices_altWitnessK (m : ℕ) : totalDevices (altWitnessK m) = 4 * (m + 1) := by
  simp [totalDevices_def, altWitnessK]

/-- Divergence `totalDevices (altWitnessK m) → +∞` as `m → ∞`. -/
theorem tendsto_totalDevices_altWitnessK :
    Tendsto (fun m ↦ (totalDevices (altWitnessK m) : ℝ)) atTop atTop := by
  simp_rw [totalDevices_altWitnessK, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Exact convergence of empirical stratum proportions to `altWitnessW`. -/
theorem tendsto_weight_altWitnessK (i : Fin 4) :
    Tendsto (fun m ↦ (altWitnessK m i : ℝ) / (totalDevices (altWitnessK m) : ℝ))
      atTop (𝓝 (altWitnessW i)) := by
  refine tendsto_const_nhds.congr fun m ↦ ?_
  rw [totalDevices_altWitnessK]; dsimp only [altWitnessK, altWitnessW]; push_cast
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm]

/-- Comprehensive intended-domain joint non-vacuity theorem: on the concrete four-stratum `J = 1`
log-logistic accelerated life-test design `(altWitnessX, altWitnessTau, altWitnessW, altWitnessK,
altWitnessTheta0, altWitnessParamSet, altWitnessConstraint, altWitnessJacobianT)`, all regularity,
identifiability, positive-definiteness, full-rank constraint, and sample-allocation hypotheses hold
simultaneously, and measurable sequences of unrestricted and restricted WMDPDE (`γ > 0`) and MLE
(`γ = 0`) estimators jointly satisfy Gaussian asymptotic normality and chi-squared Wald limits. -/
theorem exists_intendedDomain_joint_alt_witness {γ : ℝ} (hγ : 0 < γ) :
    let P := fun m ↦ altWitnessSampleMeasure (altWitnessK m)
    let Z := fun (θ_s : (m : ℕ) → DeviceSample (altWitnessK m) → ParamSpace 1) m ω ↦
      √(totalDevices (altWitnessK m) : ℝ) • (θ_s m ω - altWitnessTheta0)
    (∀ i, 0 < altWitnessTau i) ∧ IsCompact altWitnessParamSet ∧
    altWitnessTheta0 ∈ interior altWitnessParamSet ∧
    (∀ θ : ParamSpace 1, (∀ i, 0 < altWitnessW i → modelFailureProb altWitnessX altWitnessTau θ i =
      modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i) → θ = altWitnessTheta0) ∧
    (∀ γ' : ℝ,
      (logLogisticJMatrix altWitnessX altWitnessTau altWitnessW γ' altWitnessTheta0).PosDef ∧
      IsUnit (logLogisticJMatrix altWitnessX altWitnessTau altWitnessW γ' altWitnessTheta0).det) ∧
    (logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0).PosDef ∧
    IsUnit (logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0).det ∧
    altWitnessConstraint altWitnessTheta0 = 0 ∧
    (∀ θ, HasFDerivAt altWitnessConstraint
      (LinearMap.toContinuousLinearMap (altWitnessJacobianT θ).transpose.toEuclideanLin) θ) ∧
    (∀ θ v, altWitnessJacobianT θ *ᵥ v = 0 → v = 0) ∧
    Tendsto (fun m ↦ (totalDevices (altWitnessK m) : ℝ)) atTop atTop ∧
    (∀ i, Tendsto (fun m ↦ (altWitnessK m i : ℝ) / (totalDevices (altWitnessK m) : ℝ))
      atTop (𝓝 (altWitnessW i))) ∧
    ∃ (θ_wmdp θ_mle θ_rwmdp θ_rmle : (m : ℕ) → DeviceSample (altWitnessK m) → ParamSpace 1),
      (∀ m, Measurable (θ_wmdp m)) ∧ (∀ m ω, θ_wmdp m ω ∈ altWitnessParamSet) ∧
      (∀ m ω, IsMinOn (weightedDPDCore altWitnessX altWitnessTau (altWitnessK m)
        (failureCount (altWitnessK m) ω) γ) altWitnessParamSet (θ_wmdp m ω)) ∧
      TendstoInDistribution (Z θ_wmdp) atTop (id : ParamSpace 1 → ParamSpace 1) P
        (multivariateGaussian 0
          (sandwichCovMatrix altWitnessX altWitnessTau altWitnessW γ altWitnessTheta0)) ∧
      WaldChiSqLimit (Fin 2) altWitnessX altWitnessTau altWitnessTau_pos altWitnessTheta0
        altWitnessK (fun m ω ↦ wmdpWaldStat altWitnessX altWitnessTau (altWitnessK m) γ
          altWitnessConstraint altWitnessJacobianT (θ_wmdp m ω)) ∧
      TendstoInDistribution (Z θ_mle) atTop (id : ParamSpace 1 → ParamSpace 1) P
        (multivariateGaussian 0
          (logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0)⁻¹) ∧
      WaldChiSqLimit (Fin 2) altWitnessX altWitnessTau altWitnessTau_pos altWitnessTheta0
        altWitnessK (fun m ω ↦ mleWaldStat altWitnessX altWitnessTau (altWitnessK m)
          altWitnessConstraint altWitnessJacobianT (θ_mle m ω)) ∧
      TendstoInDistribution (Z θ_rwmdp) atTop (id : ParamSpace 1 → ParamSpace 1) P
        (multivariateGaussian 0 (rwmdpCovMatrix altWitnessX altWitnessTau altWitnessW γ
          altWitnessJacobianT altWitnessTheta0)) ∧
      WaldChiSqLimit (Fin 2) altWitnessX altWitnessTau altWitnessTau_pos altWitnessTheta0
        altWitnessK (fun m ω ↦ wmdpRaoStat altWitnessX altWitnessTau (altWitnessK m)
          (failureCount (altWitnessK m) ω) γ altWitnessJacobianT (θ_rwmdp m ω)) ∧
      TendstoInDistribution (Z θ_rmle) atTop (id : ParamSpace 1 → ParamSpace 1) P
        (multivariateGaussian 0 (mleRestrictedCovMatrix altWitnessX altWitnessTau altWitnessW
          altWitnessJacobianT altWitnessTheta0)) ∧
      WaldChiSqLimit (Fin 2) altWitnessX altWitnessTau altWitnessTau_pos altWitnessTheta0
        altWitnessK (fun m ω ↦ mleRaoStat altWitnessX altWitnessTau (altWitnessK m)
          (failureCount (altWitnessK m) ω) altWitnessJacobianT (θ_rmle m ω)) := by
  intro P Z
  have hΘ_ne : altWitnessParamSet.Nonempty :=
    ⟨altWitnessTheta0, interior_subset altWitnessTheta0_mem_interior⟩
  have hθ₀_restr : altWitnessTheta0 ∈ restrictedParamSet altWitnessParamSet altWitnessConstraint :=
    ⟨interior_subset altWitnessTheta0_mem_interior, altWitnessConstraint_theta0⟩
  have hcont_m : ContinuousOn altWitnessConstraint altWitnessParamSet :=
    continuous_altWitnessConstraint.continuousOn
  have hex_w (m : ℕ) := exists_measurable_wmdpMinimizer altWitnessX altWitnessTau_pos
    isCompact_altWitnessParamSet hΘ_ne (altWitnessK m) γ
  have hex_m (m : ℕ) := exists_measurable_logLogisticMLE altWitnessX altWitnessTau_pos
    isCompact_altWitnessParamSet hΘ_ne (altWitnessK m)
  have hex_rw (m : ℕ) := exists_measurable_rwmdpMinimizer altWitnessX altWitnessTau_pos
    isCompact_altWitnessParamSet hcont_m hθ₀_restr (altWitnessK m) γ
  have hex_rm (m : ℕ) := exists_measurable_rwmdpMLE altWitnessX altWitnessTau_pos
    isCompact_altWitnessParamSet hcont_m hθ₀_restr (altWitnessK m)
  refine ⟨altWitnessTau_pos, isCompact_altWitnessParamSet, altWitnessTheta0_mem_interior,
    altWitness_identifiable,
    fun γ' ↦ ⟨posDef_altWitness_JMatrix γ', isUnit_det_altWitness_JMatrix γ'⟩,
    posDef_altWitness_FisherMatrix, isUnit_det_altWitness_FisherMatrix, altWitnessConstraint_theta0,
    hasFDerivAt_altWitnessConstraint, mulVec_altWitnessJacobianT_eq_zero,
    tendsto_totalDevices_altWitnessK, tendsto_weight_altWitnessK,
    fun m ↦ (hex_w m).choose, fun m ↦ (hex_m m).choose,
    fun m ↦ (hex_rw m).choose, fun m ↦ (hex_rm m).choose,
    fun m ↦ (hex_w m).choose_spec.1, fun m ↦ (hex_w m).choose_spec.2.1,
    fun m ↦ (hex_w m).choose_spec.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendstoInDistribution_wmdpMinimizer altWitnessX altWitnessTau_pos
      isCompact_altWitnessParamSet altWitnessTheta0_mem_interior (fun θ _ ↦ altWitness_identifiable
      θ) hγ (isUnit_det_altWitness_JMatrix γ) altWitnessK altWitnessK_pos
      tendsto_totalDevices_altWitnessK tendsto_weight_altWitnessK (fun m ↦ (hex_w m).choose_spec.1)
      (fun m ↦ (hex_w m).choose_spec.2.1) (fun m ↦ (hex_w m).choose_spec.2.2.1)
  · exact tendstoInDistribution_wmdpWaldStat altWitnessX altWitnessTau_pos
      isCompact_altWitnessParamSet altWitnessTheta0_mem_interior (fun θ _ ↦ altWitness_identifiable
      θ) hγ (isUnit_det_altWitness_JMatrix γ) altWitnessConstraint_theta0 hcont_m continuousOn_const
      (hasFDerivAt_altWitnessConstraint altWitnessTheta0)
      (mulVec_altWitnessJacobianT_eq_zero altWitnessTheta0) altWitnessK altWitnessK_pos
      tendsto_totalDevices_altWitnessK tendsto_weight_altWitnessK (fun m ↦ (hex_w m).choose_spec.1)
      (fun m ↦ (hex_w m).choose_spec.2.1) (fun m ↦ (hex_w m).choose_spec.2.2.1)
  · exact tendstoInDistribution_logLogisticMLE altWitnessX altWitnessTau_pos
      isCompact_altWitnessParamSet altWitnessTheta0_mem_interior (fun θ _ ↦ altWitness_identifiable
      θ) isUnit_det_altWitness_FisherMatrix altWitnessK altWitnessK_pos
      tendsto_totalDevices_altWitnessK tendsto_weight_altWitnessK (fun m ↦ (hex_m m).choose_spec.1)
      (fun m ↦ (hex_m m).choose_spec.2.1) (fun m ↦ (hex_m m).choose_spec.2.2)
  · exact tendstoInDistribution_mleWaldStat altWitnessX altWitnessTau_pos
      isCompact_altWitnessParamSet altWitnessTheta0_mem_interior (fun θ _ ↦ altWitness_identifiable
      θ) isUnit_det_altWitness_FisherMatrix altWitnessConstraint_theta0 hcont_m continuousOn_const
      (hasFDerivAt_altWitnessConstraint altWitnessTheta0)
      (mulVec_altWitnessJacobianT_eq_zero altWitnessTheta0) altWitnessK altWitnessK_pos
      tendsto_totalDevices_altWitnessK tendsto_weight_altWitnessK (fun m ↦ (hex_m m).choose_spec.1)
      (fun m ↦ (hex_m m).choose_spec.2.1) (fun m ↦ (hex_m m).choose_spec.2.2)
  · exact tendstoInDistribution_rwmdpMinimizer altWitnessX altWitnessTau_pos
      isCompact_altWitnessParamSet altWitnessTheta0_mem_interior (fun θ _ ↦ altWitness_identifiable
      θ) hγ (isUnit_det_altWitness_JMatrix γ) altWitnessConstraint_theta0 hcont_m continuousOn_const
      (fun θ _ ↦ hasFDerivAt_altWitnessConstraint θ)
      (mulVec_altWitnessJacobianT_eq_zero altWitnessTheta0) altWitnessK altWitnessK_pos
      tendsto_totalDevices_altWitnessK tendsto_weight_altWitnessK
      (fun m ↦ (hex_rw m).choose_spec.1) (fun m ↦ (hex_rw m).choose_spec.2.1)
      (fun m ↦ (hex_rw m).choose_spec.2.2.1)
  · exact tendstoInDistribution_wmdpRaoStat altWitnessX altWitnessTau_pos
      isCompact_altWitnessParamSet altWitnessTheta0_mem_interior (fun θ _ ↦ altWitness_identifiable
      θ) altWitnessConstraint_theta0 hcont_m continuousOn_const
      (fun θ _ ↦ hasFDerivAt_altWitnessConstraint θ)
      (mulVec_altWitnessJacobianT_eq_zero altWitnessTheta0) altWitnessK altWitnessK_pos
      tendsto_totalDevices_altWitnessK tendsto_weight_altWitnessK
      (fun m ↦ (hex_rw m).choose_spec.1) (fun m ↦ (hex_rw m).choose_spec.2.1) hγ
      (isUnit_det_altWitness_JMatrix γ) (fun m ↦ (hex_rw m).choose_spec.2.2.1)
  · exact tendstoInDistribution_rwmdpMLE altWitnessX altWitnessTau_pos
      isCompact_altWitnessParamSet altWitnessTheta0_mem_interior (fun θ _ ↦ altWitness_identifiable
      θ) isUnit_det_altWitness_FisherMatrix altWitnessConstraint_theta0 hcont_m continuousOn_const
      (fun θ _ ↦ hasFDerivAt_altWitnessConstraint θ)
      (mulVec_altWitnessJacobianT_eq_zero altWitnessTheta0) altWitnessK altWitnessK_pos
      tendsto_totalDevices_altWitnessK tendsto_weight_altWitnessK
      (fun m ↦ (hex_rm m).choose_spec.1) (fun m ↦ (hex_rm m).choose_spec.2.1)
      (fun m ↦ (hex_rm m).choose_spec.2.2)
  · exact tendstoInDistribution_mleRaoStat altWitnessX altWitnessTau_pos
      isCompact_altWitnessParamSet altWitnessTheta0_mem_interior (fun θ _ ↦ altWitness_identifiable
      θ) altWitnessConstraint_theta0 hcont_m continuousOn_const
      (fun θ _ ↦ hasFDerivAt_altWitnessConstraint θ)
      (mulVec_altWitnessJacobianT_eq_zero altWitnessTheta0) altWitnessK altWitnessK_pos
      tendsto_totalDevices_altWitnessK tendsto_weight_altWitnessK
      (fun m ↦ (hex_rm m).choose_spec.1) (fun m ↦ (hex_rm m).choose_spec.2.1)
      isUnit_det_altWitness_FisherMatrix (fun m ↦ (hex_rm m).choose_spec.2.2)

end JointNonVacuityWitness

/-! ### 2. Section 2 Discrepancy: Log-Logistic Hazard Peak Formula -/

section HazardPeakCounterexample

/-- Refutes the candidate hazard-peak expression `((α - 1) / β) ^ (1 / α)` for `1 < β` at both
`α = 1, β = 2` (collapsing to `0` with zero hazard) and `α = 2, β = 2` (giving `√(1 / 2) > 0`
strictly below the true maximizer `logLogisticHazardPeak 2 2 = 2`). -/
theorem erratum_section2_hazard_peak :
    ((((1 : ℝ) - 1) / 2) ^ (1 / (1 : ℝ)) = 0 ∧ logLogisticHazard 1 2 0 = 0 ∧
      logLogisticHazard 1 2 0 < logLogisticHazard 1 2 (logLogisticHazardPeak 1 2)) ∧
    ((((2 : ℝ) - 1) / 2) ^ (1 / (2 : ℝ)) = √(1 / 2) ∧ logLogisticHazardPeak 2 2 = 2 ∧
      logLogisticHazard 2 2 (√(1 / 2)) < logLogisticHazard 2 2 (logLogisticHazardPeak 2 2)) := by
  refine ⟨⟨by norm_num, by rw [logLogisticHazard_def]; norm_num, ?_⟩,
    ⟨by rw [Real.sqrt_eq_rpow]; norm_num, by rw [logLogisticHazardPeak_def]; norm_num, ?_⟩⟩
  · rw [logLogisticHazard_def, logLogisticHazardPeak_def, logLogisticHazard_def]; norm_num
  · have hpos : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hlt : √(1 / 2 : ℝ) < logLogisticHazardPeak 2 2 := by
      rw [logLogisticHazardPeak_def, Real.sqrt_lt' (by norm_num)]; norm_num
    exact strictMonoOn_logLogisticHazard_Ioc (by norm_num) (by norm_num)
      ⟨hpos, hlt.le⟩ ⟨hpos.trans hlt, le_rfl⟩ hlt

end HazardPeakCounterexample

/-! ### 3. Section 3 Corollary 4: Missing `1 / K` in `I_F(θ)` -/

section UnnormalizedFisherCounterexample

/-- On the four-stratum witness design with `K_i = 2` (`totalDevices K = 8 > 1`), omitting the
`1 / K` factor in the Fisher information sum multiplies `logLogisticFisherMatrix` by `8` and
breaks equality with `logLogisticJMatrix ... 0`, whereas normalized weights `w_i = K_i / K`
satisfy `J_0(θ₀) = I_F(θ₀)`. -/
theorem erratum_section3_unnormalized_fisher_ne_J0 :
    let K : Fin 4 → ℕ := fun _ ↦ 2
    (∀ i, 0 < K i) ∧ totalDevices K = 8 ∧
    (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) = altWitnessW ∧
    (∑ i : Fin 4, ((K i : ℝ) *
        (modelSurvivalProb altWitnessX altWitnessTau altWitnessTheta0 i *
          modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i) ^ 2 *
        ((modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i)⁻¹ +
          (modelSurvivalProb altWitnessX altWitnessTau altWitnessTheta0 i)⁻¹)) •
        infoBlockMatrix altWitnessX altWitnessTau altWitnessTheta0 i) =
      (totalDevices K : ℝ) •
        logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0 ∧
    (totalDevices K : ℝ) •
        logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0 ≠
      logLogisticJMatrix altWitnessX altWitnessTau altWitnessW 0 altWitnessTheta0 ∧
    logLogisticJMatrix altWitnessX altWitnessTau altWitnessW 0 altWitnessTheta0 =
      logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0 := by
  intro K
  have hKtot : totalDevices K = 8 := by simp [totalDevices_def, K]
  refine ⟨fun _ ↦ by norm_num [K], hKtot, by ext i; rw [hKtot]; norm_num [K, altWitnessW], ?_, ?_,
    logLogisticJMatrix_zero_eq_fisher _ _ _ _⟩
  · rw [logLogisticFisherMatrix_def, hKtot, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]; congr 1; norm_num [K, altWitnessW]; ring
  · rw [logLogisticJMatrix_zero_eq_fisher, hKtot]; intro heq
    let v : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 1
    have hpos := quad_pos_of_posDef posDef_altWitness_FisherMatrix
      (show v ≠ 0 from fun h ↦ one_ne_zero (congrFun h (Sum.inl 0)))
    have heq_quad := congrArg (fun M ↦ star v ⬝ᵥ (M *ᵥ v)) heq
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Nat.cast_ofNat] at heq_quad; linarith

end UnnormalizedFisherCounterexample

/-! ### 4. Section 4 Discrepancies: Score `(γ + 1)` Factor, IF Sign, and `1 / K_i` Averaging -/

section InfluenceFunctionCounterexamples

private lemma sum_smul_modelFailureGrad_ne_zero (θ : ParamSpace 1) {c : Fin 4 → ℝ}
    (hc : ∀ i, 0 < c i) :
    ∑ i : Fin 4, c i • modelFailureGrad altWitnessX altWitnessTau θ i ≠ 0 := by
  intro h0
  let proj0 : ParamSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inl 0)
  have ha0 : proj0 (∑ i : Fin 4, c i • modelFailureGrad altWitnessX altWitnessTau θ i) = 0 := by
    rw [h0, map_zero]
  rw [map_sum] at ha0
  have hneg : ∑ i : Fin 4, proj0 (c i • modelFailureGrad altWitnessX altWitnessTau θ i) < 0 :=
    Finset.sum_neg (fun i _ ↦ by
      rw [proj0.map_smul, smul_eq_mul]
      change c i * aParam (modelFailureGrad altWitnessX altWitnessTau θ i) 0 < 0
      rw [aParam_modelFailureGrad, show altWitnessX i 0 = 1 by fin_cases i <;> rfl, mul_one]
      have hpos := mul_pos (mul_pos
        (modelFailureProb_pos (x := altWitnessX) θ (altWitnessTau_pos i))
        (modelSurvivalProb_pos (x := altWitnessX) θ (altWitnessTau_pos i)))
        (logLinearBeta_pos (altWitnessX i) θ)
      exact mul_neg_of_pos_of_neg (hc i) (neg_lt_zero.mpr hpos)) Finset.univ_nonempty
  linarith

/-- Establishes all three population-score and influence-function discrepancies on the genuine
four-stratum log-logistic witness model (`γ = 1`):
1. At `θ₁ = mkParam ![1, 0] ![0, 0]`, the Fréchet derivative of `popWeightedDPDCore` carries the
   `(1 + 1)` factor and differs from the unscaled score.
2. Under single-stratum contamination at `i₀ = 0` (`Δ = 1`), the directional derivative of
   `wmdpFunctional` equals `logLogisticIF` (`Δ - F`) and is strictly non-equal to `-logLogisticIF`.
3. Under all-strata perturbations with `K_i = 2` set to `Δ_{i,k} = F_i(θ₀)`, normalized
   `stratumContamAvg` gives zero influence whereas unaveraged `∑_k Δ_{i,k}` gives nonzero bias. -/
theorem erratum_section4_score_factor_and_if_sign :
    let p₀ : EuclideanSpace ℝ (Fin 4) :=
      toLp 2 (modelFailureProb altWitnessX altWitnessTau altWitnessTheta0)
    let θ₁ : ParamSpace 1 := mkParam ![1, 0] ![0, 0]
    let hdet := isUnit_det_altWitness_JMatrix 1
    let δ_single := singleStratumContamTarget altWitnessX altWitnessTau altWitnessTheta0 0 1
    let K : Fin 4 → ℕ := fun _ ↦ 2
    let Δ_true : (i : Fin 4) → Fin (K i) → ℝ :=
      fun i _ ↦ modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i
    let δ_unavg : EuclideanSpace ℝ (Fin 4) := toLp 2 fun i ↦ ∑ k : Fin (K i), Δ_true i k
    (HasFDerivAt (popWeightedDPDCore altWitnessX altWitnessTau altWitnessW 1 p₀) (innerSL ℝ
        (((1 : ℝ) + 1) • logLogisticPopScoreVec altWitnessX altWitnessTau altWitnessW 1 p₀ θ₁)) θ₁ ∧
      ¬ HasFDerivAt (popWeightedDPDCore altWitnessX altWitnessTau altWitnessW 1 p₀)
        (innerSL ℝ (logLogisticPopScoreVec altWitnessX altWitnessTau altWitnessW 1 p₀ θ₁)) θ₁) ∧
    (deriv (fun ε : ℝ ↦ wmdpFunctional altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0
        altWitnessTau_pos hdet (contaminatedProbVec p₀ δ_single ε)) 0 =
        logLogisticIF altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0 δ_single ∧
      deriv (fun ε : ℝ ↦ wmdpFunctional altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0
        altWitnessTau_pos hdet (contaminatedProbVec p₀ δ_single ε)) 0 ≠
        -logLogisticIF altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0 δ_single) ∧
    (logLogisticIF altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0
        (stratumContamAvg K Δ_true) = 0 ∧
      logLogisticIF altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0 δ_unavg ≠ 0) := by
  intro p₀ θ₁ hdet δ_single K Δ_true δ_unavg
  have hfderiv := hasFDerivAt_popWeightedDPDCore altWitnessX altWitnessTau altWitnessW
    one_pos altWitnessTau_pos p₀ θ₁
  have hscore_ne : logLogisticPopScoreVec altWitnessX altWitnessTau altWitnessW 1 p₀ θ₁ ≠ 0 := by
    rw [logLogisticPopScoreVec_def, ← neg_ne_zero, ← Finset.sum_neg_distrib]
    simp_rw [← neg_smul]
    refine sum_smul_modelFailureGrad_ne_zero θ₁ fun i ↦ ?_
    rw [sub_self, Real.rpow_zero, Real.rpow_zero]
    have hτi := altWitnessTau_pos i
    have hα1 : logLinearAlpha (altWitnessX i) θ₁ = Real.exp 1 := by
      fin_cases i <;> simp [logLinearAlpha_def, θ₁, altWitnessX, Fin.sum_univ_two]
    have hβ1 : logLinearBeta (altWitnessX i) θ₁ = 1 := by
      fin_cases i <;> simp [logLinearBeta_def, θ₁, altWitnessX, Fin.sum_univ_two]
    have hF_lt : modelFailureProb altWitnessX altWitnessTau θ₁ i < p₀ i := by
      change modelFailureProb altWitnessX altWitnessTau θ₁ i <
        modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i
      rw [modelFailureProb_eq θ₁ hτi, modelFailureProb_altWitnessTheta0, hα1, hβ1,
        Real.rpow_one, Real.rpow_one]
      have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      exact div_lt_div_of_pos_left hτi (by positivity) (by linarith)
    have hw := altWitnessW_pos i; linarith [mul_pos hw (sub_pos.mpr hF_lt)]
  have hnot_fderiv : ¬ HasFDerivAt (popWeightedDPDCore altWitnessX altWitnessTau altWitnessW 1 p₀)
      (innerSL ℝ (logLogisticPopScoreVec altWitnessX altWitnessTau altWitnessW 1 p₀ θ₁)) θ₁ := by
    intro hbad
    let v := logLogisticPopScoreVec altWitnessX altWitnessTau altWitnessW 1 p₀ θ₁
    have heq := congrArg (fun L : ParamSpace 1 →L[ℝ] ℝ ↦ L v) (hfderiv.unique hbad)
    simp only [innerSL_apply_apply, real_inner_smul_left] at heq
    exact hscore_ne (inner_self_eq_zero.mp (by linarith : ⟪v, v⟫ = 0))
  have hderiv_if := (hasDerivAt_wmdpFunctional_contaminatedProbVec altWitnessX altWitnessTau
    altWitnessW 1 altWitnessTheta0 altWitnessTau_pos hdet δ_single).deriv
  have hJinv_inj (z : ParamSpace 1) (hz : Matrix.toEuclideanCLM (𝕜 := ℝ)
      (logLogisticJMatrix altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0)⁻¹ z = 0) :
      z = 0 := by
    let J₁ := logLogisticJMatrix altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0
    have hmul : J₁ *ᵥ (J₁⁻¹ *ᵥ z.ofLp) = 0 := by
      rw [show J₁⁻¹ *ᵥ z.ofLp = 0 from congrArg WithLp.ofLp hz, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at hmul
    exact WithLp.ofLp_injective 2 hmul
  have hif_ne :
      logLogisticIF altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0 δ_single ≠ 0 := by
    intro h0; rw [logLogisticIF_singleStratum_eq_explicit] at h0
    have hu0_ne : logLogisticScoreUnit altWitnessX altWitnessTau altWitnessTheta0 0 ≠ 0 :=
      fun hu ↦ by
        have hs := congrArg (fun w : ParamSpace 1 ↦ w (Sum.inl 0)) hu
        simp [logLogisticScoreUnit_def, logLinearBeta_altWitnessTheta0, altWitnessX] at hs
    have hc_eq0 := (smul_eq_zero.mp (hJinv_inj _ h0)).resolve_right hu0_ne
    have hF0 : modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 0 = 1 / 2 := by
      rw [modelFailureProb_altWitnessTheta0]; norm_num [altWitnessTau]
    rw [modelSurvivalProb_def, hF0] at hc_eq0; norm_num [altWitnessW] at hc_eq0
  have hunavg_ne :
      logLogisticIF altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0 δ_unavg ≠ 0 := by
    intro h0; rw [logLogisticIF_def] at h0
    refine sum_smul_modelFailureGrad_ne_zero altWitnessTheta0 (fun i ↦ ?_) (hJinv_inj _ h0)
    rw [sub_self, Real.rpow_zero, Real.rpow_zero]
    have hFi := modelFailureProb_pos (x := altWitnessX) altWitnessTheta0 (altWitnessTau_pos i)
    have hδi : δ_unavg i - modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i =
        modelFailureProb altWitnessX altWitnessTau altWitnessTheta0 i := by
      simp only [δ_unavg, Δ_true, K, Fin.sum_univ_two]; ring
    have hw := altWitnessW_pos i; rw [hδi]; positivity
  refine ⟨⟨hfderiv, hnot_fderiv⟩, ⟨hderiv_if, ?_⟩, ⟨?_, hunavg_ne⟩⟩
  · rw [hderiv_if]; intro heq
    have hv2 : (2 : ℝ) •
        logLogisticIF altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0 δ_single = 0 := by
      ext s; have hs := congrArg (fun w : ParamSpace 1 ↦ w s) heq
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hs ⊢; linarith
    exact hif_ne ((smul_eq_zero.mp hv2).resolve_left two_ne_zero)
  · have havg_eq : stratumContamAvg K Δ_true = p₀ := by
      ext i; simp [stratumContamAvg_apply, Δ_true, K, p₀]
    rw [havg_eq]; exact logLogisticIF_self altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0

end InfluenceFunctionCounterexamples

/-! ### 5. Section 5.1 Discrepancies: MLE Wald Inverse, Null Rejection Limit, Swapped Columns -/

section WaldCounterexamples

private lemma altWitness_quad_entry00 (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    ((altWitnessJacobianT altWitnessTheta0).transpose * B *
      altWitnessJacobianT altWitnessTheta0) 0 0 =
      (altWitnessJacobianT altWitnessTheta0 *ᵥ ![1, 0]) ⬝ᵥ
        (B *ᵥ (altWitnessJacobianT altWitnessTheta0 *ᵥ ![1, 0])) := by
  let M₀ := altWitnessJacobianT altWitnessTheta0
  calc
    (M₀.transpose * B * M₀) 0 0 = ![1, 0] ⬝ᵥ ((M₀.transpose * B * M₀) *ᵥ ![1, 0]) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    _ = (![1, 0] ᵥ* M₀.transpose) ⬝ᵥ (B *ᵥ (M₀ *ᵥ ![1, 0])) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_mulVec]
    _ = (M₀ *ᵥ ![1, 0]) ⬝ᵥ (B *ᵥ (M₀ *ᵥ ![1, 0])) := by rw [Matrix.vecMul_transpose]

private lemma altWitness_u0_apply (s : Fin 2 ⊕ Fin 2) :
    (altWitnessJacobianT altWitnessTheta0 *ᵥ ![1, 0]) s = if s = Sum.inl 1 then 1 else 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [altWitnessJacobianT]

private lemma altWitness_u0_dot_self :
    (altWitnessJacobianT altWitnessTheta0 *ᵥ ![1, 0]) ⬝ᵥ
      (altWitnessJacobianT altWitnessTheta0 *ᵥ ![1, 0]) = 1 := by
  rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [altWitness_u0_apply]

private lemma fisher_quad_u0_lt_one_and_inv_gt_one :
    let I_F := logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0
    let M₀ := altWitnessJacobianT altWitnessTheta0
    (M₀.transpose * I_F * M₀) 0 0 < 1 ∧ 1 < (M₀.transpose * I_F⁻¹ * M₀) 0 0 := by
  intro I_F M₀; let u : Fin 2 ⊕ Fin 2 → ℝ := M₀ *ᵥ ![1, 0]
  have hquad_IF : u ⬝ᵥ (I_F *ᵥ u) < 1 := by
    have hcalc : u ⬝ᵥ (I_F *ᵥ u) = 17 / 144 := by
      simp only [u, M₀, I_F, logLogisticFisherMatrix_def, infoBlockMatrix_def,
        logLogisticScoreUnit_def, Fin.sum_univ_four, modelSurvivalProb_def,
        modelFailureProb_altWitnessTheta0, altWitnessW, logLinearAlpha_altWitnessTheta0,
        logLinearBeta_altWitnessTheta0, div_one, one_mul, dotProduct, Matrix.mulVec,
        Fintype.sum_sum_type, Fin.sum_univ_two, mkParam_def, WithLp.ofLp_toLp,
        altWitness_u0_apply, altWitnessX]
      simp [Matrix.vecMulVec_apply, altWitnessTau]; norm_num
    linarith
  have hquad_inv : 1 < u ⬝ᵥ (I_F⁻¹ *ᵥ u) := by
    let w := I_F⁻¹ *ᵥ u
    have hIw : I_F *ᵥ w = u := by
      rw [show w = I_F⁻¹ *ᵥ u from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ isUnit_det_altWitness_FisherMatrix, Matrix.one_mulVec]
    have hsymm : I_F.transpose = I_F := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact posDef_altWitness_FisherMatrix.isHermitian.eq
    have hpsd := posDef_altWitness_FisherMatrix.posSemidef.dotProduct_mulVec_nonneg (u - w)
    have hwu : w ⬝ᵥ (I_F *ᵥ u) = u ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hIw]
    have hexp : star (u - w) ⬝ᵥ (I_F *ᵥ (u - w)) = u ⬝ᵥ (I_F *ᵥ u) - 2 * (u ⬝ᵥ u) + u ⬝ᵥ w := by
      simp only [star_trivial, Matrix.mulVec_sub, hIw, sub_dotProduct, dotProduct_sub, hwu,
        dotProduct_comm w u]; ring
    rw [hexp, altWitness_u0_dot_self] at hpsd; linarith
  rw [altWitness_quad_entry00 I_F, altWitness_quad_entry00 I_F⁻¹]; exact ⟨hquad_IF, hquad_inv⟩

/-- Establishes all three composite Wald-test discrepancies on genuine carriers:
1. On `altWitness`, `M(θ₀)ᵀ I_F(θ₀) M(θ₀) ≠ mleWaldVarianceMatrix ... = M(θ₀)ᵀ I_F(θ₀)⁻¹ M(θ₀)`.
2. Under `altWitnessConstraint altWitnessTheta0 = 0` (`γ = 1 / 2`, `α = 1 / 20`), the asymptotic
   rejection probability equals `1 / 20` and does not converge to `1` (`m(θ₀) ≠ 0` is essential).
3. For `J = 2` and `l = 0, r = 1`, swapping the `(J + 1 + r)` and `(J + 1 + l)` Jacobian columns
   yields `(a_0, a_1, b_1, b_0) ≠ stressFactorConstraint 0 1 θ` whenever `b_0 ≠ b_1`. -/
theorem erratum_section5_1_wald :
    let I_F := logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0
    let M₀ := altWitnessJacobianT altWitnessTheta0
    let paperSwappedM : Matrix (Fin 3 ⊕ Fin 3) (Fin 4) ℝ := Matrix.of fun s k ↦ match k with
      | 0 => if s = Sum.inl 0 then 1 else 0 | 1 => if s = Sum.inl 1 then 1 else 0
      | 2 => if s = Sum.inr 1 then 1 else 0 | 3 => if s = Sum.inr 0 then 1 else 0
    let θ_swap : ParamSpace 2 := mkParam ![0, 0, 0] ![1, 2, 0]
    (M₀.transpose * I_F * M₀ ≠ mleWaldVarianceMatrix altWitnessX altWitnessTau altWitnessW
      altWitnessJacobianT altWitnessTheta0) ∧
    (∃ θ_hat : (m : ℕ) → DeviceSample (altWitnessK m) → ParamSpace 1,
      (∀ m, Measurable (θ_hat m)) ∧ (∀ m ω, θ_hat m ω ∈ altWitnessParamSet) ∧
      (∀ m ω, IsMinOn (weightedDPDCore altWitnessX altWitnessTau (altWitnessK m)
        (failureCount (altWitnessK m) ω) (1 / 2)) altWitnessParamSet (θ_hat m ω)) ∧
      Tendsto (fun m ↦ (altWitnessSampleMeasure (altWitnessK m)).real
        {ω | (chiSquaredMeasure 2).quantile (1 - 1 / 20) < wmdpWaldStat altWitnessX altWitnessTau
          (altWitnessK m) (1 / 2) altWitnessConstraint altWitnessJacobianT (θ_hat m ω)})
        atTop (𝓝 (1 / 20 : ℝ)) ∧
      ¬ Tendsto (fun m ↦ (altWitnessSampleMeasure (altWitnessK m)).real
        {ω | (chiSquaredMeasure 2).quantile (1 - 1 / 20) < wmdpWaldStat altWitnessX altWitnessTau
          (altWitnessK m) (1 / 2) altWitnessConstraint altWitnessJacobianT (θ_hat m ω)})
        atTop (𝓝 (1 : ℝ))) ∧
    (toLp 2 (paperSwappedM.transpose *ᵥ θ_swap.ofLp) ≠ stressFactorConstraint (0 : Fin 3) 1 θ_swap ∧
      toLp 2 ((stressFactorJacobianT (0 : Fin 3) 1).transpose *ᵥ θ_swap.ofLp) =
        stressFactorConstraint (0 : Fin 3) 1 θ_swap) := by
  intro I_F M₀ paperSwappedM θ_swap; refine ⟨?_, ?_, ?_⟩
  · rw [mleWaldVarianceMatrix_def]; intro heq
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) heq
    obtain ⟨hlt, hgt⟩ := fisher_quad_u0_lt_one_and_inv_gt_one; linarith
  · have hΘ_ne : altWitnessParamSet.Nonempty :=
      ⟨altWitnessTheta0, interior_subset altWitnessTheta0_mem_interior⟩
    have hex (m : ℕ) := exists_measurable_wmdpMinimizer altWitnessX altWitnessTau_pos
      isCompact_altWitnessParamSet hΘ_ne (altWitnessK m) (1 / 2)
    have hcal := tendsto_measureReal_gt_chiSquaredQuantile_wmdpWaldStat (ρ := Fin 2)
      altWitnessX altWitnessTau_pos isCompact_altWitnessParamSet altWitnessTheta0_mem_interior
      (fun θ _ ↦ altWitness_identifiable θ) (by norm_num : (0 : ℝ) < 1 / 2)
      (isUnit_det_altWitness_JMatrix (1 / 2)) altWitnessConstraint_theta0
      continuous_altWitnessConstraint.continuousOn continuousOn_const
      (hasFDerivAt_altWitnessConstraint altWitnessTheta0)
      (mulVec_altWitnessJacobianT_eq_zero altWitnessTheta0) altWitnessK altWitnessK_pos
      tendsto_totalDevices_altWitnessK tendsto_weight_altWitnessK
      (fun m ↦ (hex m).choose_spec.1) (fun m ↦ (hex m).choose_spec.2.1)
      (fun m ↦ (hex m).choose_spec.2.2.1)
      (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hcal
    refine ⟨fun m ↦ (hex m).choose, fun m ↦ (hex m).choose_spec.1,
      fun m ↦ (hex m).choose_spec.2.1, fun m ↦ (hex m).choose_spec.2.2.1, hcal, fun h1 ↦ ?_⟩
    have heq := tendsto_nhds_unique hcal h1; norm_num at heq
  · refine ⟨fun heq ↦ ?_, ?_⟩
    · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) heq
      simp [paperSwappedM, θ_swap, stressFactorConstraint_def, Matrix.mulVec, dotProduct] at h2
    · ext k; simp only [stressFactorConstraint_def, stressFactorJacobianT_def, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type, θ_swap]
      fin_cases k <;> simp

end WaldCounterexamples

/-! ### 6. Section 5.2 Restricted MLE Corollary: Missing Inner `I_F(θ₀)` Factor in `S(θ₀)` -/

section RestrictedMleCovCounterexample

private lemma inv_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (d⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact inv_mul_cancel₀ (hd i)

/-- Shows that omitting the inner `I_F(θ₀)` factor in the restricted MLE covariance expression
`S_cand = I_F⁻¹ * (1 - M * (Mᵀ * I_F⁻¹ * M)⁻¹ * Mᵀ) * I_F⁻¹`:
1. Differs from `rwmdpCovMatrix ... 0 ...` (which equals `mleRestrictedCovMatrix`) on `altWitness`.
2. On a genuine two-stratum full-rank design (`J = 0, I = 2`, `x_{i,0} = 4`, `τ = (2, 1 / 2)`,
   `w = (1 / 2, 1 / 2)`, `θ₀ = 0`, `H₀ : a_0 = 0`), produces a strictly negative diagonal entry
   `S₂ (Sum.inl 0) (Sum.inl 0) < 0` and fails positive semidefiniteness. -/
theorem erratum_section5_2_restricted_mle_cov :
    let I_F := logLogisticFisherMatrix altWitnessX altWitnessTau altWitnessW altWitnessTheta0
    let M₀ := altWitnessJacobianT altWitnessTheta0
    let S_cand := I_F⁻¹ * (1 - M₀ * (M₀.transpose * I_F⁻¹ * M₀)⁻¹ * M₀.transpose) * I_F⁻¹
    let x₂ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 4
    let τ₂ : Fin 2 → ℝ := ![2, 1 / 2]
    let w₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let θ₂ : ParamSpace 0 := 0
    let M₂ : ParamSpace 0 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun s _ ↦ if s = Sum.inl 0 then 1 else 0
    let I₂ := logLogisticFisherMatrix x₂ τ₂ w₂ θ₂
    let S₂ := I₂⁻¹ * (1 - M₂ θ₂ * ((M₂ θ₂).transpose * I₂⁻¹ * M₂ θ₂)⁻¹ * (M₂ θ₂).transpose) * I₂⁻¹
    (S_cand ≠ rwmdpCovMatrix altWitnessX altWitnessTau altWitnessW 0 altWitnessJacobianT
        altWitnessTheta0 ∧
      rwmdpCovMatrix altWitnessX altWitnessTau altWitnessW 0 altWitnessJacobianT altWitnessTheta0 =
        mleRestrictedCovMatrix altWitnessX altWitnessTau altWitnessW altWitnessJacobianT
          altWitnessTheta0) ∧
    ((∀ i, 0 < τ₂ i) ∧ IsUnit I₂.det ∧ S₂ (Sum.inl 0) (Sum.inl 0) < 0 ∧
      ¬ S₂.PosSemidef ∧ S₂ ≠ rwmdpCovMatrix x₂ τ₂ w₂ 0 M₂ θ₂) := by
  intro I_F M₀ S_cand x₂ τ₂ w₂ θ₂ M₂ I₂ S₂
  have hMIM_unit : IsUnit (M₀.transpose * I_F⁻¹ * M₀).det := isUnit_iff_ne_zero.mpr
    (posDef_transpose_mul_inv_mul posDef_altWitness_FisherMatrix
      (mulVec_altWitnessJacobianT_eq_zero altWitnessTheta0)).det_pos.ne'
  have hScand_ne : S_cand ≠ rwmdpCovMatrix altWitnessX altWitnessTau altWitnessW 0
      altWitnessJacobianT altWitnessTheta0 := by
    intro heq
    have hMJM0 : IsUnit (M₀.transpose *
        (logLogisticJMatrix altWitnessX altWitnessTau altWitnessW 0 altWitnessTheta0)⁻¹ *
        M₀).det := by rwa [logLogisticJMatrix_zero_eq_fisher]
    have hzero_rhs : M₀.transpose * rwmdpCovMatrix altWitnessX altWitnessTau altWitnessW 0
        altWitnessJacobianT altWitnessTheta0 * M₀ = 0 := by
      dsimp only [M₀]; rw [rwmdpCovMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        transpose_mul_rwmdpProjMatrixP _ _ hMJM0]; simp only [Matrix.zero_mul]
    have hzero_lhs : (M₀.transpose * S_cand * M₀) 0 0 = 0 := by
      rw [heq, hzero_rhs, Matrix.zero_apply]
    have hmid : M₀.transpose *
        (I_F⁻¹ * (M₀ * (M₀.transpose * I_F⁻¹ * M₀)⁻¹ * M₀.transpose) * I_F⁻¹) * M₀ =
        ((M₀.transpose * I_F⁻¹ * M₀) * (M₀.transpose * I_F⁻¹ * M₀)⁻¹) *
          (M₀.transpose * I_F⁻¹ * M₀) := by simp only [Matrix.mul_assoc]
    have hexpand : M₀.transpose * S_cand * M₀ =
        M₀.transpose * (I_F⁻¹ * I_F⁻¹) * M₀ - M₀.transpose * I_F⁻¹ * M₀ := by
      dsimp only [S_cand]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, hmid,
        Matrix.mul_nonsing_inv _ hMIM_unit, Matrix.one_mul]
    let u : Fin 2 ⊕ Fin 2 → ℝ := M₀ *ᵥ ![1, 0]; let y : Fin 2 ⊕ Fin 2 → ℝ := I_F⁻¹ *ᵥ u
    have hsymm_inv : I_F⁻¹.transpose = I_F⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        posDef_altWitness_FisherMatrix.isHermitian.eq]
    have hsq_entry : (M₀.transpose * (I_F⁻¹ * I_F⁻¹) * M₀) 0 0 = y ⬝ᵥ y := by
      rw [altWitness_quad_entry00 (I_F⁻¹ * I_F⁻¹), ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm_inv]
    have hlin_entry : (M₀.transpose * I_F⁻¹ * M₀) 0 0 = u ⬝ᵥ y := altWitness_quad_entry00 I_F⁻¹
    have hgt1 : 1 < u ⬝ᵥ y := by rw [← hlin_entry]; exact fisher_quad_u0_lt_one_and_inv_gt_one.2
    have hdiff_nn : 0 ≤ (y - u) ⬝ᵥ (y - u) := dotProduct_self_star_nonneg (y - u)
    have hdiff_exp : (y - u) ⬝ᵥ (y - u) = y ⬝ᵥ y - 2 * (u ⬝ᵥ y) + u ⬝ᵥ u := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y u]; ring
    rw [hdiff_exp, altWitness_u0_dot_self] at hdiff_nn
    rw [hexpand, Matrix.sub_apply, hsq_entry, hlin_entry] at hzero_lhs; linarith
  have hτ₂ : ∀ i, 0 < τ₂ i := fun i ↦ by fin_cases i <;> norm_num [τ₂]
  let d : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![32 / 9] ![(32 / 9) * (Real.log 2) ^ 2]
  have hI₂_diag : I₂ = Matrix.diagonal d := by
    have hα0 (i : Fin 2) : logLinearAlpha (x₂ i) θ₂ = 1 := by
      simp [logLinearAlpha_def, θ₂, aParam_def]
    have hβ0 (i : Fin 2) : logLinearBeta (x₂ i) θ₂ = 1 := by
      simp [logLinearBeta_def, θ₂, bParam_def]
    have hF0 : modelFailureProb x₂ τ₂ θ₂ 0 = 2 / 3 := by
      rw [modelFailureProb_eq θ₂ (hτ₂ 0), hα0 0, hβ0 0]; norm_num [τ₂]
    have hF1 : modelFailureProb x₂ τ₂ θ₂ 1 = 1 / 3 := by
      rw [modelFailureProb_eq θ₂ (hτ₂ 1), hα0 1, hβ0 1]; norm_num [τ₂]
    ext a b
    rw [show I₂ = logLogisticFisherMatrix x₂ τ₂ w₂ θ₂ from rfl, logLogisticFisherMatrix_def]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_two, infoBlockMatrix_def,
      Matrix.vecMulVec_apply, logLogisticScoreUnit_def, modelSurvivalProb_def, hF0, hF1,
      hα0 0, hα0 1, hβ0 0, hβ0 1, mkParam_def, WithLp.ofLp_toLp]
    rcases a with j | j <;> rcases b with k | k <;> fin_cases j <;> fin_cases k <;>
      simp [w₂, x₂, τ₂, d, Matrix.diagonal] <;> ring
  have hd_ne (s : Fin 1 ⊕ Fin 1) : d s ≠ 0 := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rcases s with j | j <;> fin_cases j <;> simp [d, hlog2]
  have hI₂_unit : IsUnit I₂.det := by
    rw [hI₂_diag, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hd_ne s
  have hS₂_neg : S₂ (Sum.inl 0) (Sum.inl 0) < 0 := by
    have hI₂_inv : I₂⁻¹ = Matrix.diagonal (d⁻¹) := by rw [hI₂_diag, inv_diagonal_eq hd_ne]
    have h1x1 : (M₂ θ₂).transpose * I₂⁻¹ * M₂ θ₂ =
        Matrix.diagonal (fun _ : Fin 1 ↦ (9 / 32 : ℝ)) := by
      ext j k; fin_cases j; fin_cases k; simp [M₂, hI₂_inv, d, Matrix.mul_apply]
    have h1x1_inv : ((M₂ θ₂).transpose * I₂⁻¹ * M₂ θ₂)⁻¹ =
        Matrix.diagonal (fun _ : Fin 1 ↦ (32 / 9 : ℝ)) := by
      rw [h1x1, inv_diagonal_eq (fun _ ↦ by norm_num)]
      ext j k; fin_cases j; fin_cases k; norm_num
    have hS₂_eq : S₂ = Matrix.diagonal (d⁻¹) *
        (1 - M₂ θ₂ * Matrix.diagonal (fun _ : Fin 1 ↦ (32 / 9 : ℝ)) * (M₂ θ₂).transpose) *
        Matrix.diagonal (d⁻¹) := by dsimp only [S₂]; rw [h1x1_inv, hI₂_inv]
    have hval : S₂ (Sum.inl 0) (Sum.inl 0) = -207 / 1024 := by
      rw [hS₂_eq]; simp [M₂, d, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num
    linarith
  have hS₂_not_psd : ¬ S₂.PosSemidef := fun hpsd ↦ by
    let e0 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![0]
    have hnn := hpsd.dotProduct_mulVec_nonneg e0
    have heval : star e0 ⬝ᵥ (S₂ *ᵥ e0) = S₂ (Sum.inl 0) (Sum.inl 0) := by
      simp [e0, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    linarith
  have hP₂_psd : (rwmdpCovMatrix x₂ τ₂ w₂ 0 M₂ θ₂).PosSemidef := by
    rw [rwmdpCovMatrix_def]
    have hw₂_nn : ∀ i, 0 ≤ w₂ i := fun i ↦ by fin_cases i <;> norm_num [w₂]
    have hK₂_psd := posSemidef_logLogisticKMatrix x₂ τ₂ hw₂_nn hτ₂ 0 θ₂
    have hJ₂_symm : (logLogisticJMatrix x₂ τ₂ w₂ 0 θ₂).transpose =
        logLogisticJMatrix x₂ τ₂ w₂ 0 θ₂ := by
      rw [logLogisticJMatrix_zero_eq_fisher,
        show logLogisticFisherMatrix x₂ τ₂ w₂ θ₂ = I₂ from rfl, hI₂_diag, Matrix.diagonal_transpose]
    have hP_symm : (rwmdpProjMatrixP (logLogisticJMatrix x₂ τ₂ w₂ 0 θ₂) (M₂ θ₂))ᴴ =
        rwmdpProjMatrixP (logLogisticJMatrix x₂ τ₂ w₂ 0 θ₂) (M₂ θ₂) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact transpose_rwmdpProjMatrixP _ _ hJ₂_symm
    simpa only [hP_symm] using hK₂_psd.mul_mul_conjTranspose_same
      (rwmdpProjMatrixP (logLogisticJMatrix x₂ τ₂ w₂ 0 θ₂) (M₂ θ₂))
  refine ⟨⟨hScand_ne, rwmdpCovMatrix_zero_eq_mleRestrictedCovMatrix altWitnessX altWitnessTau_pos
    altWitnessW altWitnessJacobianT altWitnessTheta0 isUnit_det_altWitness_FisherMatrix
    hMIM_unit⟩, ⟨hτ₂, hI₂_unit, hS₂_neg, hS₂_not_psd, fun heq ↦ hS₂_not_psd (heq ▸ hP₂_psd)⟩⟩

end RestrictedMleCovCounterexample

/-! ### 7. Section 5.2 Rao Discrepancies: Missing `1 / K` Score Scaling and Rank Deficiency -/

section RaoCounterexamples

/-- Exact coordinate variance formula for the unnormalized score `logLogisticScoreVec` under
`altSampleMeasure`: `Var(U_γ(θ₀)_a) = K * K_γ(θ₀)_{a, a}`, so multiplying by `√K` without the
`1 / K` factor scales the variance by `K²` instead of `1`. -/
theorem variance_logLogisticScoreVec_apply {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) (K : Fin I → ℕ) (hKtot : 0 < totalDevices K)
    (γ : ℝ) (θ₀ : ParamSpace J) (a : Fin (J + 1) ⊕ Fin (J + 1)) :
    let p_unit : Fin I → unitInterval := fun i ↦ ⟨modelFailureProb x τ θ₀ i,
      (modelFailureProb_pos θ₀ (hτ i)).le, (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
    let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
    Var[fun ω ↦ (logLogisticScoreVec x τ K (failureCount K ω) γ θ₀) a;
      altSampleMeasure p_unit K] = (totalDevices K : ℝ) * logLogisticKMatrix x τ w γ θ₀ a a := by
  intro p_unit w; let P := altSampleMeasure p_unit K
  let c : Fin I → ℝ := fun i ↦
    ((modelFailureProb x τ θ₀ i) ^ (γ - 1) + (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) *
      (modelFailureGrad x τ θ₀ i) a
  let Y : ((i : Fin I) × Fin (K i)) → DeviceSample K → ℝ :=
    fun u ω ↦ (-c u.1) * (ω u : ℝ) + modelFailureProb x τ θ₀ u.1 * c u.1
  have hsum_eq : (fun ω ↦ (logLogisticScoreVec x τ K (failureCount K ω) γ θ₀) a) =
      ∑ u : (i : Fin I) × Fin (K i), Y u := by
    ext ω; let proj_a : ParamSpace J →L[ℝ] ℝ := EuclideanSpace.proj a
    change proj_a (logLogisticScoreVec x τ K (failureCount K ω) γ θ₀) =
      (∑ u : (i : Fin I) × Fin (K i), Y u) ω
    rw [logLogisticScoreVec_eq_sum_grad x τ K (failureCount K ω) γ θ₀ hτ, map_sum,
      Finset.sum_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [proj_a.map_smul, smul_eq_mul]; change _ * (modelFailureGrad x τ θ₀ i) a = _
    simp only [Y, c, failureCount_def, Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hind : iIndepFun Y P := by
    have hpi : iIndepFun (fun u (ω : DeviceSample K) ↦ ω u) P := by
      dsimp only [P]; rw [altSampleMeasure_def]
      exact iIndepFun_pi (μ := fun u : (i : Fin I) × Fin (K i) ↦ Ber((1 : ℕ), 0, p_unit u.1))
        fun _ ↦ measurable_id.aemeasurable
    exact hpi.comp (fun u (n : ℕ) ↦ (-c u.1) * (n : ℝ) + modelFailureProb x τ θ₀ u.1 * c u.1)
      fun _ ↦ Measurable.of_discrete
  have hlaw_u (u : (i : Fin I) × Fin (K i)) :
      HasLaw (fun ω : DeviceSample K ↦ (ω u : ℝ)) Ber((1 : ℝ), 0, p_unit u.1) P := by
    dsimp only [P]; rw [altSampleMeasure_def]
    exact TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure
      (fun v : (i : Fin I) × Fin (K i) ↦ p_unit v.1) u
  have hmeas_u (u : (i : Fin I) × Fin (K i)) :
      Measurable (fun ω : DeviceSample K ↦ (-c u.1) * (ω u : ℝ)) :=
    measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pi_apply u))
  have hmem (u : (i : Fin I) × Fin (K i)) : MemLp (Y u) 2 P := by
    refine MemLp.of_bound ((hmeas_u u).add measurable_const).aestronglyMeasurable
      (|c u.1| + |modelFailureProb x τ θ₀ u.1 * c u.1|) ?_
    filter_upwards [ae_mem_zero_one_altSampleMeasure p_unit K] with ω hω
    dsimp only [Y]; rw [Real.norm_eq_abs]; rcases hω u with h0 | h1
    · simp only [h0, Nat.cast_zero, mul_zero, zero_add]; linarith [abs_nonneg (c u.1)]
    · simp only [h1, Nat.cast_one, mul_one]; exact (abs_add_le _ _).trans (by simp [abs_neg])
  rw [hsum_eq, IndepFun.variance_sum (fun u _ ↦ hmem u) (fun u _ v _ huv ↦ hind.indepFun huv)]
  have hvar_u (u : (i : Fin I) × Fin (K i)) :
      Var[Y u; P] = (c u.1) ^ 2 * (modelFailureProb x τ θ₀ u.1 * modelSurvivalProb x τ θ₀ u.1) := by
    dsimp only [Y]
    rw [variance_add_const (hmeas_u u).aestronglyMeasurable, variance_const_mul, neg_sq,
      TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hlaw_u u)]
    simp [p_unit, modelSurvivalProb_def]
  simp_rw [hvar_u]; rw [Fintype.sum_sigma, logLogisticKMatrix_def]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgrad_sq : (modelFailureGrad x τ θ₀ i) a ^ 2 =
      (modelFailureProb x τ θ₀ i * modelSurvivalProb x τ θ₀ i) ^ 2 *
        infoBlockMatrix x τ θ₀ i a a := by
    rw [infoBlockMatrix_def, Matrix.vecMulVec_apply]
    rcases a with j | j <;> simp [modelFailureGrad_def, logLogisticScoreUnit_def] <;> ring
  have hKtot_ne : (totalDevices K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKtot).ne'
  dsimp only [c, w]; rw [mul_pow, hgrad_sq]; field_simp [hKtot_ne]

/-- Demonstrates both score-scaling and restricted-covariance discrepancies in composite Rao
testing on the four-stratum witness design:
1. For `K_i = 2` (`totalDevices K = 8 > 1`) and `γ = 1`, `√K • (K⁻¹ • U_1(θ₀))` has coordinate
   variance `K_1(θ₀)_{a, a}`, whereas unscaled `√K • U_1(θ₀)` has variance `64 * K_1(θ₀)_{a, a}`.
2. Because `r = 2 < 4`, for every `γ : ℝ` there exists `v ≠ 0` in `ker (M(θ₀)ᵀ)` annihilated by
   `C_restr = M₀ Q_γᵀ K_γ Q_γ M₀ᵀ` (`vᵀ C_restr v = 0 < vᵀ K_γ v`), proving `C_restr ≠ K_γ`. -/
theorem erratum_section5_2_rao_scaling_and_rank :
    let K : Fin 4 → ℕ := fun _ ↦ 2
    let P := altWitnessSampleMeasure K
    let K₁ := logLogisticKMatrix altWitnessX altWitnessTau altWitnessW 1 altWitnessTheta0
    let U := fun ω ↦ logLogisticScoreVec altWitnessX altWitnessTau K (failureCount K ω) 1
      altWitnessTheta0
    (Var[fun ω ↦ (√(totalDevices K : ℝ) • ((totalDevices K : ℝ)⁻¹ • U ω)) (Sum.inl 0); P] =
        K₁ (Sum.inl 0) (Sum.inl 0) ∧
      Var[fun ω ↦ (√(totalDevices K : ℝ) • U ω) (Sum.inl 0); P] =
        (totalDevices K : ℝ) ^ 2 * K₁ (Sum.inl 0) (Sum.inl 0) ∧
      Var[fun ω ↦ (√(totalDevices K : ℝ) • U ω) (Sum.inl 0); P] ≠
        K₁ (Sum.inl 0) (Sum.inl 0)) ∧
    ∀ γ : ℝ,
      let J₀ := logLogisticJMatrix altWitnessX altWitnessTau altWitnessW γ altWitnessTheta0
      let K₀ := logLogisticKMatrix altWitnessX altWitnessTau altWitnessW γ altWitnessTheta0
      let M₀ := altWitnessJacobianT altWitnessTheta0
      let Q₀ := raoProjectionQ J₀ M₀
      let C_restr := M₀ * Q₀.transpose * K₀ * Q₀ * M₀.transpose
      (∃ v : Fin 2 ⊕ Fin 2 → ℝ, v ≠ 0 ∧
        star v ⬝ᵥ (C_restr *ᵥ v) = 0 ∧ 0 < star v ⬝ᵥ (K₀ *ᵥ v)) ∧ C_restr ≠ K₀ := by
  intro K P K₁ U
  have hKtot : totalDevices K = 8 := by simp [totalDevices_def, K]
  have hw_eq : (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) = altWitnessW := by
    ext i; rw [hKtot]; norm_num [K, altWitnessW]
  have hvar_base : Var[fun ω ↦ (U ω) (Sum.inl 0); P] =
      (totalDevices K : ℝ) * K₁ (Sum.inl 0) (Sum.inl 0) := by
    have h := variance_logLogisticScoreVec_apply altWitnessX altWitnessTau_pos K
      (by omega : 0 < totalDevices K) 1 altWitnessTheta0 (Sum.inl 0)
    dsimp only at h; rwa [hw_eq] at h
  have hvar_norm : Var[fun ω ↦ (√(totalDevices K : ℝ) • ((totalDevices K : ℝ)⁻¹ • U ω))
      (Sum.inl 0); P] = K₁ (Sum.inl 0) (Sum.inl 0) := by
    have hfn : (fun ω ↦ (√(totalDevices K : ℝ) • ((totalDevices K : ℝ)⁻¹ • U ω)) (Sum.inl 0)) =
        fun ω ↦ (√(totalDevices K : ℝ) * (totalDevices K : ℝ)⁻¹) * (U ω) (Sum.inl 0) := by
      ext ω; simp [mul_assoc]
    rw [hfn, variance_const_mul, hvar_base, hKtot]; push_cast
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]; ring
  have hvar_unscaled : Var[fun ω ↦ (√(totalDevices K : ℝ) • U ω) (Sum.inl 0); P] =
      (totalDevices K : ℝ) ^ 2 * K₁ (Sum.inl 0) (Sum.inl 0) := by
    have hfn : (fun ω ↦ (√(totalDevices K : ℝ) • U ω) (Sum.inl 0)) =
        fun ω ↦ √(totalDevices K : ℝ) * (U ω) (Sum.inl 0) := by ext ω; simp
    rw [hfn, variance_const_mul, hvar_base, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hK₁_diag_pos : 0 < K₁ (Sum.inl 0) (Sum.inl 0) := by
    let e0 : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![0, 0]
    have hpos := quad_pos_of_posDef (posDef_altWitness_KMatrix 1)
      (show e0 ≠ 0 from fun h ↦ one_ne_zero (congrFun h (Sum.inl 0)))
    have heval : star e0 ⬝ᵥ (K₁ *ᵥ e0) = K₁ (Sum.inl 0) (Sum.inl 0) := by
      simp [e0, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]
    linarith
  refine ⟨⟨hvar_norm, hvar_unscaled, by rw [hvar_unscaled, hKtot]; push_cast; linarith⟩, fun γ ↦ ?_⟩
  intro J₀ K₀ M₀ Q₀ C_restr
  let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![0, 0]
  have hv_ne : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h (Sum.inl 0))
  have hMv : M₀.transpose *ᵥ v = 0 := by
    ext k; fin_cases k <;> simp [M₀, altWitnessJacobianT, v, Matrix.mulVec, dotProduct]
  have hCv : star v ⬝ᵥ (C_restr *ᵥ v) = 0 := by
    dsimp only [C_restr]; rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero, dotProduct_zero]
  have hKv : 0 < star v ⬝ᵥ (K₀ *ᵥ v) := quad_pos_of_posDef (posDef_altWitness_KMatrix γ) hv_ne
  exact ⟨⟨v, hv_ne, hCv, hKv⟩, fun heq ↦ by rw [heq] at hCv; linarith⟩

end RaoCounterexamples

end Papers.arxiv_2502_20467

end
