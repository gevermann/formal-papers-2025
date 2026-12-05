module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_02866.BilinearPrograms
public import Papers.arxiv_2501_02866.StepHelperPolicy
public import Papers.arxiv_2501_02866.StepAuxSdp

/-!
# Numerical Experiment Models and Joint Non-Vacuity Witnesses

2D single-integrator and 4D double-integrator drone-swarm density steering models, extended
covariances, chance/moment bounds, and joint non-vacuity witnesses from Section 8 of Balci and
Bakolas (`arXiv:2501.02866v1`) under standard Lean axioms.

## Source correspondence
- `\label{s:num-exp-prob1}`: `numExpSingleSys`, `numExpSingleSys_isControllable`, `numExp1Cost`,
  `numExpSingleG0`, `numExpSingleGd`, `numExp1_hardNlp_witness`.
- `\label{s:num-exp-prob23}`: `numExp23Cost`, `numExp23_soft_and_total_witness`.
- `\label{s:num-exp-prob4}`: `droneHorizon`, `droneAMax`, `droneVMax`, `droneSys`,
  `isControllable_droneSys`, `droneCost`, `droneExtCov`, `posDef_droneExtCov`, `droneVelProj`,
  `drone_accel_chance_bound`, `drone_expected_accel_vel_bounds`, `droneG0`, `droneGd`,
  `droneSwarm_stepBilinear_joint_witness`.

## Formalization notes
None.
-/

public section
noncomputable section
open Convexity MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace MatrixOrder ComplexOrder
namespace Papers.arxiv_2501_02866

/-! ### 1. Local Helpers -/
private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x else y
private def vec4 (p₀ p₁ v₀ v₁ : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i : Fin 4 ↦
  if i = 0 then p₀ else if i = 1 then p₁ else if i = 2 then v₀ else v₁
private lemma norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [vec2, sq]
private lemma isWeightVec2 (w0 w1 : ℝ) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw : w0 + w1 = 1) :
    IsWeightVec (fun i : Fin 2 ↦ if i = 0 then w0 else w1) :=
  ⟨fun i ↦ by fin_cases i <;> assumption, by simp [Fin.sum_univ_two, hw]⟩
private def mkBimodal2D (w0 w1 : ℝ) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw : w0 + w1 = 1)
    (m0 m1 : EuclideanSpace ℝ (Fin 2)) (c0 c1 : ℝ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) :
    GaussianMixture 2 2 := mkGaussianMixture (isWeightVec2 w0 w1 hw0 hw1 hw)
  (fun i ↦ if i = 0 then m0 else m1) (fun i : Fin 2 ↦ if i = 0 then c0 • (1 : Matrix _ _ ℝ)
    else c1 • 1) fun i ↦ by fin_cases i <;> [exact .one |>.smul hc0; exact .one |>.smul hc1]
private lemma mkBimodal2D_isPosDef {w0 w1 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw : w0 + w1 = 1)
    (m0 m1 : EuclideanSpace ℝ (Fin 2)) {c0 c1 : ℝ} (hc0 : 0 < c0) (hc1 : 0 < c1) :
    (mkBimodal2D w0 w1 hw0 hw1 hw m0 m1 c0 c1 hc0.le hc1.le).IsPosDef :=
  GaussianMixture.isPosDef_iff.mpr fun i ↦ by
    rw [mkBimodal2D, mkGaussianMixture_covs]
    fin_cases i <;> [exact Matrix.PosDef.one.smul hc0; exact Matrix.PosDef.one.smul hc1]
private lemma mkBimodal2D_isPosWeights {w0 w1 : ℝ} (hw0 : 0 < w0) (hw1 : 0 < w1)
    (hw : w0 + w1 = 1) (m0 m1 : EuclideanSpace ℝ (Fin 2)) {c0 c1 : ℝ} (hc0 : 0 ≤ c0)
    (hc1 : 0 ≤ c1) : (mkBimodal2D w0 w1 hw0.le hw1.le hw m0 m1 c0 c1 hc0 hc1).IsPosWeights :=
  GaussianMixture.isPosWeights_iff.mpr fun i ↦ by
    rw [mkBimodal2D, mkGaussianMixture_realWeights]; fin_cases i <;> assumption
private lemma mkBimodal2D_nondegenerate {w0 w1 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (hw : w0 + w1 = 1) (hwne : w0 ≠ w1) {m0 m1 : EuclideanSpace ℝ (Fin 2)}
    (hm : m0.ofLp 0 ≠ m1.ofLp 0) {c0 c1 : ℝ} (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hcne : c0 ≠ c1) :
    let g := mkBimodal2D w0 w1 hw0 hw1 hw m0 m1 c0 c1 hc0 hc1
    g.means 0 ≠ g.means 1 ∧ g.covs 0 ≠ g.covs 1 ∧ g.realWeights 0 ≠ g.realWeights 1 :=
  ⟨fun h ↦ hm (by simpa [mkBimodal2D, mkGaussianMixture_means] using congrArg (·.ofLp 0) h),
   fun h ↦ hcne (by simpa [mkBimodal2D, mkGaussianMixture_covs] using congrArg (· 0 0) h),
   fun h ↦ hwne (by rw [mkBimodal2D, mkGaussianMixture_realWeights,
     mkGaussianMixture_realWeights] at h; simpa using h)⟩
private lemma isRowStochastic_one : IsRowStochastic (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h],
   fun _ ↦ by simp [Matrix.one_apply]⟩

/-! ### 2. 2D Single-Integrator Models and Bimodal Non-Vacuity Witnesses -/
/-- Discrete-time 2D single-integrator system over horizon `N = 10` with step size `dt = 1`. -/
def numExpSingleSys : LinearDynamics 10 2 2 := singleIntegrator2D 10 1
theorem numExpSingleSys_def : numExpSingleSys = singleIntegrator2D 10 1 := by rfl
/-- Controllability of `numExpSingleSys`. -/
theorem numExpSingleSys_isControllable : numExpSingleSys.IsControllable :=
  isControllable_singleIntegrator2D (by decide : 0 < 10) one_ne_zero
/-- Quadratic cost `R_k = I₂`, `Q_k = 0`, `x'_k = 0` for hard-constrained 2D steering. -/
def numExp1Cost : QuadraticCost 10 2 2 := singleIntegrator2DCost 10 0 le_rfl
theorem numExp1Cost_def : numExp1Cost = singleIntegrator2DCost 10 0 le_rfl := by rfl
/-- Quadratic cost `R_k = I₂`, `Q_k = I₂`, `x'_k = 0` for soft/total-cost 2D steering. -/
def numExp23Cost : QuadraticCost 10 2 2 := singleIntegrator2DCost 10 1 zero_le_one
theorem numExp23Cost_def : numExp23Cost = singleIntegrator2DCost 10 1 zero_le_one := by rfl
private lemma qStack_numExp1Cost : qStack numExp1Cost = 0 := by
  ext p q; simp [qStack_apply, numExp1Cost_def, singleIntegrator2DCost_def]

/-- Genuine bimodal positive-definite initial GMM (`w = (1/3, 2/3)`, `μ = (-1,0), (1,0)`,
`Σ = (1/4)I₂, I₂`). -/
def numExpSingleG0 : GaussianMixture 2 2 :=
  mkBimodal2D (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
    (vec2 (-1) 0) (vec2 1 0) (1 / 4) 1 (by norm_num) zero_le_one
theorem numExpSingleG0_realWeights (i : Fin 2) : numExpSingleG0.realWeights i =
    if i = 0 then 1 / 3 else 2 / 3 := mkGaussianMixture_realWeights _ _ _ _ i
theorem numExpSingleG0_means (i : Fin 2) : numExpSingleG0.means i = WithLp.toLp 2 (fun s : Fin 2 ↦
    if i = 0 then (if s = 0 then -1 else 0) else (if s = 0 then 1 else 0)) := by
  rw [numExpSingleG0, mkBimodal2D, mkGaussianMixture_means]
  fin_cases i <;> ext s <;> fin_cases s <;> rfl
theorem numExpSingleG0_covs (i : Fin 2) : numExpSingleG0.covs i =
    if i = 0 then (1 / 4 : ℝ) • 1 else 1 := by
  rw [numExpSingleG0, mkBimodal2D, mkGaussianMixture_covs]; split_ifs <;> simp
/-- Strict positive definiteness of every component covariance in `numExpSingleG0`. -/
theorem numExpSingleG0_isPosDef : numExpSingleG0.IsPosDef :=
  mkBimodal2D_isPosDef (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num) one_pos
/-- Strict positivity of every mixture weight in `numExpSingleG0`. -/
theorem numExpSingleG0_isPosWeights : numExpSingleG0.IsPosWeights :=
  mkBimodal2D_isPosWeights (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num) zero_le_one
/-- Non-degeneracy of `numExpSingleG0`: distinct means, covariances, and unequal weights. -/
theorem numExpSingleG0_nondegenerate : numExpSingleG0.means 0 ≠ numExpSingleG0.means 1 ∧
    numExpSingleG0.covs 0 ≠ numExpSingleG0.covs 1 ∧
    numExpSingleG0.realWeights 0 ≠ numExpSingleG0.realWeights 1 :=
  mkBimodal2D_nondegenerate (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [vec2]; norm_num) (by norm_num) zero_le_one (by norm_num)

/-- Genuine bimodal positive-definite desired GMM (`w = (2/5, 3/5)`, `μ = (-1,1/2), (1,1/2)`,
`Σ = I₂, (9/4)I₂`). -/
def numExpSingleGd : GaussianMixture 2 2 :=
  mkBimodal2D (2 / 5) (3 / 5) (by norm_num) (by norm_num) (by norm_num)
    (vec2 (-1) (1 / 2)) (vec2 1 (1 / 2)) 1 (9 / 4) zero_le_one (by norm_num)
theorem numExpSingleGd_realWeights (j : Fin 2) : numExpSingleGd.realWeights j =
    if j = 0 then 2 / 5 else 3 / 5 := mkGaussianMixture_realWeights _ _ _ _ j
theorem numExpSingleGd_means (j : Fin 2) : numExpSingleGd.means j = WithLp.toLp 2 (fun s : Fin 2 ↦
    if j = 0 then (if s = 0 then -1 else 1 / 2) else (if s = 0 then 1 else 1 / 2)) := by
  rw [numExpSingleGd, mkBimodal2D, mkGaussianMixture_means]
  fin_cases j <;> ext s <;> fin_cases s <;> rfl
theorem numExpSingleGd_covs (j : Fin 2) : numExpSingleGd.covs j = if j = 0 then 1 else
    (9 / 4 : ℝ) • 1 := by
  rw [numExpSingleGd, mkBimodal2D, mkGaussianMixture_covs]; split_ifs <;> simp
/-- Strict positive definiteness of every component covariance in `numExpSingleGd`. -/
theorem numExpSingleGd_isPosDef : numExpSingleGd.IsPosDef :=
  mkBimodal2D_isPosDef (by norm_num) (by norm_num) (by norm_num) _ _ one_pos (by norm_num)
/-- Strict positivity of every mixture weight in `numExpSingleGd`. -/
theorem numExpSingleGd_isPosWeights : numExpSingleGd.IsPosWeights :=
  mkBimodal2D_isPosWeights (by norm_num) (by norm_num) (by norm_num) _ _ zero_le_one (by norm_num)
/-- Non-degeneracy of `numExpSingleGd`: distinct means, covariances, and unequal weights. -/
theorem numExpSingleGd_nondegenerate : numExpSingleGd.means 0 ≠ numExpSingleGd.means 1 ∧
    numExpSingleGd.covs 0 ≠ numExpSingleGd.covs 1 ∧
    numExpSingleGd.realWeights 0 ≠ numExpSingleGd.realWeights 1 :=
  mkBimodal2D_nondegenerate (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [vec2]; norm_num) zero_le_one (by norm_num) (by norm_num)

/-- Joint non-vacuity witness for hard-constrained 2D single-integrator GMM density steering:
instantiates `isLeast_hardNlpObj` and `hardNlp_optimal_of_lp_minimizer`. -/
theorem numExp1_hardNlp_witness :
    let sys := numExpSingleSys; let g0 := numExpSingleG0; let gd := numExpSingleGd
    let C := hardLpCostMatrix sys numExp1Cost g0 gd
    let P := Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 10 × Fin 2)) ×
      (Fin 2 → Fin 2 → Matrix (Fin 10 × Fin 2) (Fin 2) ℝ)
    let F : Set P := {S | IsHardNlpFeasible sys g0 gd S.1 S.2.1 S.2.2}
    ∃ (lam : Matrix (Fin 2) (Fin 2) ℝ)
      (uBar : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 10 × Fin 2))
      (L : Fin 2 → Fin 2 → Matrix (Fin 10 × Fin 2) (Fin 2) ℝ),
      IsHardNlpFeasible sys g0 gd lam uBar L ∧
      IsHardGmmPolicyFeasible sys g0 gd (gmmPolicyKernel g0 lam uBar L) ∧
      expectedTotalCost sys numExp1Cost g0.toMeasure (gmmPolicyKernel g0 lam uBar L) =
        discreteOMTVal C g0.realWeights gd.realWeights ∧
      IsLeast ((fun S : P ↦ expectedTotalCost sys numExp1Cost g0.toMeasure
        (gmmPolicyKernel g0 S.1 S.2.1 S.2.2)) '' F)
        (discreteOMTVal C g0.realWeights gd.realWeights) ∧
      IsLeast ((fun S : P ↦ hardNlpObj sys numExp1Cost g0 S.1 S.2.1 S.2.2) '' F)
        (discreteOMTVal C g0.realWeights gd.realWeights) := by
  intro sys g0 gd C _ _
  let t : ℝ := if 0 ≤ C 0 1 + C 1 0 - C 0 0 - C 1 1 then 0 else 1 / 3
  let lamT : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 / 3 - t else t) else (if j = 0 then 1 / 15 + t else 3 / 5 - t)
  have hmem : lamT ∈ transportPolytope g0.realWeights gd.realWeights :=
    mem_transportPolytope_iff.mpr
      ⟨fun i j ↦ by dsimp only [lamT, t, Matrix.of_apply]; split_ifs <;> norm_num,
       fun i ↦ by
         dsimp only [g0, lamT]; rw [Fin.sum_univ_two, numExpSingleG0_realWeights]
         fin_cases i <;> simp; ring,
       fun j ↦ by
         dsimp only [gd, lamT]; rw [Fin.sum_univ_two, numExpSingleGd_realWeights]
         fin_cases j <;> simp; ring⟩
  have hmin : IsMinOn (fun M ↦ (Cᵀ * M).trace) (transportPolytope g0.realWeights gd.realWeights)
      lamT := fun M hM ↦ by
    change (Cᵀ * lamT).trace ≤ (Cᵀ * M).trace; rw [mem_transportPolytope_iff] at hM
    have hr0 := hM.2.1 0; have hc0 := hM.2.2 0; have hc1 := hM.2.2 1
    simp only [Fin.sum_univ_two, g0, gd, numExpSingleG0_realWeights, numExpSingleGd_realWeights,
      Fin.isValue, ↓reduceIte, Fin.reduceEq] at hr0 hc0 hc1
    simp only [trace_transpose_mul_eq_discreteOMTObj, discreteOMTObj_def, Fin.sum_univ_two, lamT,
      Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
    rw [show M 0 0 = 1 / 3 - M 0 1 by linarith, show M 1 0 = 1 / 15 + M 0 1 by linarith,
      show M 1 1 = 3 / 5 - M 0 1 by linarith]
    have h00 := hM.1 0 0; have h01 := hM.1 0 1; dsimp only [t]; split_ifs <;> nlinarith
  obtain ⟨LStar, -, hnlp, hpol, hcost, hval, -⟩ := hardNlp_optimal_of_lp_minimizer
    numExpSingleSys_isControllable numExp1Cost numExpSingleG0_isPosDef
    numExpSingleG0_isPosWeights gd hmem hmin
  have hleast := isLeast_hardNlpObj numExpSingleSys_isControllable numExp1Cost
    numExpSingleG0_isPosDef numExpSingleG0_isPosWeights gd
  exact ⟨divWeights g0.realWeights lamT, fun i j ↦ optMeanControl sys numExp1Cost (g0.means i)
    (gd.means j), LStar, hnlp, hpol, hcost.trans hval, hleast.1, hleast.2⟩

private lemma single_diag_policy (cost : QuadraticCost 10 2 2) :
    ∃ (uBar : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 10 × Fin 2))
      (L : Fin 2 → Fin 2 → Matrix (Fin 10 × Fin 2) (Fin 2) ℝ), (∀ i, uBar i i = 0 ∧ L i i = 0) ∧
      (∀ i j, uBar i j ∈ meanSteeringFeasible numExpSingleSys (numExpSingleG0.means i)
        (numExpSingleG0.means j)) ∧ (∀ i j, L i j ∈ covSteeringFeasible numExpSingleSys
        (numExpSingleG0.covs i) (numExpSingleG0.covs j)) := by
  classical
  let uBar : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 10 × Fin 2) := fun i j ↦ if i = j then 0
    else optMeanControl numExpSingleSys cost (numExpSingleG0.means i) (numExpSingleG0.means j)
  let L : Fin 2 → Fin 2 → Matrix (Fin 10 × Fin 2) (Fin 2) ℝ := fun i j ↦ if i = j then 0
    else Classical.choose ((isLeast_covSteeringObj numExpSingleSys_isControllable cost
      (numExpSingleG0_isPosDef i) (numExpSingleG0.posSemidef j)).1)
  refine ⟨uBar, L, fun i ↦ by simp [uBar, L], fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases h : i = j
    · subst h; simp [uBar, mem_meanSteeringFeasible_iff, numExpSingleSys_def]
    · simpa only [uBar, h, ↓reduceIte] using optMeanControl_mem_meanSteeringFeasible
        numExpSingleSys_isControllable cost (numExpSingleG0.means i) (numExpSingleG0.means j)
  · by_cases h : i = j
    · subst h; simp [L, mem_covSteeringFeasible_iff, numExpSingleSys_def]
    · simpa only [L, h, ↓reduceIte] using (Classical.choose_spec ((isLeast_covSteeringObj
        numExpSingleSys_isControllable cost (numExpSingleG0_isPosDef i)
        (numExpSingleG0.posSemidef j)).1)).1

/-- Joint non-vacuity witness for soft- and total-cost-constrained 2D single-integrator GMM
steering at `κ = 50` and bimodal `q = 2, r = 2, t = 2` global policy optimality. -/
theorem numExp23_soft_and_total_witness :
    let sys := numExpSingleSys; let g0 := numExpSingleG0; let gd := numExpSingleGd
    (∃ (S : SoftBilinearVars 2 2 2 2) (hS : IsSoftBilinearFeasible sys numExp23Cost g0 gd S),
      S.b1.muN = g0.means ∧ S.b1.SigmaN = g0.covs ∧ S.b2.pN = g0.realWeights ∧
      IsTotalBilinearFeasible sys numExp23Cost 50 g0 gd S ∧
      let gN := mkGaussianMixture (isWeightVec_pN_of_isSoftBilinearBlock2Feasible
        (isSoftBilinearFeasible_iff.mp hS).2) S.b1.muN S.b1.SigmaN
        (posSemidef_SigmaN_of_isSoftBilinearBlock1Feasible (isSoftBilinearFeasible_iff.mp hS).1)
      let lam := divWeights g0.realWeights S.b2.lamTilde
      let uBar := fun i j ↦ optMeanControl sys numExp23Cost (g0.means i) (S.b1.muN j)
      ∃ L_soft L_tot : Fin 2 → Fin 2 → Matrix (Fin 10 × Fin 2) (Fin 2) ℝ,
        terminalStateLaw sys g0.toMeasure (gmmPolicyKernel g0 lam uBar L_soft) = gN.toMeasure ∧
        expectedTotalCost sys numExp23Cost g0.toMeasure
          (gmmPolicyKernel g0 lam uBar L_soft) ≤ 50 ∧
        gmmWassersteinSq gN gd ≤ (S.b1.Tᵀ * S.b2.beta).trace ∧
        IsTotalCostGmmPolicyFeasible sys numExp23Cost 50 g0 gN
          (gmmPolicyKernel g0 lam uBar L_tot) ∧
        gmmWassersteinSq gN gd ≤ totalBilinearObj S) ∧
    (∃ (SStar : SoftBilinearVars 2 2 2 2) (hSoft : IsSoftBilinearFeasible sys numExp1Cost g0 g0
        SStar), IsTotalBilinearFeasible sys numExp1Cost 50 g0 g0 SStar ∧
      IsMinOn (softBilinearObj 50) {S | IsSoftBilinearFeasible sys numExp1Cost g0 g0 S} SStar ∧
      IsMinOn totalBilinearObj {S | IsTotalBilinearFeasible sys numExp1Cost 50 g0 g0 S} SStar ∧
      let gNStar := mkGaussianMixture (isWeightVec_pN_of_isSoftBilinearBlock2Feasible
        (isSoftBilinearFeasible_iff.mp hSoft).2) SStar.b1.muN SStar.b1.SigmaN
        (posSemidef_SigmaN_of_isSoftBilinearBlock1Feasible
          (isSoftBilinearFeasible_iff.mp hSoft).1)
      let lamStar := divWeights g0.realWeights SStar.b2.lamTilde
      let uBarStar := fun i j ↦ optMeanControl sys numExp1Cost (g0.means i) (SStar.b1.muN j)
      let PolFeas (gN : GaussianMixture 2 2) (lam : Matrix (Fin 2) (Fin 2) ℝ)
          (uBar : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 10 × Fin 2))
          (L : Fin 2 → Fin 2 → Matrix (Fin 10 × Fin 2) (Fin 2) ℝ) : Prop :=
        IsRowStochastic lam ∧ (∀ j, gN.realWeights j = ∑ i, g0.realWeights i * lam i j) ∧
        (∀ i j, uBar i j ∈ meanSteeringFeasible sys (g0.means i) (gN.means j)) ∧
        (∀ i j, L i j ∈ covSteeringFeasible sys (g0.covs i) (gN.covs j))
      ∃ LSoft LTot : Fin 2 → Fin 2 → Matrix (Fin 10 × Fin 2) (Fin 2) ℝ,
        terminalStateLaw sys g0.toMeasure (gmmPolicyKernel g0 lamStar uBarStar LSoft) =
          gNStar.toMeasure ∧
        softGmmPolicyObjective sys numExp1Cost 50 g0 gNStar g0
          (gmmPolicyKernel g0 lamStar uBarStar LSoft) = 0 ∧
        (∀ gN lam uBar L, PolFeas gN lam uBar L →
          softGmmPolicyObjective sys numExp1Cost 50 g0 gNStar g0
            (gmmPolicyKernel g0 lamStar uBarStar LSoft) ≤
          softGmmPolicyObjective sys numExp1Cost 50 g0 gN g0 (gmmPolicyKernel g0 lam uBar L)) ∧
        IsTotalCostGmmPolicyFeasible sys numExp1Cost 50 g0 gNStar
          (gmmPolicyKernel g0 lamStar uBarStar LTot) ∧
        gmmWassersteinSq gNStar g0 = 0 ∧
        (∀ gN lam uBar L, PolFeas gN lam uBar L →
          expectedTotalCost sys numExp1Cost g0.toMeasure (gmmPolicyKernel g0 lam uBar L) ≤ 50 →
          gmmWassersteinSq gNStar g0 ≤ gmmWassersteinSq gN g0)) := by
  intro sys g0 gd
  have h50 : (0 : ℝ) ≤ 50 := by norm_num
  have hc := numExpSingleSys_isControllable; have hp := numExpSingleG0_isPosDef
  have hpw := numExpSingleG0_isPosWeights
  have hw : ∀ j : Fin 2, g0.realWeights j = ∑ i : Fin 2,
      g0.realWeights i * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun j ↦ by simp [Matrix.one_apply]
  obtain ⟨u23, L23, hd23, hm23, hc23⟩ := single_diag_policy numExp23Cost
  obtain ⟨u1, L1, hd1, hm1, hc1⟩ := single_diag_policy numExp1Cost
  have hQ23 : qStack numExp23Cost = 1 := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; by_cases hk : k₁ = k₂ <;> by_cases hi : i₁ = i₂ <;>
      simp [qStack_apply, numExp23Cost_def, singleIntegrator2DCost_def, Matrix.one_apply, hk, hi]
  have hxr23 : xRefStack numExp23Cost = 0 := by
    rw [xRefStack_def, show numExp23Cost.xRef = 0 by simp [numExp23Cost_def,
      singleIntegrator2DCost_def], stackState_zero]
  have hgam (p : Fin 11 × Fin 2) (j : Fin 2) : gammaMat sys p j = if p.2 = j then 1 else 0 := by
    dsimp only [sys]
    rw [gammaMat_apply, numExpSingleSys_def, stateTransition_singleIntegrator2D, Matrix.one_apply]
  have hcost23 : expectedTotalCost sys numExp23Cost g0.toMeasure (gmmPolicyKernel g0 1 u23 L23) ≤
      50 := by
    rw [expectedTotalCost_eq_hardNlpObj sys numExp23Cost hp isRowStochastic_one, hardNlpObj_def]
    have hg (i : Fin 2) (k : Fin 11) (s : Fin 2) : ((gammaMat sys).toEuclideanLin
        (g0.means i)).ofLp (k, s) = (g0.means i).ofLp s := by
      change (gammaMat sys *ᵥ (g0.means i).ofLp) (k, s) = _
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hgam, hgam]; fin_cases s <;> simp
    have hd (i : Fin 2) (k : Fin 11) (s : Fin 2) :
        (gammaMat sys * g0.covs i * (gammaMat sys)ᵀ) (k, s) (k, s) = g0.covs i s s := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hgam]
      fin_cases s <;> simp
    have hdiag (i : Fin 2) : meanSteeringObj sys numExp23Cost (g0.means i) (u23 i i) +
        covSteeringObj sys numExp23Cost (g0.covs i) (L23 i i) ≤ 33 := by
      rw [meanSteeringObj_def, covSteeringObj_def, (hd23 i).1, (hd23 i).2]
      simp only [weightedNormSq_zero_right, zero_add, Matrix.mul_zero, Matrix.zero_mul,
        trace_zero, add_zero, map_zero, hxr23, sub_zero, hQ23, weightedNormSq_one, Matrix.one_mul]
      have hgm : ‖(gammaMat sys).toEuclideanLin (g0.means i)‖ ^ 2 = 11 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
        simp_rw [Fin.sum_univ_two, hg, RCLike.inner_apply, conj_trivial]
        fin_cases i <;> simp [g0, numExpSingleG0_means]
      have hgc : (gammaMat sys * g0.covs i * (gammaMat sys)ᵀ).trace ≤ 22 := by
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hd]
        fin_cases i <;> simp [g0, numExpSingleG0_covs] <;> norm_num
      linarith
    trans ∑ i : Fin 2, g0.realWeights i * 33
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
      simpa using mul_le_mul_of_nonneg_left (hdiag i) (g0.isWeightVec_realWeights.nonneg i)
    · rw [← Finset.sum_mul, g0.isWeightVec_realWeights.sum_eq_one]; norm_num
  obtain ⟨S, hmuN, hSigN, hpN, hS, htrC, _, _⟩ :=
    softBilinear_of_softPolicy hc numExp23Cost 50 hp g0 gd isRowStochastic_one hw hm23 hc23
  have hS_tot : IsTotalBilinearFeasible sys numExp23Cost 50 g0 gd S :=
    isTotalBilinearFeasible_iff.mpr ⟨hS, htrC.trans hcost23⟩
  have hcost0 :
      expectedTotalCost sys numExp1Cost g0.toMeasure (gmmPolicyKernel g0 1 u1 L1) = 0 := by
    rw [expectedTotalCost_eq_hardNlpObj sys numExp1Cost hp isRowStochastic_one, hardNlpObj_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hij : i = j
    · subst hij
      simp [meanSteeringObj_def, covSteeringObj_def, (hd1 i).1, (hd1 i).2, qStack_numExp1Cost]
    · simp [hij]
  obtain ⟨SStar, -, -, -, hSoft, htrC0, htrT0, hsoft_le⟩ :=
    softBilinear_of_softPolicy hc numExp1Cost 50 hp g0 g0 isRowStochastic_one hw hm1 hc1
  rw [hcost0] at htrC0
  rw [softGmmPolicyObjective_def, hcost0, gmmWassersteinSq_self, mul_zero, add_zero] at hsoft_le
  have hnn_s (S' : SoftBilinearVars 2 2 2 2)
      (hS' : IsSoftBilinearFeasible sys numExp1Cost g0 g0 S') : 0 ≤ softBilinearObj 50 S' := by
    obtain ⟨_, _, _, _, _, h1, h2⟩ := softPolicy_of_softBilinear hc numExp1Cost h50 hp hpw _ hS'
    exact (softGmmPolicyObjective_nonneg _ _ h50 _ _ _ _).trans (h1.trans h2)
  have hzero_s : softBilinearObj 50 SStar = 0 := le_antisymm hsoft_le (hnn_s SStar hSoft)
  have hmin_s : IsMinOn (softBilinearObj 50) {S | IsSoftBilinearFeasible sys numExp1Cost g0 g0 S}
      SStar := fun S' hS' ↦ hzero_s.symm ▸ hnn_s S' hS'
  have hTot : IsTotalBilinearFeasible sys numExp1Cost 50 g0 g0 SStar :=
    isTotalBilinearFeasible_iff.mpr ⟨hSoft, htrC0.trans h50⟩
  have hzero_t : totalBilinearObj SStar = 0 :=
    (totalBilinearObj_def SStar).trans (htrT0.trans (gmmWassersteinSq_self _))
  have hmin_t : IsMinOn totalBilinearObj {S | IsTotalBilinearFeasible sys numExp1Cost 50 g0 g0 S}
      SStar := fun S' hS' ↦ by
    obtain ⟨_, _, _, h1, h2⟩ := totalPolicy_of_totalBilinear hc numExp1Cost 50 hp hpw g0 hS'
    change totalBilinearObj SStar ≤ totalBilinearObj S'; rw [hzero_t]
    exact (gmmWassersteinSq_nonneg _ _).trans (h1.trans h2)
  obtain ⟨L_soft, _, hterm_s, hexp_le, hwass_s, _, _⟩ :=
    softPolicy_of_softBilinear hc numExp23Cost h50 hp hpw gd hS
  obtain ⟨L_tot, _, hpol_t, hwass_t, htot_le⟩ := totalPolicy_of_totalBilinear hc numExp23Cost 50
    hp hpw gd hS_tot
  obtain ⟨LSoft, hterm_s', heq_s, hopt_s⟩ := softPolicy_optimal_of_softBilinear_isMinOn hc
    numExp1Cost h50 hp hpw g0 hSoft hmin_s
  obtain ⟨LTot, hpol_t', heq_t, hopt_t⟩ := totalPolicy_optimal_of_totalBilinear_isMinOn hc
    numExp1Cost 50 hp hpw g0 hTot hmin_t
  exact ⟨⟨S, hS, hmuN, hSigN, hpN, hS_tot, L_soft, L_tot, hterm_s,
      hexp_le.trans (htrC.trans hcost23), hwass_s, hpol_t, hwass_t.trans htot_le⟩,
    ⟨SStar, hSoft, hTot, hmin_s, hmin_t, LSoft, LTot, hterm_s', heq_s.trans hzero_s,
      fun gN lam uBar L hP ↦ hopt_s gN lam uBar L hP.1 hP.2.1 hP.2.2.1 hP.2.2.2,
      hpol_t', heq_t.trans hzero_t,
      fun gN lam uBar L hP hC ↦ hopt_t gN lam uBar L hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 hC⟩⟩

/-! ### 3. 4D Drone-Swarm Double-Integrator Model, Extended Covariances, and Bounds -/
/-- Discrete-time horizon `N = 8` for the 4D drone-swarm model. -/
def droneHorizon : ℕ := 8
theorem droneHorizon_def : droneHorizon = 8 := by rfl
/-- Maximum acceleration threshold `a_max = 0.2` (`1/5`) for the 4D drone-swarm model. -/
def droneAMax : ℝ := 1 / 5
theorem droneAMax_def : droneAMax = 1 / 5 := by rfl
/-- Maximum speed threshold `v_max = 1.0` for the 4D drone-swarm model. -/
def droneVMax : ℝ := 1
theorem droneVMax_def : droneVMax = 1 := by rfl
/-- Discrete-time 4D planar double-integrator drone-swarm dynamics over horizon `N = 8`. -/
def droneSys (dt : ℝ) : LinearDynamics 8 4 2 := doubleIntegrator4D 8 dt
theorem droneSys_def (dt : ℝ) : droneSys dt = doubleIntegrator4D 8 dt := by rfl
/-- Controllability of `droneSys dt` for every nonzero step size `dt ≠ 0`. -/
theorem isControllable_droneSys {dt : ℝ} (hdt : dt ≠ 0) : (droneSys dt).IsControllable :=
  isControllable_doubleIntegrator4D (by decide : 2 ≤ 8) hdt

/-- Quadratic cost `R_k = 25 I₂`, `Q_k = bdiag(0, I₂)`, `x'_k = 0` for the 4D drone swarm. -/
def droneCost : QuadraticCost 8 4 2 := doubleIntegrator4DCost 8 (droneAMax ^ (-2 : ℤ))
  (by rw [droneAMax]; norm_num) (droneVMax ^ (-1 : ℤ)) (by rw [droneVMax]; norm_num)
theorem droneCost_def : droneCost = doubleIntegrator4DCost 8 (droneAMax ^ (-2 : ℤ))
    (by rw [droneAMax]; norm_num) (droneVMax ^ (-1 : ℤ)) (by rw [droneVMax]; norm_num) := by rfl
@[simp, grind =] theorem droneCost_R (k : Fin 8) : droneCost.R k = (25 : ℝ) • 1 := by
  simp only [droneCost_def, doubleIntegrator4DCost_def, droneAMax_def]; norm_num
@[simp, grind =] theorem droneCost_Q (k : Fin 9) : droneCost.Q k =
    Matrix.diagonal fun i : Fin 4 ↦ if i.val < 2 then 0 else (1 : ℝ) := by
  simp only [droneCost_def, doubleIntegrator4DCost_def, droneVMax_def]; norm_num
@[simp, grind =] theorem droneCost_xRef : droneCost.xRef = 0 := by
  simp only [droneCost_def, doubleIntegrator4DCost_def]
/-- Positive semidefiniteness of `droneCost.R k - 25 • 1` at every step `k : Fin 8`. -/
theorem posSemidef_droneCost_R_sub_25 (k : Fin 8) :
    (droneCost.R k - (25 : ℝ) • 1).PosSemidef := by rw [droneCost_R, sub_self]; exact .zero

/-- Block-diagonal extension `bdiag(Sigma2, eps * I₂)` to 4D position-velocity space. -/
def droneExtCov (Sigma2 : Matrix (Fin 2) (Fin 2) ℝ) (eps : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if h : i.val < 2 ∧ j.val < 2 then Sigma2 ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else if i = j ∧ 2 ≤ i.val then eps else 0
theorem droneExtCov_def (Sigma2 : Matrix (Fin 2) (Fin 2) ℝ) (eps : ℝ) :
    droneExtCov Sigma2 eps = Matrix.of (fun i j : Fin 4 ↦
      if h : i.val < 2 ∧ j.val < 2 then Sigma2 ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
      else if i = j ∧ 2 ≤ i.val then eps else 0) := by rfl
@[simp, grind =] theorem droneExtCov_apply (Sigma2 : Matrix (Fin 2) (Fin 2) ℝ) (eps : ℝ)
    (i j : Fin 4) : droneExtCov Sigma2 eps i j =
      if h : i.val < 2 ∧ j.val < 2 then Sigma2 ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
      else if i = j ∧ 2 ≤ i.val then eps else 0 := by rfl
@[simp, grind =] theorem droneExtCov_trace (Sigma2 : Matrix (Fin 2) (Fin 2) ℝ) (eps : ℝ) :
    (droneExtCov Sigma2 eps).trace = Sigma2.trace + 2 * eps := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Fin.sum_univ_two,
    droneExtCov_apply]; norm_num; ring
/-- Hermitian symmetry of `droneExtCov Sigma2 eps` whenever `Sigma2.IsHermitian`. -/
theorem isHermitian_droneExtCov {Sigma2 : Matrix (Fin 2) (Fin 2) ℝ} (hS : Sigma2.IsHermitian)
    (eps : ℝ) : (droneExtCov Sigma2 eps).IsHermitian := by
  rw [isHermitian_iff_isSymm]; ext i j; have hsymm := isHermitian_iff_isSymm.mp hS
  simp only [transpose_apply, droneExtCov_apply]; by_cases h1 : i.val < 2 ∧ j.val < 2
  · simp [h1, hsymm.apply _ _]
  · simp only [h1, show ¬(j.val < 2 ∧ i.val < 2) from fun h ↦ h1 ⟨h.2, h.1⟩, ↓reduceDIte]
    by_cases hij : i = j <;> [subst hij; simp [hij, Ne.symm hij]]; rfl
private lemma dotProduct_droneExtCov_mulVec (Sigma2 : Matrix (Fin 2) (Fin 2) ℝ) (eps : ℝ)
    (v : Fin 4 → ℝ) : v ⬝ᵥ (droneExtCov Sigma2 eps *ᵥ v) = (fun i : Fin 2 ↦ v ⟨i.val, by omega⟩)
      ⬝ᵥ (Sigma2 *ᵥ fun i : Fin 2 ↦ v ⟨i.val, by omega⟩) + eps * (v 2 ^ 2 + v 3 ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, droneExtCov_apply]
  norm_num; ring
/-- Strict positive definiteness of `droneExtCov Sigma2 eps` when `Sigma2.PosDef` and
`0 < eps`. -/
theorem posDef_droneExtCov {Sigma2 : Matrix (Fin 2) (Fin 2) ℝ} (hS : Sigma2.PosDef) {eps : ℝ}
    (heps : 0 < eps) : (droneExtCov Sigma2 eps).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_droneExtCov hS.isHermitian eps)
    fun v hv ↦ ?_; rw [star_trivial, dotProduct_droneExtCov_mulVec]
  let v2 : Fin 2 → ℝ := fun i ↦ v ⟨i.val, by omega⟩
  by_cases hv2 : v2 = 0
  · have hvel : 0 < v 2 ^ 2 + v 3 ^ 2 := lt_of_le_of_ne (by positivity) fun h0 ↦ hv <| by
      have h0' := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0.symm
      ext i; fin_cases i <;> [exact congrFun hv2 0; exact congrFun hv2 1;
        exact sq_eq_zero_iff.mp h0'.1; exact sq_eq_zero_iff.mp h0'.2]
    simpa [v2, hv2] using mul_pos heps hvel
  · have hpos := hS.dotProduct_mulVec_pos hv2; rw [star_trivial] at hpos
    exact add_pos_of_pos_of_nonneg hpos (mul_nonneg heps.le (by positivity))
/-- Positive semidefiniteness of `droneExtCov Sigma2 eps` when `Sigma2.PosSemidef` and
`0 ≤ eps`. -/
theorem posSemidef_droneExtCov {Sigma2 : Matrix (Fin 2) (Fin 2) ℝ} (hS : Sigma2.PosSemidef)
    {eps : ℝ} (heps : 0 ≤ eps) : (droneExtCov Sigma2 eps).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_droneExtCov hS.isHermitian eps) fun v ↦ ?_
  rw [star_trivial, dotProduct_droneExtCov_mulVec]
  have hnn := hS.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ v ⟨i.val, by omega⟩)
  rw [star_trivial] at hnn; exact add_nonneg hnn (mul_nonneg heps (by positivity))

/-- Velocity subvector `[v_x, v_y]ᵀ ∈ ℝ²` extracted from a 4D double-integrator state. -/
def droneVelProj (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ x.ofLp ⟨i.val + 2, by omega⟩
theorem droneVelProj_def (x : EuclideanSpace ℝ (Fin 4)) :
    droneVelProj x = WithLp.toLp 2 (fun i : Fin 2 ↦ x.ofLp ⟨i.val + 2, by omega⟩) := by rfl
@[simp, grind =] theorem droneVelProj_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 2) :
    (droneVelProj x).ofLp i = x.ofLp ⟨i.val + 2, by omega⟩ := by rfl
/-- Squared Euclidean norm of the velocity subvector `droneVelProj x`. -/
theorem norm_sq_droneVelProj (x : EuclideanSpace ℝ (Fin 4)) :
    ‖droneVelProj x‖ ^ 2 = x.ofLp 2 ^ 2 + x.ofLp 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
@[fun_prop] private lemma continuous_droneVelProj : Continuous droneVelProj :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin 2 ↦ (continuous_apply
    (⟨i.val + 2, by omega⟩ : Fin 4)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 4 ↦ ℝ)))
private lemma weightedNormSq_droneCost_Q (k : Fin 9) (x : EuclideanSpace ℝ (Fin 4)) :
    weightedNormSq (droneCost.Q k) x = ‖droneVelProj x‖ ^ 2 := by
  rw [droneCost_Q, weightedNormSq_eq_dotProduct, dotProduct, Fin.sum_univ_four,
    norm_sq_droneVelProj]; simp [Matrix.mulVec_diagonal]; ring
private lemma weightedNormSq_droneCost_R (k : Fin 8) (u : EuclideanSpace ℝ (Fin 2)) :
    weightedNormSq (droneCost.R k) u = 25 * ‖u‖ ^ 2 := by
  rw [droneCost_R, weightedNormSq_def, toEuclideanLin, map_smul, LinearMap.smul_apply,
    inner_smul_right, ← weightedNormSq_def, weightedNormSq_one]

/-- Markov tail probability bound on squared acceleration magnitude for the 4D drone-swarm model:
when `expectedStepCost (droneSys dt) droneCost μ₀ π k ≤ 1`, the exceed probability is at most
`1 / (25 * uMaxSq)`. -/
theorem drone_accel_chance_bound {dt : ℝ} (μ₀ : Measure (EuclideanSpace ℝ (Fin 4)))
    [IsFiniteMeasure μ₀] (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 8 × Fin 2))) [ProbabilityTheory.IsFiniteKernel π]
    (hLp : MemLp id 2 (jointPolicyMeasure μ₀ π)) (k : Fin 8)
    (hstep : expectedStepCost (droneSys dt) droneCost μ₀ π k ≤ 1) {uMaxSq : ℝ} (hu : 0 < uMaxSq) :
    ((jointPolicyMeasure μ₀ π) {p | uMaxSq < ‖unstackControl p.2 k‖ ^ 2}).toReal ≤
      1 / (25 * uMaxSq) :=
  markov_controlNormSq_gt_le_of_expectedStepCost (droneSys dt) droneCost μ₀ π hLp k hstep
    (by norm_num : (0 : ℝ) < 25) (posSemidef_droneCost_R_sub_25 k) hu
/-- Second-moment acceleration and velocity bounds implied by
`expectedStepCost (droneSys dt) droneCost μ₀ π k ≤ 1`. -/
theorem drone_expected_accel_vel_bounds {dt : ℝ} (μ₀ : Measure (EuclideanSpace ℝ (Fin 4)))
    [IsFiniteMeasure μ₀] (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 8 × Fin 2))) [ProbabilityTheory.IsFiniteKernel π]
    (hLp : MemLp id 2 (jointPolicyMeasure μ₀ π)) (k : Fin 8)
    (hstep : expectedStepCost (droneSys dt) droneCost μ₀ π k ≤ 1) :
    25 * (∫ p, ‖unstackControl p.2 k‖ ^ 2 ∂jointPolicyMeasure μ₀ π) ≤ 1 ∧
      (∫ p, ‖unstackControl p.2 k‖ ^ 2 ∂jointPolicyMeasure μ₀ π) ≤ droneAMax ^ 2 ∧
      (∫ p, ‖droneVelProj (stateTraj (droneSys dt) p.1 (unstackControl p.2) k.castSucc)‖ ^ 2
        ∂jointPolicyMeasure μ₀ π) ≤ droneVMax ^ 2 := by
  let ν := jointPolicyMeasure μ₀ π
  let fu : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 8 × Fin 2) → ℝ :=
    fun p ↦ 25 * ‖unstackControl p.2 k‖ ^ 2
  let fv : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 8 × Fin 2) → ℝ :=
    fun p ↦ ‖droneVelProj (stateTraj (droneSys dt) p.1 (unstackControl p.2) k.castSucc)‖ ^ 2
  have hf_eq (p) : stepCost droneCost k
      (stateTraj (droneSys dt) p.1 (unstackControl p.2) k.castSucc) (unstackControl p.2 k) =
      fu p + fv p := by
    simp only [fu, fv, stepCost_def, droneCost_xRef, Pi.zero_apply, sub_zero,
      weightedNormSq_droneCost_R, weightedNormSq_droneCost_Q]
  have hf_int : Integrable (fun p ↦ fu p + fv p) ν := by
    simpa only [← hf_eq] using integrable_stepCost_of_memLp_two _ _ _ _ hLp k
  have hfu_int : Integrable fu ν := hf_int.mono'
    (by fun_prop : Continuous fu).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ show ‖fu p‖ ≤ fu p + fv p by
      rw [Real.norm_of_nonneg (by positivity)]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hfv_int : Integrable fv ν := hf_int.mono'
    (by fun_prop : Continuous fv).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ show ‖fv p‖ ≤ fu p + fv p by
      rw [Real.norm_of_nonneg (by positivity)]; exact le_add_of_nonneg_left (by positivity))
  have hsum_eq : expectedStepCost (droneSys dt) droneCost μ₀ π k =
      25 * (∫ p, ‖unstackControl p.2 k‖ ^ 2 ∂ν) + ∫ p, fv p ∂ν := by
    rw [expectedStepCost_def]; simp_rw [hf_eq]
    rw [integral_add hfu_int hfv_int, ← integral_const_mul]
  have hnn_u : 0 ≤ ∫ p, ‖unstackControl p.2 k‖ ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hnn_v : 0 ≤ ∫ p, fv p ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  exact ⟨by linarith, by rw [droneAMax_def]; linarith, by rw [droneVMax_def]; linarith⟩

/-- Bimodal positive-definite initial GMM (`w = (1/3, 2/3)`, `μ = (0,0,0,0), (2,2,0,0)`). -/
def droneG0 : GaussianMixture 2 4 :=
  mkGaussianMixture (isWeightVec2 (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num))
    (fun i ↦ if i = 0 then vec4 0 0 0 0 else vec4 2 2 0 0) (fun i : Fin 2 ↦
      if i = 0 then droneExtCov 1 (1 / 100) else droneExtCov ((2 : ℝ) • 1) (1 / 100))
    fun i ↦ by fin_cases i <;> [exact posSemidef_droneExtCov .one (by norm_num);
      exact posSemidef_droneExtCov (Matrix.PosSemidef.one.smul (by norm_num)) (by norm_num)]
theorem droneG0_realWeights (i : Fin 2) : droneG0.realWeights i =
    if i = 0 then 1 / 3 else 2 / 3 := by rw [droneG0, mkGaussianMixture_realWeights]
theorem droneG0_means (i : Fin 2) : droneG0.means i = WithLp.toLp 2 (fun s : Fin 4 ↦
    if i = 0 then 0 else if s.val < 2 then (2 : ℝ) else 0) := by
  rw [droneG0, mkGaussianMixture_means]; fin_cases i <;> ext s <;> fin_cases s <;> rfl
theorem droneG0_covs (i : Fin 2) : droneG0.covs i = if i = 0 then droneExtCov 1 (1 / 100) else
    droneExtCov ((2 : ℝ) • 1) (1 / 100) := by rw [droneG0, mkGaussianMixture_covs]
/-- Strict positive definiteness of every component covariance in `droneG0`. -/
theorem droneG0_isPosDef : droneG0.IsPosDef := GaussianMixture.isPosDef_iff.mpr fun i ↦ by
  rw [droneG0_covs]; fin_cases i <;> [exact posDef_droneExtCov .one (by norm_num);
    exact posDef_droneExtCov (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)) (by norm_num)]
/-- Strict positivity of every mixture weight in `droneG0`. -/
theorem droneG0_isPosWeights : droneG0.IsPosWeights := GaussianMixture.isPosWeights_iff.mpr
  fun i ↦ by rw [droneG0_realWeights]; fin_cases i <;> norm_num

private lemma posSemidef_droneGdCovs (i : Fin 2) : (stateTransition (droneSys 2) 8 0 *
    droneG0.covs i * (stateTransition (droneSys 2) 8 0)ᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (droneG0.posSemidef i).mul_mul_conjTranspose_same (stateTransition (droneSys 2) 8 0)
/-- Bimodal positive-definite terminal target GMM reached from `droneG0` under `droneSys 2`. -/
def droneGd : GaussianMixture 2 4 :=
  mkGaussianMixture (isWeightVec2 (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num))
    (fun i ↦ if i = 0 then vec4 (1 / 10) (1 / 10) (1 / 20) (1 / 20)
      else vec4 (19 / 10) (21 / 10) (-1 / 20) (1 / 20)) _ posSemidef_droneGdCovs
theorem droneGd_realWeights (j : Fin 2) : droneGd.realWeights j =
    if j = 0 then 1 / 3 else 2 / 3 := by rw [droneGd, mkGaussianMixture_realWeights]
theorem droneGd_means (j : Fin 2) : droneGd.means j = WithLp.toLp 2 (fun s : Fin 4 ↦
    if j = 0 then (if s.val < 2 then 1 / 10 else 1 / 20) else if s = 0 then 19 / 10
    else if s = 1 then 21 / 10 else if s = 2 then -1 / 20 else 1 / 20) := by
  rw [droneGd, mkGaussianMixture_means]; fin_cases j <;> ext s <;> fin_cases s <;> rfl
theorem droneGd_covs (j : Fin 2) : droneGd.covs j = stateTransition (droneSys 2) 8 0 *
    droneG0.covs j * (stateTransition (droneSys 2) 8 0)ᵀ := by
  rw [droneGd, mkGaussianMixture_covs]
private lemma isUnit_det_stateTransition_droneSys (dt : ℝ) (m : ℕ) :
    IsUnit (stateTransition (droneSys dt) m 0).det := by
  induction m with
  | zero => rw [stateTransition_self, det_one]; exact isUnit_one
  | succ m ih =>
    by_cases hm : m < 8
    · have hinv : (droneSys dt).A ⟨m, hm⟩ * (droneSys (-dt)).A ⟨m, hm⟩ = 1 := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;> simp [droneSys_def, doubleIntegrator4D_def]
      have hA : IsUnit ((droneSys dt).A ⟨m, hm⟩).det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
        have h := congrArg Matrix.det hinv; simp [det_mul, h0] at h
      rw [stateTransition_succ_of_le (droneSys dt) (Nat.zero_le m) hm, det_mul]; exact hA.mul ih
    · rw [stateTransition_def]; simpa [hm] using ih
/-- Strict positive definiteness of every component covariance in `droneGd`. -/
theorem droneGd_isPosDef : droneGd.IsPosDef := by
  rw [GaussianMixture.isPosDef_iff]; intro j; rw [droneGd_covs]
  have hPhit : IsUnit (stateTransition (droneSys 2) 8 0)ᵀ.det := by
    rw [det_transpose]; exact isUnit_det_stateTransition_droneSys 2 8
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_droneGdCovs j).isHermitian fun v hv ↦ ?_
  have hv' : (stateTransition (droneSys 2) 8 0)ᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    have hmul := congrArg (((stateTransition (droneSys 2) 8 0)ᵀ)⁻¹ *ᵥ ·) h0
    rwa [mulVec_mulVec, nonsing_inv_mul _ hPhit, one_mulVec, mulVec_zero] at hmul
  rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simpa only [star_trivial] using (droneG0_isPosDef j).dotProduct_mulVec_pos hv'
/-- Strict positivity of every mixture weight in `droneGd`. -/
theorem droneGd_isPosWeights : droneGd.IsPosWeights := GaussianMixture.isPosWeights_iff.mpr
  fun j ↦ by rw [droneGd_realWeights]; fin_cases j <;> norm_num
/-- Non-degeneracy of `droneG0` and `droneGd`: distinct means and distinct covariances. -/
theorem drone_gmms_nondegenerate :
    droneG0.means 0 ≠ droneG0.means 1 ∧ droneG0.covs 0 ≠ droneG0.covs 1 ∧
      droneGd.means 0 ≠ droneGd.means 1 ∧ droneGd.covs 0 ≠ droneGd.covs 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (·.ofLp 0) h; rw [droneG0_means, droneG0_means] at h0; norm_num at h0
  · have h0 := congrArg (· 0 0) h; rw [droneG0_covs, droneG0_covs] at h0; simp at h0
  · have h0 := congrArg (·.ofLp 0) h; rw [droneGd_means, droneGd_means] at h0; norm_num at h0
  · rw [droneGd_covs, droneGd_covs] at h; set Φ := stateTransition (droneSys 2) 8 0
    have hPhi : IsUnit Φ.det := isUnit_det_stateTransition_droneSys 2 8
    have hPhit : IsUnit Φᵀ.det := by rwa [det_transpose]
    have hmul := congrArg (fun M ↦ Φ⁻¹ * M * (Φᵀ)⁻¹) h
    simp only [Matrix.mul_assoc, mul_nonsing_inv Φᵀ hPhit, Matrix.mul_one] at hmul
    simp only [← Matrix.mul_assoc, nonsing_inv_mul Φ hPhi, Matrix.one_mul] at hmul
    have h00 := congrArg (· 0 0) hmul; rw [droneG0_covs, droneG0_covs] at h00; simp at h00

private lemma stateTransition_droneSys_zeroVel {dt : ℝ} {v : EuclideanSpace ℝ (Fin 4)}
    (hv2 : v.ofLp 2 = 0) (hv3 : v.ofLp 3 = 0) (m : ℕ) :
    (stateTransition (droneSys dt) m 0).toEuclideanLin v = v := by
  induction m with
  | zero => rw [stateTransition_self, toLpLin_one, LinearMap.id_apply]
  | succ m ih =>
    by_cases hm : m < 8
    · rw [stateTransition_succ_of_le (droneSys dt) (Nat.zero_le m) hm, toLpLin_mul 2 2 2,
        LinearMap.comp_apply, ih]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, droneSys_def, doubleIntegrator4D_def, hv2, hv3]
    · rw [stateTransition_def]; simpa [hm] using ih
private lemma droneCost_Q_mul_stateTransition (dt : ℝ) (k : Fin 9) (m : ℕ) :
    droneCost.Q k * stateTransition (droneSys dt) m 0 = droneCost.Q k := by
  induction m with
  | zero => rw [stateTransition_self, Matrix.mul_one]
  | succ m ih =>
    by_cases hm : m < 8
    · have hQA : droneCost.Q k * (droneSys dt).A ⟨m, hm⟩ = droneCost.Q k := by
        ext i j; rw [droneCost_Q, Matrix.diagonal_mul]
        fin_cases i <;> fin_cases j <;> simp [droneSys_def, doubleIntegrator4D_def]
      rw [stateTransition_succ_of_le (droneSys dt) (Nat.zero_le m) hm,
        ← Matrix.mul_assoc, hQA, ih]
    · rw [stateTransition_def]; simpa [hm] using ih
private def droneStep7Control (a0 a1 : ℝ) : EuclideanSpace ℝ (Fin 8 × Fin 2) :=
  WithLp.toLp 2 fun p ↦ if p.1 = 7 then (if p.2 = 0 then a0 else a1) else 0
private lemma bnMat_droneSys_step7 (a0 a1 : ℝ) : (bnMat (droneSys 2)).toEuclideanLin
    (droneStep7Control a0 a1) = vec4 (2 * a0) (2 * a1) a0 a1 := by
  ext i; change (bnMat (droneSys 2) *ᵥ (droneStep7Control a0 a1).ofLp) i = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single 7]
  · rw [Fin.sum_univ_two]; fin_cases i <;> simp only [bnMat_apply, droneSys_def,
      doubleIntegrator4D_def, droneStep7Control, vec4, PiLp.toLp_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero] <;> norm_num
  · intro k _ hk; rw [Fin.sum_univ_two]; have hk' : k ≠ 7 := hk; simp [droneStep7Control, hk']
  · simp
private lemma projState_huMat_drone_step7 (k : Fin 8) (a0 a1 : ℝ) :
    (projState 8 4 k.castSucc * huMat (droneSys 2)).toEuclideanLin
      (droneStep7Control a0 a1) = 0 := by
  ext i; change ((projState 8 4 k.castSucc * huMat (droneSys 2)) *ᵥ
    (droneStep7Control a0 a1).ofLp) i = 0
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single 7]
  · have hcol (s : Fin 2) : (projState 8 4 k.castSucc * huMat (droneSys 2)) i (7, s) = 0 := by
      rw [Matrix.mul_apply]; simp only [projState_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, huMat_apply, Fin.val_castSucc]
      exact ite_eq_right_iff.mpr fun h ↦ by have := k.isLt; change (7 : ℕ) < k.val at h; omega
    rw [Fin.sum_univ_two, hcol 0, hcol 1]; simp
  · intro q _ hq; rw [Fin.sum_univ_two]; have hq' : q ≠ 7 := hq; simp [droneStep7Control, hq']
  · simp
private lemma projControl_drone_step7 (k : Fin 8) (a0 a1 : ℝ) : (projControl 8 2 k).toEuclideanLin
    (droneStep7Control a0 a1) = if k = 7 then vec2 a0 a1 else 0 := by
  ext i; rw [toEuclideanLin_projControl, unstackControl_apply]
  fin_cases i <;> by_cases hk : k = 7 <;> simp [hk, droneStep7Control, vec2]

/-- Joint non-vacuity witness for the 4D drone-swarm step-cost-constrained GMM steering model:
instantiates `isControllable_droneSys`, `stepBilinear_of_stepPolicy`,
`isStepCostGmmPolicyFeasible_gmmNoisyPolicyKernel`,
`isStepCostGmmPolicyFeasible_gmmPolicyKernel_of_tight`,
`gmmWassersteinSq_eq_stepBilinearObj_of_isMinOn`, `drone_accel_chance_bound`, and
`drone_expected_accel_vel_bounds`. -/
theorem droneSwarm_stepBilinear_joint_witness :
    let κ : Fin 8 → ℝ := fun _ ↦ 1
    (droneSys 2).IsControllable ∧ ∃ (S : StepBilinearVars 8 4 2 2 2 2) (hS :
      IsStepBilinearFeasible (droneSys 2) droneCost κ droneG0 droneGd S),
      IsMinOn stepBilinearObj {S' | IsStepBilinearFeasible (droneSys 2) droneCost κ
        droneG0 droneGd S'} S ∧ gmmWassersteinSq (stepTerminalGmm hS) droneGd =
        stepBilinearObj S ∧ stepBilinearObj S = 0 ∧
      let lam := extractModeTransition droneG0 S.lamTilde
      let L_noisy := fun i j ↦ S.b1.Yctrl i j * (droneG0.covs i)⁻¹
      let W := fun i j ↦ stepSchurSlack (droneG0.covs i) (S.b1.Mctrl i j) (S.b1.Yctrl i j)
      let ν := jointPolicyMeasure droneG0.toMeasure
        (gmmPolicyKernel droneG0 lam S.b1.uBar L_noisy)
      IsStepCostGmmPolicyFeasible (droneSys 2) droneCost κ droneG0 (stepTerminalGmm hS)
        (gmmNoisyPolicyKernel droneG0 lam S.b1.uBar L_noisy W) ∧
      IsStepCostGmmPolicyFeasible (droneSys 2) droneCost κ droneG0 (stepTerminalGmm hS)
        (gmmPolicyKernel droneG0 lam S.b1.uBar L_noisy) ∧
      (∀ (k : Fin 8) {uMaxSq : ℝ}, 0 < uMaxSq →
        (ν {p | uMaxSq < ‖unstackControl p.2 k‖ ^ 2}).toReal ≤ 1 / (25 * uMaxSq)) ∧
      (∀ k : Fin 8, (∫ p, ‖unstackControl p.2 k‖ ^ 2 ∂ν) ≤ droneAMax ^ 2 ∧
        (∫ p, ‖droneVelProj (stateTraj (droneSys 2) p.1 (unstackControl p.2) k.castSucc)‖ ^ 2
          ∂ν) ≤ droneVMax ^ 2) := by
  classical
  intro κ
  have hctrl : (droneSys 2).IsControllable := isControllable_droneSys two_ne_zero
  have hκ : ∀ k : Fin 8, 0 < κ k := fun _ ↦ zero_lt_one
  have hw : ∀ j : Fin 2, droneGd.realWeights j = ∑ i : Fin 2,
      droneG0.realWeights i * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun j ↦ by
    fin_cases j <;> simp only [Fin.sum_univ_two, Matrix.one_apply, droneGd_realWeights,
      droneG0_realWeights] <;> norm_num
  let uDiag : Fin 2 → EuclideanSpace ℝ (Fin 8 × Fin 2) := fun i ↦
    if i = 0 then droneStep7Control (1 / 20) (1 / 20) else droneStep7Control (-1 / 20) (1 / 20)
  let uBar : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 8 × Fin 2) := fun i j ↦ if i = j then
    uDiag i else optMeanControl (droneSys 2) droneCost (droneG0.means i) (droneGd.means j)
  let L : Fin 2 → Fin 2 → Matrix (Fin 8 × Fin 2) (Fin 4) ℝ := fun i j ↦ if i = j then 0 else
    Classical.choose ((isLeast_covSteeringObj hctrl droneCost (droneG0_isPosDef i)
      (droneGd.posSemidef j)).1)
  have hmeans : ∀ i j : Fin 2, droneGd.means j = (stateTransition (droneSys 2) 8 0).toEuclideanLin
      (droneG0.means i) + (bnMat (droneSys 2)).toEuclideanLin (uBar i j) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [stateTransition_droneSys_zeroVel (by rw [droneG0_means]; fin_cases i <;> simp)
        (by rw [droneG0_means]; fin_cases i <;> simp)]
      dsimp only [uBar]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      fin_cases i <;> [rw [show uDiag _ = droneStep7Control (1 / 20) (1 / 20) from rfl];
        rw [show uDiag _ = droneStep7Control (-1 / 20) (1 / 20) from rfl]] <;>
        (rw [bnMat_droneSys_step7, droneGd_means, droneG0_means]; ext s;
          fin_cases s <;> norm_num [vec4])
    · simpa only [uBar, hij, ↓reduceIte] using mem_meanSteeringFeasible_iff.mp
        (optMeanControl_mem_meanSteeringFeasible hctrl droneCost _ _)
  have hcovs : ∀ i j : Fin 2, droneGd.covs j = gmmClosedLoopMat (droneSys 2) (L i j) *
      droneG0.covs i * (gmmClosedLoopMat (droneSys 2) (L i j))ᵀ := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [L, gmmClosedLoopMat_def, droneGd_covs]
    · simpa only [L, hij, ↓reduceIte, gmmClosedLoopMat_def] using mem_covSteeringFeasible_iff.mp
        (Classical.choose_spec ((isLeast_covSteeringObj hctrl droneCost
          (droneG0_isPosDef i) (droneGd.posSemidef j)).1)).1
  have hstep : ∀ k : Fin 8, expectedStepCost (droneSys 2) droneCost droneG0.toMeasure
      (gmmPolicyKernel droneG0 1 uBar L) k ≤ κ k := fun k ↦ by
    rw [expectedStepCost_gmmPolicyKernel_eq_stepExpectedAffineCost (droneSys 2) droneCost
      droneG0_isPosDef isRowStochastic_one uBar L k]
    have hdiag (i : Fin 2) : stepExpectedAffineCost (droneSys 2) droneCost k (droneG0.means i)
        (droneG0.covs i) (uBar i i) (L i i) ≤ 29 / 200 := by
      rw [stepExpectedAffineCost_def]; simp only [uBar, L, ↓reduceIte, Matrix.mul_zero,
        Matrix.zero_mul, transpose_zero, trace_zero, add_zero, droneCost_xRef, Pi.zero_apply,
        sub_zero]
      have hR : weightedNormSq (droneCost.R k) ((projControl 8 2 k).toEuclideanLin (uDiag i)) ≤
          1 / 8 := by rw [weightedNormSq_droneCost_R]; dsimp only [uDiag]; split_ifs <;>
        rw [projControl_drone_step7] <;> split_ifs <;> norm_num [norm_sq_vec2]
      have hQmean : weightedNormSq (droneCost.Q k.castSucc)
          ((projState 8 4 k.castSucc).toEuclideanLin ((gammaMat (droneSys 2)).toEuclideanLin
            (droneG0.means i) + (huMat (droneSys 2)).toEuclideanLin (uDiag i))) = 0 := by
        have hhu0 : (projState 8 4 k.castSucc * huMat (droneSys 2)).toEuclideanLin (uDiag i) =
            0 := by dsimp only [uDiag]; split_ifs <;> exact projState_huMat_drone_step7 k _ _
        rw [map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, projState_mul_gammaMat,
          ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2]
        change weightedNormSq _ ((stateTransition (droneSys 2) k.castSucc.val 0).toEuclideanLin
          (droneG0.means i) + (projState 8 4 k.castSucc * huMat (droneSys 2)).toEuclideanLin
          (uDiag i)) = 0
        rw [hhu0, add_zero, stateTransition_droneSys_zeroVel
          (by rw [droneG0_means]; fin_cases i <;> simp)
          (by rw [droneG0_means]; fin_cases i <;> simp),
          weightedNormSq_droneCost_Q, norm_sq_droneVelProj, droneG0_means]; fin_cases i <;> simp
      have hQcov : (droneCost.Q k.castSucc * projState 8 4 k.castSucc * gammaMat (droneSys 2) *
          droneG0.covs i * (gammaMat (droneSys 2))ᵀ * (projState 8 4 k.castSucc)ᵀ).trace =
          1 / 50 := by
        have hGtQ : (stateTransition (droneSys 2) k.castSucc.val 0)ᵀ * droneCost.Q k.castSucc =
            droneCost.Q k.castSucc := by
          have ht := congrArg Matrix.transpose
            (droneCost_Q_mul_stateTransition 2 k.castSucc k.castSucc.val)
          rwa [transpose_mul, (by rw [droneCost_Q]; exact isSymm_diagonal _ :
            (droneCost.Q k.castSucc).IsSymm).eq] at ht
        rw [Matrix.mul_assoc (droneCost.Q k.castSucc), projState_mul_gammaMat, Matrix.mul_assoc _
          (gammaMat (droneSys 2))ᵀ, ← transpose_mul, projState_mul_gammaMat,
          droneCost_Q_mul_stateTransition, trace_mul_comm, ← Matrix.mul_assoc, hGtQ, droneCost_Q,
          Matrix.trace]
        simp only [Matrix.diag_apply, Fin.sum_univ_four, Matrix.diagonal_mul, droneG0_covs]
        fin_cases i <;> simp [droneExtCov_apply] <;> norm_num
      linarith
    trans ∑ i : Fin 2, droneG0.realWeights i * (29 / 200 : ℝ)
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Matrix.one_apply_ne hj.symm]) (by simp)]
      simpa using mul_le_mul_of_nonneg_left (hdiag i) (droneG0.isWeightVec_realWeights.nonneg i)
    · rw [← Finset.sum_mul, droneG0.isWeightVec_realWeights.sum_eq_one, one_mul]; norm_num [κ]
  obtain ⟨S, _, _, _, hYctrl, hMctrl, hS, hobj⟩ := stepBilinear_of_stepPolicy (droneSys 2)
    droneCost hκ droneG0_isPosDef droneGd droneGd isRowStochastic_one uBar L hw hmeans hcovs hstep
  have hobj0 : stepBilinearObj S = 0 := hobj.trans (gmmWassersteinSq_self _)
  have hmin : IsMinOn stepBilinearObj {S' | IsStepBilinearFeasible (droneSys 2) droneCost κ
      droneG0 droneGd S'} S := fun S' hS' ↦ (hobj0 ▸ (gmmWassersteinSq_nonneg _ _).trans
    (gmmWassersteinSq_le_stepBilinearObj hS') : stepBilinearObj S ≤ _)
  have htight : ∀ i j : Fin 2,
      stepSchurSlack (droneG0.covs i) (S.b1.Mctrl i j) (S.b1.Yctrl i j) = 0 := fun i j ↦ by
    have hS0 := droneG0_isPosDef i
    rw [stepSchurSlack_def, hYctrl i j, hMctrl i j, transpose_mul,
      (isHermitian_iff_isSymm.mp hS0.isHermitian).eq, Matrix.mul_assoc (L i j) (droneG0.covs i)
      (droneG0.covs i)⁻¹, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS0.isUnit),
      Matrix.mul_one, Matrix.mul_assoc, sub_self]
  obtain ⟨hnoisy, _⟩ := isStepCostGmmPolicyFeasible_gmmNoisyPolicyKernel hκ droneG0_isPosDef hS
  obtain ⟨hdet, _⟩ :=
    isStepCostGmmPolicyFeasible_gmmPolicyKernel_of_tight hκ droneG0_isPosDef hS htight
  obtain ⟨_, hLp, _, hstep_det⟩ := isStepCostGmmPolicyFeasible_iff.mp hdet
  exact ⟨hctrl, S, hS, hmin, gmmWassersteinSq_eq_stepBilinearObj_of_isMinOn hS hmin, hobj0,
    hnoisy, hdet, fun k _ hu ↦ drone_accel_chance_bound _ _ hLp k (hstep_det k) hu,
    fun k ↦ let hb := drone_expected_accel_vel_bounds _ _ hLp k (hstep_det k); ⟨hb.2.1, hb.2.2⟩⟩
end Papers.arxiv_2501_02866
end
end
