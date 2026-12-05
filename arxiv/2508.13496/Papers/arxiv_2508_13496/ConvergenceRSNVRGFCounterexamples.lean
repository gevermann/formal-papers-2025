module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13496.ConvergenceRSNVRGF
public import Papers.arxiv_2508_13496.Estimators
public import Papers.arxiv_2508_13496.Smoothing
public import Papers.arxiv_2508_13496.TechnicalLemmas

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Counterexamples for Literal `RS-NVRGF` Pseudocode, Step Size, and Appendix D.5

Formalizes the four Section 4.3 (`alg:storm`, `thm:result_nsvrg`) and Appendix D.5 counterexamples
of Xia, Lin, and Deng (`arXiv:2508.13496`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set
  TauCeti TauCeti.Probability Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

section Counterexamples

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
local notation "μS" => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
local notation "UB" => uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1
local notation "SS2" => SphereStreamSpace (EuclideanSpace ℝ (Fin 2))
local notation "FS1" => sphereStreamFiltration (EuclideanSpace ℝ (Fin 2)) 1

/-- Coupled state of the literal transcription of `alg:storm` (`main.tex` lines 618–625), where
1-based `t = k + 1` tests `(k + 1) % q = 1` and the iterate update sits in the `else` branch. -/
def rsnvrgfStateLiteral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E) :
    ℕ → SphereStreamSpace E → E × E
  | 0, _ => (x₀, 0)
  | k + 1, ω =>
    let xm := rsnvrgfStateLiteral f δ q b B η x₀ k ω
    if (k + 1) % q = 1 then
      (xm.1, batchTwoPointEstimator f δ xm.1 (fun j : Fin (B xm.1) ↦ ω k j.1))
    else
      let xprev := (rsnvrgfStateLiteral f δ q b B η x₀ (k - 1) ω).1
      let mk := xm.2 + batchTwoPointEstimator f δ xm.1 (fun j : Fin b ↦ ω k j.1) -
        batchTwoPointEstimator f δ xprev (fun j : Fin b ↦ ω k j.1)
      (xm.1 - η xm.1 • NormedSpace.normalize mk, mk)

/-- Iterate sequence of the literal pseudocode transcription `rsnvrgfStateLiteral`. -/
def rsnvrgfIterLiteral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    (k : ℕ) (ω : SphereStreamSpace E) : E :=
  (rsnvrgfStateLiteral f δ q b B η x₀ k ω).1

/-- Initial iterate equality for `rsnvrgfIterLiteral`. -/
@[simp] theorem rsnvrgfIterLiteral_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (q b : ℕ) (B : E → ℕ) (η : E → ℝ) (x₀ : E) (ω : SphereStreamSpace E) :
    rsnvrgfIterLiteral f δ q b B η x₀ 0 ω = x₀ := by
  simp [rsnvrgfIterLiteral, rsnvrgfStateLiteral]

/-- Literal four-branch step-size factor prior to swapping `Δ` from branch 3 to branch 1. -/
def rsnvrgfStepFactorLiteral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  let d := (Module.finrank ℝ E : ℝ); let c1 := α x + β x δ
  let r := Δ / ((c1 + 1) * Real.sqrt T); let ℓ := localSmoothness c δ α β x r
  min (Real.sqrt δ / d ^ (1 / 4 : ℝ)) (min (Δ / (24 * (c1 + 1))) (min
    (Δ * Real.sqrt δ / (d ^ (1 / 4 : ℝ) * (α x + β x (δ + r)))) (Real.sqrt (2 * Δ / (3 * ℓ)))))

/-- Evaluation formula for `rsnvrgfStepFactorLiteral`. -/
@[simp] theorem rsnvrgfStepFactorLiteral_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsnvrgfStepFactorLiteral c δ Δ T α β x =
      let d := (Module.finrank ℝ E : ℝ); let c1 := α x + β x δ
      let r := Δ / ((c1 + 1) * Real.sqrt T); let ℓ := localSmoothness c δ α β x r
      min (Real.sqrt δ / d ^ (1 / 4 : ℝ)) (min (Δ / (24 * (c1 + 1))) (min
        (Δ * Real.sqrt δ / (d ^ (1 / 4 : ℝ) * (α x + β x (δ + r))))
        (Real.sqrt (2 * Δ / (3 * ℓ))))) := by rfl

private def halfNormSqE2 (z : E2) : ℝ := (1 / 2) * ‖z‖ ^ 2
private lemma nonneg_ballSmoothedFun_halfNormSqE2 (δ : ℝ) (z : E2) :
    0 ≤ ballSmoothedFun δ halfNormSqE2 z := ballSmoothedFun_def δ halfNormSqE2 z ▸
  integral_nonneg fun _ ↦ by dsimp [halfNormSqE2]; positivity
private lemma integrable_halfNormSqE2_ball (x₀ : E2) (c : ℝ) :
    Integrable (fun u : E2 ↦ halfNormSqE2 (x₀ + c • u)) UB :=
  let hc : Continuous (fun u : E2 ↦ halfNormSqE2 (x₀ + c • u)) :=
    hasSubgradGrowth_halfNormSqE2.locallyLipschitz.continuous.comp (by fun_prop)
  let ⟨M, hM⟩ := (isCompact_closedBall (0 : E2) 1).exists_bound_of_continuousOn hc.continuousOn
  Integrable.of_bound hc.aestronglyMeasurable M
    ((ae_mem_closedBall_uniformBallMeasure 0 1).mono hM)
open scoped Pointwise in
private lemma ballSmoothedFun_halfNormSqE2_le (δ : ℝ) (hδ : 0 ≤ δ) (z : E2) :
    ballSmoothedFun δ halfNormSqE2 z ≤ (1 / 2) * ‖z‖ ^ 2 + (1 / 2) * δ ^ 2 := by
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E2)) zero_le_one
  have hmp : MeasurePreserving Neg.neg UB UB := ⟨measurable_neg, by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, uniformBallMeasure_apply one_ne_zero,
      uniformBallMeasure_apply one_ne_zero, show ball (0 : E2) 1 ∩ Neg.neg ⁻¹' s =
        -(ball (0 : E2) 1 ∩ s) by ext y; simp [mem_ball, dist_zero_right],
      Measure.measure_neg]⟩
  have hsymm : ∫ u : E2, halfNormSqE2 (z + δ • u) ∂UB =
      ∫ u : E2, halfNormSqE2 (z + (-δ) • u) ∂UB := by
    simpa [neg_smul] using (hmp.integral_comp (MeasurableEquiv.neg E2).measurableEmbedding
      (fun u ↦ halfNormSqE2 (z + δ • u))).symm
  have hsum : ∫ u : E2, (halfNormSqE2 (z + δ • u) + halfNormSqE2 (z + (-δ) • u)) ∂UB ≤
      ‖z‖ ^ 2 + δ ^ 2 := by
    refine (integral_mono_ae ((integrable_halfNormSqE2_ball z δ).add
      (integrable_halfNormSqE2_ball z (-δ))) (integrable_const (‖z‖ ^ 2 + δ ^ 2))
      ?_).trans_eq (by simp)
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E2) 1] with u hu
    have hu2 : (δ * ‖u‖) ^ 2 ≤ δ ^ 2 := (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by simpa using hu) hδ) 2).trans_eq (by ring)
    dsimp only [Pi.add_apply, halfNormSqE2]
    rw [neg_smul, ← sub_eq_add_neg, norm_add_sq_real, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg hδ]; linarith
  rw [integral_add (integrable_halfNormSqE2_ball z δ) (integrable_halfNormSqE2_ball z (-δ)),
    ← hsymm] at hsum; rw [ballSmoothedFun_def]; linarith
private lemma isLevelBounded_ballSmoothedFun_halfNormSqE2 (δ : ℝ) (hδ : 0 ≤ δ) :
    IsLevelBounded (ballSmoothedFun δ halfNormSqE2) :=
  isLevelBounded_ballSmoothedFun_of_error_bound
    hasSubgradGrowth_halfNormSqE2.locallyLipschitz.continuous hδ (Set.singleton_nonempty (0 : E2))
    Bornology.isBounded_singleton (f_star := 0) (σ := 1 / 2) (p := 2) (by norm_num) (by norm_num)
    fun z ↦ by rw [Metric.infDist_singleton, dist_zero_right, Real.rpow_two, zero_add]
private lemma integrable_sphere_continuous {F : Type*} [NormedAddCommGroup F] {φ : S1 → F}
    (hφ : Continuous φ) : Integrable φ μS :=
  let ⟨M, hM⟩ := (isCompact_iff_isCompact_univ.1
    (isCompact_sphere (0 : E2) 1)).exists_bound_of_continuousOn hφ.continuousOn
  Integrable.of_bound hφ.aestronglyMeasurable M (.of_forall fun u ↦ hM u trivial)
private lemma int_ss2 {φ : SS2 → ℝ} (hm : Measurable φ) (M : ℝ) (hM : ∀ ω, |φ ω| ≤ M) :
    Integrable φ (sphereStreamMeasure E2) :=
  have := isProbabilityMeasure_sphereStreamMeasure (E := E2) (by simp)
  Integrable.of_bound hm.aestronglyMeasurable M
    (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM ω))
private lemma twoPointEstimator_halfNormSqE2 (δ : ℝ) (hδ : δ ≠ 0) (z : E2) (u : S1) :
    twoPointEstimator halfNormSqE2 δ z (u : E2) = (2 * ⟪z, (u : E2)⟫) • (u : E2) := by
  have hd : halfNormSqE2 (z + δ • (u : E2)) - halfNormSqE2 (z - δ • (u : E2)) =
      2 * δ * ⟪z, (u : E2)⟫ := by
    dsimp [halfNormSqE2]
    rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right]; ring
  rw [twoPointEstimator_def, show (Module.finrank ℝ E2 : ℝ) = 2 by simp, hd, smul_smul]
  field_simp
private lemma gradient_ballSmoothedFun_halfNormSqE2 (δ : ℝ) (hδ : 0 < δ) (z : E2) :
    gradient (ballSmoothedFun δ halfNormSqE2) z = z := by
  rw [← integral_twoPointEstimator_eq_gradient (f := halfNormSqE2)
    hasSubgradGrowth_halfNormSqE2 hδ z]
  simp_rw [twoPointEstimator_halfNormSqE2 δ hδ.ne' z]
  have := isProbabilityMeasure_uniformSphereMeasure (E := E2)
  have hint : Integrable _ μS := integrable_sphere_continuous
    (by fun_prop : Continuous (fun u : S1 ↦ (2 * ⟪z, (u : E2)⟫) • (u : E2)))
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [← integral_inner hint w, show (fun u : S1 ↦ ⟪w, (2 * ⟪z, (u : E2)⟫) • (u : E2)⟫) =
      fun u : S1 ↦ 2 * (⟪z, (u : E2)⟫ * ⟪w, (u : E2)⟫) from
      funext fun u ↦ by rw [real_inner_smul_right]; ring, integral_const_mul,
    integral_inner_mul_inner_uniformSphereMeasure, show (Module.finrank ℝ E2 : ℝ) = 2 by simp,
    real_inner_comm w z]; ring

/-- **Counterexample 1 (`alg:storm`)**: Under literal `(k + 1) % q = 1` with updates in `else`:
`q₁ = 1` (`ε = 1`) freezes forever (`m_k = 0, x_k = x₀`); `q₂ = 2` (`ε = 1/2`) freezes at every
checkpoint (`x_{2m+1} = x_{2m}`, `‖∇f₁(x_1)‖ = 10 > 1/2`). -/
theorem counterexample_alg3_else_branch_freeze (b : ℕ) (B : E2 → ℕ) (η : E2 → ℝ) :
    let f : E2 → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2; let x₀ : E2 := EuclideanSpace.single 0 (10 : ℝ)
    let q₁ : ℕ := Nat.ceil (1 : ℝ)⁻¹; let q₂ : ℕ := Nat.ceil (1 / 2 : ℝ)⁻¹
    HasSubgradGrowth f (fun z ↦ ‖z‖) (fun _ r ↦ r) ∧ IsLevelBounded (ballSmoothedFun 1 f) ∧
      (∀ k : ℕ, ∀ ω : SphereStreamSpace E2, rsnvrgfStateLiteral f 1 q₁ b B η x₀ k ω = (x₀, 0)) ∧
      (∀ T ≥ 1, ∀ k < T, ∀ ω : SphereStreamSpace E2,
        ‖gradient (ballSmoothedFun 1 f) (rsnvrgfIterLiteral f 1 q₁ b B η x₀ k ω)‖ = 10 ∧
          (1 : ℝ) < ‖gradient (ballSmoothedFun 1 f) (rsnvrgfIterLiteral f 1 q₁ b B η x₀ k ω)‖) ∧
      (∀ m : ℕ, ∀ ω : SphereStreamSpace E2,
        rsnvrgfIterLiteral f 1 q₂ b B η x₀ (2 * m + 1) ω =
          rsnvrgfIterLiteral f 1 q₂ b B η x₀ (2 * m) ω) ∧
      (∀ ω : SphereStreamSpace E2,
        ‖gradient (ballSmoothedFun 1 f) (rsnvrgfIterLiteral f 1 q₂ b B η x₀ 1 ω)‖ = 10 ∧
          (1 / 2 : ℝ) <
            ‖gradient (ballSmoothedFun 1 f) (rsnvrgfIterLiteral f 1 q₂ b B η x₀ 1 ω)‖) := by
  dsimp only; rw [show (fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = halfNormSqE2 from rfl]
  set x₀ : E2 := EuclideanSpace.single 0 (10 : ℝ)
  have hx₀ : ‖x₀‖ = 10 := by dsimp [x₀]; rw [norm_single_E2 0]; norm_num
  have hfrz1 (k : ℕ) (ω : SS2) : rsnvrgfStateLiteral halfNormSqE2 1 (Nat.ceil (1 : ℝ)⁻¹)
      b B η x₀ k ω = (x₀, 0) := by
    rw [show Nat.ceil (1 : ℝ)⁻¹ = 1 by norm_num]; induction k using Nat.strong_induction_on with
    | ind k ih => cases k with | zero => simp [rsnvrgfStateLiteral] | succ m =>
      simp only [rsnvrgfStateLiteral, Nat.mod_one, zero_ne_one, ↓reduceIte,
        ih m (Nat.lt_succ_self m), ih (m - 1) (by omega), NormedSpace.normalize]; simp
  have hfrz2 (m : ℕ) (ω : SS2) :
      rsnvrgfIterLiteral halfNormSqE2 1 (Nat.ceil (1 / 2 : ℝ)⁻¹) b B η x₀ (2 * m + 1) ω =
        rsnvrgfIterLiteral halfNormSqE2 1 (Nat.ceil (1 / 2 : ℝ)⁻¹) b B η x₀ (2 * m) ω := by
    rw [show Nat.ceil (1 / 2 : ℝ)⁻¹ = 2 by norm_num]; simp [rsnvrgfIterLiteral,
      rsnvrgfStateLiteral, show (2 * m + 1) % 2 = 1 by omega]
  refine ⟨hasSubgradGrowth_halfNormSqE2, isLevelBounded_ballSmoothedFun_halfNormSqE2 1
    zero_le_one, hfrz1, fun _ _ k _ ω ↦ ?_, hfrz2, fun ω ↦ ?_⟩
  · rw [show rsnvrgfIterLiteral halfNormSqE2 1 (Nat.ceil (1 : ℝ)⁻¹) b B η x₀ k ω = x₀ from
      congrArg Prod.fst (hfrz1 k ω), gradient_ballSmoothedFun_halfNormSqE2 1 one_pos, hx₀]
    norm_num
  · rw [show rsnvrgfIterLiteral halfNormSqE2 1 (Nat.ceil (1 / 2 : ℝ)⁻¹) b B η x₀ 1 ω = x₀ by
      simpa using hfrz2 0 ω, gradient_ballSmoothedFun_halfNormSqE2 1 one_pos, hx₀]; norm_num
private lemma sqrt_1e6 : Real.sqrt ((10 ^ 6 : ℕ) : ℝ) = 1000 := by
  rw [show ((10 ^ 6 : ℕ) : ℝ) = (1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma rsnvrgfStepFactorLiteral_ge_fifth {z : E2} (hz : ‖z‖ ≤ 10.01) :
    (1 / 5 : ℝ) ≤ rsnvrgfStepFactorLiteral 1 1 60 (10 ^ 6) (fun y ↦ ‖y‖) (fun _ r ↦ r) z := by
  dsimp only [rsnvrgfStepFactorLiteral]; have hd : (Module.finrank ℝ E2 : ℝ) = 2 := by simp
  rw [hd, sqrt_1e6]; set r : ℝ := 60 / ((‖z‖ + 1 + 1) * 1000); have hr_nn : 0 ≤ r := by positivity
  have hr_ub : r ≤ 0.03 := (div_le_iff₀ (by positivity)).2 (by linarith [norm_nonneg z])
  have hd4_pos : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos two_pos _
  have hd4_ub : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hℓ_ub : localSmoothness 1 1 (fun y : E2 ↦ ‖y‖) (fun _ s ↦ s) z r ≤ 23 := by
    rw [localSmoothness_def, hd, div_le_iff₀ (by norm_num)]; nlinarith [norm_nonneg z]
  have hℓ_pos : 0 < localSmoothness 1 1 (fun y : E2 ↦ ‖y‖) (fun _ s ↦ s) z r := by
    rw [localSmoothness_def, hd]; have : 0 < 2 * ‖z‖ + 1 + (r + 1) := by linarith [norm_nonneg z]
    positivity
  refine le_min (by rw [Real.sqrt_one, le_div_iff₀ hd4_pos]; linarith) (le_min (by
    rw [le_div_iff₀ (by positivity)]; linarith) (le_min (by
    rw [Real.sqrt_one, le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg z]) ?_))
  rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]; linarith
private lemma norm_normalize_le_one_E2 (v : E2) : ‖NormedSpace.normalize v‖ ≤ 1 :=
  if hv : v = 0 then by simp [hv] else (NormedSpace.norm_normalize hv).le

/-- **Counterexample 2 (`sec:nsvrg1`)**: The inequality step-size condition
`η_t ≤ C_t / (log(2T/p) √T)` permits `η_tiny = 10⁻¹⁰`, for which the actual `rsnvrgfIter`
trajectory violates the weighted gradient convergence bound. -/
theorem counterexample_thm3_stepsize_ineq (q b : ℕ) (B : E2 → ℕ) :
    let f : E2 → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    let α : E2 → ℝ := fun z ↦ ‖z‖; let β : E2 → ℝ → ℝ := fun _ r ↦ r
    let x₀ : E2 := EuclideanSpace.single 0 (10 : ℝ); let T : ℕ := 10 ^ 6
    let Δ : ℝ := 60; let p : ℝ := 1 / 2; let η_tiny : E2 → ℝ := fun _ ↦ (10 : ℝ) ^ (-10 : ℤ)
    let x := rsnvrgfIter f 1 q b B η_tiny x₀
    HasSubgradGrowth f α β ∧ IsLevelBounded (ballSmoothedFun 1 f) ∧
      (∀ z, 0 ≤ ballSmoothedFun 1 f z) ∧ ballSmoothedFun 1 f x₀ - 0 < Δ ∧
      (∀ k ≤ T, ∀ ω, 0 < η_tiny (x k ω) ∧
        η_tiny (x k ω) ≤ rsnvrgfStepFactorLiteral 1 1 Δ T α β (x k ω) /
          (Real.log (2 * (T : ℝ) / p) * Real.sqrt T)) ∧
      (∀ ω, let C_path := (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
          rsnvrgfStepFactorLiteral 1 1 Δ T α β (x k ω)
        2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_path * Real.sqrt T) <
          (∑ k ∈ Finset.range T, η_tiny (x k ω) * ‖gradient (ballSmoothedFun 1 f) (x k ω)‖) /
            (∑ k ∈ Finset.range T, η_tiny (x k ω))) := by
  dsimp only; set x₀ : E2 := EuclideanSpace.single 0 (10 : ℝ)
  set x := rsnvrgfIter (fun z : E2 ↦ (1 / 2) * ‖z‖ ^ 2) 1 q b B (fun _ ↦ (10 : ℝ) ^ (-10 : ℤ)) x₀
  have hx₀_norm : ‖x₀‖ = 10 := by dsimp [x₀]; rw [norm_single_E2 0]; norm_num
  have hx_step (k : ℕ) (ω : SS2) : ‖x (k + 1) ω - x k ω‖ ≤ (10 : ℝ) ^ (-10 : ℤ) := by
    dsimp only [x]; rw [rsnvrgfIter_succ, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) (norm_normalize_le_one_E2 _)
  have hx_dist (k : ℕ) (ω : SS2) : ‖x k ω - x₀‖ ≤ (k : ℝ) * (10 : ℝ) ^ (-10 : ℤ) := by
    induction k with | zero => simp [x] | succ m ih =>
      have h := (norm_add_le (x (m + 1) ω - x m ω) (x m ω - x₀)).trans
        (add_le_add (hx_step m ω) ih); rw [sub_add_sub_cancel] at h; push_cast; linarith
  have hx_bounds (k : ℕ) (hk : k ≤ 10 ^ 6) (ω : SS2) : 9.99 ≤ ‖x k ω‖ ∧ ‖x k ω‖ ≤ 10.01 := by
    have hd' : ‖x k ω - x₀‖ ≤ 10 ^ (-4 : ℤ) := (hx_dist k ω).trans ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk : (k : ℝ) ≤ 10 ^ 6) (by norm_num)).trans_eq (by norm_num))
    have h1 := norm_sub_norm_le (x k ω) x₀; have h2 := norm_sub_norm_le x₀ (x k ω)
    rw [norm_sub_rev] at h2; rw [hx₀_norm] at h1 h2; norm_num at hd'
    exact ⟨by linarith, by linarith⟩
  have hlog_lt : Real.log (2 * ((10 ^ 6 : ℕ) : ℝ) / (1 / 2)) < 16 := by
    rw [show (2 * ((10 ^ 6 : ℕ) : ℝ) / (1 / 2)) = 4 * 10 ^ 6 by norm_num]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    have heval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / i.factorial) = 65 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have hpow : (4 * 10 ^ 6 : ℝ) < Real.exp 1 ^ 16 := lt_of_lt_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith : (65 / 24 : ℝ) ≤ Real.exp 1) 16)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    exact (Real.log_lt_iff_lt_exp (by positivity)).2 hpow
  have hx0_lt : ballSmoothedFun 1 halfNormSqE2 x₀ - 0 < 60 := by
    have h := ballSmoothedFun_halfNormSqE2_le 1 zero_le_one x₀; rw [hx₀_norm] at h; linarith
  refine ⟨hasSubgradGrowth_halfNormSqE2,
    isLevelBounded_ballSmoothedFun_halfNormSqE2 1 zero_le_one,
    nonneg_ballSmoothedFun_halfNormSqE2 1, hx0_lt, fun k hk ω ↦ ⟨by norm_num, ?_⟩, fun ω ↦ ?_⟩
  · have hC := rsnvrgfStepFactorLiteral_ge_fifth (hx_bounds k hk ω).2
    rw [sqrt_1e6, le_div_iff₀ (by push_cast; positivity)]; nlinarith
  · set T : ℕ := 10 ^ 6; set C_path : ℝ := (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
      rsnvrgfStepFactorLiteral 1 1 60 T (fun z ↦ ‖z‖) (fun _ r ↦ r) (x k ω)
    have hC_ge : (1 / 5 : ℝ) ≤ C_path := (le_inv_mul_iff₀ (by dsimp [T]; norm_num)).2 <| by
      have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range T) ↦
        rsnvrgfStepFactorLiteral_ge_fifth (hx_bounds k (Finset.mem_range.1 hk).le ω).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum; linarith
    have hrhs_lt : 2 * 60 * Real.log (2 * (T : ℝ) / (1 / 2)) / (C_path * Real.sqrt T) < 9.6 := by
      rw [show (T : ℝ) = ((10 ^ 6 : ℕ) : ℝ) from rfl, sqrt_1e6, div_lt_iff₀ (by linarith)]
      nlinarith
    have hlhs_ge : (9.99 : ℝ) ≤ (∑ k ∈ Finset.range T, (10 : ℝ) ^ (-10 : ℤ) *
          ‖gradient (ballSmoothedFun 1 halfNormSqE2) (x k ω)‖) /
        (∑ _k ∈ Finset.range T, (10 : ℝ) ^ (-10 : ℤ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        le_div_iff₀ (by dsimp [T]; positivity)]
      have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range T) ↦
        show (10 : ℝ) ^ (-10 : ℤ) * (9.99 : ℝ) ≤
            (10 : ℝ) ^ (-10 : ℤ) * ‖gradient (ballSmoothedFun 1 halfNormSqE2) (x k ω)‖ from
          (mul_le_mul_of_nonneg_left (hx_bounds k (Finset.mem_range.1 hk).le ω).1
            (by norm_num)).trans_eq (by rw [gradient_ballSmoothedFun_halfNormSqE2 1 one_pos])
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum; linarith
    rw [show halfNormSqE2 = fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 from rfl] at hlhs_ge
    exact (hrhs_lt.trans_le (by norm_num)).trans_le hlhs_ge

private def rotE2 (θ : ℝ) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun z := WithLp.toLp 2 (fun i ↦ if i = 0 then Real.cos θ * z.ofLp 0 - Real.sin θ * z.ofLp 1
    else Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1)
  map_add' x y := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> dsimp <;> ring
  invFun z := WithLp.toLp 2 (fun i ↦ if i = 0 then Real.cos θ * z.ofLp 0 + Real.sin θ * z.ofLp 1
    else -Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1)
  left_inv z := by ext i; fin_cases i <;> dsimp <;>
    first | linear_combination z.ofLp 0 * Real.cos_sq_add_sin_sq θ
          | linear_combination z.ofLp 1 * Real.cos_sq_add_sin_sq θ
  right_inv z := by ext i; fin_cases i <;> dsimp <;>
    first | linear_combination z.ofLp 0 * Real.cos_sq_add_sin_sq θ
          | linear_combination z.ofLp 1 * Real.cos_sq_add_sin_sq θ
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp; linear_combination (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma rotE2_coord0 (θ : ℝ) (z : E2) :
    (rotE2 θ z).ofLp 0 = Real.cos θ * z.ofLp 0 - Real.sin θ * z.ofLp 1 := rfl
private lemma rotE2_coord1 (θ : ℝ) (z : E2) :
    (rotE2 θ z).ofLp 1 = Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1 := rfl
private def rotSphere (θ : ℝ) : S1 → S1 := Subtype.map (rotE2 θ)
  fun _ hz ↦ by simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using hz
private lemma measurable_rotSphere (θ : ℝ) : Measurable (rotSphere θ) :=
  ((rotE2 θ).continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
private lemma map_rotSphere (θ : ℝ) : Measure.map (rotSphere θ) μS = μS :=
  LinearIsometryEquiv.map_uniformSphereMeasure (rotE2 θ)
private lemma inner_single_one_E2 (i : Fin 2) (v : E2) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v.ofLp i := by simp [EuclideanSpace.inner_single_left]
private lemma continuous_sphere_coord (i : Fin 2) : Continuous (fun u : S1 ↦ (u : E2).ofLp i) :=
  ((continuous_const (y := (EuclideanSpace.single i (1 : ℝ) : E2))).inner
    continuous_subtype_val).congr fun u ↦ inner_single_one_E2 i (u : E2)
private lemma continuous_sphere_rot0 (θ : ℝ) :
    Continuous (fun u : S1 ↦ (rotE2 θ (u : E2)).ofLp 0) :=
  ((continuous_const (y := (EuclideanSpace.single 0 (1 : ℝ) : E2))).inner
    ((rotE2 θ).continuous.comp continuous_subtype_val)).congr fun _ ↦ inner_single_one_E2 0 _
private lemma integrable_sphere_pow (i : Fin 2) (k : ℕ) :
    Integrable (fun u : S1 ↦ ((u : E2).ofLp i) ^ k) μS :=
  integrable_sphere_continuous ((continuous_sphere_coord i).pow k)
private lemma sphere_coord_sq_sum (u : S1) : (u : E2).ofLp 0 ^ 2 + (u : E2).ofLp 1 ^ 2 = 1 := by
  have h1 : ‖(u : E2)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u, one_pow]
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
private lemma sphere_coord_abs_le_one (i : Fin 2) (u : S1) : |(u : E2).ofLp i| ≤ 1 := by
  have h1 := sphere_coord_sq_sum u; rw [← sq_le_one_iff_abs_le_one]
  fin_cases i <;> dsimp <;>
    nlinarith [sq_nonneg ((u : E2).ofLp 0), sq_nonneg ((u : E2).ofLp 1)]
private lemma cont_gS : Continuous (fun u : S1 ↦ ((u : E2).ofLp 0) ^ 2 - 1 / 2) :=
  ((continuous_sphere_coord 0).pow 2).sub continuous_const
private def smallCoordSet : Set S1 := {u | |(u : E2).ofLp 0| < 1 / 128}
private lemma measurableSet_smallCoordSet : MeasurableSet smallCoordSet :=
  measurableSet_lt (continuous_sphere_coord 0).abs.measurable measurable_const
private lemma integral_uniformSphere_coord0_sq : ∫ u : S1, ((u : E2).ofLp 0) ^ 2 ∂μS = 1 / 2 := by
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  simp_rw [show ∀ u : S1, ((u : E2).ofLp 0) ^ 2 = ⟪e₀, (u : E2)⟫ * ⟪e₀, (u : E2)⟫
    from fun u ↦ by rw [inner_single_one_E2 0 (u : E2), sq]]
  rw [integral_inner_mul_inner_uniformSphereMeasure, show (Module.finrank ℝ E2 : ℝ) = 2 by simp,
    real_inner_self_eq_norm_sq, norm_single_E2 0, abs_one, one_pow]
private lemma integral_gS_eq_zero : ∫ u : S1, (((u : E2).ofLp 0) ^ 2 - 1 / 2) ∂μS = 0 := by
  rw [integral_sub (integrable_sphere_pow 0 2) (integrable_const _),
    integral_uniformSphere_coord0_sq]; simp
private lemma integral_uniformSphere_coord0_pow4 :
    ∫ u : S1, ((u : E2).ofLp 0) ^ 4 ∂μS = 3 / 8 := by
  have := isProbabilityMeasure_uniformSphereMeasure (E := E2)
  have hc0 := continuous_sphere_coord 0; have hc1 := continuous_sphere_coord 1
  have hrot_int (θ : ℝ) : ∫ u : S1, ((rotE2 θ (u : E2)).ofLp 0) ^ 4 ∂μS =
      ∫ u : S1, ((u : E2).ofLp 0) ^ 4 ∂μS := (integral_map (measurable_rotSphere θ).aemeasurable
    (hc0.pow 4).aestronglyMeasurable (f := fun v : S1 ↦ ((v : E2).ofLp 0) ^ 4)).symm.trans
    (by rw [map_rotSphere])
  have h2 := integrable_sphere_pow 0 2; have h4 := integrable_sphere_pow 0 4
  have h4' := integrable_sphere_pow 1 4
  have h22 : Integrable (fun u : S1 ↦ ((u : E2).ofLp 0) ^ 2 * ((u : E2).ofLp 1) ^ 2) μS :=
    integrable_sphere_continuous ((hc0.pow 2).mul (hc1.pow 2))
  have hrot4 (θ : ℝ) : Integrable (fun u : S1 ↦ ((rotE2 θ (u : E2)).ofLp 0) ^ 4) μS :=
    integrable_sphere_continuous ((continuous_sphere_rot0 θ).pow 4)
  have hy4 : ∫ u : S1, ((u : E2).ofLp 1) ^ 4 ∂μS = ∫ u : S1, ((u : E2).ofLp 0) ^ 4 ∂μS :=
    (integral_congr_ae (.of_forall fun u ↦ by
      rw [rotE2_coord0, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring)).trans (hrot_int _)
  have hxy : ∫ u : S1, ((u : E2).ofLp 0) ^ 2 * ((u : E2).ofLp 1) ^ 2 ∂μS =
      1 / 2 - ∫ u : S1, ((u : E2).ofLp 0) ^ 4 ∂μS := by
    simp_rw [show ∀ u : S1, ((u : E2).ofLp 0) ^ 2 * ((u : E2).ofLp 1) ^ 2 =
      ((u : E2).ofLp 0) ^ 2 - ((u : E2).ofLp 0) ^ 4 from fun u ↦ by
        linear_combination ((u : E2).ofLp 0 ^ 2) * sphere_coord_sq_sum u]
    rw [integral_sub h2 h4, integral_uniformSphere_coord0_sq]
  have hs2 : (Real.sqrt 2 / 2) ^ 4 = (1 / 4 : ℝ) := by
    rw [div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
  have hsum45 : ∫ u : S1, (((rotE2 (Real.pi / 4) (u : E2)).ofLp 0) ^ 4 +
        ((rotE2 (-(Real.pi / 4)) (u : E2)).ofLp 0) ^ 4) ∂μS =
      ∫ u : S1, ((1 / 2 : ℝ) * (((u : E2).ofLp 0) ^ 4 + ((u : E2).ofLp 1) ^ 4) +
        3 * (((u : E2).ofLp 0) ^ 2 * ((u : E2).ofLp 1) ^ 2)) ∂μS :=
    integral_congr_ae (.of_forall fun u ↦ by
      dsimp only; rw [rotE2_coord0, rotE2_coord0, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      linear_combination (2 * ((u : E2).ofLp 0 ^ 4 + (u : E2).ofLp 1 ^ 4) +
        12 * ((u : E2).ofLp 0 ^ 2 * (u : E2).ofLp 1 ^ 2)) * hs2)
  have h4h : Integrable (fun u : S1 ↦ (1 / 2 : ℝ) * (((u : E2).ofLp 0) ^ 4 +
      ((u : E2).ofLp 1) ^ 4)) μS := (h4.add h4').const_mul _
  have h22_3 : Integrable (fun u : S1 ↦
      3 * (((u : E2).ofLp 0) ^ 2 * ((u : E2).ofLp 1) ^ 2)) μS := h22.const_mul _
  rw [integral_add (hrot4 _) (hrot4 _), hrot_int, hrot_int, integral_add h4h h22_3,
    integral_const_mul, integral_add h4 h4', integral_const_mul, hy4, hxy] at hsum45; linarith

private lemma integral_uniformSphere_abs_coord0_mul_g :
    (1 / 16 : ℝ) ≤ ∫ u : S1, |(u : E2).ofLp 0| * (((u : E2).ofLp 0) ^ 2 - 1 / 2) ∂μS := by
  have := isProbabilityMeasure_uniformSphereMeasure (E := E2)
  have hc0 := continuous_sphere_coord 0; set s := (Real.sqrt 2)⁻¹
  have hs_sq : s ^ 2 = 1 / 2 := by dsimp [s]; rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hs_le1 : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  have hpt (u : S1) : (1 / 2 : ℝ) * (((u : E2).ofLp 0) ^ 2 - 1 / 2) ^ 2 ≤
      (|(u : E2).ofLp 0| - s) * (((u : E2).ofLp 0) ^ 2 - 1 / 2) := by
    set t := |(u : E2).ofLp 0|; have ht1 : t ≤ 1 := sphere_coord_abs_le_one 0 u
    rw [show ((u : E2).ofLp 0) ^ 2 - 1 / 2 = (t - s) * (t + s) by
      dsimp [t]; rw [← sq_abs, ← hs_sq]; ring]
    have hdiff : (t - s) * ((t - s) * (t + s)) - 1 / 2 * ((t - s) * (t + s)) ^ 2 =
        (t - s) ^ 2 * (t + s) * (1 - (t + s) / 2) := by ring
    have ht0 : 0 ≤ t := abs_nonneg _; have hs0 : 0 ≤ s := by positivity
    have hnn : 0 ≤ (t - s) ^ 2 * (t + s) * (1 - (t + s) / 2) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith [ht1, hs_le1])
    linarith
  have hlhs_int : Integrable (fun u : S1 ↦ |(u : E2).ofLp 0| * (((u : E2).ofLp 0) ^ 2 - 1 / 2))
      μS := integrable_sphere_continuous (hc0.abs.mul cont_gS)
  have hl_i : Integrable (fun u : S1 ↦ (1 / 2 : ℝ) * (((u : E2).ofLp 0) ^ 2 - 1 / 2) ^ 2) μS :=
    integrable_sphere_continuous (continuous_const.mul (cont_gS.pow 2))
  have hr_i : Integrable (fun u : S1 ↦ (|(u : E2).ofLp 0| - s) * (((u : E2).ofLp 0) ^ 2 - 1 / 2))
      μS := integrable_sphere_continuous ((hc0.abs.sub continuous_const).mul cont_gS)
  have hg2_val : ∫ u : S1, (1 / 2 : ℝ) * (((u : E2).ofLp 0) ^ 2 - 1 / 2) ^ 2 ∂μS = 1 / 16 := by
    rw [integral_const_mul]; simp_rw [show ∀ u : S1, (((u : E2).ofLp 0) ^ 2 - 1 / 2) ^ 2 =
      ((u : E2).ofLp 0) ^ 4 - ((u : E2).ofLp 0) ^ 2 + 1 / 4 from fun _ ↦ by ring]
    have h4 := integrable_sphere_pow 0 4; have h2 := integrable_sphere_pow 0 2
    have h42 : Integrable (fun u : S1 ↦ ((u : E2).ofLp 0) ^ 4 - ((u : E2).ofLp 0) ^ 2) μS :=
      h4.sub h2
    rw [integral_add h42 (integrable_const _), integral_sub h4 h2,
      integral_uniformSphere_coord0_pow4, integral_uniformSphere_coord0_sq]; simp; norm_num
  have hsplit : ∫ u : S1, (|(u : E2).ofLp 0| - s) * (((u : E2).ofLp 0) ^ 2 - 1 / 2) ∂μS =
      ∫ u : S1, |(u : E2).ofLp 0| * (((u : E2).ofLp 0) ^ 2 - 1 / 2) ∂μS := by
    simp_rw [sub_mul]
    rw [integral_sub hlhs_int ((integrable_sphere_continuous cont_gS).const_mul s),
      integral_const_mul, integral_gS_eq_zero]; ring
  linarith [integral_mono hl_i hr_i hpt]

private lemma measureReal_uniformSphere_coord0_lt_le :
    Measure.real μS smallCoordSet ≤ 1 / 64 := by
  have := isProbabilityMeasure_uniformSphereMeasure (E := E2)
  let A (k : Fin 64) : Set S1 :=
    {u | |(rotE2 (-(k : ℝ) * (Real.pi / 64)) (u : E2)).ofLp 0| < 1 / 128}
  have hA_eq (k : Fin 64) : μS (A k) = μS smallCoordSet := by
    let θ := -(k : ℝ) * (Real.pi / 64)
    rw [← show rotSphere θ ⁻¹' smallCoordSet = A k from rfl,
      ← Measure.map_apply (measurable_rotSphere θ) measurableSet_smallCoordSet, map_rotSphere θ]
  have hdisj : Pairwise (fun k₁ k₂ : Fin 64 ↦ Disjoint (A k₁) (A k₂)) := by
    have hlt {k₁ k₂ : Fin 64} (hk : k₁ < k₂) : Disjoint (A k₁) (A k₂) := by
      rw [Set.disjoint_left]; intro u hu1 hu2
      set θ₁ := -(k₁ : ℝ) * (Real.pi / 64); set θ₂ := -(k₂ : ℝ) * (Real.pi / 64)
      set w₁ := rotE2 θ₁ (u : E2); set w₂ := rotE2 θ₂ (u : E2); set θ := θ₂ - θ₁
      have hcoord : w₂.ofLp 0 = Real.cos θ * w₁.ofLp 0 - Real.sin θ * w₁.ofLp 1 := by
        dsimp only [w₂, w₁, θ]; rw [rotE2_coord0, rotE2_coord0, rotE2_coord1, Real.cos_sub,
          Real.sin_sub]; linear_combination (Real.cos θ₂ * (u : E2).ofLp 0 -
            Real.sin θ₂ * (u : E2).ofLp 1) * (Real.cos_sq_add_sin_sq θ₁).symm
      have hsin_mul : |Real.sin θ| * |w₁.ofLp 1| < 1 / 64 := by
        rw [← abs_mul, show Real.sin θ * w₁.ofLp 1 = Real.cos θ * w₁.ofLp 0 - w₂.ofLp 0 by
          linarith]
        have htri := abs_sub (Real.cos θ * w₁.ofLp 0) (w₂.ofLp 0); rw [abs_mul] at htri
        have hcos1 := Real.abs_cos_le_one θ; have hx1 : |w₁.ofLp 0| < 1 / 128 := hu1
        have hx2 : |w₂.ofLp 0| < 1 / 128 := hu2; nlinarith [abs_nonneg (w₁.ofLp 0)]
      have hy1_ge : (1 / 2 : ℝ) ≤ |w₁.ofLp 1| := by
        have hw1_sq : w₁.ofLp 0 ^ 2 + w₁.ofLp 1 ^ 2 = 1 := by
          rw [← Fin.sum_univ_two (f := fun i ↦ w₁.ofLp i ^ 2), ← EuclideanSpace.real_norm_sq_eq]
          dsimp [w₁]; rw [(rotE2 θ₁).norm_map, norm_eq_of_mem_sphere u, one_pow]
        have hx1_sq : w₁.ofLp 0 ^ 2 < (1 / 128 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (w₁.ofLp 0)]) hu1
        have hy1_sq : (1 / 4 : ℝ) ≤ |w₁.ofLp 1| ^ 2 := by rw [sq_abs]; linarith
        nlinarith [abs_nonneg (w₁.ofLp 1)]
      set α := ((k₂.1 - k₁.1 : ℕ) : ℝ) * (Real.pi / 64)
      have hθ_eq : θ = -α := by dsimp [θ, α, θ₁, θ₂]; rw [Nat.cast_sub hk.le]; ring
      have hk1 : (1 : ℝ) ≤ ((k₂.1 - k₁.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
      have hk63 : ((k₂.1 - k₁.1 : ℕ) : ℝ) ≤ 63 := by exact_mod_cast show k₂.1 - k₁.1 ≤ 63 by omega
      have hα_lo : Real.pi / 64 ≤ α := by dsimp [α]; nlinarith [Real.pi_pos]
      have hα_hi : α ≤ 63 * (Real.pi / 64) := by dsimp [α]; nlinarith [Real.pi_pos]
      have hsin_ge : (1 / 32 : ℝ) ≤ |Real.sin θ| := by
        have hbd (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) (hlo : Real.pi / 64 ≤ x) :
            (1 / 32 : ℝ) ≤ |Real.sin x| :=
          (((le_div_iff₀ Real.pi_pos).2 (by linarith)).trans_eq (div_mul_eq_mul_div _ _ _).symm
            |>.trans (Real.mul_le_sin hx0 hx1)).trans (le_abs_self _)
        rw [hθ_eq, Real.sin_neg, abs_neg]; rcases le_or_gt α (Real.pi / 2) with hα | hα
        · exact hbd α (by linarith [Real.pi_pos]) hα hα_lo
        · simpa [Real.sin_pi_sub] using
            hbd (Real.pi - α) (by linarith [Real.pi_pos]) (by linarith) (by linarith)
      nlinarith
    intro i j hij; rcases lt_or_gt_of_ne hij with h | h; exacts [hlt h, (hlt h).symm]
  have hsum_le : ∑ k : Fin 64, μS (A k) ≤ 1 := by
    rw [← measure_biUnion_finset (s := Finset.univ) (fun _ _ _ _ h ↦ hdisj h)
      fun k _ ↦ measurableSet_lt (continuous_sphere_rot0 _).abs.measurable measurable_const]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  simp_rw [hA_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have h64 : (64 : ℝ) * Measure.real μS smallCoordSet ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
  linarith
private lemma norm_normalize_sub_normalize_le {a b : E2} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖NormedSpace.normalize a - NormedSpace.normalize b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have ha_pos := norm_pos_iff.2 ha; have hb_pos := norm_pos_iff.2 hb
  rw [show NormedSpace.normalize a - NormedSpace.normalize b = ‖b‖⁻¹ • (a - b) +
    (‖a‖⁻¹ - ‖b‖⁻¹) • a by simp only [NormedSpace.normalize, smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb_pos.le), Real.norm_eq_abs,
    show |‖a‖⁻¹ - ‖b‖⁻¹| * ‖a‖ = |‖b‖ - ‖a‖| / ‖b‖ by
      rw [inv_sub_inv ha_pos.ne' hb_pos.ne', abs_div, abs_mul, abs_of_pos ha_pos,
        abs_of_pos hb_pos]; field_simp [ha_pos.ne', hb_pos.ne'],
    inv_mul_eq_div, two_mul, add_div]
  have hdiff : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  linarith [div_le_div_of_nonneg_right hdiff hb_pos.le]

/-- **Counterexample 3 (Appendix D.5, `main.tex` lines 1788, 1825, 1838, 1861)**:
Centered directional error `Z = φ(m₁) - 𝔼[φ(m₁)]` and exact `A_t` summand `Y = -η₁ Z ‖∇f₁(x₁)‖`
are not martingale difference sequences w.r.t. `ℱ₁ = sphereStreamFiltration E2 1`. -/
theorem counterexample_thm3_app_d5_non_martingale_diff :
    let f : E2 → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    let α : E2 → ℝ := fun z ↦ ‖z‖; let β : E2 → ℝ → ℝ := fun _ r ↦ r
    let x₀ : E2 := EuclideanSpace.single 0 (10 : ℝ); let B : E2 → ℕ := fun _ ↦ 1
    let η : E2 → ℝ := fun _ ↦ 1 / 1000
    let x := rsnvrgfIter f 1 2 1 B η x₀; let m := rsnvrgfEst f 1 2 1 B η x₀
    let μ := sphereStreamMeasure E2; let ℱ₁ := sphereStreamFiltration E2 1
    let φ : SphereStreamSpace E2 → ℝ := fun ω ↦
      ⟪NormedSpace.normalize (gradient (ballSmoothedFun 1 f) (x 1 ω)),
        NormedSpace.normalize (m 1 ω)⟫
    let Z : SphereStreamSpace E2 → ℝ := fun ω ↦ φ ω - ∫ ω', φ ω' ∂μ
    let Y : SphereStreamSpace E2 → ℝ := fun ω ↦
      -η (x 1 ω) * Z ω * ‖gradient (ballSmoothedFun 1 f) (x 1 ω)‖
    let g : SphereStreamSpace E2 → ℝ := fun ω ↦ ((ω 0 0 : E2).ofLp 0) ^ 2 - 1 / 2
    HasSubgradGrowth f α β ∧ IsLevelBounded (ballSmoothedFun 1 f) ∧
      (∀ z, 0 ≤ ballSmoothedFun 1 f z) ∧ (∫ ω, Z ω ∂μ = 0) ∧
      (0 < ∫ ω, Z ω * g ω ∂μ) ∧ ¬ (μ[Z | ℱ₁] =ᵐ[μ] 0) ∧ ¬ (μ[Y | ℱ₁] =ᵐ[μ] 0) := by
  dsimp only; have h1 : 1 ≤ Module.finrank ℝ E2 := by simp
  have := isProbabilityMeasure_sphereStreamMeasure (E := E2) h1
  have := isProbabilityMeasure_sphereRowMeasure (E := E2) h1
  set f : E2 → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2; set x₀ : E2 := EuclideanSpace.single 0 (10 : ℝ)
  set B : E2 → ℕ := fun _ ↦ 1; set η : E2 → ℝ := fun _ ↦ 1 / 1000
  set x := rsnvrgfIter f 1 2 1 B η x₀; set m := rsnvrgfEst f 1 2 1 B η x₀
  set μ := sphereStreamMeasure E2; set g : SS2 → ℝ := fun ω ↦ ((ω 0 0 : E2).ofLp 0) ^ 2 - 1 / 2
  set φ : SS2 → ℝ := fun ω ↦
    ⟪NormedSpace.normalize (gradient (ballSmoothedFun 1 f) (x 1 ω)),
      NormedSpace.normalize (m 1 ω)⟫
  set Z : SS2 → ℝ := fun ω ↦ φ ω - ∫ ω', φ ω' ∂μ
  set Y : SS2 → ℝ := fun ω ↦ -η (x 1 ω) * Z ω * ‖gradient (ballSmoothedFun 1 f) (x 1 ω)‖
  have hx₀_norm : ‖x₀‖ = 10 := by dsimp [x₀]; rw [norm_single_E2 0]; norm_num
  have he₀_eq : NormedSpace.normalize x₀ = EuclideanSpace.single 0 (1 : ℝ) := by
    dsimp [x₀]; rw [NormedSpace.normalize, norm_single_E2 0, abs_of_pos (by norm_num)]
    ext i; fin_cases i <;> simp
  have hm₀_eq (ω : SS2) : m 0 ω = (20 * ((ω 0 0 : E2).ofLp 0)) • (ω 0 0 : E2) := by
    dsimp only [m, B]; rw [rsnvrgfEst_zero, batchTwoPointEstimator_def, Fin.sum_univ_one]
    simp only [Nat.cast_one, inv_one, one_smul]
    change twoPointEstimator halfNormSqE2 1 x₀ (ω 0 0 : E2) = _
    rw [twoPointEstimator_halfNormSqE2 1 one_ne_zero]; simp [x₀, EuclideanSpace.inner_single_left]
    ring_nf
  have hx1_sub (ω : SS2) : ‖x 1 ω - x₀‖ ≤ 1 / 1000 := by
    dsimp only [x, η]; rw [rsnvrgfIter_succ, rsnvrgfIter_zero, sub_sub_cancel_left, norm_neg,
      norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith [norm_normalize_le_one_E2 (m 0 ω)]
  have hx1_lo (ω : SS2) : 9.999 ≤ ‖x 1 ω‖ := by
    have h := norm_sub_norm_le x₀ (x 1 ω); rw [norm_sub_rev, hx₀_norm] at h; linarith [hx1_sub ω]
  have hx1_hi (ω : SS2) : ‖x 1 ω‖ ≤ 10.001 := by
    have h := norm_sub_norm_le (x 1 ω) x₀; rw [hx₀_norm] at h; linarith [hx1_sub ω]
  have hm1_sub (ω : SS2) : ‖m 1 ω - m 0 ω‖ ≤ 1 / 500 := by
    dsimp only [m]; rw [rsnvrgfEst_succ_of_mod_ne_zero f 1 (q := 2) 1 B η x₀ (by norm_num) ω,
      add_sub_assoc, add_sub_cancel_left]
    simp only [batchTwoPointEstimator_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
    change ‖twoPointEstimator halfNormSqE2 1 (x 1 ω) (ω 1 0 : E2) -
      twoPointEstimator halfNormSqE2 1 (x 0 ω) (ω 1 0 : E2)‖ ≤ 1 / 500
    rw [twoPointEstimator_halfNormSqE2 1 one_ne_zero,
      twoPointEstimator_halfNormSqE2 1 one_ne_zero, ← sub_smul, norm_smul,
      norm_eq_of_mem_sphere (ω 1 0), mul_one, Real.norm_eq_abs, ← mul_sub, ← inner_sub_left,
      abs_mul, abs_of_pos two_pos, show x 0 ω = x₀ by simp [x]]
    have hcs := (abs_real_inner_le_norm (x 1 ω - x₀) (ω 1 0 : E2)).trans_eq
      (by rw [norm_eq_of_mem_sphere (ω 1 0), mul_one]); linarith [hx1_sub ω]
  have hnorm_meas : Measurable (NormedSpace.normalize : E2 → E2) :=
    continuous_norm.measurable.inv.smul measurable_id
  have hst1 := measurable_rsnvrgfState hasSubgradGrowth_halfNormSqE2.locallyLipschitz.continuous
    1 2 1 (measurable_const : Measurable B) (measurable_const : Measurable η) x₀ 1
  have hle1 : FS1 ≤ MeasurableSpace.pi := (sphereStreamFiltration E2).le 1
  have hx1_meas : Measurable[FS1] (x 1) := hst1.1
  have hm1_meas : Measurable (m 1) := hst1.2.mono ((sphereStreamFiltration E2).le 2) le_rfl
  have hgrad_x1 (ω : SS2) : gradient (ballSmoothedFun 1 f) (x 1 ω) = x 1 ω :=
    gradient_ballSmoothedFun_halfNormSqE2 1 one_pos (x 1 ω)
  have hφ_meas : Measurable φ := (show φ = fun ω ↦ ⟪NormedSpace.normalize (x 1 ω),
      NormedSpace.normalize (m 1 ω)⟫ from funext fun ω ↦ by dsimp only [φ]; rw [hgrad_x1 ω]) ▸
    continuous_inner.measurable.comp
      ((hnorm_meas.comp (hx1_meas.mono hle1 le_rfl)).prodMk (hnorm_meas.comp hm1_meas))
  have hφ_bd (ω : SS2) : |φ ω| ≤ 1 := (abs_real_inner_le_norm _ _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) (norm_normalize_le_one_E2 _)).trans
      (norm_normalize_le_one_E2 _)
  have hφ_int : Integrable φ μ := int_ss2 hφ_meas 1 hφ_bd
  have hZ_int : Integrable Z μ := hφ_int.sub (integrable_const _)
  have hZ_bd (ω : SS2) : |Z ω| ≤ 2 := (abs_sub _ _).trans <| by
    linarith [hφ_bd ω, (abs_integral_le_integral_abs).trans
      ((integral_mono hφ_int.abs (integrable_const (1 : ℝ)) hφ_bd).trans_eq
        (by simp : ∫ _ : SS2, (1 : ℝ) ∂μ = 1))]
  have heval00 : Measurable[FS1] (fun ω : SS2 ↦ ω 0 0) :=
    (measurable_pi_apply 0).comp (measurable_sphereStream_row 0)
  have heval00_m : Measurable (fun ω : SS2 ↦ ω 0 0) := heval00.mono hle1 le_rfl
  have hc0_meas : Measurable[FS1] (fun ω : SS2 ↦ ((ω 0 0 : E2).ofLp 0)) :=
    (continuous_sphere_coord 0).measurable.comp heval00
  have hg_F1 : Measurable[FS1] g := (hc0_meas.pow_const 2).sub measurable_const
  have hg_meas : Measurable g := hg_F1.mono hle1 le_rfl
  have hg_bd (ω : SS2) : |g ω| ≤ 1 / 2 := by
    have h1 := sphere_coord_sq_sum (ω 0 0); dsimp only [g]; rw [abs_le]
    constructor <;> linarith [sq_nonneg ((ω 0 0 : E2).ofLp 0), sq_nonneg ((ω 0 0 : E2).ofLp 1)]
  have hmap00 : μ.map (fun ω : SS2 ↦ ω 0 0) = μS := by
    change μ.map ((fun r : SphereRow E2 ↦ r 0) ∘ (fun ω : SS2 ↦ ω 0)) = _
    rw [← Measure.map_map (measurable_pi_apply 0) (measurable_pi_apply 0),
      map_sphereStream_row h1 0, map_sphereRowMeasure_eval h1 0]
  have hg0 : ∫ ω, g ω ∂μ = 0 := (integral_map heval00_m.aemeasurable
    cont_gS.aestronglyMeasurable).symm.trans (by rw [hmap00]; exact integral_gS_eq_zero)
  have hZ_eq0 : ∫ ω, Z ω ∂μ = 0 := by rw [integral_sub hφ_int (integrable_const _)]; simp
  have hmain_lb : (1 / 16 : ℝ) ≤ ∫ ω, |((ω 0 0 : E2).ofLp 0)| * g ω ∂μ :=
    integral_uniformSphere_abs_coord0_mul_g.trans_eq (by
      rw [← hmap00]; exact integral_map heval00_m.aemeasurable
        ((continuous_sphere_coord 0).abs.mul cont_gS).aestronglyMeasurable
        (f := fun u : S1 ↦ |(u : E2).ofLp 0| * (((u : E2).ofLp 0) ^ 2 - 1 / 2)))
  let S_bad : Set SS2 := (fun ω : SS2 ↦ ω 0 0) ⁻¹' smallCoordSet
  have hS_meas : MeasurableSet S_bad := measurableSet_smallCoordSet.preimage heval00_m
  have hS_prob : μ.real S_bad ≤ 1 / 64 := by
    rw [measureReal_def, ← Measure.map_apply heval00_m measurableSet_smallCoordSet, hmap00]
    exact measureReal_uniformSphere_coord0_lt_le
  have herr_pt (ω : SS2) : |(φ ω - abs ((ω 0 0 : E2).ofLp 0)) * g ω| ≤
      0.0129 + S_bad.indicator (fun _ ↦ (1 : ℝ)) ω := by
    by_cases hbad : ω ∈ S_bad
    · rw [Set.indicator_of_mem hbad, abs_mul]
      have h1' : |φ ω - abs ((ω 0 0 : E2).ofLp 0)| ≤ 2 := (abs_sub _ _).trans
        (by rw [abs_abs]; linarith [hφ_bd ω, sphere_coord_abs_le_one 0 (ω 0 0)])
      linarith [mul_le_mul h1' (hg_bd ω) (abs_nonneg _) zero_le_two]
    · rw [Set.indicator_of_notMem hbad, add_zero, abs_mul]
      have ha_ge : (1 / 128 : ℝ) ≤ |((ω 0 0 : E2).ofLp 0)| := by
        simpa [S_bad, smallCoordSet] using hbad
      have ha_ne : ((ω 0 0 : E2).ofLp 0) ≠ 0 := fun hz ↦ by rw [hz, abs_zero] at ha_ge; linarith
      have hm0_norm : ‖m 0 ω‖ = 20 * |((ω 0 0 : E2).ofLp 0)| := by
        rw [hm₀_eq ω, norm_smul, norm_eq_of_mem_sphere (ω 0 0), mul_one]; simp
      have hm0_ge : (5 / 32 : ℝ) ≤ ‖m 0 ω‖ := by rw [hm0_norm]; linarith
      have hm0_ne : m 0 ω ≠ 0 := norm_pos_iff.1 (by linarith)
      have hm1_ne : m 1 ω ≠ 0 := norm_pos_iff.1 <| by
        have h := norm_sub_norm_le (m 0 ω) (m 1 ω); rw [norm_sub_rev] at h; linarith [hm1_sub ω]
      let nx1 := NormedSpace.normalize (x 1 ω); let nx0 := NormedSpace.normalize x₀
      let nm1 := NormedSpace.normalize (m 1 ω); let nm0 := NormedSpace.normalize (m 0 ω)
      have hnx1 : ‖nx1 - nx0‖ ≤ 1 / 5000 := (norm_normalize_sub_normalize_le
        (norm_pos_iff.1 (by linarith [hx1_lo ω])) (norm_pos_iff.1 (by linarith [hx₀_norm]))).trans
        (by rw [hx₀_norm, div_le_iff₀ (by norm_num)]; linarith [hx1_sub ω])
      have hnm1 : ‖nm1 - nm0‖ ≤ 16 / 625 := (norm_normalize_sub_normalize_le hm1_ne hm0_ne).trans
        (by rw [div_le_iff₀ (by linarith)]; linarith [hm1_sub ω])
      have hbase : ⟪nx0, nm0⟫ = |((ω 0 0 : E2).ofLp 0)| := by
        dsimp only [nx0, nm0]; rw [he₀_eq, hm₀_eq ω, NormedSpace.normalize, norm_smul,
          norm_eq_of_mem_sphere (ω 0 0), mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 20), smul_smul, real_inner_smul_right,
          inner_single_one_E2 0 (ω 0 0 : E2)]
        rcases lt_or_gt_of_ne ha_ne with hlt | hgt <;>
          [rw [abs_of_neg hlt]; rw [abs_of_pos hgt]] <;> field_simp [ha_ne]
      have hdiff_φ : |φ ω - abs ((ω 0 0 : E2).ofLp 0)| ≤ 0.0258 := by
        dsimp only [φ]; rw [hgrad_x1 ω, ← hbase]; change |⟪nx1, nm1⟫ - ⟪nx0, nm0⟫| ≤ 0.0258
        rw [show ⟪nx1, nm1⟫ - ⟪nx0, nm0⟫ = ⟪nx1 - nx0, nm1⟫ + ⟪nx0, nm1 - nm0⟫ by
          rw [inner_sub_left, inner_sub_right]; ring]
        have h1' := (abs_real_inner_le_norm (nx1 - nx0) nm1).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (norm_normalize_le_one_E2 _)).trans hnx1)
        have h2' := (abs_real_inner_le_norm nx0 (nm1 - nm0)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (norm_normalize_le_one_E2 _)).trans hnm1)
        exact (abs_add_le _ _).trans (by linarith)
      exact (mul_le_mul hdiff_φ (hg_bd ω) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hφg_int : Integrable (fun ω ↦ φ ω * g ω) μ := int_ss2 (φ := fun ω ↦ φ ω * g ω)
    (hφ_meas.mul hg_meas) (1 / 2) fun ω ↦ (abs_mul _ _).trans_le
    ((mul_le_of_le_one_left (abs_nonneg _) (hφ_bd ω)).trans (hg_bd ω))
  have hmain_int : Integrable (fun ω ↦ |((ω 0 0 : E2).ofLp 0)| * g ω) μ :=
    int_ss2 (φ := fun ω ↦ |((ω 0 0 : E2).ofLp 0)| * g ω)
      ((continuous_abs.measurable.comp (hc0_meas.mono hle1 le_rfl)).mul hg_meas) (1 / 2) fun ω ↦
      (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _)
        (by rw [abs_abs]; exact sphere_coord_abs_le_one 0 (ω 0 0))).trans (hg_bd ω))
  have herr_int : |∫ ω, (φ ω - abs ((ω 0 0 : E2).ofLp 0)) * g ω ∂μ| ≤ 0.0129 + 1 / 64 := by
    have hmono := (abs_integral_le_integral_abs).trans (integral_mono
      ((hφg_int.sub hmain_int).congr (.of_forall fun ω ↦ by dsimp; ring)).abs
      ((integrable_const (0.0129 : ℝ)).add ((integrable_const (1 : ℝ)).indicator hS_meas))
      herr_pt)
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hS_meas),
      integral_indicator hS_meas, setIntegral_const] at hmono
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hmono; linarith
  have hZg_pos : 0 < ∫ ω, Z ω * g ω ∂μ := by
    have hZg_eq : ∫ ω, Z ω * g ω ∂μ = ∫ ω, φ ω * g ω ∂μ := by
      rw [show (fun ω ↦ Z ω * g ω) = fun ω ↦ φ ω * g ω - (∫ ω', φ ω' ∂μ) * g ω from
          funext fun ω ↦ by dsimp only [Z]; ring,
        integral_sub hφg_int ((int_ss2 hg_meas (1 / 2) hg_bd).const_mul _),
        integral_const_mul, hg0, mul_zero, sub_zero]
    have hsub_eq := (integral_sub hφg_int hmain_int).symm; simp_rw [← sub_mul] at hsub_eq
    rw [hZg_eq]; linarith [(abs_le.1 herr_int).1, hmain_lb]
  have hnot_Z : ¬ (μ[Z | FS1] =ᵐ[μ] 0) := by
    intro hce
    have hZg_int : Integrable (g * Z) μ := int_ss2 (hg_meas.mul (hφ_meas.sub measurable_const)) 1
      fun ω ↦ by rw [Pi.mul_apply, abs_mul]; nlinarith [hg_bd ω, hZ_bd ω, abs_nonneg (Z ω),
        abs_nonneg (g ω)]
    have hpull := condExp_mul_of_stronglyMeasurable_left hg_F1.stronglyMeasurable hZg_int hZ_int
    have hint0 : ∫ ω, Z ω * g ω ∂μ = 0 := by
      rw [show (fun ω ↦ Z ω * g ω) = (g * Z) from funext fun ω ↦ mul_comm _ _,
        ← integral_condExp hle1]
      have h0 : μ[g * Z | FS1] =ᵐ[μ] 0 := by
        filter_upwards [hpull, hce] with ω h1' h2'; simp [Pi.mul_apply, h1', h2']
      exact (integral_congr_ae h0).trans (by simp)
    linarith
  have hnot_Y : ¬ (μ[Y | FS1] =ᵐ[μ] 0) := by
    intro hce; let a : SS2 → ℝ := fun ω ↦ -(1 / 1000 : ℝ) * ‖x 1 ω‖
    have hY_eq (ω : SS2) : Y ω = a ω * Z ω := by dsimp only [Y, a, η]; rw [hgrad_x1 ω]; ring
    have ha_F1 : Measurable[FS1] a :=
      (measurable_const : Measurable[FS1] _).mul (continuous_norm.measurable.comp hx1_meas)
    have hY_int : Integrable Y μ := int_ss2 ((show Y = fun ω ↦ a ω * Z ω from funext hY_eq) ▸
        (ha_F1.mono hle1 le_rfl).mul (hφ_meas.sub measurable_const)) (10.001 / 500) fun ω ↦ by
      rw [hY_eq, abs_mul]; dsimp only [a]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num),
        abs_norm]; nlinarith [hx1_hi ω, hZ_bd ω, abs_nonneg (Z ω)]
    have hZ_eq_prod : Z = a⁻¹ * Y := by
      ext ω; rw [Pi.mul_apply, Pi.inv_apply, hY_eq, inv_mul_cancel_left₀ (by
        dsimp only [a]; linarith [hx1_lo ω])]
    have hpull := condExp_mul_of_stronglyMeasurable_left ha_F1.inv.stronglyMeasurable
      (hZ_eq_prod ▸ hZ_int) hY_int
    exact hnot_Z (by
      filter_upwards [hpull, hce] with ω h1' h2'
      rw [hZ_eq_prod]; simp [Pi.mul_apply, h1', h2'])
  exact ⟨hasSubgradGrowth_halfNormSqE2, isLevelBounded_ballSmoothedFun_halfNormSqE2 1 zero_le_one,
    nonneg_ballSmoothedFun_halfNormSqE2 1, hZ_eq0, hZg_pos, hnot_Z, hnot_Y⟩

/-- **Counterexample 4 (`thm:result_nsvrg`, `main.tex` lines 637–639, 1771)**:
With `Δ` in branch 3 (`rsnvrgfStepFactorLiteral`), for `f(z) = (1/2)‖z‖^2` on `E2`, `x₀ = 0`,
`c = 1`, `δ = 10⁻⁸`, `Δ = 10⁻⁵`, `T = 1`, the `Δ √δ / d^{1/4}` and `Δ / (3 T)` bounds fail. -/
theorem counterexample_thm3_literal_step_factor :
    let f : E2 → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    let α : E2 → ℝ := fun z ↦ ‖z‖; let β : E2 → ℝ → ℝ := fun _ r ↦ r
    let x₀ : E2 := 0; let c : ℝ := 1; let δ : ℝ := 10 ^ (-8 : ℤ); let Δ : ℝ := 10 ^ (-5 : ℤ)
    let T : ℕ := 1
    HasSubgradGrowth f α β ∧ (∀ z, 0 < α z + β z δ) ∧ IsLevelBounded (ballSmoothedFun δ f) ∧
      (∀ z, 0 ≤ ballSmoothedFun δ f z) ∧ ballSmoothedFun δ f x₀ - 0 < Δ ∧
      Δ * Real.sqrt δ / (Module.finrank ℝ E2 : ℝ) ^ (1 / 4 : ℝ) <
        rsnvrgfStepFactorLiteral c δ Δ T α β x₀ ∧
      Δ / (3 * (T : ℝ)) < 2 * (rsnvrgfStepFactorLiteral c δ Δ T α β x₀ / Real.sqrt T) *
        ((Module.finrank ℝ E2 : ℝ) ^ (1 / 4 : ℝ) / (6 * Real.sqrt (T * δ))) := by
  dsimp only; set δ : ℝ := 10 ^ (-8 : ℤ); set Δ : ℝ := 10 ^ (-5 : ℤ)
  have hδ_val : δ = 1 / 10 ^ 8 := by dsimp [δ]; norm_num
  have hΔ_val : Δ = 1 / 10 ^ 5 := by dsimp [Δ]; norm_num
  have hδ_pos : 0 < δ := by rw [hδ_val]; norm_num
  have hsqrtδ : Real.sqrt δ = 10 ^ (-4 : ℤ) := by
    rw [show δ = ((10 : ℝ) ^ (-4 : ℤ)) ^ 2 by rw [hδ_val]; norm_num, Real.sqrt_sq (by norm_num)]
  have hd : (Module.finrank ℝ E2 : ℝ) = 2 := by simp
  have hd4_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
  have hd4_le2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hx0_sm : ballSmoothedFun δ halfNormSqE2 (0 : E2) - 0 < Δ := by
    have h := ballSmoothedFun_halfNormSqE2_le δ hδ_pos.le 0
    rw [norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, hδ_val] at h; rw [hΔ_val]; linarith
  have hlit_ge : (4 * 10 ^ (-7 : ℤ) : ℝ) ≤
      rsnvrgfStepFactorLiteral 1 δ Δ 1 (fun z : E2 ↦ ‖z‖) (fun _ r ↦ r) 0 := by
    rw [rsnvrgfStepFactorLiteral_apply]; dsimp only
    rw [hd, hsqrtδ, norm_zero, zero_add, zero_add, Nat.cast_one, Real.sqrt_one, mul_one]
    set r : ℝ := Δ / (δ + 1)
    set ℓ : ℝ := localSmoothness 1 δ (fun z : E2 ↦ ‖z‖) (fun _ s ↦ s) 0 r
    have hr_pos : 0 < r := by dsimp [r]; rw [hδ_val, hΔ_val]; positivity
    have hr_ub : r ≤ Δ := div_le_self (by rw [hΔ_val]; positivity) (by linarith)
    have hℓ_ub : ℓ ≤ 1002 := by
      dsimp [ℓ]; rw [localSmoothness_def, hd, norm_zero, mul_zero, zero_add, one_mul,
        div_le_iff₀ (by positivity)]
      rw [hΔ_val] at hr_ub; rw [hδ_val]; nlinarith [Real.sqrt_nonneg 2]
    have hℓ_pos : 0 < ℓ := by dsimp [ℓ]; rw [localSmoothness_def, hd, norm_zero]; positivity
    refine le_min (by rw [le_div_iff₀ (by positivity)]; nlinarith)
      (le_min (by rw [le_div_iff₀ (by positivity), hδ_val, hΔ_val]; norm_num) (le_min ?_ ?_))
    · rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (a := (4 * 10 ^ (-7 : ℤ) : ℝ))
        (mul_le_mul hd4_le2 (add_le_add_right hr_ub δ) (by positivity) zero_le_two)
        (by norm_num)).trans (by rw [hδ_val, hΔ_val]; norm_num)
    · rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (a := (4 * 10 ^ (-7 : ℤ) : ℝ) ^ 2)
        (mul_le_mul_of_nonneg_left (a := (3 : ℝ)) hℓ_ub (by norm_num))
        (by positivity)).trans (by rw [hΔ_val]; norm_num)
  refine ⟨hasSubgradGrowth_halfNormSqE2, fun z ↦ by linarith [norm_nonneg z, hδ_pos],
    isLevelBounded_ballSmoothedFun_halfNormSqE2 δ hδ_pos.le,
    nonneg_ballSmoothedFun_halfNormSqE2 δ, hx0_sm, ?_, ?_⟩
  · rw [hd]
    have hlhs : Δ * Real.sqrt δ / (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ (-9 : ℤ) := by
      rw [hsqrtδ, div_le_iff₀ (by positivity), hΔ_val]; nlinarith
    exact hlhs.trans_lt
      ((by norm_num : (10 ^ (-9 : ℤ) : ℝ) < 4 * 10 ^ (-7 : ℤ)).trans_le hlit_ge)
  · rw [hd, Nat.cast_one, Real.sqrt_one, div_one, one_mul, hsqrtδ]
    have hmul := mul_le_mul hlit_ge (div_le_div_of_nonneg_right hd4_ge1
      (by positivity : 0 < 6 * (10 ^ (-4 : ℤ) : ℝ)).le) (by positivity) (by positivity)
    exact (by rw [hΔ_val]; norm_num : Δ / (3 * (1 : ℝ)) < 2 * ((4 * 10 ^ (-7 : ℤ) : ℝ) *
      (1 / (6 * (10 ^ (-4 : ℤ) : ℝ))))).trans_le
        ((mul_le_mul_of_nonneg_left hmul zero_le_two).trans_eq (mul_assoc _ _ _).symm)

end Counterexamples
end Papers.arxiv_2508_13496
end
