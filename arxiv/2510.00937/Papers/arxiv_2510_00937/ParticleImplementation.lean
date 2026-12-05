module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manfred Opper and Sebastian Reich,
"Digital Twins: McKean--Pontryagin Control for Partially Observed Physical Twins",
arXiv:2510.00937 (v3), https://arxiv.org/abs/2510.00937v3.
Original paper copyright (c) 2026 by the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2510_00937.BenchmarkModels
public import Papers.arxiv_2510_00937.Defs
public import Papers.arxiv_2510_00937.KernelAndBridge

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Interacting-Particle Digital Twin Implementation and Benchmark Instantiations

Algorithmic interacting-particle approximation of the McKean--Pontryagin equations for partially
observed physical twins, empirical belief-measure bridges, rank-deficiency vs. covariance-inflation
analysis, empirical open-loop control minimization, forward Euler bistochastic structure, and
concrete instantiations on both numerical benchmark models:

1. **Empirical belief measure and covariance singularity vs. inflation**: uniform index measure
   `uniformCountingMeasure` and $M$-particle empirical belief measure `particleEmpMeasure`, exact
   pushforward identity `map_uniformCountingMeasure`, exact moment bridges linking `lawMean`,
   `lawObsMean`, `lawCrossCov`, and `lawStateCov` of `particleEmpMeasure X` to `empMeanVec`,
   `empObsMeanVec`, `empCrossCovMat`, and `empStateCovMat`, and universal singularity
   `(empStateCovMat X).det = 0` and non-positive-definiteness `¬ (empStateCovMat X).PosDef`
   whenever `0 < dx` and `M ≤ dx`, contrasted against strict positive definiteness of
   `inflatedStateCovMat σ X` for every `σ > 0` and every `M`.
2. **Empirical open-loop control minimization and sign-discrepancy analysis**: literal unnegated
   empirical control `empControlPaper`, sign-consistent empirical control `empControlRepaired`, and
   empirical integrated Hamiltonian `empIntegratedHamiltonian`; exact measure bridge
   `empControlRepaired G X P = dtOpenLoopControl G X P uniformCountingMeasure`; exact quadratic
   completion showing `empControlRepaired G X P` is the unique global minimizer of
   `empIntegratedHamiltonian` while `empControlPaper` incurs excess cost
   `2 * ‖empControlRepaired G X P‖ ^ 2`; and an explicit four-particle Lorenz-63 counterexample
   `empControl_lorenz63_sign_counterexample` satisfying all standing assumptions (`S.PosDef`,
   `R.PosDef`, injective particle states, `0 ≤ c`, and `P_i = ψ(X_i)`).
3. **Interacting particle system and forward Euler discretization**: $M$-particle state velocity
   `particleStateVel`, co-state velocity `particleCostateVel`, coupled phase-space vector field
   `particleJointVel`, and forward Euler step `particleJointEulerStep` via `forwardEulerStep`;
   exact ensemble-mean EnKBF conservation (`empMean_particleStateVel`); convergence of the
   finite-difference co-state velocity (`nwDirectionalDiff`) to the exact Fréchet-derivative
   co-state velocity as `Δt → 0` (`tendsto_particleCostateVel_nwDirectionalDiff`); and the
   `α = Δt` bistochastic cancellation identities showing that the forward Euler diffusive co-state
   step reduces to a doubly stochastic convex average of `P` with uniform norm stability.
4. **Benchmark digital-twin instantiations**: complete parameter instantiations and joint
   structural theorems for the controlled Lorenz-63 digital twin (`lorenz63DigitalTwinControl`,
   `lorenz63DigitalTwinStateVel`, `lorenz63DigitalTwinCostateVel`,
   `lorenz63DigitalTwin_joint_properties`, and specializations at `M = 100` and `M = 4`) and for
   the controlled damped inverted pendulum digital twin (`pendulumDigitalTwinStateVel`,
   `pendulumDigitalTwinCostateVel`, `pendulumDigitalTwin_joint_properties` at `M = 3` and
   `α = Δt = 1 / 1000`).

## Main declarations

* Empirical belief measure & covariance rank-deficiency:
  `uniformCountingMeasure`, `particleEmpMeasure`,
  `map_uniformCountingMeasure`,
  `lawMean_particleEmpMeasure`,
  `lawObsMean_particleEmpMeasure`,
  `lawCrossCov_particleEmpMeasure`,
  `lawStateCov_particleEmpMeasure`,
  `sum_sub_empMeanVec_eq_zero`,
  `det_empStateCovMat_eq_zero_of_le`,
  `not_posDef_empStateCovMat_of_le`,
  `empStateCovMat_singular_vs_inflated_posDef`.
* Empirical open-loop control & Hamiltonian minimization:
  `empControlPaper`, `empControlRepaired`,
  `empIntegratedHamiltonian`,
  `empControlRepaired_eq_dtOpenLoopControl`,
  `empIntegratedHamiltonian_eq_dtIntegratedHamiltonian`,
  `empIntegratedHamiltonian_sub_empControlRepaired`,
  `empIntegratedHamiltonian_empControlRepaired_le`,
  `empIntegratedHamiltonian_eq_empControlRepaired_iff`,
  `empIntegratedHamiltonian_empControlPaper_sub_repaired`,
  `empControl_lorenz63_sign_counterexample`.
* Interacting particle ODEs & forward Euler bistochastic structure:
  `particleStateVel`, `particleCostateVel`,
  `empMean_particleStateVel`,
  `tendsto_particleCostateVel_nwDirectionalDiff`,
  `tendsto_particleCostateVel_nwDirectionalDiff_pi`,
  `particleJointVel`, `particleJointEulerStep`,
  `euler_costate_diffusive_eq_bistochastic`,
  `norm_bistochastic_costate_avg_le`,
  `euler_state_diffusive_eq_two_smul_sub_bistochastic`,
  `particleJointEulerStep_state_alpha_eq_dt`,
  `particleJointEulerStep_costate_alpha_eq_dt`.
* Section 5 benchmark digital-twin instantiations:
  `lorenz63DigitalTwinControl`,
  `lorenz63DigitalTwinStateVel`,
  `lorenz63DigitalTwinCostateVel`,
  `lorenz63DigitalTwin_joint_properties`,
  `lorenz63DigitalTwin_M100_properties`,
  `lorenz63DigitalTwin_M4_properties`,
  `pendulumDigitalTwinStateVel`,
  `pendulumDigitalTwinCostateVel`,
  `pendulumDigitalTwin_joint_properties`.

## Source correspondence

From `main_JCP_DT.tex` (`arXiv:2510.00937v3`):
* Section `\label{sec:implementation}`:
  `uniformCountingMeasure`, `particleEmpMeasure`, `lawMean_particleEmpMeasure`,
  `lawObsMean_particleEmpMeasure`, `lawCrossCov_particleEmpMeasure`,
  `lawStateCov_particleEmpMeasure`, `det_empStateCovMat_eq_zero_of_le`, `empControlPaper`,
  `empControlRepaired`, `empIntegratedHamiltonian`, `empControlRepaired_eq_dtOpenLoopControl`,
  `empIntegratedHamiltonian_sub_empControlRepaired`, `particleStateVel`, `particleCostateVel`,
  `empMean_particleStateVel`, `tendsto_particleCostateVel_nwDirectionalDiff`,
  `particleJointVel`, `particleJointEulerStep`, `euler_costate_diffusive_eq_bistochastic`,
  `euler_state_diffusive_eq_two_smul_sub_bistochastic`,
  `particleJointEulerStep_state_alpha_eq_dt`, `particleJointEulerStep_costate_alpha_eq_dt`.
* Section `\label{sec:example}`:
  `empControl_lorenz63_sign_counterexample`, `lorenz63DigitalTwinControl`,
  `lorenz63DigitalTwinStateVel`, `lorenz63DigitalTwinCostateVel`,
  `lorenz63DigitalTwin_joint_properties`, `lorenz63DigitalTwin_M100_properties`,
  `lorenz63DigitalTwin_M4_properties`, `pendulumDigitalTwinStateVel`,
  `pendulumDigitalTwinCostateVel`, `pendulumDigitalTwin_joint_properties`.

## Formalization notes

* Statement discrepancy in `\label{eq:empirical control}`: the displayed $M$-particle control
  writes $U_t^\ast = \frac{1}{M}\sum_{i=1}^M G(X_t^{(i)})^{\mathrm{T}} P_t^{(i)}$ without the
  leading minus sign present in `\label{eq:openU}` and `\label{eq:openU2}`. Both the literal
  displayed formula (`empControlPaper`) and the sign-consistent formula (`empControlRepaired`) are
  formalized here; `empControlRepaired` equals `dtOpenLoopControl G X P uniformCountingMeasure` and
  uniquely minimizes `empIntegratedHamiltonian`, whereas `empControl_lorenz63_sign_counterexample`
  exhibits a four-particle Lorenz-63 ensemble satisfying all standing hypotheses on which
  `empControlPaper` strictly increases the empirical Hamiltonian by `2`.
* In `\label{eq:interacting particle formulation}`b, the displayed Jacobian term omits a closing
  parenthesis in $G(X_t^{(i)} U_t^\ast$; `particleCostateVel` evaluates
  `euclideanJacobianMat (twinControlledDrift b G uStar) (X i)` on $b(x) + G(x) U_t^\ast$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00937

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

/-! ### 1. Empirical Belief Measure Bridge and Covariance Singularity vs. Inflation -/

section EmpiricalMeasureAndSingularity

variable {M dx dy : ℕ}

/-- Normalized uniform counting measure `M⁻¹ • ∑ i : Fin M, δ_i` on `Fin M` (`0` when `M = 0`). -/
def uniformCountingMeasure {M : ℕ} : Measure (Fin M) :=
  (M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac i

/-- Definitional unfolding of `uniformCountingMeasure`. -/
theorem uniformCountingMeasure_def (M : ℕ) :
    (uniformCountingMeasure : Measure (Fin M)) =
      (M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac i := by
  rw [uniformCountingMeasure]

@[simp, grind =]
theorem uniformCountingMeasure_apply (s : Set (Fin M)) :
    uniformCountingMeasure s =
      (M : ℝ≥0∞)⁻¹ * ∑ i : Fin M, s.indicator (1 : Fin M → ℝ≥0∞) i := by
  rw [uniformCountingMeasure_def, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Measure.dirac_apply' i MeasurableSet.of_discrete

/-- For `[NeZero M]`, `uniformCountingMeasure` is a probability measure on `Fin M`. -/
scoped instance isProbabilityMeasure_uniformCountingMeasure [NeZero M] :
    IsProbabilityMeasure (uniformCountingMeasure (M := M)) where
  measure_univ := by
    have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
    rw [uniformCountingMeasure_apply]
    simp only [indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hM0 hMtop

/-- Empirical $M$-particle belief measure `π^M = M⁻¹ • ∑ i : Fin M, δ_{X i}` (`0` when `M = 0`). -/
def particleEmpMeasure {M : ℕ} {α : Type*} [MeasurableSpace α] (X : Fin M → α) : Measure α :=
  (M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac (X i)

/-- Definitional unfolding of `particleEmpMeasure`. -/
theorem particleEmpMeasure_def {M : ℕ} {α : Type*} [MeasurableSpace α] (X : Fin M → α) :
    particleEmpMeasure X = (M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac (X i) := by
  rw [particleEmpMeasure]

@[simp, grind =]
theorem particleEmpMeasure_apply {α : Type*} [MeasurableSpace α] (X : Fin M → α)
    {s : Set α} (hs : MeasurableSet s) :
    particleEmpMeasure X s =
      (M : ℝ≥0∞)⁻¹ * ∑ i : Fin M, s.indicator (1 : α → ℝ≥0∞) (X i) := by
  rw [particleEmpMeasure_def, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Measure.dirac_apply' (X i) hs

/-- For `[NeZero M]`, `particleEmpMeasure X` is a probability measure on `α`. -/
scoped instance isProbabilityMeasure_particleEmpMeasure [NeZero M] {α : Type*} [MeasurableSpace α]
    (X : Fin M → α) : IsProbabilityMeasure (particleEmpMeasure X) where
  measure_univ := by
    have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
    rw [particleEmpMeasure_apply X MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hM0 hMtop

/-- Pushing `uniformCountingMeasure` forward along `X` produces `particleEmpMeasure X`. -/
theorem map_uniformCountingMeasure {α : Type*} [MeasurableSpace α] (X : Fin M → α) :
    Measure.map X uniformCountingMeasure = particleEmpMeasure X := by
  have hX : Measurable X := measurable_of_finite X
  ext s hs
  rw [Measure.map_apply hX hs, uniformCountingMeasure_apply, particleEmpMeasure_apply X hs]
  rfl

private lemma integral_uniformCountingMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Fin M → E) :
    ∫ i, f i ∂uniformCountingMeasure = (M : ℝ)⁻¹ • ∑ i : Fin M, f i := by
  rw [uniformCountingMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun i _ ↦ integrable_dirac (by simp))]
  have htoReal : ((M : ℝ≥0∞)⁻¹).toReal = (M : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [htoReal]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_dirac f i

private lemma integral_particleEmpMeasure {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : Fin M → α) (f : α → E) :
    ∫ x, f x ∂particleEmpMeasure X = (M : ℝ)⁻¹ • ∑ i : Fin M, f (X i) := by
  rw [particleEmpMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun i _ ↦ integrable_dirac (by simp))]
  have htoReal : ((M : ℝ≥0∞)⁻¹).toReal = (M : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [htoReal]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_dirac f (X i)

/-- Exact empirical mean bridge: the measure-level state mean `lawMean` of `particleEmpMeasure X`
equals `empMeanVec X`. -/
theorem lawMean_particleEmpMeasure (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    lawMean (particleEmpMeasure X) = empMeanVec X := by
  rw [lawMean_apply, integral_particleEmpMeasure, empMeanVec_def]

/-- Exact empirical observation-mean bridge: `lawObsMean h (particleEmpMeasure X)` equals
`empObsMeanVec h X`. -/
theorem lawObsMean_particleEmpMeasure
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    lawObsMean h (particleEmpMeasure X) = empObsMeanVec h X := by
  rw [lawObsMean_apply, integral_particleEmpMeasure, empObsMeanVec_def, empMeanVec_def]

/-- Exact empirical cross-covariance bridge: `lawCrossCov h (particleEmpMeasure X)` equals
`empCrossCovMat h X`. -/
theorem lawCrossCov_particleEmpMeasure
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    lawCrossCov h (particleEmpMeasure X) = empCrossCovMat h X := by
  ext i j
  rw [lawCrossCov_apply, lawMean_particleEmpMeasure, lawObsMean_particleEmpMeasure,
    integral_particleEmpMeasure, empCrossCovMat_apply, smul_eq_mul]

/-- Exact empirical state-covariance bridge: `lawStateCov (particleEmpMeasure X)` equals
`empStateCovMat X`. -/
theorem lawStateCov_particleEmpMeasure (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    lawStateCov (particleEmpMeasure X) = empStateCovMat X := by
  rw [lawStateCov_def, empStateCovMat_def, lawCrossCov_particleEmpMeasure]

/-- Centered state anomalies sum to zero across any nonempty ensemble (`[NeZero M]`). -/
theorem sum_sub_empMeanVec_eq_zero [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    ∑ k : Fin M, (X k - empMeanVec X) = 0 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, empMeanVec_def, smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]

/-- **Rank-deficiency of uninflated empirical state covariance (`M ≤ dx`)**: whenever `0 < dx` and
`M ≤ dx`, the centered anomalies lie in a subspace of dimension at most `M - 1 < dx`, forcing
`(empStateCovMat X).det = 0` for every ensemble `X : Fin M → EuclideanSpace ℝ (Fin dx)`. -/
theorem det_empStateCovMat_eq_zero_of_le (hdx : 0 < dx) (hM : M ≤ dx)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (empStateCovMat X).det = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · have hzero : empStateCovMat X = 0 := by ext i j; simp [empStateCovMat_apply]
    have : Nonempty (Fin dx) := ⟨⟨0, hdx⟩⟩
    rw [hzero, Matrix.det_zero]
  · have hne : NeZero M := ⟨hMpos.ne'⟩
    let L : (Fin dx → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
      { toFun := fun v k ↦ ∑ j : Fin dx, ((X k) j - (empMeanVec X) j) * v j
        map_add' := fun u v ↦ by ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
    let φ : (Fin M → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ ∑ k : Fin M, w k
        map_add' := fun u v ↦ Finset.sum_add_distrib
        map_smul' := fun c u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
    have hrange_le : LinearMap.range L ≤ LinearMap.ker φ := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      change ∑ k : Fin M, ∑ j : Fin dx, ((X k) j - (empMeanVec X) j) * v j = 0
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      have hcoord : ∑ k : Fin M, ((X k) j - (empMeanVec X) j) = 0 := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin dx) ↦ z j)
          (sum_sub_empMeanVec_eq_zero X)
      rw [hcoord, zero_mul]
    have hφ_surj : Function.Surjective φ := fun r ↦ ⟨Pi.single 0 r, by simp [φ]⟩
    have hφ_rn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hφ_rn
    have hrange_lt : Module.finrank ℝ (LinearMap.range L) < dx := by
      have hle := Submodule.finrank_mono hrange_le
      omega
    have hL_rn := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_fin_fun] at hL_rn
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
    have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    rw [LinearMap.mem_ker] at hv_ker
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, empStateCovMat_apply, Pi.zero_apply]
    have hrew : ∑ j : Fin dx,
        ((M : ℝ)⁻¹ * ∑ k : Fin M, ((X k) i - (empMeanVec X) i) * ((X k) j - (empMeanVec X) j)) *
          v j =
        (M : ℝ)⁻¹ * ∑ k : Fin M, ((X k) i - (empMeanVec X) i) * L v k := by
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_assoc]
    rw [hrew, hv_ker]; simp

/-- Whenever `0 < dx` and `M ≤ dx`, the uninflated empirical state covariance `empStateCovMat X` is
never positive definite. -/
theorem not_posDef_empStateCovMat_of_le (hdx : 0 < dx) (hM : M ≤ dx)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    ¬ (empStateCovMat X).PosDef :=
  fun hpd ↦ hpd.det_pos.ne' (det_empStateCovMat_eq_zero_of_le hdx hM X)

/-- **Singularity vs. additive inflation contrast**: for `0 < dx`, `M ≤ dx`, and `0 < σ`, every
ensemble `X : Fin M → EuclideanSpace ℝ (Fin dx)` has singular uninflated covariance
(`det = 0`, `¬ PosDef`) while its additively inflated covariance `inflatedStateCovMat σ X` is
strictly positive definite (`PosDef`, `0 < det`). -/
theorem empStateCovMat_singular_vs_inflated_posDef (hdx : 0 < dx) (hM : M ≤ dx) {σ : ℝ}
    (hσ : 0 < σ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (empStateCovMat X).det = 0 ∧ ¬ (empStateCovMat X).PosDef ∧
      (inflatedStateCovMat σ X).PosDef ∧ 0 < (inflatedStateCovMat σ X).det :=
  ⟨det_empStateCovMat_eq_zero_of_le hdx hM X,
   not_posDef_empStateCovMat_of_le hdx hM X,
   posDef_inflatedStateCovMat hσ X,
   det_inflatedStateCovMat_pos hσ X⟩

end EmpiricalMeasureAndSingularity

/-! ### 2. Empirical Open-Loop Control Minimization and Sign-Discrepancy Counterexample -/

section EmpiricalControl

variable {M dx du : ℕ}
variable (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)

private abbrev ctrlProj {k : ℕ} (j : Fin k) : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin k ↦ ℝ) j

/-- Literal unnegated $M$-particle empirical control
$U_{\mathrm{paper}}^\ast = \frac{1}{M}\sum_{i=1}^M G(X^{(i)})^{\mathrm{T}} P^{(i)}$ displayed in
`\label{eq:empirical control}`. -/
def empControlPaper (X P : Fin M → EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin du) :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, Matrix.toEuclideanLin (G (X i))ᵀ (P i)

/-- Definitional unfolding of `empControlPaper`. -/
theorem empControlPaper_def (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empControlPaper G X P = (M : ℝ)⁻¹ • ∑ i : Fin M, Matrix.toEuclideanLin (G (X i))ᵀ (P i) := by
  rw [empControlPaper]

@[simp, grind =]
theorem empControlPaper_apply (X P : Fin M → EuclideanSpace ℝ (Fin dx)) (j : Fin du) :
    empControlPaper G X P j =
      (M : ℝ)⁻¹ * ∑ i : Fin M, (Matrix.toEuclideanLin (G (X i))ᵀ (P i)) j := by
  rw [empControlPaper_def, PiLp.smul_apply, smul_eq_mul]
  congr 1
  exact map_sum (ctrlProj j) _ Finset.univ

/-- Sign-consistent $M$-particle empirical open-loop control
$U^\ast = -\frac{1}{M}\sum_{i=1}^M G(X^{(i)})^{\mathrm{T}} P^{(i)}$ matching `\label{eq:openU}` and
`\label{eq:openU2}`. -/
def empControlRepaired (X P : Fin M → EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin du) :=
  -(M : ℝ)⁻¹ • ∑ i : Fin M, Matrix.toEuclideanLin (G (X i))ᵀ (P i)

/-- Definitional unfolding of `empControlRepaired`. -/
theorem empControlRepaired_def (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empControlRepaired G X P =
      -(M : ℝ)⁻¹ • ∑ i : Fin M, Matrix.toEuclideanLin (G (X i))ᵀ (P i) := by
  rw [empControlRepaired]

@[simp, grind =]
theorem empControlRepaired_apply (X P : Fin M → EuclideanSpace ℝ (Fin dx)) (j : Fin du) :
    empControlRepaired G X P j =
      -((M : ℝ)⁻¹ * ∑ i : Fin M, (Matrix.toEuclideanLin (G (X i))ᵀ (P i)) j) := by
  rw [empControlRepaired_def, neg_smul, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  congr 2
  exact map_sum (ctrlProj j) _ Finset.univ

/-- `empControlRepaired` is the exact negation of `empControlPaper`. -/
theorem empControlRepaired_eq_neg_empControlPaper (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empControlRepaired G X P = -empControlPaper G X P := by
  rw [empControlRepaired_def, empControlPaper_def, neg_smul]

/-- `empControlPaper` is the exact negation of `empControlRepaired`. -/
theorem empControlPaper_eq_neg_empControlRepaired (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empControlPaper G X P = -empControlRepaired G X P := by
  rw [empControlRepaired_eq_neg_empControlPaper, neg_neg]

/-- Exact measure bridge: `empControlRepaired G X P` equals `dtOpenLoopControl` integrated against
`uniformCountingMeasure`. -/
theorem empControlRepaired_eq_dtOpenLoopControl (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empControlRepaired G X P = dtOpenLoopControl G X P uniformCountingMeasure := by
  rw [dtOpenLoopControl_apply, integral_uniformCountingMeasure, empControlRepaired_def, neg_smul]

end EmpiricalControl

section EmpiricalHamiltonian

variable {M dx du : ℕ}
variable (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
variable (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
variable (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
variable (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
variable (β X P : Fin M → EuclideanSpace ℝ (Fin dx))

/-- Empirical $M$-particle integrated McKean--Pontryagin Hamiltonian
$\mathcal{H}_M(X, P, u; \beta) = \frac{1}{M}\sum_{i=1}^M H(X^{(i)}, P^{(i)}, u; \beta^{(i)})$. -/
def empIntegratedHamiltonian (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, dtHamiltonianDensity b G c S ψ (β i) (X i) (P i) u

/-- Definitional unfolding of `empIntegratedHamiltonian`. -/
theorem empIntegratedHamiltonian_def :
    empIntegratedHamiltonian b G c S ψ β X P = fun u ↦
      (M : ℝ)⁻¹ * ∑ i : Fin M, dtHamiltonianDensity b G c S ψ (β i) (X i) (P i) u := by
  ext u
  rw [empIntegratedHamiltonian]

@[simp, grind =]
theorem empIntegratedHamiltonian_apply (u : EuclideanSpace ℝ (Fin du)) :
    empIntegratedHamiltonian b G c S ψ β X P u =
      (M : ℝ)⁻¹ * ∑ i : Fin M, dtHamiltonianDensity b G c S ψ (β i) (X i) (P i) u := by
  rw [empIntegratedHamiltonian]

/-- Exact measure bridge: `empIntegratedHamiltonian` equals `dtIntegratedHamiltonian` integrated
against `uniformCountingMeasure`. -/
theorem empIntegratedHamiltonian_eq_dtIntegratedHamiltonian (u : EuclideanSpace ℝ (Fin du)) :
    empIntegratedHamiltonian b G c S ψ β X P u =
      dtIntegratedHamiltonian b G c S ψ β X P uniformCountingMeasure u := by
  rw [dtIntegratedHamiltonian_apply, integral_uniformCountingMeasure,
    empIntegratedHamiltonian_apply, smul_eq_mul]

end EmpiricalHamiltonian

section EmpiricalHamiltonianMinimization

variable {M dx du : ℕ} [NeZero M]
variable (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
variable (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
variable (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
variable (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
variable (β X P : Fin M → EuclideanSpace ℝ (Fin dx))

/-- **Exact quadratic completion of `empIntegratedHamiltonian`**: for `[NeZero M]`,
`empIntegratedHamiltonian ... u - empIntegratedHamiltonian ... (empControlRepaired G X P) =
  (1 / 2) ‖u - empControlRepaired G X P‖ ^ 2`. -/
theorem empIntegratedHamiltonian_sub_empControlRepaired (u : EuclideanSpace ℝ (Fin du)) :
    empIntegratedHamiltonian b G c S ψ β X P u -
        empIntegratedHamiltonian b G c S ψ β X P (empControlRepaired G X P) =
      (1 / 2 : ℝ) * ‖u - empControlRepaired G X P‖ ^ 2 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hexpand : ∀ v : EuclideanSpace ℝ (Fin du),
      empIntegratedHamiltonian b G c S ψ β X P v =
        empIntegratedHamiltonian b G c S ψ β X P 0 -
          ⟪empControlRepaired G X P, v⟫_ℝ + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    intro v
    rw [empIntegratedHamiltonian_apply, empIntegratedHamiltonian_apply]
    simp_rw [dtHamiltonianDensity_eq_zero_add_control b G c S ψ _ _ _ v]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hinner : (M : ℝ)⁻¹ * ∑ i : Fin M, ⟪Matrix.toEuclideanLin (G (X i))ᵀ (P i), v⟫_ℝ =
        -⟪empControlRepaired G X P, v⟫_ℝ := by
      rw [empControlRepaired_def, neg_smul, inner_neg_left, real_inner_smul_left, sum_inner,
        neg_neg]
    linarith [hinner, mul_inv_cancel₀ hM,
      show (M : ℝ)⁻¹ * ((M : ℝ) * ((1 / 2 : ℝ) * ‖v‖ ^ 2)) = (1 / 2 : ℝ) * ‖v‖ ^ 2 by
        field_simp [hM]]
  set uStar := empControlRepaired G X P
  rw [hexpand u, hexpand uStar, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm u uStar]
  ring

/-- Global optimality of `empControlRepaired`: for `[NeZero M]`, `empControlRepaired G X P`
globally minimizes `empIntegratedHamiltonian` over `EuclideanSpace ℝ (Fin du)`. -/
theorem empIntegratedHamiltonian_empControlRepaired_le (u : EuclideanSpace ℝ (Fin du)) :
    empIntegratedHamiltonian b G c S ψ β X P (empControlRepaired G X P) ≤
      empIntegratedHamiltonian b G c S ψ β X P u := by
  have hsub := empIntegratedHamiltonian_sub_empControlRepaired b G c S ψ β X P u
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖u - empControlRepaired G X P‖ ^ 2 := by positivity
  linarith

/-- Strict uniqueness of the empirical control minimizer: for `[NeZero M]`,
`empIntegratedHamiltonian` attains its minimum at `u` if and only if
`u = empControlRepaired G X P`. -/
theorem empIntegratedHamiltonian_eq_empControlRepaired_iff (u : EuclideanSpace ℝ (Fin du)) :
    empIntegratedHamiltonian b G c S ψ β X P u =
        empIntegratedHamiltonian b G c S ψ β X P (empControlRepaired G X P) ↔
      u = empControlRepaired G X P := by
  have hsub := empIntegratedHamiltonian_sub_empControlRepaired b G c S ψ β X P u
  constructor
  · intro heq
    have hsq : ‖u - empControlRepaired G X P‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl; rfl

/-- **Excess Hamiltonian cost of the unnegated formula `empControlPaper`**: for `[NeZero M]`,
evaluating `empIntegratedHamiltonian` at `empControlPaper G X P` exceeds the minimum value at
`empControlRepaired G X P` by `2 * ‖empControlRepaired G X P‖ ^ 2`. -/
theorem empIntegratedHamiltonian_empControlPaper_sub_repaired :
    empIntegratedHamiltonian b G c S ψ β X P (empControlPaper G X P) -
        empIntegratedHamiltonian b G c S ψ β X P (empControlRepaired G X P) =
      2 * ‖empControlRepaired G X P‖ ^ 2 := by
  rw [empIntegratedHamiltonian_sub_empControlRepaired, empControlPaper_eq_neg_empControlRepaired]
  have htwo : -empControlRepaired G X P - empControlRepaired G X P =
      (-2 : ℝ) • empControlRepaired G X P := by module
  rw [htwo, norm_smul, Real.norm_eq_abs]
  norm_num
  ring

end EmpiricalHamiltonianMinimization

/-- **Standing-assumption-compliant counterexample on the `M = 4` Lorenz-63 ensemble**: there exist
pairwise distinct four-particle states `X : Fin 4 → EuclideanSpace ℝ (Fin 3)` and co-states `P`
satisfying the Section 5.1 Lorenz-63 parameters (`S = (1 / 2) • 1`, `R = (1 / 400) • 1`,
`b = lorenz63Drift 10 28 (8 / 3)`, `G = fun _ ↦ lorenz63ControlMat`,
`c = lorenz63RunningCost 5000`, `ψ = nwCostateReg 1 X P`, and `∀ i, P i = ψ (X i)`) such
that `S` and `R` are positive definite, `c ≥ 0`, `empControlPaper` disagrees with
`dtOpenLoopControl`, and `empControlPaper` strictly increases `empIntegratedHamiltonian` above
`empControlRepaired`. -/
theorem empControl_lorenz63_sign_counterexample :
    ∃ X P : Fin 4 → EuclideanSpace ℝ (Fin 3),
      (let S : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1
       let R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 400 : ℝ) • 1
       let b := lorenz63Drift 10 28 (8 / 3)
       let G := fun _ : EuclideanSpace ℝ (Fin 3) ↦ lorenz63ControlMat
       let c := lorenz63RunningCost 5000
       let ψ := nwCostateReg 1 X P
       (S.PosDef ∧ R.PosDef ∧ Function.Injective X ∧ (∀ z, 0 ≤ c z) ∧ ∀ i, P i = ψ (X i)) ∧
         empControlPaper G X P ≠ dtOpenLoopControl G X P uniformCountingMeasure ∧
         empIntegratedHamiltonian b G c S ψ (fun _ ↦ 0) X P (empControlRepaired G X P) <
           empIntegratedHamiltonian b G c S ψ (fun _ ↦ 0) X P (empControlPaper G X P)) := by
  let X : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 ![(i : ℝ), 0, 0]
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let P : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ p₀
  refine ⟨X, P, ?_⟩
  dsimp only
  set S : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1
  set R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 400 : ℝ) • 1
  set b := lorenz63Drift 10 28 (8 / 3)
  set G := fun _ : EuclideanSpace ℝ (Fin 3) ↦ lorenz63ControlMat
  set c := lorenz63RunningCost 5000
  set ψ := nwCostateReg 1 X P
  have hS : S.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hR : R.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hX_inj : Function.Injective X := by
    intro i j hij
    have h0 : (i : ℝ) = (j : ℝ) := by simpa [X] using congrArg (fun v ↦ v 0) hij
    exact Fin.ext (Nat.cast_injective h0)
  have hc_nn : ∀ z, 0 ≤ c z := lorenz63RunningCost_nonneg (by norm_num)
  have hPψ : ∀ i, P i = ψ (X i) := fun i ↦ (nwCostateReg_const 1 X p₀ (X i)).symm
  have hGt_p₀ : ∀ x, (Matrix.toEuclideanLin (G x)ᵀ p₀) 0 = 1 := fun x ↦ by
    simp [G, p₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hpaper0 : empControlPaper G X P 0 = 1 := by
    rw [empControlPaper_apply]
    simp only [P, hGt_p₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hrep0 : empControlRepaired G X P 0 = -1 := by
    rw [empControlRepaired_apply]
    simp only [P, hGt_p₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hne : empControlPaper G X P ≠ dtOpenLoopControl G X P uniformCountingMeasure := by
    rw [← empControlRepaired_eq_dtOpenLoopControl]
    intro heq
    have h0 := congrArg (fun u ↦ u 0) heq
    rw [hpaper0, hrep0] at h0
    norm_num at h0
  have hnorm_pos : 0 < ‖empControlRepaired G X P‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
    have hc0 := congrArg (fun u ↦ u 0) h0
    rw [hrep0] at hc0
    norm_num at hc0
  have hlt : empIntegratedHamiltonian b G c S ψ (fun _ ↦ 0) X P (empControlRepaired G X P) <
      empIntegratedHamiltonian b G c S ψ (fun _ ↦ 0) X P (empControlPaper G X P) := by
    have hdiff := empIntegratedHamiltonian_empControlPaper_sub_repaired b G c S ψ (fun _ ↦ 0) X P
    linarith
  exact ⟨⟨hS, hR, hX_inj, hc_nn, hPψ⟩, hne, hlt⟩

/-! ### 3. Interacting Particle System and Forward Euler Discretization -/

section StateVelocity

variable {M dx du dy : ℕ}
variable (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
variable (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
variable (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
variable (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
variable (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
variable (yDot : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))

/-- $M$-particle state velocity
$\dot{X}^{(i)} = b(X^{(i)}) + G(X^{(i)}) U^\ast - \sum_{j=1}^M \mu^{(ij)} X^{(j)} +
  C^{xh} R^{-1}(\dot{Y}^\dagger - \frac{1}{2}(h(X^{(i)}) + m^h))$ from
`\label{eq:interacting particle formulation}`a. -/
def particleStateVel (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    EuclideanSpace ℝ (Fin dx) :=
  twinControlledDrift b G uStar (X i) -
    (∑ j : Fin M, schrodingerRateMat α S X i j • X j) +
    Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X))

/-- Definitional unfolding of `particleStateVel`. -/
theorem particleStateVel_def (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    particleStateVel b G α S Cxh R h yDot uStar X = fun i ↦
      twinControlledDrift b G uStar (X i) -
        (∑ j : Fin M, schrodingerRateMat α S X i j • X j) +
        Matrix.toEuclideanLin (Cxh * R⁻¹)
          (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X)) := by
  funext i
  rw [particleStateVel]

@[simp, grind =]
theorem particleStateVel_apply (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    particleStateVel b G α S Cxh R h yDot uStar X i =
      twinControlledDrift b G uStar (X i) -
        (∑ j : Fin M, schrodingerRateMat α S X i j • X j) +
        Matrix.toEuclideanLin (Cxh * R⁻¹)
          (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X)) := by
  rw [particleStateVel]

end StateVelocity

/-- **Exact ensemble-mean EnKBF conservation**: for `[NeZero M]`, averaging `particleStateVel`
across all `M` particles annihilates the Schr\"odinger-bridge interaction force and collapses the
centered innovation `(1 / 2)(h(X^{(i)}) + m^h)` to `m^h`. -/
theorem empMean_particleStateVel {M dx du dy : ℕ} [NeZero M]
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (yDot : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (M : ℝ)⁻¹ • ∑ i : Fin M, particleStateVel b G α S Cxh R h yDot uStar X i =
      (M : ℝ)⁻¹ • (∑ i : Fin M, twinControlledDrift b G uStar (X i)) +
        Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - empObsMeanVec h X) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp only [particleStateVel_apply]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_sum_schrodingerRateMat_smul α S X X,
    sub_zero, smul_add, ← map_sum, ← LinearMap.map_smul]
  congr 2
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hM, one_smul]
  have hobs : (M : ℝ)⁻¹ • ∑ i : Fin M, h (X i) = empObsMeanVec h X := by
    rw [empObsMeanVec_def, empMeanVec_def]
  rw [smul_comm (M : ℝ)⁻¹ (1 / 2 : ℝ), smul_add, hobs, smul_smul, inv_mul_cancel₀ hM, one_smul]
  module

section CostateVelocity

variable {M dx du dy : ℕ}
variable (γ ε : ℝ)
variable (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
variable (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
variable (c : EuclideanSpace ℝ (Fin dx) → ℝ)
variable (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
variable (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
variable (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
variable (yDot : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))

section GeneralDψ

variable (Dψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
variable (X P : Fin M → EuclideanSpace ℝ (Fin dx))

/-- $M$-particle co-state velocity $\dot{P}^{(i)}$ from
`\label{eq:interacting particle formulation}`b, parameterized by a directional Jacobian action
`Dψ` covering both exact Fréchet differentiation and directional finite differences
`nwDirectionalDiff`. -/
def particleCostateVel (i : Fin M) : EuclideanSpace ℝ (Fin dx) :=
  ε⁻¹ • (-γ • P i +
    Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) (X i))ᵀ (P i) +
    gradient c (X i) +
    (∑ j : Fin M, schrodingerRateMat α S X i j • P j) +
    (1 + ε) • Dψ (X i) (particleStateVel b G α S Cxh R h yDot uStar X i) -
    Dψ (X i) (Matrix.toEuclideanLin (Cxh * R⁻¹)
      (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X))))

/-- Definitional unfolding of `particleCostateVel`. -/
theorem particleCostateVel_def :
    particleCostateVel γ ε b G c α S Cxh R h yDot uStar Dψ X P = fun i ↦
      ε⁻¹ • (-γ • P i +
        Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) (X i))ᵀ (P i) +
        gradient c (X i) +
        (∑ j : Fin M, schrodingerRateMat α S X i j • P j) +
        (1 + ε) • Dψ (X i) (particleStateVel b G α S Cxh R h yDot uStar X i) -
        Dψ (X i) (Matrix.toEuclideanLin (Cxh * R⁻¹)
          (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X)))) := by
  funext i
  rw [particleCostateVel]

@[simp, grind =]
theorem particleCostateVel_apply (i : Fin M) :
    particleCostateVel γ ε b G c α S Cxh R h yDot uStar Dψ X P i =
      ε⁻¹ • (-γ • P i +
        Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) (X i))ᵀ (P i) +
        gradient c (X i) +
        (∑ j : Fin M, schrodingerRateMat α S X i j • P j) +
        (1 + ε) • Dψ (X i) (particleStateVel b G α S Cxh R h yDot uStar X i) -
        Dψ (X i) (Matrix.toEuclideanLin (Cxh * R⁻¹)
          (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X)))) := by
  rw [particleCostateVel]

end GeneralDψ

/-- **Finite-difference co-state velocity convergence (`Δt → 0`)**: for every particle `i : Fin M`,
replacing `nwDirectionalDiff δ Δt X P` by the exact Fréchet derivative of `nwCostateReg δ X P` is
recovered in the limit `Δt → 0` (`Δt ≠ 0`). -/
theorem tendsto_particleCostateVel_nwDirectionalDiff (δ : ℝ)
    (X P : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    Tendsto
      (fun Δt ↦ particleCostateVel γ ε b G c α S Cxh R h yDot uStar
        (nwDirectionalDiff δ Δt X P) X P i)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (particleCostateVel γ ε b G c α S Cxh R h yDot uStar
        (fun x d ↦ fderiv ℝ (nwCostateReg δ X P) x d) X P i)) := by
  have : NeZero M := ⟨i.pos.ne'⟩
  simp only [particleCostateVel_apply]
  have ht1 := tendsto_nwDirectionalDiff_nhdsWithin_zero δ X P (X i)
    (particleStateVel b G α S Cxh R h yDot uStar X i)
  have ht2 := tendsto_nwDirectionalDiff_nhdsWithin_zero δ X P (X i)
    (Matrix.toEuclideanLin (Cxh * R⁻¹) (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X)))
  exact ((tendsto_const_nhds.add (ht1.const_smul (1 + ε))).sub ht2).const_smul ε⁻¹

/-- Ensemble-wide convergence of `particleCostateVel` under `nwDirectionalDiff` as `Δt → 0`. -/
theorem tendsto_particleCostateVel_nwDirectionalDiff_pi (δ : ℝ)
    (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    Tendsto
      (fun Δt ↦ particleCostateVel γ ε b G c α S Cxh R h yDot uStar
        (nwDirectionalDiff δ Δt X P) X P)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (particleCostateVel γ ε b G c α S Cxh R h yDot uStar
        (fun x d ↦ fderiv ℝ (nwCostateReg δ X P) x d) X P)) :=
  tendsto_pi_nhds.mpr fun i ↦
    tendsto_particleCostateVel_nwDirectionalDiff γ ε b G c α S Cxh R h yDot uStar δ X P i

end CostateVelocity

/-- Cleared-timescale co-state equation `ε • particleCostateVel ...` when `ε ≠ 0`. -/
theorem smul_particleCostateVel_of_ne_zero {M dx du dy : ℕ} {ε : ℝ} (hε : ε ≠ 0) (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (Cxh : Matrix (Fin dx) (Fin dy) ℝ) (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (yDot : EuclideanSpace ℝ (Fin dy)) (uStar : EuclideanSpace ℝ (Fin du))
    (Dψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (X P : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    ε • particleCostateVel γ ε b G c α S Cxh R h yDot uStar Dψ X P i =
      -γ • P i +
        Matrix.toEuclideanLin (euclideanJacobianMat (twinControlledDrift b G uStar) (X i))ᵀ (P i) +
        gradient c (X i) +
        (∑ j : Fin M, schrodingerRateMat α S X i j • P j) +
        (1 + ε) • Dψ (X i) (particleStateVel b G α S Cxh R h yDot uStar X i) -
        Dψ (X i) (Matrix.toEuclideanLin (Cxh * R⁻¹)
          (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X))) := by
  rw [particleCostateVel_apply, smul_inv_smul₀ hε]

section ForwardEulerAndBistochastic

variable {M dx du dy : ℕ}

section JointVelocity

variable (γ ε : ℝ)
variable (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
variable (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
variable (c : EuclideanSpace ℝ (Fin dx) → ℝ)
variable (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
variable (CxhFn : (Fin M → EuclideanSpace ℝ (Fin dx)) → Matrix (Fin dx) (Fin dy) ℝ)
variable (R : Matrix (Fin dy) (Fin dy) ℝ)
variable (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
variable (yDot : EuclideanSpace ℝ (Fin dy))
variable (uStarFn : (Fin M → EuclideanSpace ℝ (Fin dx)) →
  (Fin M → EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin du))
variable (DψFn : (Fin M → EuclideanSpace ℝ (Fin dx)) →
  (Fin M → EuclideanSpace ℝ (Fin dx)) →
  EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))

/-- Coupled $2 M d_x$-dimensional state-costate vector field on
`(Fin M → EuclideanSpace ℝ (Fin dx)) × (Fin M → EuclideanSpace ℝ (Fin dx))`. -/
def particleJointVel
    (Z : (Fin M → EuclideanSpace ℝ (Fin dx)) × (Fin M → EuclideanSpace ℝ (Fin dx))) :
    (Fin M → EuclideanSpace ℝ (Fin dx)) × (Fin M → EuclideanSpace ℝ (Fin dx)) :=
  (particleStateVel b G α S (CxhFn Z.1) R h yDot (uStarFn Z.1 Z.2) Z.1,
   particleCostateVel γ ε b G c α S (CxhFn Z.1) R h yDot (uStarFn Z.1 Z.2) (DψFn Z.1 Z.2) Z.1 Z.2)

/-- Definitional unfolding of `particleJointVel`. -/
theorem particleJointVel_def :
    particleJointVel γ ε b G c α S CxhFn R h yDot uStarFn DψFn = fun Z ↦
      (particleStateVel b G α S (CxhFn Z.1) R h yDot (uStarFn Z.1 Z.2) Z.1,
       particleCostateVel γ ε b G c α S (CxhFn Z.1) R h yDot (uStarFn Z.1 Z.2)
         (DψFn Z.1 Z.2) Z.1 Z.2) := by
  funext Z
  rw [particleJointVel]

@[simp, grind =]
theorem particleJointVel_apply
    (Z : (Fin M → EuclideanSpace ℝ (Fin dx)) × (Fin M → EuclideanSpace ℝ (Fin dx))) :
    particleJointVel γ ε b G c α S CxhFn R h yDot uStarFn DψFn Z =
      (particleStateVel b G α S (CxhFn Z.1) R h yDot (uStarFn Z.1 Z.2) Z.1,
       particleCostateVel γ ε b G c α S (CxhFn Z.1) R h yDot (uStarFn Z.1 Z.2)
         (DψFn Z.1 Z.2) Z.1 Z.2) := by
  rw [particleJointVel]

end JointVelocity

section EulerStep

variable (Δt γ ε : ℝ)
variable (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
variable (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
variable (c : EuclideanSpace ℝ (Fin dx) → ℝ)
variable (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
variable (CxhFn : (Fin M → EuclideanSpace ℝ (Fin dx)) → Matrix (Fin dx) (Fin dy) ℝ)
variable (R : Matrix (Fin dy) (Fin dy) ℝ)
variable (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
variable (yDot : EuclideanSpace ℝ (Fin dy))
variable (uStarFn : (Fin M → EuclideanSpace ℝ (Fin dx)) →
  (Fin M → EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin du))
variable (DψFn : (Fin M → EuclideanSpace ℝ (Fin dx)) →
  (Fin M → EuclideanSpace ℝ (Fin dx)) →
  EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))

/-- Fully discretized forward Euler step `forwardEulerStep (particleJointVel ...) Δt Z` advancing
the joint state-costate particle digital twin by step size `Δt`. -/
def particleJointEulerStep
    (Z : (Fin M → EuclideanSpace ℝ (Fin dx)) × (Fin M → EuclideanSpace ℝ (Fin dx))) :
    (Fin M → EuclideanSpace ℝ (Fin dx)) × (Fin M → EuclideanSpace ℝ (Fin dx)) :=
  forwardEulerStep (particleJointVel γ ε b G c α S CxhFn R h yDot uStarFn DψFn) Δt Z

/-- Definitional unfolding of `particleJointEulerStep`. -/
theorem particleJointEulerStep_def :
    particleJointEulerStep Δt γ ε b G c α S CxhFn R h yDot uStarFn DψFn =
      forwardEulerStep (particleJointVel γ ε b G c α S CxhFn R h yDot uStarFn DψFn) Δt := by
  funext Z
  rw [particleJointEulerStep]

@[simp, grind =]
theorem particleJointEulerStep_apply
    (Z : (Fin M → EuclideanSpace ℝ (Fin dx)) × (Fin M → EuclideanSpace ℝ (Fin dx))) :
    particleJointEulerStep Δt γ ε b G c α S CxhFn R h yDot uStarFn DψFn Z =
      (Z.1 + Δt • particleStateVel b G α S (CxhFn Z.1) R h yDot (uStarFn Z.1 Z.2) Z.1,
       Z.2 + Δt • particleCostateVel γ ε b G c α S (CxhFn Z.1) R h yDot (uStarFn Z.1 Z.2)
         (DψFn Z.1 Z.2) Z.1 Z.2) := by
  rw [particleJointEulerStep_def, forwardEulerStep_apply, particleJointVel_apply]
  rfl

end EulerStep

private lemma smul_sum_schrodingerRateMat_eq {Δt : ℝ} (hΔt : Δt ≠ 0)
    (S : Matrix (Fin dx) (Fin dx) ℝ) (X Z : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    Δt • (∑ j : Fin M, schrodingerRateMat Δt S X i j • Z j) =
      (∑ j : Fin M, schrodingerBistochasticMat Δt S X i j • Z j) - Z i := by
  rw [Finset.smul_sum]
  have hterm : ∀ j : Fin M,
      Δt • (schrodingerRateMat Δt S X i j • Z j) =
        schrodingerBistochasticMat Δt S X i j • Z j -
          (if i = j then (1 : ℝ) else 0) • Z j := by
    intro j
    rw [schrodingerRateMat_apply, smul_smul, mul_inv_cancel_left₀ hΔt, sub_smul]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  congr 1
  simp [ite_smul]

/-- **$\alpha = \Delta t$ forward Euler bistochastic co-state cancellation**: when `Δt ≠ 0` and
`α = Δt`, the Kronecker delta in `schrodingerRateMat` cancels `P i` in the diffusive forward Euler
step, leaving an exact doubly stochastic convex combination of `P`. -/
theorem euler_costate_diffusive_eq_bistochastic {Δt : ℝ} (hΔt : Δt ≠ 0)
    (S : Matrix (Fin dx) (Fin dx) ℝ) (X P : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    P i + Δt • (∑ j : Fin M, schrodingerRateMat Δt S X i j • P j) =
      ∑ j : Fin M, schrodingerBistochasticMat Δt S X i j • P j := by
  rw [smul_sum_schrodingerRateMat_eq hΔt S X P i, add_sub_cancel]

/-- Uniform Euclidean norm stability of the bistochastic co-state average: if `∀ j, ‖P j‖ ≤ B`,
then `‖∑ j, schrodingerBistochasticMat α S X i j • P j‖ ≤ B`. -/
theorem norm_bistochastic_costate_avg_le (α : ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (X P : Fin M → EuclideanSpace ℝ (Fin dx)) {B : ℝ} (hP : ∀ j, ‖P j‖ ≤ B) (i : Fin M) :
    ‖∑ j : Fin M, schrodingerBistochasticMat α S X i j • P j‖ ≤ B := by
  have hds := isDoublyStochastic_schrodingerBistochasticMat α S X
  calc ‖∑ j : Fin M, schrodingerBistochasticMat α S X i j • P j‖
      ≤ ∑ j : Fin M, ‖schrodingerBistochasticMat α S X i j • P j‖ := norm_sum_le _ _
    _ = ∑ j : Fin M, schrodingerBistochasticMat α S X i j * ‖P j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hds.nonneg i j)]
    _ ≤ ∑ j : Fin M, schrodingerBistochasticMat α S X i j * B :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hP j) (hds.nonneg i j)
    _ = (∑ j : Fin M, schrodingerBistochasticMat α S X i j) * B := (Finset.sum_mul _ _ B).symm
    _ = B := by rw [hds.rowSum_eq_one i, one_mul]

/-- **$\alpha = \Delta t$ forward Euler repulsive state update**: when `Δt ≠ 0` and `α = Δt`, the
diffusive state step `X i - Δt • ∑ j, μ_{ij} X_j` equals `(2 : ℝ) • X i` minus the bistochastic
average `∑ j, schrodingerBistochasticMat Δt S X i j • X j`. -/
theorem euler_state_diffusive_eq_two_smul_sub_bistochastic {Δt : ℝ} (hΔt : Δt ≠ 0)
    (S : Matrix (Fin dx) (Fin dx) ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    X i - Δt • (∑ j : Fin M, schrodingerRateMat Δt S X i j • X j) =
      (2 : ℝ) • X i - ∑ j : Fin M, schrodingerBistochasticMat Δt S X i j • X j := by
  rw [smul_sum_schrodingerRateMat_eq hΔt S X X i]
  module

/-- Full state component of `particleJointEulerStep` at `α = Δt` (`Δt ≠ 0`), expressing the
Schr\"odinger-bridge interaction via `(2 : ℝ) • X i - ∑ j, B_{ij} • X j`. -/
theorem particleJointEulerStep_state_alpha_eq_dt {Δt : ℝ} (hΔt : Δt ≠ 0) (γ ε : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (CxhFn : (Fin M → EuclideanSpace ℝ (Fin dx)) → Matrix (Fin dx) (Fin dy) ℝ)
    (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (yDot : EuclideanSpace ℝ (Fin dy))
    (uStarFn : (Fin M → EuclideanSpace ℝ (Fin dx)) →
      (Fin M → EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin du))
    (DψFn : (Fin M → EuclideanSpace ℝ (Fin dx)) →
      (Fin M → EuclideanSpace ℝ (Fin dx)) →
      EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (X P : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    (particleJointEulerStep Δt γ ε b G c Δt S CxhFn R h yDot uStarFn DψFn (X, P)).1 i =
      ((2 : ℝ) • X i - ∑ j : Fin M, schrodingerBistochasticMat Δt S X i j • X j) +
        Δt • (twinControlledDrift b G (uStarFn X P) (X i) +
          Matrix.toEuclideanLin (CxhFn X * R⁻¹)
            (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X))) := by
  rw [particleJointEulerStep_apply]
  dsimp only
  rw [Pi.add_apply, Pi.smul_apply, particleStateVel_apply]
  have hrep := euler_state_diffusive_eq_two_smul_sub_bistochastic hΔt S X i
  calc X i + Δt • (twinControlledDrift b G (uStarFn X P) (X i) -
        (∑ j : Fin M, schrodingerRateMat Δt S X i j • X j) +
        Matrix.toEuclideanLin (CxhFn X * R⁻¹)
          (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X)))
      = (X i - Δt • ∑ j : Fin M, schrodingerRateMat Δt S X i j • X j) +
          Δt • (twinControlledDrift b G (uStarFn X P) (X i) +
            Matrix.toEuclideanLin (CxhFn X * R⁻¹)
              (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X))) := by module
    _ = ((2 : ℝ) • X i - ∑ j : Fin M, schrodingerBistochasticMat Δt S X i j • X j) +
          Δt • (twinControlledDrift b G (uStarFn X P) (X i) +
            Matrix.toEuclideanLin (CxhFn X * R⁻¹)
              (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X))) := by rw [hrep]

/-- Full co-state component of `particleJointEulerStep` at `ε = 1` and `α = Δt` (`Δt ≠ 0`),
replacing `P i + Δt • ∑ j, μ_{ij} P_j` by the doubly stochastic convex combination
`∑ j, schrodingerBistochasticMat Δt S X i j • P j`. -/
theorem particleJointEulerStep_costate_alpha_eq_dt {Δt : ℝ} (hΔt : Δt ≠ 0) (γ : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (CxhFn : (Fin M → EuclideanSpace ℝ (Fin dx)) → Matrix (Fin dx) (Fin dy) ℝ)
    (R : Matrix (Fin dy) (Fin dy) ℝ)
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (yDot : EuclideanSpace ℝ (Fin dy))
    (uStarFn : (Fin M → EuclideanSpace ℝ (Fin dx)) →
      (Fin M → EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin du))
    (DψFn : (Fin M → EuclideanSpace ℝ (Fin dx)) →
      (Fin M → EuclideanSpace ℝ (Fin dx)) →
      EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (X P : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    (particleJointEulerStep Δt γ 1 b G c Δt S CxhFn R h yDot uStarFn DψFn (X, P)).2 i =
      (∑ j : Fin M, schrodingerBistochasticMat Δt S X i j • P j) +
        Δt • (-γ • P i +
          Matrix.toEuclideanLin
            (euclideanJacobianMat (twinControlledDrift b G (uStarFn X P)) (X i))ᵀ (P i) +
          gradient c (X i) +
          (2 : ℝ) • DψFn X P (X i)
            (particleStateVel b G Δt S (CxhFn X) R h yDot (uStarFn X P) X i) -
          DψFn X P (X i) (Matrix.toEuclideanLin (CxhFn X * R⁻¹)
            (yDot - (1 / 2 : ℝ) • (h (X i) + empObsMeanVec h X)))) := by
  rw [particleJointEulerStep_apply]
  dsimp only
  rw [Pi.add_apply, Pi.smul_apply, particleCostateVel_apply, inv_one, one_smul]
  have hbis := euler_costate_diffusive_eq_bistochastic hΔt S X P i
  have htwo : (1 + (1 : ℝ)) = 2 := by norm_num
  rw [htwo, ← hbis]
  module

end ForwardEulerAndBistochastic

/-! ### 4. Concrete Joint Instantiations on Both Section 5 Benchmarks -/

section BenchmarkInstantiations

/-- Clamped empirical open-loop scalar control on `[-uMax, uMax]` for the Section 5.1 Lorenz-63
digital twin. -/
def lorenz63DigitalTwinControl {M : ℕ} (uMax : ℝ)
    (X P : Fin M → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 1) :=
  clampedControl1D uMax
    (empControlRepaired (fun _ ↦ lorenz63ControlMat) X P)

/-- Definitional unfolding of `lorenz63DigitalTwinControl`. -/
theorem lorenz63DigitalTwinControl_def {M : ℕ} (uMax : ℝ)
    (X P : Fin M → EuclideanSpace ℝ (Fin 3)) :
    lorenz63DigitalTwinControl uMax X P =
      clampedControl1D uMax
        (empControlRepaired (fun _ ↦ lorenz63ControlMat) X P) := by
  rw [lorenz63DigitalTwinControl]

@[simp, grind =]
theorem lorenz63DigitalTwinControl_apply {M : ℕ} (uMax : ℝ)
    (X P : Fin M → EuclideanSpace ℝ (Fin 3)) (j : Fin 1) :
    lorenz63DigitalTwinControl uMax X P j =
      max (-uMax)
        (min uMax (empControlRepaired (fun _ ↦ lorenz63ControlMat) X P 0)) := by
  rw [lorenz63DigitalTwinControl_def, clampedControl1D_apply]

/-- $M$-particle state velocity of the Section 5.1 controlled Lorenz-63 digital twin
(`σ_L = 10`, `r = 28`, `b_L = 8 / 3`, `α = 1 / 10`, `S = (1 / 2) • 1`, `σ_inf = 1 / 5`,
`R = (1 / 400) • 1`, `H = lorenz63ObsMat`). -/
def lorenz63DigitalTwinStateVel {M : ℕ} (uMax : ℝ) (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin M) : EuclideanSpace ℝ (Fin 3) :=
  particleStateVel (lorenz63Drift 10 28 (8 / 3)) (fun _ ↦ lorenz63ControlMat)
    (1 / 10 : ℝ) ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (inflatedStateCovMat (1 / 5 : ℝ) X * lorenz63ObsMatᵀ)
    ((1 / 400 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun x ↦ Matrix.toEuclideanLin lorenz63ObsMat x)
    yDot (lorenz63DigitalTwinControl uMax X P) X i

/-- Definitional unfolding of `lorenz63DigitalTwinStateVel`. -/
theorem lorenz63DigitalTwinStateVel_def {M : ℕ} (uMax : ℝ) (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin M → EuclideanSpace ℝ (Fin 3)) :
    lorenz63DigitalTwinStateVel uMax yDot X P =
      particleStateVel (lorenz63Drift 10 28 (8 / 3))
        (fun _ ↦ lorenz63ControlMat) (1 / 10 : ℝ)
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (inflatedStateCovMat (1 / 5 : ℝ) X * lorenz63ObsMatᵀ)
        ((1 / 400 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun x ↦ Matrix.toEuclideanLin lorenz63ObsMat x)
        yDot (lorenz63DigitalTwinControl uMax X P) X := by
  funext i
  rw [lorenz63DigitalTwinStateVel]

@[simp, grind =]
theorem lorenz63DigitalTwinStateVel_apply {M : ℕ} (uMax : ℝ) (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin M) :
    lorenz63DigitalTwinStateVel uMax yDot X P i =
      particleStateVel (lorenz63Drift 10 28 (8 / 3))
        (fun _ ↦ lorenz63ControlMat) (1 / 10 : ℝ)
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (inflatedStateCovMat (1 / 5 : ℝ) X * lorenz63ObsMatᵀ)
        ((1 / 400 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun x ↦ Matrix.toEuclideanLin lorenz63ObsMat x)
        yDot (lorenz63DigitalTwinControl uMax X P) X i := by
  rw [lorenz63DigitalTwinStateVel]

/-- $M$-particle co-state velocity of the Section 5.1 controlled Lorenz-63 digital twin
(`γ = 10`, `ε = 1`, `ρ = 5000`, `α = 1 / 10`, `δ = 1`, `σ_inf = 1 / 5`, `S = (1 / 2) • 1`,
`R = (1 / 400) • 1`, directional step `Δt`). -/
def lorenz63DigitalTwinCostateVel {M : ℕ} (Δt uMax : ℝ) (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin M) : EuclideanSpace ℝ (Fin 3) :=
  particleCostateVel 10 1 (lorenz63Drift 10 28 (8 / 3))
    (fun _ ↦ lorenz63ControlMat) (lorenz63RunningCost 5000)
    (1 / 10 : ℝ) ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (inflatedStateCovMat (1 / 5 : ℝ) X * lorenz63ObsMatᵀ)
    ((1 / 400 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun x ↦ Matrix.toEuclideanLin lorenz63ObsMat x)
    yDot (lorenz63DigitalTwinControl uMax X P) (nwDirectionalDiff 1 Δt X P) X P i

/-- Definitional unfolding of `lorenz63DigitalTwinCostateVel`. -/
theorem lorenz63DigitalTwinCostateVel_def {M : ℕ} (Δt uMax : ℝ)
    (yDot : EuclideanSpace ℝ (Fin 1)) (X P : Fin M → EuclideanSpace ℝ (Fin 3)) :
    lorenz63DigitalTwinCostateVel Δt uMax yDot X P =
      particleCostateVel 10 1 (lorenz63Drift 10 28 (8 / 3))
        (fun _ ↦ lorenz63ControlMat) (lorenz63RunningCost 5000)
        (1 / 10 : ℝ) ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (inflatedStateCovMat (1 / 5 : ℝ) X * lorenz63ObsMatᵀ)
        ((1 / 400 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun x ↦ Matrix.toEuclideanLin lorenz63ObsMat x)
        yDot (lorenz63DigitalTwinControl uMax X P) (nwDirectionalDiff 1 Δt X P) X P := by
  funext i
  rw [lorenz63DigitalTwinCostateVel]

@[simp, grind =]
theorem lorenz63DigitalTwinCostateVel_apply {M : ℕ} (Δt uMax : ℝ)
    (yDot : EuclideanSpace ℝ (Fin 1)) (X P : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin M) :
    lorenz63DigitalTwinCostateVel Δt uMax yDot X P i =
      particleCostateVel 10 1 (lorenz63Drift 10 28 (8 / 3))
        (fun _ ↦ lorenz63ControlMat) (lorenz63RunningCost 5000)
        (1 / 10 : ℝ) ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (inflatedStateCovMat (1 / 5 : ℝ) X * lorenz63ObsMatᵀ)
        ((1 / 400 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun x ↦ Matrix.toEuclideanLin lorenz63ObsMat x)
        yDot (lorenz63DigitalTwinControl uMax X P) (nwDirectionalDiff 1 Δt X P) X P i := by
  rw [lorenz63DigitalTwinCostateVel]

/-- **Joint structural properties of the Section 5.1 Lorenz-63 digital twin (`[NeZero M]`)**:
simultaneously verifies positive definiteness of `S`, `R`, and `inflatedStateCovMat (1 / 5) X`,
doubly stochastic Sinkhorn coupling at `α = 1 / 10`, Nadaraya--Watson denominator positivity at
`δ = 1`, clamped control saturation `‖uStar‖ ≤ uMax`, and the exact ensemble-mean EnKBF update
law. -/
theorem lorenz63DigitalTwin_joint_properties {M : ℕ} [NeZero M] {uMax : ℝ} (huMax : 0 ≤ uMax)
    (yDot : EuclideanSpace ℝ (Fin 1)) (X P : Fin M → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (let S : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1
     let R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 400 : ℝ) • 1
     let H := lorenz63ObsMat
     let uStar := lorenz63DigitalTwinControl uMax X P
     S.PosDef ∧ R.PosDef ∧ (inflatedStateCovMat (1 / 5 : ℝ) X).PosDef ∧
       (schrodingerBistochasticMat (1 / 10 : ℝ) S X).IsDoublyStochastic ∧
       0 < nwCostateDenom 1 X x ∧
       ‖uStar‖ ≤ uMax ∧
       (M : ℝ)⁻¹ • ∑ i : Fin M, lorenz63DigitalTwinStateVel uMax yDot X P i =
         (M : ℝ)⁻¹ • (∑ i : Fin M, lorenz63ControlledDrift 10 28 (8 / 3) (X i) uStar) +
           Matrix.toEuclideanLin ((inflatedStateCovMat (1 / 5 : ℝ) X * Hᵀ) * R⁻¹)
             (yDot - empObsMeanVec (fun z ↦ Matrix.toEuclideanLin H z) X)) := by
  dsimp only
  refine ⟨Matrix.PosDef.one.smul (by norm_num),
    Matrix.PosDef.one.smul (by norm_num),
    posDef_inflatedStateCovMat (by norm_num) X,
    isDoublyStochastic_schrodingerBistochasticMat (1 / 10 : ℝ) _ X,
    nwCostateDenom_pos 1 X x,
    by rw [lorenz63DigitalTwinControl_def]; exact norm_clampedControl1D_le huMax _,
    ?_⟩
  simp_rw [lorenz63DigitalTwinStateVel_apply]
  rw [empMean_particleStateVel]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [twinControlledDrift_apply, lorenz63ControlledDrift_def]

/-- Specialization of `lorenz63DigitalTwin_joint_properties` to the `M = 100` particle ensemble of
Section 5.1 across both saturation regimes `uMax = 50` (left panels of Figures 1--3) and
`uMax = 100` (right panels of Figures 1--3). -/
theorem lorenz63DigitalTwin_M100_properties
    (yDot : EuclideanSpace ℝ (Fin 1)) (X P : Fin 100 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (let S : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1
     let R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 400 : ℝ) • 1
     let H := lorenz63ObsMat
     let u50 := lorenz63DigitalTwinControl 50 X P
     let u100 := lorenz63DigitalTwinControl 100 X P
     S.PosDef ∧ R.PosDef ∧ (inflatedStateCovMat (1 / 5 : ℝ) X).PosDef ∧
       (schrodingerBistochasticMat (1 / 10 : ℝ) S X).IsDoublyStochastic ∧
       0 < nwCostateDenom 1 X x ∧
       ‖u50‖ ≤ 50 ∧ ‖u100‖ ≤ 100 ∧
       (100 : ℝ)⁻¹ • ∑ i : Fin 100, lorenz63DigitalTwinStateVel 100 yDot X P i =
         (100 : ℝ)⁻¹ •
             (∑ i : Fin 100, lorenz63ControlledDrift 10 28 (8 / 3) (X i) u100) +
           Matrix.toEuclideanLin ((inflatedStateCovMat (1 / 5 : ℝ) X * Hᵀ) * R⁻¹)
             (yDot - empObsMeanVec (fun z ↦ Matrix.toEuclideanLin H z) X)) := by
  have h50 := lorenz63DigitalTwin_joint_properties (M := 100) (uMax := 50) (by norm_num) yDot X P x
  have h100 := lorenz63DigitalTwin_joint_properties (M := 100) (uMax := 100) (by norm_num) yDot X
    P x
  dsimp only at h50 h100 ⊢
  exact ⟨h100.1, h100.2.1, h100.2.2.1, h100.2.2.2.1, h100.2.2.2.2.1, h50.2.2.2.2.2.1,
    h100.2.2.2.2.2.1, by simpa using h100.2.2.2.2.2.2⟩

/-- Specialization of `lorenz63DigitalTwin_joint_properties` to the `M = 4` small-ensemble
experiment of Section 5.1 (Figures 4--6), contrasted with universal singularity of any `M = 3`
uninflated empirical state covariance on `ℝ³`. -/
theorem lorenz63DigitalTwin_M4_properties {uMax : ℝ} (huMax : 0 ≤ uMax)
    (yDot : EuclideanSpace ℝ (Fin 1)) (X P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (X₃ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    (let S : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1
     let R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 400 : ℝ) • 1
     let H := lorenz63ObsMat
     let uStar := lorenz63DigitalTwinControl uMax X P
     S.PosDef ∧ R.PosDef ∧ (inflatedStateCovMat (1 / 5 : ℝ) X).PosDef ∧
       (empStateCovMat X₃).det = 0 ∧ ¬ (empStateCovMat X₃).PosDef ∧
       (schrodingerBistochasticMat (1 / 10 : ℝ) S X).IsDoublyStochastic ∧
       0 < nwCostateDenom 1 X x ∧
       ‖uStar‖ ≤ uMax ∧
       (4 : ℝ)⁻¹ • ∑ i : Fin 4, lorenz63DigitalTwinStateVel uMax yDot X P i =
         (4 : ℝ)⁻¹ • (∑ i : Fin 4, lorenz63ControlledDrift 10 28 (8 / 3) (X i) uStar) +
           Matrix.toEuclideanLin ((inflatedStateCovMat (1 / 5 : ℝ) X * Hᵀ) * R⁻¹)
             (yDot - empObsMeanVec (fun z ↦ Matrix.toEuclideanLin H z) X)) := by
  have h4 := lorenz63DigitalTwin_joint_properties (M := 4) huMax yDot X P x
  dsimp only at h4 ⊢
  exact ⟨h4.1, h4.2.1, h4.2.2.1,
    det_empStateCovMat_eq_zero_of_le (by norm_num) le_rfl X₃,
    not_posDef_empStateCovMat_of_le (by norm_num) le_rfl X₃,
    h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1, by simpa using h4.2.2.2.2.2.2⟩

/-- $M$-particle state velocity of the Section 5.2 controlled damped inverted pendulum digital twin
(`σ_p = 2`, `α = Δt = 1 / 1000`, `S = (1 / 10) • 1`, `σ_inf = 2 / 1000`, `R = (1 / 100) • 1`,
`H = pendulumObsMat`, position-dependent `pendulumControlMat`). -/
def pendulumDigitalTwinStateVel {M : ℕ} (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin M → EuclideanSpace ℝ (Fin 2)) (i : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  particleStateVel (pendulumDrift 2) pendulumControlMat (1 / 1000 : ℝ)
    ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (inflatedStateCovMat (2 / 1000 : ℝ) X * pendulumObsMatᵀ)
    ((1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun x ↦ Matrix.toEuclideanLin pendulumObsMat x)
    yDot (empControlRepaired pendulumControlMat X P) X i

/-- Definitional unfolding of `pendulumDigitalTwinStateVel`. -/
theorem pendulumDigitalTwinStateVel_def {M : ℕ} (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin M → EuclideanSpace ℝ (Fin 2)) :
    pendulumDigitalTwinStateVel yDot X P =
      particleStateVel (pendulumDrift 2) pendulumControlMat (1 / 1000 : ℝ)
        ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (inflatedStateCovMat (2 / 1000 : ℝ) X * pendulumObsMatᵀ)
        ((1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun x ↦ Matrix.toEuclideanLin pendulumObsMat x)
        yDot (empControlRepaired pendulumControlMat X P) X := by
  funext i
  rw [pendulumDigitalTwinStateVel]

@[simp, grind =]
theorem pendulumDigitalTwinStateVel_apply {M : ℕ} (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin M → EuclideanSpace ℝ (Fin 2)) (i : Fin M) :
    pendulumDigitalTwinStateVel yDot X P i =
      particleStateVel (pendulumDrift 2) pendulumControlMat (1 / 1000 : ℝ)
        ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (inflatedStateCovMat (2 / 1000 : ℝ) X * pendulumObsMatᵀ)
        ((1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun x ↦ Matrix.toEuclideanLin pendulumObsMat x)
        yDot (empControlRepaired pendulumControlMat X P) X i := by
  rw [pendulumDigitalTwinStateVel]

/-- $M$-particle co-state velocity of the Section 5.2 controlled damped inverted pendulum digital
twin (`γ = 1`, `ε = 1`, `ρ = 500`, `δ = 1 / 10`, `α = Δt = 1 / 1000`, `σ_inf = 2 / 1000`,
`S = (1 / 10) • 1`, `R = (1 / 100) • 1`). -/
def pendulumDigitalTwinCostateVel {M : ℕ} (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin M → EuclideanSpace ℝ (Fin 2)) (i : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  particleCostateVel 1 1 (pendulumDrift 2) pendulumControlMat
    (pendulumRunningCost 500) (1 / 1000 : ℝ)
    ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (inflatedStateCovMat (2 / 1000 : ℝ) X * pendulumObsMatᵀ)
    ((1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun x ↦ Matrix.toEuclideanLin pendulumObsMat x)
    yDot (empControlRepaired pendulumControlMat X P)
    (nwDirectionalDiff (1 / 10 : ℝ) (1 / 1000 : ℝ) X P) X P i

/-- Definitional unfolding of `pendulumDigitalTwinCostateVel`. -/
theorem pendulumDigitalTwinCostateVel_def {M : ℕ} (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin M → EuclideanSpace ℝ (Fin 2)) :
    pendulumDigitalTwinCostateVel yDot X P =
      particleCostateVel 1 1 (pendulumDrift 2) pendulumControlMat
        (pendulumRunningCost 500) (1 / 1000 : ℝ)
        ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (inflatedStateCovMat (2 / 1000 : ℝ) X * pendulumObsMatᵀ)
        ((1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun x ↦ Matrix.toEuclideanLin pendulumObsMat x)
        yDot (empControlRepaired pendulumControlMat X P)
        (nwDirectionalDiff (1 / 10 : ℝ) (1 / 1000 : ℝ) X P) X P := by
  funext i
  rw [pendulumDigitalTwinCostateVel]

@[simp, grind =]
theorem pendulumDigitalTwinCostateVel_apply {M : ℕ} (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin M → EuclideanSpace ℝ (Fin 2)) (i : Fin M) :
    pendulumDigitalTwinCostateVel yDot X P i =
      particleCostateVel 1 1 (pendulumDrift 2) pendulumControlMat
        (pendulumRunningCost 500) (1 / 1000 : ℝ)
        ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (inflatedStateCovMat (2 / 1000 : ℝ) X * pendulumObsMatᵀ)
        ((1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun x ↦ Matrix.toEuclideanLin pendulumObsMat x)
        yDot (empControlRepaired pendulumControlMat X P)
        (nwDirectionalDiff (1 / 10 : ℝ) (1 / 1000 : ℝ) X P) X P i := by
  rw [pendulumDigitalTwinCostateVel]

/-- **Joint structural properties of the Section 5.2 inverted pendulum digital twin (`M = 3`)**:
simultaneously establishes positive definiteness of `S = (1 / 10) • 1`, `R = (1 / 100) • 1`, and
`inflatedStateCovMat (2 / 1000) X`, doubly stochastic coupling at `α = Δt = 1 / 1000`,
Nadaraya--Watson denominator positivity at `δ = 1 / 10`, exact three-particle ensemble-mean EnKBF
conservation, and the `α = Δt = 1 / 1000` forward Euler bistochastic co-state averaging identity
with uniform norm bound. -/
theorem pendulumDigitalTwin_joint_properties (yDot : EuclideanSpace ℝ (Fin 1))
    (X P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (B : ℝ) :
    (let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1
     let R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 100 : ℝ) • 1
     let H := pendulumObsMat
     let uStar := empControlRepaired pendulumControlMat X P
     S.PosDef ∧ R.PosDef ∧ (inflatedStateCovMat (2 / 1000 : ℝ) X).PosDef ∧
       (schrodingerBistochasticMat (1 / 1000 : ℝ) S X).IsDoublyStochastic ∧
       0 < nwCostateDenom (1 / 10 : ℝ) X x ∧
       (3 : ℝ)⁻¹ • ∑ i : Fin 3, pendulumDigitalTwinStateVel yDot X P i =
         (3 : ℝ)⁻¹ • (∑ i : Fin 3, pendulumControlledDrift 2 (X i) uStar) +
           Matrix.toEuclideanLin ((inflatedStateCovMat (2 / 1000 : ℝ) X * Hᵀ) * R⁻¹)
             (yDot - empObsMeanVec (fun z ↦ Matrix.toEuclideanLin H z) X) ∧
       (∀ i : Fin 3,
         P i + (1 / 1000 : ℝ) •
             (∑ j : Fin 3, schrodingerRateMat (1 / 1000 : ℝ) S X i j • P j) =
           ∑ j : Fin 3, schrodingerBistochasticMat (1 / 1000 : ℝ) S X i j • P j) ∧
       ((∀ j : Fin 3, ‖P j‖ ≤ B) → ∀ i : Fin 3,
         ‖∑ j : Fin 3, schrodingerBistochasticMat (1 / 1000 : ℝ) S X i j • P j‖ ≤ B)) := by
  dsimp only
  refine ⟨Matrix.PosDef.one.smul (by norm_num),
    Matrix.PosDef.one.smul (by norm_num),
    posDef_inflatedStateCovMat (by norm_num) X,
    isDoublyStochastic_schrodingerBistochasticMat (1 / 1000 : ℝ) _ X,
    nwCostateDenom_pos (1 / 10 : ℝ) X x,
    ?_,
    fun i ↦ euler_costate_diffusive_eq_bistochastic (by norm_num) _ X P i,
    fun hP i ↦ norm_bistochastic_costate_avg_le (1 / 1000 : ℝ) _ X P hP i⟩
  have hmean := empMean_particleStateVel
    (pendulumDrift 2) pendulumControlMat (1 / 1000 : ℝ)
    ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (inflatedStateCovMat (2 / 1000 : ℝ) X * pendulumObsMatᵀ)
    ((1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun z ↦ Matrix.toEuclideanLin pendulumObsMat z)
    yDot (empControlRepaired pendulumControlMat X P) X
  simp_rw [pendulumDigitalTwinStateVel_apply]
  rw [Nat.cast_ofNat] at hmean
  rw [hmean]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [twinControlledDrift_apply, pendulumControlledDrift_def]

end BenchmarkInstantiations

end Papers.arxiv_2510_00937
