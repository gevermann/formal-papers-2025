module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Lucian Toma, and Ion Necoara,
"Modified projected Gauss-Newton method for constrained nonlinear least-squares: application to
power flow analysis", arXiv:2504.00783 (v1), https://arxiv.org/abs/2504.00783 (DOI:
10.23919/ECC57647.2023.10178179). Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_00783.Algorithm
public import Papers.arxiv_2504_00783.NodalPower

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Modified Projected Gauss–Newton Method for $N$-Bus AC Power Flow Analysis

Couples the Modified Projected Gauss–Newton (`MPG-N`) optimization framework with the polar $N$-bus
alternating-current (`AC`) power flow model on `EuclideanSpace ℝ (Fin (2 * N))`: composite sharp and
squared box-constrained power flow objectives, global polar minimizer equivalences, the projected
gradient descent (`PGD`) update identity, strong convexity and projection-dual minimax reformulation
of the power flow `MPG-N` subproblem, canonical Lipschitz-Jacobian regularity and weak convexity on
`powerFlowBox`, Moreau-envelope $C^1$ smoothness, unconditional global $O(k^{-1/2})$ proximal
stationarity and stationary cluster-point existence on the compact voltage-angle box, and planted
load optimality with a concrete non-degenerate $2$-bus singular-Jacobian convergence benchmark for
`arXiv:2504.00783v1`.

## Main declarations

- `Papers.arxiv_2504_00783.powerFlowObjective`, `Papers.arxiv_2504_00783.powerFlowSqObjective`,
  `Papers.arxiv_2504_00783.toReal_powerFlowObjective_of_mem`,
  `Papers.arxiv_2504_00783.isProper_powerFlowObjective`,
  `Papers.arxiv_2504_00783.lowerSemicontinuous_powerFlowObjective`,
  `Papers.arxiv_2504_00783.isMinOn_powerFlowObjective_tfae`,
  `Papers.arxiv_2504_00783.pgdStep_powerFlowResidual_eq`.
- `Papers.arxiv_2504_00783.strongConvexOn_mpgnModel_powerFlow`,
  `Papers.arxiv_2504_00783.existsUnique_isMinOn_mpgnModel_powerFlow`,
  `Papers.arxiv_2504_00783.mpgnStep_powerFlow_mem`,
  `Papers.arxiv_2504_00783.mpgnModel_mpgnStep_powerFlow_eq_sSup_mpgnDualObjective`.
- `Papers.arxiv_2504_00783.powerFlowLipConst`, `Papers.arxiv_2504_00783.powerFlowLipConst_pos`,
  `Papers.arxiv_2504_00783.satisfiesMPGNAssumption_powerFlow`,
  `Papers.arxiv_2504_00783.isWeaklyConvexEReal_powerFlowObjective`,
  `Papers.arxiv_2504_00783.exists_satisfiesMPGNAssumption_powerFlow`,
  `Papers.arxiv_2504_00783.hasGradientAt_moreauEnvMu_powerFlow`,
  `Papers.arxiv_2504_00783.contDiff_one_moreauEnvMu_powerFlow`.
- `Papers.arxiv_2504_00783.isMPGNSequence_const_powerFlow`,
  `Papers.arxiv_2504_00783.isMPGNSequence_lineSearch_powerFlow`,
  `Papers.arxiv_2504_00783.isMPGNSequence_lineSearch_powerFlow_of_dyadic_mem`,
  `Papers.arxiv_2504_00783.powerFlow_mpgn_mismatch_descent`,
  `Papers.arxiv_2504_00783.summable_norm_sub_sq_powerFlow_mpgn`,
  `Papers.arxiv_2504_00783.tendsto_norm_sub_powerFlow_mpgn`,
  `Papers.arxiv_2504_00783.powerFlow_mpgn_min_subdiffDistZero_le`,
  `Papers.arxiv_2504_00783.isBigO_powerFlow_mpgn_min_subdiffDistZero`,
  `Papers.arxiv_2504_00783.zero_mem_hilbertLimitingSubdiff_powerFlow_of_tendsto_subseq`,
  `Papers.arxiv_2504_00783.exists_stationary_clusterPt_powerFlow_mpgn`.
- `Papers.arxiv_2504_00783.hilbertLimitingSubdiff_powerFlowObjective_of_mem_nhds`,
  `Papers.arxiv_2504_00783.isMinOn_powerFlowObjective_planted_load`,
  `Papers.arxiv_2504_00783.exists_two_bus_planted_mpgn_convergence`.

## Source correspondence

Anchored to `arXiv:2504.00783v1` (`main.tex`): Section I (Eq. (2), lines 96–103),
Section III (Eq. (8), Eq. (10), Lemma 4, lines 195–386), Section IV (Eqs. (14)–(15), lines
432–478), and Section IV-A (lines 479–494).
-/

public section

open Filter Set Topology VariationalAnalysis Optimization
open scoped ENNReal NNReal InnerProductSpace Gradient Asymptotics ContDiff

namespace Papers.arxiv_2504_00783

/-! ### 1. Composite Constrained Power Flow Objectives and Polar Minimizer Equivalence -/

section PowerFlowObjectives
variable {N : ℕ} (G B : Matrix (Fin N) (Fin N) ℝ) (sR sI : Fin N → ℝ) (uMin uMax : ℝ)

/-- Sharp box-constrained AC power flow objective
$f(x) = \|F_{\mathrm{PF}}(x)\| + \delta_{\mathbf{C}}(x)$ on `EuclideanSpace ℝ (Fin (2 * N))`. -/
@[expose] noncomputable def powerFlowObjective : EuclideanSpace ℝ (Fin (2 * N)) → EReal :=
  constrainedLSObjective (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax)
theorem powerFlowObjective_def : powerFlowObjective G B sR sI uMin uMax =
    constrainedLSObjective (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) := rfl

/-- Squared box-constrained AC power flow objective
$f_{\mathrm{sq}}(x) = \|F_{\mathrm{PF}}(x)\|^2 + \delta_{\mathbf{C}}(x)$ on
`EuclideanSpace ℝ (Fin (2 * N))`. -/
@[expose] noncomputable def powerFlowSqObjective : EuclideanSpace ℝ (Fin (2 * N)) → EReal :=
  constrainedLSSqObjective (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax)
theorem powerFlowSqObjective_def : powerFlowSqObjective G B sR sI uMin uMax =
    constrainedLSSqObjective (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) := rfl

section Eval
variable {G B sR sI uMin uMax}
@[simp, grind =] theorem powerFlowObjective_of_mem {x : EuclideanSpace ℝ (Fin (2 * N))}
    (hx : x ∈ powerFlowBox N uMin uMax) :
    powerFlowObjective G B sR sI uMin uMax x = (‖powerFlowResidual G B sR sI x‖ : EReal) := by
  rw [powerFlowObjective_def, constrainedLSObjective_of_mem hx]
@[simp, grind =] theorem powerFlowObjective_of_notMem {x : EuclideanSpace ℝ (Fin (2 * N))}
    (hx : x ∉ powerFlowBox N uMin uMax) : powerFlowObjective G B sR sI uMin uMax x = ⊤ := by
  rw [powerFlowObjective_def, constrainedLSObjective_of_notMem hx]
/-- Real value `(powerFlowObjective G B sR sI uMin uMax x).toReal` on `powerFlowBox N uMin uMax`. -/
@[grind =] theorem toReal_powerFlowObjective_of_mem {x : EuclideanSpace ℝ (Fin (2 * N))}
    (hx : x ∈ powerFlowBox N uMin uMax) :
    (powerFlowObjective G B sR sI uMin uMax x).toReal = ‖powerFlowResidual G B sR sI x‖ := by
  rw [powerFlowObjective_def, toReal_constrainedLSObjective_of_mem hx]
/-- Evaluation of `powerFlowObjective` on a feasible packed polar state `(u, θ)` in terms of the
complex nodal power mismatch `‖complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) -
complexLoad sR sI‖`. -/
theorem powerFlowObjective_packPowerFlowState_of_mem {u θ : Fin N → ℝ}
    (hx : packPowerFlowState u θ ∈ powerFlowBox N uMin uMax) :
    powerFlowObjective G B sR sI uMin uMax (packPowerFlowState u θ) =
      (‖complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) -
        complexLoad sR sI‖ : EReal) := by
  rw [powerFlowObjective_of_mem hx, norm_complexPowerInjection_sub_eq_norm_powerFlowResidual]
@[simp, grind =] theorem powerFlowObjective_eq_top_iff {x : EuclideanSpace ℝ (Fin (2 * N))} :
    powerFlowObjective G B sR sI uMin uMax x = ⊤ ↔ x ∉ powerFlowBox N uMin uMax := by
  rw [powerFlowObjective_def, constrainedLSObjective_eq_top_iff]
@[simp, grind =] theorem powerFlowSqObjective_of_mem {x : EuclideanSpace ℝ (Fin (2 * N))}
    (hx : x ∈ powerFlowBox N uMin uMax) : powerFlowSqObjective G B sR sI uMin uMax x =
      (‖powerFlowResidual G B sR sI x‖ ^ 2 : EReal) := by
  rw [powerFlowSqObjective_def, constrainedLSSqObjective_of_mem hx]
@[simp, grind =] theorem powerFlowSqObjective_of_notMem {x : EuclideanSpace ℝ (Fin (2 * N))}
    (hx : x ∉ powerFlowBox N uMin uMax) : powerFlowSqObjective G B sR sI uMin uMax x = ⊤ := by
  rw [powerFlowSqObjective_def, constrainedLSSqObjective_of_notMem hx]
/-- Real value `(powerFlowSqObjective G B sR sI uMin uMax x).toReal` on `powerFlowBox`. -/
@[grind =] theorem toReal_powerFlowSqObjective_of_mem {x : EuclideanSpace ℝ (Fin (2 * N))}
    (hx : x ∈ powerFlowBox N uMin uMax) : (powerFlowSqObjective G B sR sI uMin uMax x).toReal =
      ‖powerFlowResidual G B sR sI x‖ ^ 2 := by
  rw [powerFlowSqObjective_def, toReal_constrainedLSSqObjective_of_mem hx]
@[simp, grind =] theorem powerFlowSqObjective_eq_top_iff {x : EuclideanSpace ℝ (Fin (2 * N))} :
    powerFlowSqObjective G B sR sI uMin uMax x = ⊤ ↔ x ∉ powerFlowBox N uMin uMax := by
  rw [powerFlowSqObjective_def, constrainedLSSqObjective_eq_top_iff]
end Eval

@[simp] theorem powerFlowObjective_ne_bot (x : EuclideanSpace ℝ (Fin (2 * N))) :
    powerFlowObjective G B sR sI uMin uMax x ≠ ⊥ := by
  rw [powerFlowObjective_def]; exact constrainedLSObjective_ne_bot _ _ x
/-- Nonnegativity `0 ≤ powerFlowObjective G B sR sI uMin uMax x` for all states `x`. -/
theorem powerFlowObjective_nonneg (x : EuclideanSpace ℝ (Fin (2 * N))) :
    0 ≤ powerFlowObjective G B sR sI uMin uMax x := by
  rw [powerFlowObjective_def]; exact constrainedLSObjective_nonneg _ _ x
@[simp] theorem powerFlowSqObjective_ne_bot (x : EuclideanSpace ℝ (Fin (2 * N))) :
    powerFlowSqObjective G B sR sI uMin uMax x ≠ ⊥ := by
  rw [powerFlowSqObjective_def]; exact constrainedLSSqObjective_ne_bot _ _ x
/-- Nonnegativity `0 ≤ powerFlowSqObjective G B sR sI uMin uMax x` for all states `x`. -/
theorem powerFlowSqObjective_nonneg (x : EuclideanSpace ℝ (Fin (2 * N))) :
    0 ≤ powerFlowSqObjective G B sR sI uMin uMax x := by
  rw [powerFlowSqObjective_def]; exact constrainedLSSqObjective_nonneg _ _ x

/-- Whenever `uMin ≤ uMax`, `powerFlowObjective G B sR sI uMin uMax` is proper. -/
theorem isProper_powerFlowObjective {uMin uMax : ℝ} (hu : uMin ≤ uMax) :
    TauCeti.IsProper (powerFlowObjective G B sR sI uMin uMax) := by
  rw [powerFlowObjective_def]; exact isProper_constrainedLSObjective (nonempty_powerFlowBox hu)

/-- Whenever `uMin ≤ uMax`, `powerFlowSqObjective G B sR sI uMin uMax` is proper. -/
theorem isProper_powerFlowSqObjective {uMin uMax : ℝ} (hu : uMin ≤ uMax) :
    TauCeti.IsProper (powerFlowSqObjective G B sR sI uMin uMax) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_powerFlowBox (N := N) hu
  refine TauCeti.isProper_iff.2 ⟨powerFlowSqObjective_ne_bot G B sR sI uMin uMax, x₀, ?_⟩
  rw [powerFlowSqObjective_of_mem hx₀, ← EReal.coe_pow]; exact EReal.coe_ne_top _

/-- Lower semicontinuity of `powerFlowObjective G B sR sI uMin uMax` on
`EuclideanSpace ℝ (Fin (2 * N))`. -/
theorem lowerSemicontinuous_powerFlowObjective :
    LowerSemicontinuous (powerFlowObjective G B sR sI uMin uMax) := by
  rw [powerFlowObjective_def]
  exact lowerSemicontinuous_constrainedLSObjective (isClosed_powerFlowBox N uMin uMax)
    (differentiable_powerFlowResidual G B sR sI).continuous.continuousOn

/-- Lower semicontinuity of `powerFlowSqObjective G B sR sI uMin uMax` on
`EuclideanSpace ℝ (Fin (2 * N))`. -/
theorem lowerSemicontinuous_powerFlowSqObjective :
    LowerSemicontinuous (powerFlowSqObjective G B sR sI uMin uMax) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; induction y with
  | bot => convert isClosed_empty using 1; ext x; simp [powerFlowSqObjective_ne_bot]
  | top => convert isClosed_univ using 1; ext x; simp
  | coe r =>
    have hset : powerFlowSqObjective G B sR sI uMin uMax ⁻¹' Iic (r : EReal) =
        powerFlowBox N uMin uMax ∩ (fun x ↦ ‖powerFlowResidual G B sR sI x‖ ^ 2) ⁻¹' Iic r := by
      ext x; by_cases hx : x ∈ powerFlowBox N uMin uMax <;> simp [hx, ← EReal.coe_pow]
    rw [hset]
    exact (((continuous_norm.comp (differentiable_powerFlowResidual G B sR sI).continuous).pow
      2).continuousOn).preimage_isClosed_of_isClosed (isClosed_powerFlowBox N uMin uMax)
      isClosed_Iic

/-- Existence of a global minimizer of `powerFlowObjective G B sR sI uMin uMax` whenever
`uMin ≤ uMax`. -/
theorem exists_isMinOn_powerFlowObjective {uMin uMax : ℝ} (hu : uMin ≤ uMax) :
    ∃ xStar ∈ powerFlowBox N uMin uMax,
      IsMinOn (powerFlowObjective G B sR sI uMin uMax) Set.univ xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_norm_powerFlowResidual G B sR sI hu
  exact ⟨xStar, hxStar, powerFlowObjective_def G B sR sI uMin uMax ▸
    (isMinOn_norm_iff_isMinOn_constrainedLSObjective (nonempty_powerFlowBox hu)).1 ⟨hxStar, hmin⟩⟩

/-- Global minimizers of `powerFlowObjective` and `powerFlowSqObjective` coincide. -/
theorem isMinOn_powerFlowObjective_iff_isMinOn_powerFlowSqObjective
    {xStar : EuclideanSpace ℝ (Fin (2 * N))} :
    IsMinOn (powerFlowObjective G B sR sI uMin uMax) Set.univ xStar ↔
      IsMinOn (powerFlowSqObjective G B sR sI uMin uMax) Set.univ xStar := by
  rw [powerFlowObjective_def, powerFlowSqObjective_def]
  exact isMinOn_constrainedLSObjective_iff_isMinOn_constrainedLSSqObjective

/-- Equivalence between global minimization of `powerFlowObjective` at `xStar` and polar complex
nodal power mismatch minimization over `[uMin, uMax]^N × [-π, π]^N` when `uMin ≤ uMax`. -/
theorem isMinOn_powerFlowObjective_iff {uMin uMax : ℝ} (hu : uMin ≤ uMax)
    {xStar : EuclideanSpace ℝ (Fin (2 * N))} :
    IsMinOn (powerFlowObjective G B sR sI uMin uMax) Set.univ xStar ↔
      (∀ i : Fin N, uMin ≤ voltageCoord xStar i ∧ voltageCoord xStar i ≤ uMax) ∧
      (∀ i : Fin N, -Real.pi ≤ angleCoord xStar i ∧ angleCoord xStar i ≤ Real.pi) ∧
      ∀ u θ : Fin N → ℝ, (∀ i : Fin N, uMin ≤ u i ∧ u i ≤ uMax) →
        (∀ i : Fin N, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi) →
          ‖complexPowerInjection (admittanceMatrix G B)
              (polarVoltage (voltageCoord xStar) (angleCoord xStar)) - complexLoad sR sI‖ ≤
            ‖complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) -
              complexLoad sR sI‖ := by
  rw [powerFlowObjective_def,
    ← isMinOn_norm_iff_isMinOn_constrainedLSObjective (nonempty_powerFlowBox hu),
    isMinOn_norm_powerFlowResidual_iff]

/-- Packed-state specialization of `Papers.arxiv_2504_00783.isMinOn_powerFlowObjective_iff` for
`uMin ≤ uMax`. -/
theorem isMinOn_powerFlowObjective_packPowerFlowState_iff {uMin uMax : ℝ} (hu : uMin ≤ uMax)
    (uStar θStar : Fin N → ℝ) :
    IsMinOn (powerFlowObjective G B sR sI uMin uMax) Set.univ
        (packPowerFlowState uStar θStar) ↔
      (∀ i : Fin N, uMin ≤ uStar i ∧ uStar i ≤ uMax) ∧
      (∀ i : Fin N, -Real.pi ≤ θStar i ∧ θStar i ≤ Real.pi) ∧
      ∀ u θ : Fin N → ℝ, (∀ i : Fin N, uMin ≤ u i ∧ u i ≤ uMax) →
        (∀ i : Fin N, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi) →
          ‖complexPowerInjection (admittanceMatrix G B) (polarVoltage uStar θStar) -
              complexLoad sR sI‖ ≤
            ‖complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) -
              complexLoad sR sI‖ := by
  rw [isMinOn_powerFlowObjective_iff G B sR sI hu, voltageCoord_packPowerFlowState,
    angleCoord_packPowerFlowState]

/-- **Three-way global/polar minimizer equivalence for constrained AC power flow**: when
`uMin ≤ uMax`, a packed state `packPowerFlowState uStar θStar` globally minimizes the sharp
composite objective `powerFlowObjective` if and only if it globally minimizes the squared composite
objective `powerFlowSqObjective`, if and only if `(uStar, θStar)` satisfies the voltage-magnitude
and phase-angle box bounds and minimizes the complex nodal mismatch
`‖complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) - complexLoad sR sI‖` over all
feasible `(u, θ)`. -/
theorem isMinOn_powerFlowObjective_tfae {uMin uMax : ℝ} (hu : uMin ≤ uMax)
    (uStar θStar : Fin N → ℝ) :
    [IsMinOn (powerFlowObjective G B sR sI uMin uMax) Set.univ (packPowerFlowState uStar θStar),
     IsMinOn (powerFlowSqObjective G B sR sI uMin uMax) Set.univ (packPowerFlowState uStar θStar),
     (∀ i : Fin N, uMin ≤ uStar i ∧ uStar i ≤ uMax) ∧
       (∀ i : Fin N, -Real.pi ≤ θStar i ∧ θStar i ≤ Real.pi) ∧
       ∀ u θ : Fin N → ℝ, (∀ i : Fin N, uMin ≤ u i ∧ u i ≤ uMax) →
         (∀ i : Fin N, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi) →
           ‖complexPowerInjection (admittanceMatrix G B) (polarVoltage uStar θStar) -
               complexLoad sR sI‖ ≤
             ‖complexPowerInjection (admittanceMatrix G B) (polarVoltage u θ) -
               complexLoad sR sI‖].TFAE := by
  tfae_have 1 ↔ 2 :=
    isMinOn_powerFlowObjective_iff_isMinOn_powerFlowSqObjective G B sR sI uMin uMax
  tfae_have 1 ↔ 3 := isMinOn_powerFlowObjective_packPowerFlowState_iff G B sR sI hu uStar θStar
  tfae_finish

end PowerFlowObjectives

/-! ### 2. PGD Step Identity and MPG-N Power Flow Subproblem / Dual Reformulation -/

section PGDAndSubproblemDuality
variable {N : ℕ} (G B : Matrix (Fin N) (Fin N) ℝ) (sR sI : Fin N → ℝ)

/-- **Projected Gradient Descent (`PGD`) power flow update identity**: one `pgdStep` for
`powerFlowResidual G B sR sI` on `powerFlowBox N uMin uMax` with step size `α` equals metric
projection of `x - α • powerFlowHalfSqSumGrad G B sR sI x` onto `powerFlowBox N uMin uMax`. -/
@[simp, grind =] theorem pgdStep_powerFlowResidual_eq (uMin uMax α : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * N))) :
    pgdStep (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) α x =
      Optimization.metricProj (powerFlowBox N uMin uMax)
        (x - α • powerFlowHalfSqSumGrad G B sR sI x) := by
  rw [pgdStep_def, adjoint_fderiv_powerFlowResidual_apply]

/-- Feasibility of `pgdStep` on `powerFlowBox N uMin uMax` whenever `uMin ≤ uMax`. -/
theorem pgdStep_powerFlowResidual_mem {uMin uMax : ℝ} (hu : uMin ≤ uMax) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * N))) :
    pgdStep (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) α x ∈
      powerFlowBox N uMin uMax := by
  rw [pgdStep_powerFlowResidual_eq]
  exact Optimization.metricProj_mem (nonempty_powerFlowBox hu) (isClosed_powerFlowBox N uMin uMax)
    (convex_powerFlowBox N uMin uMax) _

/-- Explicit evaluation of `mpgnModel` for `powerFlowResidual G B sR sI` via
`powerFlowJacobian G B x`. -/
theorem mpgnModel_powerFlowResidual_apply (M : ℝ) (x y : EuclideanSpace ℝ (Fin (2 * N))) :
    mpgnModel (powerFlowResidual G B sR sI) M x y =
      ‖powerFlowResidual G B sR sI x + powerFlowJacobian G B x (y - x)‖ +
        (M / 2) * ‖y - x‖ ^ 2 := by
  rw [mpgnModel_def, fderiv_powerFlowResidual]

/-- Strong convexity of the power flow `MPG-N` subproblem model with modulus `M` on
`powerFlowBox N uMin uMax`. -/
theorem strongConvexOn_mpgnModel_powerFlow (uMin uMax M : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * N))) :
    StrongConvexOn (powerFlowBox N uMin uMax) M
      (mpgnModel (powerFlowResidual G B sR sI) M x) :=
  strongConvexOn_mpgnModel (convex_powerFlowBox N uMin uMax) (powerFlowResidual G B sR sI) M x

/-- Strict convexity of the power flow `MPG-N` subproblem model on `powerFlowBox N uMin uMax` when
`0 < M`. -/
theorem strictConvexOn_mpgnModel_powerFlow (uMin uMax : ℝ) {M : ℝ} (hM : 0 < M)
    (x : EuclideanSpace ℝ (Fin (2 * N))) :
    StrictConvexOn ℝ (powerFlowBox N uMin uMax)
      (mpgnModel (powerFlowResidual G B sR sI) M x) :=
  strictConvexOn_mpgnModel (convex_powerFlowBox N uMin uMax) hM (powerFlowResidual G B sR sI) x

/-- **Unique solvability of the strongly convex power flow `MPG-N` subproblem** in
`powerFlowBox N uMin uMax` whenever `uMin ≤ uMax` and `0 < M`. -/
theorem existsUnique_isMinOn_mpgnModel_powerFlow {uMin uMax : ℝ} (hu : uMin ≤ uMax) {M : ℝ}
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    ∃! y : EuclideanSpace ℝ (Fin (2 * N)),
      y ∈ powerFlowBox N uMin uMax ∧
        IsMinOn (mpgnModel (powerFlowResidual G B sR sI) M x) (powerFlowBox N uMin uMax) y :=
  existsUnique_isMinOn_mpgnModel (nonempty_powerFlowBox hu) (isClosed_powerFlowBox N uMin uMax)
    (convex_powerFlowBox N uMin uMax) hM (powerFlowResidual G B sR sI) x

/-- Feasibility of the power flow `MPG-N` step `mpgnStep` in `powerFlowBox N uMin uMax` whenever
`uMin ≤ uMax` and `0 < M`. -/
theorem mpgnStep_powerFlow_mem {uMin uMax : ℝ} (hu : uMin ≤ uMax) {M : ℝ} (hM : 0 < M)
    (x : EuclideanSpace ℝ (Fin (2 * N))) :
    mpgnStep (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) M x ∈
      powerFlowBox N uMin uMax :=
  mpgnStep_mem (nonempty_powerFlowBox hu) (isClosed_powerFlowBox N uMin uMax)
    (convex_powerFlowBox N uMin uMax) hM (powerFlowResidual G B sR sI) x

/-- Global optimality of `mpgnStep` for the power flow `MPG-N` subproblem on
`powerFlowBox N uMin uMax` whenever `uMin ≤ uMax` and `0 < M`. -/
theorem isMinOn_mpgnModel_mpgnStep_powerFlow {uMin uMax : ℝ} (hu : uMin ≤ uMax) {M : ℝ}
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    IsMinOn (mpgnModel (powerFlowResidual G B sR sI) M x) (powerFlowBox N uMin uMax)
      (mpgnStep (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) M x) :=
  isMinOn_mpgnModel_mpgnStep (nonempty_powerFlowBox hu) (isClosed_powerFlowBox N uMin uMax)
    (convex_powerFlowBox N uMin uMax) hM (powerFlowResidual G B sR sI) x

/-- Unique-minimizer characterization of `mpgnStep` on `powerFlowBox N uMin uMax` for `uMin ≤ uMax`
and `0 < M`. -/
theorem eq_mpgnStep_powerFlow_iff_isMinOn {uMin uMax : ℝ} (hu : uMin ≤ uMax) {M : ℝ} (hM : 0 < M)
    {x y : EuclideanSpace ℝ (Fin (2 * N))} :
    y = mpgnStep (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) M x ↔
      y ∈ powerFlowBox N uMin uMax ∧
        IsMinOn (mpgnModel (powerFlowResidual G B sR sI) M x) (powerFlowBox N uMin uMax) y :=
  eq_mpgnStep_iff_isMinOn (nonempty_powerFlowBox hu) (isClosed_powerFlowBox N uMin uMax)
    (convex_powerFlowBox N uMin uMax) hM

/-- Dual attainment for the power flow `MPG-N` subproblem over the unit Euclidean ball
`Metric.closedBall 0 1` whenever `uMin ≤ uMax` and `0 < M`. -/
theorem exists_mem_closedBall_mpgnDualObjective_powerFlow_eq {uMin uMax : ℝ} (hu : uMin ≤ uMax)
    {M : ℝ} (hM : 0 < M) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    ∃ sStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * N))) 1,
      mpgnDualObjective (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) M x sStar =
        mpgnModel (powerFlowResidual G B sR sI) M x
          (mpgnStep (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) M x) :=
  exists_mem_closedBall_mpgnDualObjective_eq (nonempty_powerFlowBox hu)
    (isClosed_powerFlowBox N uMin uMax) (convex_powerFlowBox N uMin uMax) hM
    (powerFlowResidual G B sR sI) x

/-- **Strong minimax projection duality for the AC power flow `MPG-N` subproblem** on
`powerFlowBox N uMin uMax` whenever `uMin ≤ uMax` and `0 < M`. -/
theorem mpgnModel_mpgnStep_powerFlow_eq_sSup_mpgnDualObjective {uMin uMax : ℝ} (hu : uMin ≤ uMax)
    {M : ℝ} (hM : 0 < M) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    mpgnModel (powerFlowResidual G B sR sI) M x
        (mpgnStep (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) M x) =
      sSup (mpgnDualObjective (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) M x ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * N))) 1) :=
  mpgnModel_mpgnStep_eq_sSup_mpgnDualObjective (nonempty_powerFlowBox hu)
    (isClosed_powerFlowBox N uMin uMax) (convex_powerFlowBox N uMin uMax) hM
    (powerFlowResidual G B sR sI) x

end PGDAndSubproblemDuality

/-! ### 3. Standing Regularity, Canonical Lipschitz Modulus, Weak Convexity & Moreau Smoothness -/

section RegularityAndMoreau
variable {N : ℕ} (G B : Matrix (Fin N) (Fin N) ℝ) (sR sI : Fin N → ℝ)

/-- Canonical strictly positive Lipschitz modulus of `fderiv ℝ (powerFlowResidual G B sR sI)` on
`powerFlowBox N uMin uMax`. -/
@[expose] noncomputable def powerFlowLipConst (uMin uMax : ℝ) : ℝ :=
  (exists_lipschitz_fderiv_powerFlowResidual_on_box G B sR sI uMin uMax).choose
theorem powerFlowLipConst_def (uMin uMax : ℝ) : powerFlowLipConst G B sR sI uMin uMax =
    (exists_lipschitz_fderiv_powerFlowResidual_on_box G B sR sI uMin uMax).choose := rfl
/-- Strict positivity `0 < powerFlowLipConst G B sR sI uMin uMax`. -/
theorem powerFlowLipConst_pos (uMin uMax : ℝ) : 0 < powerFlowLipConst G B sR sI uMin uMax :=
  (exists_lipschitz_fderiv_powerFlowResidual_on_box G B sR sI uMin uMax).choose_spec.1
/-- Nonnegativity `0 ≤ powerFlowLipConst G B sR sI uMin uMax`. -/
theorem powerFlowLipConst_nonneg (uMin uMax : ℝ) : 0 ≤ powerFlowLipConst G B sR sI uMin uMax :=
  (powerFlowLipConst_pos G B sR sI uMin uMax).le

/-- Operator-norm Lipschitz bound for `fderiv ℝ (powerFlowResidual G B sR sI)` on
`powerFlowBox N uMin uMax` with modulus `powerFlowLipConst G B sR sI uMin uMax`. -/
theorem norm_fderiv_powerFlowResidual_sub_le {uMin uMax : ℝ}
    {x y : EuclideanSpace ℝ (Fin (2 * N))}
    (hx : x ∈ powerFlowBox N uMin uMax) (hy : y ∈ powerFlowBox N uMin uMax) :
    ‖fderiv ℝ (powerFlowResidual G B sR sI) x - fderiv ℝ (powerFlowResidual G B sR sI) y‖ ≤
      powerFlowLipConst G B sR sI uMin uMax * ‖x - y‖ :=
  (exists_lipschitz_fderiv_powerFlowResidual_on_box G B sR sI uMin uMax).choose_spec.2 x hx y hy

/-- `powerFlowResidual G B sR sI` satisfies `IsLipschitzJacobianOn` on `powerFlowBox N uMin uMax`
with modulus `powerFlowLipConst G B sR sI uMin uMax`. -/
theorem isLipschitzJacobianOn_powerFlowResidual (uMin uMax : ℝ) :
    IsLipschitzJacobianOn (powerFlowLipConst G B sR sI uMin uMax)
      (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) :=
  ⟨powerFlowLipConst_nonneg G B sR sI uMin uMax, differentiable_powerFlowResidual G B sR sI,
    fun _ hx _ hy ↦ norm_fderiv_powerFlowResidual_sub_le G B sR sI hx hy⟩

/-- Verification of `SatisfiesMPGNAssumption` on any nonempty `powerFlowBox N uMin uMax` with
canonical Lipschitz modulus `powerFlowLipConst G B sR sI uMin uMax`. -/
theorem satisfiesMPGNAssumption_powerFlow_of_nonempty {uMin uMax : ℝ}
    (hne : (powerFlowBox N uMin uMax).Nonempty) :
    SatisfiesMPGNAssumption (powerFlowLipConst G B sR sI uMin uMax)
      (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) :=
  satisfiesMPGNAssumption_iff_nonempty.2 ⟨isClosed_powerFlowBox N uMin uMax,
    convex_powerFlowBox N uMin uMax, isLipschitzJacobianOn_powerFlowResidual G B sR sI uMin uMax,
    hne⟩

/-- **Verification of the standing `MPG-N` assumptions on $N$-bus AC power flow**: for every
`N : ℕ`, `G B : Matrix (Fin N) (Fin N) ℝ`, `sR sI : Fin N → ℝ`, and `uMin ≤ uMax`,
`SatisfiesMPGNAssumption` holds on `powerFlowBox N uMin uMax` with modulus
`powerFlowLipConst G B sR sI uMin uMax`. -/
theorem satisfiesMPGNAssumption_powerFlow {uMin uMax : ℝ} (hu : uMin ≤ uMax) :
    SatisfiesMPGNAssumption (powerFlowLipConst G B sR sI uMin uMax)
      (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) :=
  satisfiesMPGNAssumption_powerFlow_of_nonempty G B sR sI (nonempty_powerFlowBox hu)

/-- **Weak convexity of `powerFlowObjective`** with modulus `powerFlowLipConst G B sR sI uMin uMax`
whenever `uMin ≤ uMax`. -/
theorem isWeaklyConvexEReal_powerFlowObjective {uMin uMax : ℝ} (hu : uMin ≤ uMax) :
    IsWeaklyConvexEReal (powerFlowLipConst G B sR sI uMin uMax)
      (powerFlowObjective G B sR sI uMin uMax) := by
  rw [powerFlowObjective_def]
  exact isWeaklyConvexEReal_constrainedLSObjective (satisfiesMPGNAssumption_powerFlow G B sR sI hu)

/-- **Joint existence of a strictly positive Lipschitz-Jacobian and weak-convexity modulus** for
general $N$-bus AC power flow whenever `uMin ≤ uMax`. -/
theorem exists_satisfiesMPGNAssumption_powerFlow {uMin uMax : ℝ} (hu : uMin ≤ uMax) :
    ∃ L_PF > 0,
      SatisfiesMPGNAssumption L_PF (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) ∧
      IsWeaklyConvexEReal L_PF (powerFlowObjective G B sR sI uMin uMax) :=
  ⟨powerFlowLipConst G B sR sI uMin uMax, powerFlowLipConst_pos G B sR sI uMin uMax,
    satisfiesMPGNAssumption_powerFlow G B sR sI hu,
    isWeaklyConvexEReal_powerFlowObjective G B sR sI hu⟩

section MoreauPowerFlow
variable {uMin uMax μ : ℝ} (hu : uMin ≤ uMax)
  (hμ : powerFlowLipConst G B sR sI uMin uMax < μ)
include hu hμ

/-- Unique single-valuedness of `moreauResolventMu` for `powerFlowObjective` when
`powerFlowLipConst G B sR sI uMin uMax < μ` and `uMin ≤ uMax`. -/
theorem existsUnique_mem_moreauResolventMu_powerFlow (x : EuclideanSpace ℝ (Fin (2 * N))) :
    ∃! p : EuclideanSpace ℝ (Fin (2 * N)),
      p ∈ moreauResolventMu μ (powerFlowObjective G B sR sI uMin uMax) x := by
  rw [powerFlowObjective_def]
  exact existsUnique_mem_moreauResolventMu_constrainedLSObjective
    (satisfiesMPGNAssumption_powerFlow G B sR sI hu) hμ x

/-- Feasibility of `proxMu μ (powerFlowObjective G B sR sI uMin uMax) x` in
`powerFlowBox N uMin uMax` when `powerFlowLipConst G B sR sI uMin uMax < μ` and `uMin ≤ uMax`. -/
theorem proxMu_powerFlowObjective_mem (x : EuclideanSpace ℝ (Fin (2 * N))) :
    proxMu μ (powerFlowObjective G B sR sI uMin uMax) x ∈ powerFlowBox N uMin uMax := by
  rw [powerFlowObjective_def]
  exact proxMu_constrainedLSObjective_mem (satisfiesMPGNAssumption_powerFlow G B sR sI hu) hμ x

/-- Attainment formula for `moreauEnvMu μ (powerFlowObjective G B sR sI uMin uMax)` when
`powerFlowLipConst G B sR sI uMin uMax < μ` and `uMin ≤ uMax`. -/
theorem moreauEnvMu_powerFlow_eq (x : EuclideanSpace ℝ (Fin (2 * N))) :
    moreauEnvMu μ (powerFlowObjective G B sR sI uMin uMax) x =
      ‖powerFlowResidual G B sR sI (proxMu μ (powerFlowObjective G B sR sI uMin uMax) x)‖ +
        (μ / 2) * ‖proxMu μ (powerFlowObjective G B sR sI uMin uMax) x - x‖ ^ 2 := by
  rw [powerFlowObjective_def]
  exact moreauEnvMu_constrainedLSObjective_eq (satisfiesMPGNAssumption_powerFlow G B sR sI hu) hμ x

/-- **Fréchet gradient of the power flow Moreau envelope**: for `uMin ≤ uMax` and
`powerFlowLipConst G B sR sI uMin uMax < μ`, `moreauEnvMu μ (powerFlowObjective ...)` has gradient
`μ • (x - proxMu μ (powerFlowObjective ...) x)` at every `x`. -/
theorem hasGradientAt_moreauEnvMu_powerFlow (x : EuclideanSpace ℝ (Fin (2 * N))) :
    HasGradientAt (moreauEnvMu μ (powerFlowObjective G B sR sI uMin uMax))
      (μ • (x - proxMu μ (powerFlowObjective G B sR sI uMin uMax) x)) x := by
  rw [powerFlowObjective_def]
  exact hasGradientAt_moreauEnvMu_constrainedLSObjective
    (satisfiesMPGNAssumption_powerFlow G B sR sI hu) hμ x

/-- Explicit gradient formula `∇ (moreauEnvMu μ (powerFlowObjective ...)) x` when `uMin ≤ uMax`
and `powerFlowLipConst G B sR sI uMin uMax < μ`. -/
theorem gradient_moreauEnvMu_powerFlow (x : EuclideanSpace ℝ (Fin (2 * N))) :
    ∇ (moreauEnvMu μ (powerFlowObjective G B sR sI uMin uMax)) x =
      μ • (x - proxMu μ (powerFlowObjective G B sR sI uMin uMax) x) :=
  (hasGradientAt_moreauEnvMu_powerFlow G B sR sI hu hμ x).gradient

/-- **$C^1$ smoothness of the power flow Moreau envelope** (`ContDiff ℝ 1`) when `uMin ≤ uMax` and
`powerFlowLipConst G B sR sI uMin uMax < μ`. -/
theorem contDiff_one_moreauEnvMu_powerFlow :
    ContDiff ℝ 1 (moreauEnvMu μ (powerFlowObjective G B sR sI uMin uMax)) := by
  rw [powerFlowObjective_def]
  exact contDiff_one_moreauEnvMu_constrainedLSObjective
    (satisfiesMPGNAssumption_powerFlow G B sR sI hu) hμ

end MoreauPowerFlow
end RegularityAndMoreau

/-! ### 4. Global Convergence of MPG-N on $N$-Bus AC Power Flow -/

section PowerFlowGlobalConvergence

section Constructibility
variable {N : ℕ} (G B : Matrix (Fin N) (Fin N) ℝ) (sR sI : Fin N → ℝ)

/-- **Constant-regularization `MPG-N` constructibility on AC power flow**: from any feasible
initialization `x₀ ∈ powerFlowBox N uMin uMax`, constant regularization
`M_k = powerFlowLipConst G B sR sI uMin uMax + δ` (`0 < δ ≤ powerFlowLipConst ...` and
`0 < L₀ ≤ powerFlowLipConst ... + δ`) generates a valid `IsMPGNSequence`. -/
theorem isMPGNSequence_const_powerFlow {uMin uMax L₀ δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (2 * N))} (hx₀ : x₀ ∈ powerFlowBox N uMin uMax)
    (hL₀ : 0 < L₀) (hL₀_le : L₀ ≤ powerFlowLipConst G B sR sI uMin uMax + δ)
    (hδ : 0 < δ) (hδL : δ ≤ powerFlowLipConst G B sR sI uMin uMax) :
    IsMPGNSequence (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax)
      (powerFlowLipConst G B sR sI uMin uMax) L₀ δ
      (mpgnConstSeq (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax)
        (powerFlowLipConst G B sR sI uMin uMax + δ) x₀)
      (fun _ ↦ powerFlowLipConst G B sR sI uMin uMax + δ) :=
  isMPGNSequence_const (satisfiesMPGNAssumption_powerFlow_of_nonempty G B sR sI ⟨x₀, hx₀⟩) hx₀
    hL₀ hL₀_le hδ hδL

/-- **Adaptive doubling line-search `MPG-N` constructibility on AC power flow**: from any feasible
initialization `x₀ ∈ powerFlowBox N uMin uMax` and initial trial parameter
`M_init ∈ [L₀, 2 * (powerFlowLipConst G B sR sI uMin uMax + δ)]` (`0 < L₀`, `0 < δ`),
`(mpgnLineSearchSeq, mpgnLineSearchReg)` satisfies `SatisfiesMPGNAssumption` and `IsMPGNSequence`
with modulus `powerFlowLipConst G B sR sI uMin uMax + δ`. -/
theorem isMPGNSequence_lineSearch_powerFlow {uMin uMax L₀ δ M_init : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (2 * N))} (hx₀ : x₀ ∈ powerFlowBox N uMin uMax)
    (hL₀ : 0 < L₀) (hδ : 0 < δ) (hM_low : L₀ ≤ M_init)
    (hM_high : M_init ≤ 2 * (powerFlowLipConst G B sR sI uMin uMax + δ)) :
    SatisfiesMPGNAssumption (powerFlowLipConst G B sR sI uMin uMax + δ)
        (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) ∧
      IsMPGNSequence (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax)
        (powerFlowLipConst G B sR sI uMin uMax + δ) L₀ δ
        (mpgnLineSearchSeq (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) L₀ δ M_init x₀)
        (mpgnLineSearchReg (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) L₀ δ M_init
          x₀) :=
  isMPGNSequence_mpgnLineSearchSeq
    (satisfiesMPGNAssumption_powerFlow_of_nonempty G B sR sI ⟨x₀, hx₀⟩) hx₀ hL₀ hδ hM_low hM_high

/-- **Exact-modulus adaptive doubling line-search `MPG-N` constructibility on AC power flow**:
when a dyadic multiple `(2 : ℝ) ^ K * L₀` lies in `[powerFlowLipConst G B sR sI uMin uMax + δ,
2 * powerFlowLipConst G B sR sI uMin uMax]`, starting from `M_init = L₀` satisfies
`IsMPGNSequence` with the unmodified `powerFlowLipConst G B sR sI uMin uMax` (`M k ≤ 2 * L_PF`).
-/
theorem isMPGNSequence_lineSearch_powerFlow_of_dyadic_mem {uMin uMax L₀ δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (2 * N))} (hx₀ : x₀ ∈ powerFlowBox N uMin uMax)
    (hL₀ : 0 < L₀) (hδ : 0 < δ) {K : ℕ}
    (hdyadic : (2 : ℝ) ^ K * L₀ ∈
      Icc (powerFlowLipConst G B sR sI uMin uMax + δ)
        (2 * powerFlowLipConst G B sR sI uMin uMax)) :
    IsMPGNSequence (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax)
      (powerFlowLipConst G B sR sI uMin uMax) L₀ δ
      (mpgnLineSearchSeq (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) L₀ δ L₀ x₀)
      (mpgnLineSearchReg (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) L₀ δ L₀ x₀) :=
  isMPGNSequence_mpgnLineSearchSeq_of_dyadic_mem
    (satisfiesMPGNAssumption_powerFlow_of_nonempty G B sR sI ⟨x₀, hx₀⟩) hx₀ hL₀ hδ hdyadic

end Constructibility

/-- Every iterate `x k` of a power flow `IsMPGNSequence` remains in `powerFlowBox N uMin uMax`. -/
theorem powerFlow_mpgn_mem_box {N : ℕ} {G B : Matrix (Fin N) (Fin N) ℝ} {sR sI : Fin N → ℝ}
    {uMin uMax L_PF L₀ δ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin (2 * N))} {M : ℕ → ℝ}
    (hseq : IsMPGNSequence (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) L_PF L₀ δ x M)
    (k : ℕ) : x k ∈ powerFlowBox N uMin uMax :=
  hseq.mem_C (isClosed_powerFlowBox N uMin uMax) (convex_powerFlowBox N uMin uMax) k

section TrajectoryGuarantees
variable {N : ℕ} {G B : Matrix (Fin N) (Fin N) ℝ} {sR sI : Fin N → ℝ}
  {uMin uMax L_PF L₀ δ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin (2 * N))} {M : ℕ → ℝ}
  (hass : SatisfiesMPGNAssumption L_PF (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax))
  (hseq : IsMPGNSequence (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) L_PF L₀ δ x M)
include hass hseq

/-- Sufficient residual-norm decrease `(δ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
‖powerFlowResidual G B sR sI (x k)‖ - ‖powerFlowResidual G B sR sI (x (k + 1))‖` along `MPG-N`. -/
theorem powerFlow_mpgn_residual_descent (k : ℕ) :
    (δ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
      ‖powerFlowResidual G B sR sI (x k)‖ - ‖powerFlowResidual G B sR sI (x (k + 1))‖ :=
  mpgn_descent_step hass hseq k

/-- **Feasible complex nodal power mismatch decrease along `MPG-N`**: every iterate stays in
`powerFlowBox N uMin uMax` and decreases the Euclidean norm of the complex power mismatch
`complexPowerInjection (admittanceMatrix G B) (polarVoltage (voltageCoord (x k))
(angleCoord (x k))) - complexLoad sR sI` by at least `(δ / 2) * ‖x (k + 1) - x k‖ ^ 2`. -/
theorem powerFlow_mpgn_mismatch_descent (k : ℕ) :
    x k ∈ powerFlowBox N uMin uMax ∧
      (δ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
        ‖complexPowerInjection (admittanceMatrix G B)
            (polarVoltage (voltageCoord (x k)) (angleCoord (x k))) - complexLoad sR sI‖ -
          ‖complexPowerInjection (admittanceMatrix G B)
              (polarVoltage (voltageCoord (x (k + 1))) (angleCoord (x (k + 1)))) -
            complexLoad sR sI‖ := by
  refine ⟨powerFlow_mpgn_mem_box hseq k, ?_⟩
  rw [norm_complexPowerInjection_sub_eq_norm_powerFlowResidual,
    norm_complexPowerInjection_sub_eq_norm_powerFlowResidual,
    packPowerFlowState_voltageCoord_angleCoord, packPowerFlowState_voltageCoord_angleCoord]
  exact mpgn_descent_step hass hseq k

/-- Monotone nonincreasing property of complex nodal power mismatches along a power flow `MPG-N`
sequence. -/
theorem antitone_powerFlow_mpgn_mismatch :
    Antitone (fun k ↦ ‖complexPowerInjection (admittanceMatrix G B)
      (polarVoltage (voltageCoord (x k)) (angleCoord (x k))) - complexLoad sR sI‖) := by
  intro i j hij; dsimp only
  rw [norm_complexPowerInjection_sub_eq_norm_powerFlowResidual,
    norm_complexPowerInjection_sub_eq_norm_powerFlowResidual,
    packPowerFlowState_voltageCoord_angleCoord, packPowerFlowState_voltageCoord_angleCoord]
  exact antitone_norm_mpgn hass hseq hij

/-- **Square-summability of step lengths** along any power flow `MPG-N` sequence. -/
theorem summable_norm_sub_sq_powerFlow_mpgn : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) :=
  summable_norm_sub_sq_mpgn hass hseq

/-- Squared step lengths `‖x (k + 1) - x k‖ ^ 2` tend to `0` along any power flow `MPG-N`
sequence. -/
theorem tendsto_norm_sub_sq_powerFlow_mpgn :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) := tendsto_norm_sub_sq_mpgn hass hseq

/-- **Asymptotic step regularity** `‖x (k + 1) - x k‖ → 0` along any power flow `MPG-N` sequence.
-/
theorem tendsto_norm_sub_powerFlow_mpgn : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
  tendsto_norm_sub_mpgn hass hseq

/-- Convergence of the complex nodal power mismatches along `MPG-N` to a finite nonnegative limit
`fStar ≥ 0`. -/
theorem exists_tendsto_powerFlow_mpgn_mismatch :
    ∃ fStar ≥ 0, Tendsto (fun k ↦ ‖complexPowerInjection (admittanceMatrix G B)
      (polarVoltage (voltageCoord (x k)) (angleCoord (x k))) - complexLoad sR sI‖)
      atTop (𝓝 fStar) := by
  obtain ⟨fStar, hfStar, hlim⟩ := exists_tendsto_norm_mpgn hass hseq
  refine ⟨fStar, hfStar, hlim.congr fun k ↦ ?_⟩
  rw [norm_complexPowerInjection_sub_eq_norm_powerFlowResidual,
    packPowerFlowState_voltageCoord_angleCoord]

/-- **Explicit $O(k^{-1/2})$ proximal subgradient stationarity bound** for `powerFlowObjective`
along any power flow `MPG-N` sequence when `3 * L_PF < μ` and `1 ≤ k`. -/
theorem powerFlow_mpgn_min_subdiffDistZero_le {μ : ℝ} (hμ : 3 * L_PF < μ) {k : ℕ}
    (hs : (Finset.Icc 1 k).Nonempty) :
    (Finset.Icc 1 k).inf' hs (fun j ↦ subdiffDistZero (powerFlowObjective G B sR sI uMin uMax)
        (proxMu μ (powerFlowObjective G B sR sI uMin uMax) (x (j - 1)))) ≤
      Real.sqrt (2 * μ ^ 3 * (‖powerFlowResidual G B sR sI (x 0)‖ -
          sInf (norm '' (powerFlowResidual G B sR sI '' powerFlowBox N uMin uMax))) /
        (δ * (μ - 3 * L_PF))) / Real.sqrt (k : ℝ) := by
  simp_rw [powerFlowObjective_def]; exact min_subdiffDistZero_proxMu_le hass hseq hμ hs

/-- **Asymptotic `=O[atTop]` $k^{-1/2}$ proximal stationarity rate** for `powerFlowObjective`
along any power flow `MPG-N` sequence when `3 * L_PF < μ`. -/
theorem isBigO_powerFlow_mpgn_min_subdiffDistZero {μ : ℝ} (hμ : 3 * L_PF < μ) :
    (fun k : ℕ ↦ @dite ℝ (Finset.Icc 1 k).Nonempty (Classical.propDecidable _)
      (fun hs ↦ (Finset.Icc 1 k).inf' hs (fun j ↦
        subdiffDistZero (powerFlowObjective G B sR sI uMin uMax)
          (proxMu μ (powerFlowObjective G B sR sI uMin uMax) (x (j - 1)))))
      (fun _ ↦ 0)) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 / 2 : ℝ)) := by
  simp_rw [powerFlowObjective_def]; exact isBigO_min_subdiffDistZero_proxMu hass hseq hμ

/-- **Subsequential limit-point Mordukhovich stationarity on AC power flow**: the limit `xBar` of
any convergent subsequence `x ∘ φ` (`StrictMono φ`) lies in `powerFlowBox N uMin uMax` and
satisfies `0 ∈ hilbertLimitingSubdiff (powerFlowObjective G B sR sI uMin uMax) xBar`. -/
theorem zero_mem_hilbertLimitingSubdiff_powerFlow_of_tendsto_subseq {φ : ℕ → ℕ}
    {xBar : EuclideanSpace ℝ (Fin (2 * N))} (hφ : StrictMono φ)
    (hlim : Tendsto (x ∘ φ) atTop (𝓝 xBar)) :
    xBar ∈ powerFlowBox N uMin uMax ∧
      (0 : EuclideanSpace ℝ (Fin (2 * N))) ∈
        hilbertLimitingSubdiff (powerFlowObjective G B sR sI uMin uMax) xBar := by
  rw [powerFlowObjective_def]
  exact zero_mem_hilbertLimitingSubdiff_of_tendsto_subseq hass hseq hφ hlim

/-- **Cluster-point Mordukhovich stationarity on AC power flow**: every cluster point `xBar` of `x`
along `atTop` is feasible in `powerFlowBox N uMin uMax` and stationary for `powerFlowObjective`. -/
theorem zero_mem_hilbertLimitingSubdiff_powerFlow_of_mapClusterPt
    {xBar : EuclideanSpace ℝ (Fin (2 * N))} (hcl : MapClusterPt xBar atTop x) :
    xBar ∈ powerFlowBox N uMin uMax ∧
      (0 : EuclideanSpace ℝ (Fin (2 * N))) ∈
        hilbertLimitingSubdiff (powerFlowObjective G B sR sI uMin uMax) xBar := by
  rw [powerFlowObjective_def]; exact zero_mem_hilbertLimitingSubdiff_of_mapClusterPt hass hseq hcl

/-- **Unconditional existence of a feasible Mordukhovich-stationary cluster point for AC power flow
`MPG-N`**: because `powerFlowBox N uMin uMax` is compact, every `MPG-N` sequence `x` admits a
strictly increasing index map `φ : ℕ → ℕ` and a cluster point `xBar ∈ powerFlowBox N uMin uMax`
such that `x ∘ φ → xBar` and `0 ∈ hilbertLimitingSubdiff (powerFlowObjective G B sR sI uMin uMax)
xBar` without any Jacobian nondegeneracy assumption. -/
theorem exists_stationary_clusterPt_powerFlow_mpgn :
    ∃ (xBar : EuclideanSpace ℝ (Fin (2 * N))) (φ : ℕ → ℕ),
      xBar ∈ powerFlowBox N uMin uMax ∧ StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xBar) ∧
      MapClusterPt xBar atTop x ∧
      (0 : EuclideanSpace ℝ (Fin (2 * N))) ∈
        hilbertLimitingSubdiff (powerFlowObjective G B sR sI uMin uMax) xBar := by
  obtain ⟨xBar, hxBar, φ, hφ, hlim⟩ :=
    (isCompact_powerFlowBox N uMin uMax).tendsto_subseq fun k ↦ powerFlow_mpgn_mem_box hseq k
  have hstat := (zero_mem_hilbertLimitingSubdiff_powerFlow_of_tendsto_subseq hass hseq hφ hlim).2
  exact ⟨xBar, φ, hxBar, hφ, hlim, hlim.mapClusterPt.of_comp hφ.tendsto_atTop, hstat⟩

end TrajectoryGuarantees
end PowerFlowGlobalConvergence

/-! ### 5. Interior Subdifferential, Planted-Load Optimality, and 2-Bus Benchmark -/

section PlantedLoadAndTwoBusBenchmark

section InteriorAndPlantedGeneral
variable {N : ℕ} (G B : Matrix (Fin N) (Fin N) ℝ) (sR sI : Fin N → ℝ)

/-- Any state `x` satisfying strict voltage-magnitude and phase-angle box inequalities lies in the
topological interior of `powerFlowBox N uMin uMax` (`powerFlowBox N uMin uMax ∈ 𝓝 x`). -/
theorem powerFlowBox_mem_nhds_of_strict_bounds {uMin uMax : ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * N))}
    (hu : ∀ i : Fin N, uMin < voltageCoord x i ∧ voltageCoord x i < uMax)
    (hθ : ∀ i : Fin N, -Real.pi < angleCoord x i ∧ angleCoord x i < Real.pi) :
    powerFlowBox N uMin uMax ∈ 𝓝 x := by
  let U : Set (EuclideanSpace ℝ (Fin (2 * N))) :=
    (⋂ i : Fin N, (fun z ↦ voltageCoord z i) ⁻¹' Ioo uMin uMax) ∩
      (⋂ i : Fin N, (fun z ↦ angleCoord z i) ⁻¹' Ioo (-Real.pi) Real.pi)
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
        (((ContinuousLinearMap.proj i).comp voltageProjL).continuous)) |>.inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
        (((ContinuousLinearMap.proj i).comp angleProjL).continuous))
  refine Filter.mem_of_superset (hU_open.mem_nhds ⟨mem_iInter.2 hu, mem_iInter.2 hθ⟩) fun z hz ↦ ?_
  exact ⟨fun i ↦ ⟨(mem_iInter.1 hz.1 i).1.le, (mem_iInter.1 hz.1 i).2.le⟩,
    fun i ↦ ⟨(mem_iInter.1 hz.2 i).1.le, (mem_iInter.1 hz.2 i).2.le⟩⟩

/-- **Singleton collapse of `hilbertLimitingSubdiff` at interior non-zero-residual states**: if
`powerFlowBox N uMin uMax ∈ 𝓝 x` and `powerFlowResidual G B sR sI x ≠ 0`, then
`hilbertLimitingSubdiff (powerFlowObjective G B sR sI uMin uMax) x` equals the singleton
`{‖powerFlowResidual G B sR sI x‖⁻¹ • powerFlowHalfSqSumGrad G B sR sI x}`. -/
theorem hilbertLimitingSubdiff_powerFlowObjective_of_mem_nhds {uMin uMax : ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * N))} (hnhds : powerFlowBox N uMin uMax ∈ 𝓝 x)
    (hx : powerFlowResidual G B sR sI x ≠ 0) :
    hilbertLimitingSubdiff (powerFlowObjective G B sR sI uMin uMax) x =
      {‖powerFlowResidual G B sR sI x‖⁻¹ • powerFlowHalfSqSumGrad G B sR sI x} := by
  have hx_mem : x ∈ powerFlowBox N uMin uMax := mem_of_mem_nhds hnhds
  let g : EuclideanSpace ℝ (Fin (2 * N)) → ℝ := fun z ↦ ‖powerFlowResidual G B sR sI z‖
  have hg_cd : ContDiffAt ℝ 1 g x :=
    ((contDiff_powerFlowResidual G B sR sI).contDiffAt.norm ℝ hx).of_le le_top
  have hg_fderiv : fderiv ℝ g x = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (2 * N)))
      (‖powerFlowResidual G B sR sI x‖⁻¹ • powerFlowHalfSqSumGrad G B sR sI x) :=
    (hasGradientAt_norm_powerFlowResidual G B sR sI hx).hasFDerivAt.fderiv
  have hobj_eq : powerFlowObjective G B sR sI uMin uMax =
      fun y ↦ charIndicator (powerFlowBox N uMin uMax) y + (g y : EReal) := by
    ext y; rw [powerFlowObjective_def, constrainedLSObjective_def, add_comm]
  ext v
  rw [← toDual_mem_limitingSubdiff_iff, hobj_eq, mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      hg_cd, mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hx_mem,
    limitingNormalCone_eq_frechetNormalCone_of_convex (convex_powerFlowBox N uMin uMax) hx_mem,
    frechetNormalCone_eq_singleton_zero_of_mem_nhds hnhds, mem_singleton_iff, sub_eq_zero,
    hg_fderiv, EmbeddingLike.apply_eq_iff_eq, mem_singleton_iff]

/-- At any interior state `x` (`powerFlowBox N uMin uMax ∈ 𝓝 x`) with nonzero residual
`powerFlowResidual G B sR sI x ≠ 0`, Mordukhovich stationarity `0 ∈ hilbertLimitingSubdiff` holds
if and only if `powerFlowHalfSqSumGrad G B sR sI x = 0`. -/
theorem zero_mem_hilbertLimitingSubdiff_powerFlowObjective_iff_of_mem_nhds {uMin uMax : ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * N))} (hnhds : powerFlowBox N uMin uMax ∈ 𝓝 x)
    (hx : powerFlowResidual G B sR sI x ≠ 0) :
    (0 : EuclideanSpace ℝ (Fin (2 * N))) ∈
        hilbertLimitingSubdiff (powerFlowObjective G B sR sI uMin uMax) x ↔
      powerFlowHalfSqSumGrad G B sR sI x = 0 := by
  rw [hilbertLimitingSubdiff_powerFlowObjective_of_mem_nhds G B sR sI hnhds hx, mem_singleton_iff,
    eq_comm, smul_eq_zero]
  simp [inv_ne_zero (norm_ne_zero_iff.2 hx)]

/-- Exact zero residual at `xStar` when active and reactive loads `(sR, sI)` are planted as
`activePower G B (voltageCoord xStar) (angleCoord xStar)` and
`reactivePower G B (voltageCoord xStar) (angleCoord xStar)`. -/
@[simp, grind =] theorem plantedLoad_powerFlowResidual_self
    (xStar : EuclideanSpace ℝ (Fin (2 * N))) :
    powerFlowResidual G B (activePower G B (voltageCoord xStar) (angleCoord xStar))
      (reactivePower G B (voltageCoord xStar) (angleCoord xStar)) xStar = 0 := by
  rw [powerFlowResidual_def]; simp only [sub_self]; exact packPowerFlowState_zero

/-- Exact complex power balance `complexPowerInjection = complexLoad` for planted loads at `xStar`.
-/
theorem plantedLoad_complexPowerInjection_eq (xStar : EuclideanSpace ℝ (Fin (2 * N))) :
    complexPowerInjection (admittanceMatrix G B)
        (polarVoltage (voltageCoord xStar) (angleCoord xStar)) =
      complexLoad (activePower G B (voltageCoord xStar) (angleCoord xStar))
        (reactivePower G B (voltageCoord xStar) (angleCoord xStar)) := by
  ext i; rw [complexPowerInjection_polar_eq, complexLoad_apply]

/-- **Planted-load global optimality and stationarity**: for any `N : ℕ`, admittance matrices
`G, B`, bounds `uMin, uMax`, and feasible target state `xStar ∈ powerFlowBox N uMin uMax`, setting
`sR := activePower G B (voltageCoord xStar) (angleCoord xStar)` and
`sI := reactivePower G B (voltageCoord xStar) (angleCoord xStar)` yields zero residual at `xStar`,
global minimization of both `powerFlowObjective` and `powerFlowSqObjective` at `xStar`, and
Mordukhovich stationarity `0 ∈ hilbertLimitingSubdiff (powerFlowObjective ...) xStar`. -/
theorem isMinOn_powerFlowObjective_planted_load {uMin uMax : ℝ}
    {xStar : EuclideanSpace ℝ (Fin (2 * N))} (hxStar : xStar ∈ powerFlowBox N uMin uMax) :
    let sR := activePower G B (voltageCoord xStar) (angleCoord xStar)
    let sI := reactivePower G B (voltageCoord xStar) (angleCoord xStar)
    powerFlowResidual G B sR sI xStar = 0 ∧
      IsMinOn (powerFlowObjective G B sR sI uMin uMax) Set.univ xStar ∧
      IsMinOn (powerFlowSqObjective G B sR sI uMin uMax) Set.univ xStar ∧
      (0 : EuclideanSpace ℝ (Fin (2 * N))) ∈
        hilbertLimitingSubdiff (powerFlowObjective G B sR sI uMin uMax) xStar := by
  intro sR sI
  have hres : powerFlowResidual G B sR sI xStar = 0 := plantedLoad_powerFlowResidual_self G B xStar
  have hf_val : powerFlowObjective G B sR sI uMin uMax xStar = 0 := by
    rw [powerFlowObjective_of_mem hxStar, hres, norm_zero, EReal.coe_zero]
  have hmin : IsMinOn (powerFlowObjective G B sR sI uMin uMax) Set.univ xStar :=
    isMinOn_univ_iff.2 fun y ↦ hf_val ▸ powerFlowObjective_nonneg G B sR sI uMin uMax y
  have hmin_sq : IsMinOn (powerFlowSqObjective G B sR sI uMin uMax) Set.univ xStar :=
    (isMinOn_powerFlowObjective_iff_isMinOn_powerFlowSqObjective G B sR sI uMin uMax).1 hmin
  have hstat_dual : (0 : EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ) ∈
      limitingSubdiff (powerFlowObjective G B sR sI uMin uMax) xStar :=
    zero_mem_limitingSubdiff_of_isMinOn (powerFlowObjective_ne_bot G B sR sI uMin uMax xStar)
      (by rw [hf_val]; exact EReal.zero_ne_top) Filter.univ_mem hmin
  exact ⟨hres, hmin, hmin_sq, toDual_mem_limitingSubdiff_iff.1 (by rwa [map_zero])⟩

end InteriorAndPlantedGeneral

section ConcreteTwoBusBenchmark

private def benchTwoBusG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ if i = k then 1 else -1
private def benchTwoBusB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ if i = k then -2 else 2
private noncomputable def benchTwoBusStar : EuclideanSpace ℝ (Fin (2 * 2)) :=
  packPowerFlowState (fun _ ↦ 1) (fun _ ↦ 0)
private noncomputable def benchTwoBusInit : EuclideanSpace ℝ (Fin (2 * 2)) :=
  packPowerFlowState (fun _ ↦ 1) (fun k ↦ if k = 0 then Real.pi / 2 else 0)

private lemma benchTwoBus_init_props :
    let sR := activePower benchTwoBusG benchTwoBusB (voltageCoord benchTwoBusStar)
      (angleCoord benchTwoBusStar)
    let sI := reactivePower benchTwoBusG benchTwoBusB (voltageCoord benchTwoBusStar)
      (angleCoord benchTwoBusStar)
    powerFlowBox 2 (9 / 10) (11 / 10) ∈ 𝓝 benchTwoBusInit ∧
      0 < ‖powerFlowResidual benchTwoBusG benchTwoBusB sR sI benchTwoBusInit‖ ∧
      powerFlowHalfSqSumGrad benchTwoBusG benchTwoBusB sR sI benchTwoBusInit ≠ 0 := by
  intro sR sI
  have hx₀_nhds : powerFlowBox 2 (9 / 10) (11 / 10) ∈ 𝓝 benchTwoBusInit :=
    powerFlowBox_mem_nhds_of_strict_bounds
      (fun _ ↦ by simp [benchTwoBusInit]; constructor <;> norm_num)
      (fun k ↦ by
        simp only [benchTwoBusInit, angleCoord_packPowerFlowState]
        split_ifs <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hsR_zero (i : Fin 2) : sR i = 0 := by
    simp only [sR, benchTwoBusStar, voltageCoord_packPowerFlowState, angleCoord_packPowerFlowState,
      activePower_def, Fin.sum_univ_two, sub_self, Real.cos_zero, Real.sin_zero]
    fin_cases i <;> simp [benchTwoBusG, benchTwoBusB]
  have hsI_zero (i : Fin 2) : sI i = 0 := by
    simp only [sI, benchTwoBusStar, voltageCoord_packPowerFlowState, angleCoord_packPowerFlowState,
      reactivePower_def, Fin.sum_univ_two, sub_self, Real.cos_zero, Real.sin_zero]
    fin_cases i <;> simp [benchTwoBusG, benchTwoBusB]
  have hp₀ : activePower benchTwoBusG benchTwoBusB (voltageCoord benchTwoBusInit)
        (angleCoord benchTwoBusInit) 0 = 3 ∧
      activePower benchTwoBusG benchTwoBusB (voltageCoord benchTwoBusInit)
        (angleCoord benchTwoBusInit) 1 = -1 := by
    simp only [benchTwoBusInit, voltageCoord_packPowerFlowState, angleCoord_packPowerFlowState,
      activePower_def, Fin.sum_univ_two, benchTwoBusG, benchTwoBusB, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, sub_self, sub_zero, zero_sub, Real.cos_zero,
      Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg]
    norm_num
  have hq₀ : reactivePower benchTwoBusG benchTwoBusB (voltageCoord benchTwoBusInit)
        (angleCoord benchTwoBusInit) 0 = 1 ∧
      reactivePower benchTwoBusG benchTwoBusB (voltageCoord benchTwoBusInit)
        (angleCoord benchTwoBusInit) 1 = 3 := by
    simp only [benchTwoBusInit, voltageCoord_packPowerFlowState, angleCoord_packPowerFlowState,
      reactivePower_def, Fin.sum_univ_two, benchTwoBusG, benchTwoBusB, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, sub_self, sub_zero, zero_sub, Real.cos_zero,
      Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg]
    norm_num
  have hres₀_sq : ‖powerFlowResidual benchTwoBusG benchTwoBusB sR sI benchTwoBusInit‖ ^ 2 = 20 := by
    rw [powerFlowResidual_def, norm_packPowerFlowState_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      hp₀.1, hp₀.2, hq₀.1, hq₀.2, hsR_zero 0, hsR_zero 1, hsI_zero 0, hsI_zero 1]
    norm_num
  have hres₀_pos : 0 < ‖powerFlowResidual benchTwoBusG benchTwoBusB sR sI benchTwoBusInit‖ := by
    by_contra hle
    have h0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
    rw [h0] at hres₀_sq; norm_num at hres₀_sq
  have hgrad₀_coord : voltageCoord
      (powerFlowHalfSqSumGrad benchTwoBusG benchTwoBusB sR sI benchTwoBusInit) 0 = 20 := by
    have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [powerFlowHalfSqSumGrad_def, Fin.sum_univ_two]
    simp only [voltageCoord_add, voltageCoord_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hp₀.1, hp₀.2, hq₀.1, hq₀.2, hsR_zero 0, hsR_zero 1, hsI_zero 0, hsI_zero 1, sub_zero,
      voltageCoord_activePowerGrad, voltageCoord_reactivePowerGrad, Fin.isValue, ↓reduceIte,
      zero_ne_one]
    rw [dpDuDiag_def, dqDuDiag_def, herase0, Finset.sum_singleton, Finset.sum_singleton,
      dpDuOffDiag_def, dqDuOffDiag_def]
    simp only [benchTwoBusInit, voltageCoord_packPowerFlowState, angleCoord_packPowerFlowState,
      benchTwoBusG, benchTwoBusB, Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, sub_zero, zero_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg,
      Real.sin_neg]
    norm_num
  refine ⟨hx₀_nhds, hres₀_pos, fun hg0 ↦ ?_⟩
  rw [hg0, voltageCoord_zero, Pi.zero_apply] at hgrad₀_coord; norm_num at hgrad₀_coord

/-- **Non-degenerate $2$-bus planted-load `MPG-N` convergence benchmark with everywhere-singular
Jacobian**: exhibits a concrete lossy inductive $2$-bus network (`G 0 1 ≠ 0`, `B 0 1 ≠ 0`) on
`powerFlowBox 2 (9 / 10) (11 / 10)`, a planted global optimum `xStar`, a strictly positive-mismatch
non-stationary feasible initialization `x₀`, and an explicit `MPG-N` trajectory `(x, M)` starting
at `x 0 = x₀` such that:
1. At every state `z : EuclideanSpace ℝ (Fin (2 * 2))`, `fderiv ℝ (powerFlowResidual G B sR sI) z`
   fails to be injective (so uniform Jacobian singular-value nondegeneracy fails everywhere on the
   initial sublevel set);
2. The first `MPG-N` step makes a nontrivial move `x 1 ≠ x₀` and strictly decreases the power flow
   residual norm `‖powerFlowResidual G B sR sI (x 1)‖ < ‖powerFlowResidual G B sR sI x₀‖`;
3. Proximal subgradient norms decay at the global `=O[atTop]` rate $O(k^{-1/2})$, and `x` admits a
   subsequence converging to a feasible Mordukhovich-stationary point
   `xBar ∈ powerFlowBox 2 (9 / 10) (11 / 10)`. -/
theorem exists_two_bus_planted_mpgn_convergence :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (xStar x₀ : EuclideanSpace ℝ (Fin (2 * 2)))
      (L_PF L₀ δ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin (2 * 2))) (M : ℕ → ℝ),
      let sR := activePower G B (voltageCoord xStar) (angleCoord xStar)
      let sI := reactivePower G B (voltageCoord xStar) (angleCoord xStar)
      G 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧
      xStar ∈ powerFlowBox 2 (9 / 10) (11 / 10) ∧
      powerFlowResidual G B sR sI xStar = 0 ∧
      IsMinOn (powerFlowObjective G B sR sI (9 / 10) (11 / 10)) Set.univ xStar ∧
      x₀ ∈ powerFlowBox 2 (9 / 10) (11 / 10) ∧
      0 < ‖powerFlowResidual G B sR sI x₀‖ ∧
      (0 : EuclideanSpace ℝ (Fin (2 * 2))) ∉
        hilbertLimitingSubdiff (powerFlowObjective G B sR sI (9 / 10) (11 / 10)) x₀ ∧
      (∀ z : EuclideanSpace ℝ (Fin (2 * 2)),
        ¬ Function.Injective (fderiv ℝ (powerFlowResidual G B sR sI) z)) ∧
      SatisfiesMPGNAssumption L_PF (powerFlowResidual G B sR sI)
        (powerFlowBox 2 (9 / 10) (11 / 10)) ∧
      IsMPGNSequence (powerFlowResidual G B sR sI) (powerFlowBox 2 (9 / 10) (11 / 10))
        L_PF L₀ δ x M ∧
      x 0 = x₀ ∧ x 1 ≠ x₀ ∧
      ‖powerFlowResidual G B sR sI (x 1)‖ < ‖powerFlowResidual G B sR sI x₀‖ ∧
      ((fun k : ℕ ↦ @dite ℝ (Finset.Icc 1 k).Nonempty (Classical.propDecidable _)
        (fun hs ↦ (Finset.Icc 1 k).inf' hs (fun j ↦
          subdiffDistZero (powerFlowObjective G B sR sI (9 / 10) (11 / 10))
            (proxMu (3 * L_PF + 1) (powerFlowObjective G B sR sI (9 / 10) (11 / 10)) (x (j - 1)))))
        (fun _ ↦ 0)) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 / 2 : ℝ))) ∧
      ∃ (xBar : EuclideanSpace ℝ (Fin (2 * 2))) (φ : ℕ → ℕ),
        xBar ∈ powerFlowBox 2 (9 / 10) (11 / 10) ∧ StrictMono φ ∧
        Tendsto (x ∘ φ) atTop (𝓝 xBar) ∧
        (0 : EuclideanSpace ℝ (Fin (2 * 2))) ∈
          hilbertLimitingSubdiff (powerFlowObjective G B sR sI (9 / 10) (11 / 10)) xBar := by
  set sR : Fin 2 → ℝ := activePower benchTwoBusG benchTwoBusB (voltageCoord benchTwoBusStar)
    (angleCoord benchTwoBusStar)
  set sI : Fin 2 → ℝ := reactivePower benchTwoBusG benchTwoBusB (voltageCoord benchTwoBusStar)
    (angleCoord benchTwoBusStar)
  have hxStar_mem : benchTwoBusStar ∈ powerFlowBox 2 (9 / 10) (11 / 10) :=
    packPowerFlowState_mem_powerFlowBox_iff.2
      ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  obtain ⟨hx₀_nhds, hres₀_pos, hgrad₀_ne⟩ := benchTwoBus_init_props
  have hx₀_mem : benchTwoBusInit ∈ powerFlowBox 2 (9 / 10) (11 / 10) := mem_of_mem_nhds hx₀_nhds
  have hnot_stat₀ : (0 : EuclideanSpace ℝ (Fin (2 * 2))) ∉
      hilbertLimitingSubdiff (powerFlowObjective benchTwoBusG benchTwoBusB sR sI (9 / 10) (11 / 10))
        benchTwoBusInit :=
    (zero_mem_hilbertLimitingSubdiff_powerFlowObjective_iff_of_mem_nhds benchTwoBusG benchTwoBusB
      sR sI hx₀_nhds (norm_ne_zero_iff.1 hres₀_pos.ne')).not.2 hgrad₀_ne
  set L_PF : ℝ := powerFlowLipConst benchTwoBusG benchTwoBusB sR sI (9 / 10) (11 / 10)
  have hL_pos : 0 < L_PF := powerFlowLipConst_pos benchTwoBusG benchTwoBusB sR sI (9 / 10) (11 / 10)
  set δ : ℝ := L_PF / 2
  have hδ_pos : 0 < δ := half_pos hL_pos
  let x : ℕ → EuclideanSpace ℝ (Fin (2 * 2)) :=
    mpgnConstSeq (powerFlowResidual benchTwoBusG benchTwoBusB sR sI)
      (powerFlowBox 2 (9 / 10) (11 / 10)) (L_PF + δ) benchTwoBusInit
  have hass : SatisfiesMPGNAssumption L_PF (powerFlowResidual benchTwoBusG benchTwoBusB sR sI)
      (powerFlowBox 2 (9 / 10) (11 / 10)) :=
    satisfiesMPGNAssumption_powerFlow benchTwoBusG benchTwoBusB sR sI (by norm_num)
  have hseq : IsMPGNSequence (powerFlowResidual benchTwoBusG benchTwoBusB sR sI)
      (powerFlowBox 2 (9 / 10) (11 / 10)) L_PF L_PF δ x (fun _ ↦ L_PF + δ) :=
    isMPGNSequence_const_powerFlow benchTwoBusG benchTwoBusB sR sI hx₀_mem hL_pos
      (by linarith) hδ_pos (by dsimp [δ]; linarith)
  have hx1_ne : x 1 ≠ benchTwoBusInit := fun hx1 ↦ by
    have hconst (k : ℕ) : x k = benchTwoBusInit := by
      induction k with
      | zero => rfl
      | succ k ih => change mpgnStep _ _ _ (x k) = benchTwoBusInit; rw [ih]; exact hx1
    exact hnot_stat₀ (zero_mem_hilbertLimitingSubdiff_powerFlow_of_tendsto_subseq hass hseq
      strictMono_id (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)).2
  have hstrict_desc : ‖powerFlowResidual benchTwoBusG benchTwoBusB sR sI (x 1)‖ <
      ‖powerFlowResidual benchTwoBusG benchTwoBusB sR sI benchTwoBusInit‖ := by
    have hd := powerFlow_mpgn_residual_descent hass hseq 0
    have hpos_step : 0 < (δ / 2) * ‖x 1 - x 0‖ ^ 2 :=
      mul_pos (half_pos hδ_pos) (sq_pos_of_pos (norm_sub_pos_iff.2 hx1_ne))
    change (δ / 2) * ‖x 1 - x 0‖ ^ 2 ≤
      ‖powerFlowResidual benchTwoBusG benchTwoBusB sR sI benchTwoBusInit‖ -
        ‖powerFlowResidual benchTwoBusG benchTwoBusB sR sI (x 1)‖ at hd
    linarith
  obtain ⟨hres_star, hmin_star, _, _⟩ :=
    isMinOn_powerFlowObjective_planted_load benchTwoBusG benchTwoBusB hxStar_mem
  obtain ⟨xBar, φ, hxBar_mem, hφ, hlim, _, hxBar_stat⟩ :=
    exists_stationary_clusterPt_powerFlow_mpgn hass hseq
  exact ⟨benchTwoBusG, benchTwoBusB, benchTwoBusStar, benchTwoBusInit, L_PF, L_PF, δ, x,
    fun _ ↦ L_PF + δ, by norm_num [benchTwoBusG], by norm_num [benchTwoBusB], hxStar_mem,
    hres_star, hmin_star, hx₀_mem, hres₀_pos, hnot_stat₀,
    not_injective_fderiv_powerFlowResidual (by decide) benchTwoBusG benchTwoBusB sR sI,
    hass, hseq, rfl, hx1_ne, hstrict_desc,
    isBigO_powerFlow_mpgn_min_subdiffDistZero hass hseq (by linarith),
    ⟨xBar, φ, hxBar_mem, hφ, hlim, hxBar_stat⟩⟩

end ConcreteTwoBusBenchmark
end PlantedLoadAndTwoBusBenchmark

end Papers.arxiv_2504_00783
end
