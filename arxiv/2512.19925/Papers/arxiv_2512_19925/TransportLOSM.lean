module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Weight Window Method for Global Time-Dependent Monte Carlo Particle Transport
   Calculations", arXiv:2512.19925v2, https://arxiv.org/abs/2512.19925v2, DOI:
   https://doi.org/10.1080/23324309.2026.2638248. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_19925.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous 1D Slab Transport and Low-Order Second-Moment (LOSM) Equations

This module formalizes the continuous one-group, time-dependent 1D slab neutron transport equation
and the derivation of the continuous low-order second-moment (LOSM) system from Section 3 of
Shaw and Anistratov (`arXiv:2512.19925v2`), together with symmetry and positivity of the reduced
spatial LOSM differential operator mentioned in Section 1.

## Main declarations

* `TransportProblem`, `IsAdmissible`, `scalarFlux`, `current`, `closureF`, `halfCurrentLeft`,
  `halfCurrentRight`, `boundaryClosurePL`, `boundaryClosurePR`, `phiIni`, `jIni`,
  `IsClassicalTransportSol`, `IsClassicalLOSMSol`, `losmSpatialOp`: continuous problem
  definitions, angular moments, closures, and classical solution predicates (imported from `Defs`),
  along with `isAdmissible_iff`, `IsClassicalTransportSol.hasDerivAt_t`, and
  `IsClassicalTransportSol.hasDerivAt_x`.
* `losm_balance_of_transport`, `losm_moment_of_transport`, `losm_bc_left_of_transport`,
  `losm_bc_right_of_transport`, `isClassicalLOSMSol_of_transport`: derivation of the LOSM balance,
  first-moment, initial, and boundary equations via Leibniz differentiation under the angular
  integral.
* `losmSpatialOp_bilinear`, `losmSpatialOp_symmetric`, `losmSpatialOp_pos`,
  `losmSpatialOp_nonneg`: symmetry and energy identity for the reduced spatial LOSM operator under
  homogeneous Marshak/Robin boundary conditions.
* `witnessProblem`, `witness_isClassicalTransportSol`, `witness_isClassicalLOSMSol`,
  `losm_bc_right_printed_counterexample`: non-vacuity witness and explicit counterexample to the
  printed right-boundary discrepancy in Eq. `\eqref{losm-bcs}` (line 211) of `arXiv:2512.19925v2`.

## Source correspondence

* Section 1 (line 100): self-adjointness of the LOSM spatial differential operator (`losmSpatialOp`,
  `losmSpatialOp_symmetric`).
* Section 3 (lines 174–235), Eqs. `\eqref{eqn:HO_transport}`–`\eqref{F}`: continuous transport
  problem, angular moments, closure functionals `F`, `P_L`, `P_R`, and continuous LOSM balance,
  moment, boundary, and initial conditions.

## Formalization Notes

In `arXiv:2512.19925v2`, Section 3, Eq. `\eqref{losm-bcs}` (line 211) prints the right-boundary
LOSM condition as `J(X, t) = \frac{1}{2}\phi(0, t) + 2 J_R(t) - P_R(t)`, placing `\phi(0, t)`
rather than `\phi(X, t)` in the first term (compare Eq. `\eqref{losm-disc-bc}` using
`\phi_{I+1}^n`). Theorem `losm_bc_right_of_transport` derives the transport-consistent boundary
relation with `\phi(X, t)`, and `losm_bc_right_printed_counterexample` exhibits a nonnegative
stationary pure-scattering transport solution on `[0, 1]` where `J(1, t) = -2/3` while the
printed expression evaluates to `-5/3`.
-/

public section

namespace Papers.arxiv_2512_19925

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### 1D Slab Transport Problem and Angular Moments -/

/-- Unfolding characterization of `IsAdmissible`. -/
theorem isAdmissible_iff (P : TransportProblem) :
    IsAdmissible P ↔
      0 < P.v ∧ 0 < P.X ∧
        (∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
          0 ≤ P.sigmaT x t ∧ 0 ≤ P.sigmaS x t ∧ 0 ≤ P.sigmaF x t ∧
            0 ≤ P.nuF x t ∧ 0 ≤ P.q x t) := by
  constructor
  · intro h
    exact ⟨h.v_pos, h.X_pos, fun x hx t ht ↦
      ⟨h.sigmaT_nonneg x hx t ht, h.sigmaS_nonneg x hx t ht, h.sigmaF_nonneg x hx t ht,
        h.nuF_nonneg x hx t ht, h.q_nonneg x hx t ht⟩⟩
  · rintro ⟨hv, hX, h⟩
    exact
      { v_pos := hv
        X_pos := hX
        sigmaT_nonneg := fun x hx t ht ↦ (h x hx t ht).1
        sigmaS_nonneg := fun x hx t ht ↦ (h x hx t ht).2.1
        sigmaF_nonneg := fun x hx t ht ↦ (h x hx t ht).2.2.1
        nuF_nonneg := fun x hx t ht ↦ (h x hx t ht).2.2.2.1
        q_nonneg := fun x hx t ht ↦ (h x hx t ht).2.2.2.2 }

/-! ### Classical Transport and LOSM Solution Predicates -/

/-- Pointwise time derivative extracted from `IsClassicalTransportSol`. -/
theorem IsClassicalTransportSol.hasDerivAt_t {P : TransportProblem}
    {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ} (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {x μ t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (hμ : μ ∈ Set.Icc (-1) 1) (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ψ x μ s) (ψ_t x μ t) t := by
  obtain ⟨s, hs, _, _, _, _, hreg⟩ := hsol.time_reg x hx t ht
  exact (hreg μ hμ t (mem_of_mem_nhds hs)).2

/-- Pointwise spatial derivative extracted from `IsClassicalTransportSol`. -/
theorem IsClassicalTransportSol.hasDerivAt_x {P : TransportProblem}
    {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ} (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {x μ t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (hμ : μ ∈ Set.Icc (-1) 1) (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ ψ y μ t) (ψ_x x μ t) x := by
  obtain ⟨u, hu, _, _, _, _, hreg⟩ := hsol.space_reg x hx t ht
  exact (hreg μ hμ x (mem_of_mem_nhds hu)).2

/-! ### Derivation of the LOSM System from Transport -/

private lemma hasDerivAt_weighted_integral
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Icc (-1) 1))
    (hw_le : ∀ μ ∈ Set.Icc (-1) 1, ‖w μ‖ ≤ 1)
    {f f' : ℝ → ℝ → ℝ} {p₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 p₀)
    (hf_int : IntervalIntegrable (f p₀) volume (-1) 1)
    (hf_meas : ∀ p ∈ s, AEStronglyMeasurable (f p) (volume.restrict (Ι (-1) 1)))
    (hf'_meas : AEStronglyMeasurable (f' p₀) (volume.restrict (Ι (-1) 1)))
    {B : ℝ → ℝ} (hB_int : IntervalIntegrable B volume (-1) 1)
    (h_reg : ∀ μ ∈ Set.Icc (-1) 1, ∀ p ∈ s,
      ‖f' p μ‖ ≤ B μ ∧ HasDerivAt (fun r ↦ f r μ) (f' p μ) p) :
    IntervalIntegrable (fun μ ↦ w μ * f' p₀ μ) volume (-1) 1 ∧
      HasDerivAt (fun p ↦ ∫ μ in (-1 : ℝ)..1, w μ * f p μ)
        (∫ μ in (-1 : ℝ)..1, w μ * f' p₀ μ) p₀ := by
  have h_uIoc : Ι (-1 : ℝ) 1 ⊆ Set.Icc (-1) 1 := by
    rw [Set.uIoc_of_le (by norm_num)]
    exact Set.Ioc_subset_Icc_self
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ι (-1) 1)) :=
    (hw_cont.mono h_uIoc).aestronglyMeasurable measurableSet_uIoc
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (E := ℝ) (F := fun p μ ↦ w μ * f p μ) (F' := fun p μ ↦ w μ * f' p μ)
    hs ?_ ?_ ?_ ?_ hB_int ?_
  · refine Filter.Eventually.mono hs fun p hp ↦ hw_meas.mul (hf_meas p hp)
  · refine hf_int.continuousOn_mul ?_
    rwa [Set.uIcc_of_le (by norm_num)]
  · exact hw_meas.mul hf'_meas
  · refine Filter.Eventually.of_forall fun μ hμ p hp ↦ ?_
    have hμ_icc : μ ∈ Set.Icc (-1) 1 := h_uIoc hμ
    calc
      ‖w μ * f' p μ‖ = ‖w μ‖ * ‖f' p μ‖ := norm_mul _ _
      _ ≤ 1 * B μ := by
        exact mul_le_mul (hw_le μ hμ_icc) (h_reg μ hμ_icc p hp).1
          (norm_nonneg _) zero_le_one
      _ = B μ := one_mul _
  · refine Filter.Eventually.of_forall fun μ hμ p hp ↦ ?_
    exact (h_reg μ (h_uIoc hμ) p hp).2.const_mul (w μ)

private lemma hasDerivAt_weighted_time
    {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Icc (-1) 1))
    (hw_le : ∀ μ ∈ Set.Icc (-1) 1, ‖w μ‖ ≤ 1)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht : 0 ≤ t) :
    IntervalIntegrable (fun μ ↦ w μ * ψ_t x μ t) volume (-1) 1 ∧
      HasDerivAt (fun s ↦ ∫ μ in (-1 : ℝ)..1, w μ * ψ x μ s)
        (∫ μ in (-1 : ℝ)..1, w μ * ψ_t x μ t) t := by
  obtain ⟨s, hs, hψ_meas, hψt_meas, B, hB_int, hreg⟩ := hsol.time_reg x hx t ht
  exact hasDerivAt_weighted_integral hw_cont hw_le hs (hsol.integrable x hx t ht)
    hψ_meas hψt_meas hB_int hreg

private lemma hasDerivAt_weighted_space
    {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Icc (-1) 1))
    (hw_le : ∀ μ ∈ Set.Icc (-1) 1, ‖w μ‖ ≤ 1)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht : 0 ≤ t) :
    IntervalIntegrable (fun μ ↦ w μ * ψ_x x μ t) volume (-1) 1 ∧
      HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, w μ * ψ y μ t)
        (∫ μ in (-1 : ℝ)..1, w μ * ψ_x x μ t) x := by
  obtain ⟨u, hu, hψ_meas, hψx_meas, B, hB_int, hreg⟩ := hsol.space_reg x hx t ht
  exact hasDerivAt_weighted_integral hw_cont hw_le hu (hsol.integrable x hx t ht)
    hψ_meas hψx_meas hB_int hreg

private lemma weight_one_le (μ : ℝ) (_ : μ ∈ Set.Icc (-1 : ℝ) 1) : ‖(1 : ℝ)‖ ≤ 1 := by
  norm_num

private lemma weight_id_le (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) : ‖μ‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact hμ

private lemma weight_closure_le (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(1 / 3 : ℝ) - μ ^ 2‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith [hμ.1, hμ.2]
  have hμ2_nonneg : 0 ≤ μ ^ 2 := sq_nonneg μ
  constructor <;> linarith

/-- Time differentiability of the scalar flux under `IsClassicalTransportSol`. -/
theorem scalarFlux_hasDerivAt_t {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ scalarFlux ψ x s) (∫ μ in (-1 : ℝ)..1, ψ_t x μ t) t := by
  have h := hasDerivAt_weighted_time hsol continuousOn_const weight_one_le hx ht
  simpa [scalarFlux_def] using h.2

/-- Spatial differentiability of the scalar flux under `IsClassicalTransportSol`. -/
theorem scalarFlux_hasDerivAt_x {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ scalarFlux ψ y t) (∫ μ in (-1 : ℝ)..1, ψ_x x μ t) x := by
  have h := hasDerivAt_weighted_space hsol continuousOn_const weight_one_le hx ht
  simpa [scalarFlux_def] using h.2

/-- Time differentiability of the particle current under `IsClassicalTransportSol`. -/
theorem current_hasDerivAt_t {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ current ψ x s) (∫ μ in (-1 : ℝ)..1, μ * ψ_t x μ t) t := by
  have h := hasDerivAt_weighted_time hsol continuousOn_id weight_id_le hx ht
  simpa [current_def] using h.2

/-- Spatial differentiability of the particle current under `IsClassicalTransportSol`. -/
theorem current_hasDerivAt_x {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ current ψ y t) (∫ μ in (-1 : ℝ)..1, μ * ψ_x x μ t) x := by
  have h := hasDerivAt_weighted_space hsol continuousOn_id weight_id_le hx ht
  simpa [current_def] using h.2

/-- Spatial differentiability of the second-moment closure `F` under `IsClassicalTransportSol`. -/
theorem closureF_hasDerivAt_x {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ closureF ψ y t)
      (∫ μ in (-1 : ℝ)..1, (1 / 3 - μ ^ 2) * ψ_x x μ t) x := by
  have hw_cont : ContinuousOn (fun μ : ℝ ↦ 1 / 3 - μ ^ 2) (Set.Icc (-1) 1) :=
    (continuous_const.sub (continuous_pow 2)).continuousOn
  have h := hasDerivAt_weighted_space hsol hw_cont weight_closure_le hx ht
  simpa [closureF_def] using h.2

/-- Derivation of the continuous LOSM balance equation from `IsClassicalTransportSol` by
integrating the transport equation over `\mu \in [-1, 1]`. -/
theorem losm_balance_of_transport {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht : 0 ≤ t) :
    (1 / P.v) * (∫ μ in (-1 : ℝ)..1, ψ_t x μ t) +
        (∫ μ in (-1 : ℝ)..1, μ * ψ_x x μ t) +
        (P.sigmaT x t - P.sigmaS x t - P.nuF x t * P.sigmaF x t) * scalarFlux ψ x t =
      P.q x t := by
  have hψt_int : IntervalIntegrable (fun μ ↦ ψ_t x μ t) volume (-1) 1 := by
    simpa using (hasDerivAt_weighted_time hsol continuousOn_const weight_one_le hx ht).1
  have hμψx_int : IntervalIntegrable (fun μ ↦ μ * ψ_x x μ t) volume (-1) 1 :=
    (hasDerivAt_weighted_space hsol continuousOn_id weight_id_le hx ht).1
  have hψ_int : IntervalIntegrable (fun μ ↦ ψ x μ t) volume (-1) 1 :=
    hsol.integrable x hx t ht
  set rhsVal : ℝ :=
    (1 / 2) * ((P.sigmaS x t + P.nuF x t * P.sigmaF x t) * scalarFlux ψ x t + P.q x t)
  have h_eq :
      ∫ μ in (-1 : ℝ)..1, ((1 / P.v) * ψ_t x μ t + μ * ψ_x x μ t + P.sigmaT x t * ψ x μ t) =
        ∫ _ in (-1 : ℝ)..1, rhsVal := by
    refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hμ
    exact hsol.pde x hx μ hμ t ht
  have h_lhs :
      ∫ μ in (-1 : ℝ)..1, ((1 / P.v) * ψ_t x μ t + μ * ψ_x x μ t + P.sigmaT x t * ψ x μ t) =
        (1 / P.v) * (∫ μ in (-1 : ℝ)..1, ψ_t x μ t) +
          (∫ μ in (-1 : ℝ)..1, μ * ψ_x x μ t) +
          P.sigmaT x t * scalarFlux ψ x t := by
    rw [intervalIntegral.integral_add ((hψt_int.const_mul _).add hμψx_int) (hψ_int.const_mul _),
      intervalIntegral.integral_add (hψt_int.const_mul _) hμψx_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, scalarFlux_def]
  have h_rhs : (∫ _ in (-1 : ℝ)..1, rhsVal) =
      (P.sigmaS x t + P.nuF x t * P.sigmaF x t) * scalarFlux ψ x t + P.q x t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    simp only [rhsVal]
    ring
  rw [h_lhs, h_rhs] at h_eq
  linarith

/-- Derivation of the continuous LOSM first-moment equation from `IsClassicalTransportSol` by
integrating `\mu` times the transport equation over `\mu \in [-1, 1]`. -/
theorem losm_moment_of_transport {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht : 0 ≤ t) :
    (1 / P.v) * (∫ μ in (-1 : ℝ)..1, μ * ψ_t x μ t) +
        (1 / 3) * (∫ μ in (-1 : ℝ)..1, ψ_x x μ t) +
        P.sigmaT x t * current ψ x t =
      deriv (fun y ↦ closureF ψ y t) x := by
  have hμψt_int : IntervalIntegrable (fun μ ↦ μ * ψ_t x μ t) volume (-1) 1 :=
    (hasDerivAt_weighted_time hsol continuousOn_id weight_id_le hx ht).1
  have hψx_int : IntervalIntegrable (fun μ ↦ ψ_x x μ t) volume (-1) 1 := by
    simpa using (hasDerivAt_weighted_space hsol continuousOn_const weight_one_le hx ht).1
  have hw_cont : ContinuousOn (fun μ : ℝ ↦ 1 / 3 - μ ^ 2) (Set.Icc (-1) 1) :=
    (continuous_const.sub (continuous_pow 2)).continuousOn
  have hFψx_int : IntervalIntegrable (fun μ ↦ (1 / 3 - μ ^ 2) * ψ_x x μ t) volume (-1) 1 :=
    (hasDerivAt_weighted_space hsol hw_cont weight_closure_le hx ht).1
  have hμψ_int : IntervalIntegrable (fun μ ↦ μ * ψ x μ t) volume (-1) 1 :=
    (hsol.integrable x hx t ht).continuousOn_mul continuousOn_id
  set rhsVal : ℝ :=
    (1 / 2) * ((P.sigmaS x t + P.nuF x t * P.sigmaF x t) * scalarFlux ψ x t + P.q x t)
  have h_eq :
      ∫ μ in (-1 : ℝ)..1,
          ((1 / P.v) * (μ * ψ_t x μ t) +
            ((1 / 3) * ψ_x x μ t - (1 / 3 - μ ^ 2) * ψ_x x μ t) +
            P.sigmaT x t * (μ * ψ x μ t)) =
        ∫ μ in (-1 : ℝ)..1, μ * rhsVal := by
    refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hμ
    have hpde := congrArg (fun z ↦ μ * z) (hsol.pde x hx μ hμ t ht)
    calc
      (1 / P.v) * (μ * ψ_t x μ t) +
          ((1 / 3) * ψ_x x μ t - (1 / 3 - μ ^ 2) * ψ_x x μ t) +
          P.sigmaT x t * (μ * ψ x μ t)
          = μ * ((1 / P.v) * ψ_t x μ t + μ * ψ_x x μ t + P.sigmaT x t * ψ x μ t) := by ring
      _ = μ * rhsVal := hpde
  have h_lhs :
      ∫ μ in (-1 : ℝ)..1,
          ((1 / P.v) * (μ * ψ_t x μ t) +
            ((1 / 3) * ψ_x x μ t - (1 / 3 - μ ^ 2) * ψ_x x μ t) +
            P.sigmaT x t * (μ * ψ x μ t)) =
        (1 / P.v) * (∫ μ in (-1 : ℝ)..1, μ * ψ_t x μ t) +
          ((1 / 3) * (∫ μ in (-1 : ℝ)..1, ψ_x x μ t) -
            (∫ μ in (-1 : ℝ)..1, (1 / 3 - μ ^ 2) * ψ_x x μ t)) +
          P.sigmaT x t * current ψ x t := by
    have h12 : IntervalIntegrable
        (fun μ ↦ (1 / P.v) * (μ * ψ_t x μ t) +
          ((1 / 3) * ψ_x x μ t - (1 / 3 - μ ^ 2) * ψ_x x μ t))
        volume (-1) 1 :=
      (hμψt_int.const_mul _).add ((hψx_int.const_mul _).sub hFψx_int)
    rw [intervalIntegral.integral_add h12 (hμψ_int.const_mul _),
      intervalIntegral.integral_add (hμψt_int.const_mul _)
        ((hψx_int.const_mul _).sub hFψx_int),
      intervalIntegral.integral_sub (hψx_int.const_mul _) hFψx_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, current_def]
  have h_rhs : (∫ μ in (-1 : ℝ)..1, μ * rhsVal) = 0 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
  have h_deriv :
      deriv (fun y ↦ closureF ψ y t) x = ∫ μ in (-1 : ℝ)..1, (1 / 3 - μ ^ 2) * ψ_x x μ t :=
    (closureF_hasDerivAt_x hsol hx ht).deriv
  rw [h_lhs, h_rhs] at h_eq
  linarith

private lemma boundary_moment_identity {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) * f μ =
      (1 / 2) * (∫ μ in (-1 : ℝ)..1, f μ) +
        (∫ μ in (-1 : ℝ)..0, μ * f μ) -
        (∫ μ in (0 : ℝ)..1, μ * f μ) := by
  have hf_split :
      IntervalIntegrable f volume (-1) 0 ∧ IntervalIntegrable f volume 0 1 := by
    rw [← IntervalIntegrable.trans_iff]
    · exact hf
    · rw [Set.uIcc_of_le (by norm_num)]
      norm_num
  have hf_neg : IntervalIntegrable f volume (-1) 0 := hf_split.1
  have hf_pos : IntervalIntegrable f volume 0 1 := hf_split.2
  have hμf_neg : IntervalIntegrable (fun μ ↦ μ * f μ) volume (-1) 0 :=
    hf_neg.continuousOn_mul continuousOn_id
  have hμf_pos : IntervalIntegrable (fun μ ↦ μ * f μ) volume 0 1 :=
    hf_pos.continuousOn_mul continuousOn_id
  have hP_cont : ContinuousOn (fun μ : ℝ ↦ 1 / 2 - |μ|) (Set.uIcc (-1) 1) :=
    (continuous_const.sub continuous_abs).continuousOn
  have hPf_int : IntervalIntegrable (fun μ ↦ (1 / 2 - |μ|) * f μ) volume (-1) 1 :=
    hf.continuousOn_mul hP_cont
  have hPf_neg : IntervalIntegrable (fun μ ↦ (1 / 2 - |μ|) * f μ) volume (-1) 0 := by
    refine hPf_int.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_right (by norm_num)
  have hPf_pos : IntervalIntegrable (fun μ ↦ (1 / 2 - |μ|) * f μ) volume 0 1 := by
    refine hPf_int.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_left (by norm_num)
  have h_left :
      ∫ μ in (-1 : ℝ)..0, (1 / 2 - |μ|) * f μ =
        (1 / 2) * (∫ μ in (-1 : ℝ)..0, f μ) + ∫ μ in (-1 : ℝ)..0, μ * f μ := by
    calc
      ∫ μ in (-1 : ℝ)..0, (1 / 2 - |μ|) * f μ
          = ∫ μ in (-1 : ℝ)..0, ((1 / 2) * f μ + μ * f μ) := by
        refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hμ
        rw [abs_of_nonpos hμ.2]
        ring
      _ = (1 / 2) * (∫ μ in (-1 : ℝ)..0, f μ) + ∫ μ in (-1 : ℝ)..0, μ * f μ := by
        rw [intervalIntegral.integral_add (hf_neg.const_mul _) hμf_neg,
          intervalIntegral.integral_const_mul]
  have h_right :
      ∫ μ in (0 : ℝ)..1, (1 / 2 - |μ|) * f μ =
        (1 / 2) * (∫ μ in (0 : ℝ)..1, f μ) - ∫ μ in (0 : ℝ)..1, μ * f μ := by
    calc
      ∫ μ in (0 : ℝ)..1, (1 / 2 - |μ|) * f μ
          = ∫ μ in (0 : ℝ)..1, ((1 / 2) * f μ - μ * f μ) := by
        refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hμ
        rw [abs_of_nonneg hμ.1]
        ring
      _ = (1 / 2) * (∫ μ in (0 : ℝ)..1, f μ) - ∫ μ in (0 : ℝ)..1, μ * f μ := by
        rw [intervalIntegral.integral_sub (hf_pos.const_mul _) hμf_pos,
          intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hPf_neg hPf_pos, h_left, h_right,
    ← intervalIntegral.integral_add_adjacent_intervals hf_neg hf_pos]
  ring

/-- Derivation of the left LOSM boundary condition at `x = 0` by splitting the angular integrals
at `\mu = 0`. -/
theorem losm_bc_left_of_transport {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x) (hX : 0 ≤ P.X)
    {t : ℝ} (ht : 0 ≤ t) :
    current ψ 0 t =
      -(1 / 2) * scalarFlux ψ 0 t + 2 * halfCurrentLeft P.psiL t + boundaryClosurePL ψ t := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 P.X := ⟨le_rfl, hX⟩
  have h_int : IntervalIntegrable (fun μ ↦ ψ 0 μ t) volume (-1) 1 :=
    hsol.integrable 0 h0 t ht
  have h_split := boundary_moment_identity h_int
  have hμ_neg : IntervalIntegrable (fun μ ↦ μ * ψ 0 μ t) volume (-1) 0 :=
    (h_int.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right (by norm_num))).continuousOn_mul continuousOn_id
  have hμ_pos : IntervalIntegrable (fun μ ↦ μ * ψ 0 μ t) volume 0 1 :=
    (h_int.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num))).continuousOn_mul continuousOn_id
  have h_cur :
      current ψ 0 t = (∫ μ in (-1 : ℝ)..0, μ * ψ 0 μ t) + ∫ μ in (0 : ℝ)..1, μ * ψ 0 μ t := by
    rw [current_def, ← intervalIntegral.integral_add_adjacent_intervals hμ_neg hμ_pos]
  have h_in : (∫ μ in (0 : ℝ)..1, μ * ψ 0 μ t) = halfCurrentLeft P.psiL t := by
    rw [halfCurrentLeft_def]
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun μ hμ ↦ ?_
    rw [hsol.bc_left μ ⟨hμ.1, hμ.2.le⟩ t ht]
  rw [boundaryClosurePL_def, scalarFlux_def] at *
  linarith

/-- Derivation of the transport-consistent right LOSM boundary condition at `x = X` by splitting the
angular integrals at `\mu = 0`. -/
theorem losm_bc_right_of_transport {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x) (hX : 0 ≤ P.X)
    {t : ℝ} (ht : 0 ≤ t) :
    current ψ P.X t =
      (1 / 2) * scalarFlux ψ P.X t + 2 * halfCurrentRight P.psiR t -
        boundaryClosurePR P.X ψ t := by
  have hX_mem : P.X ∈ Set.Icc 0 P.X := ⟨hX, le_rfl⟩
  have h_int : IntervalIntegrable (fun μ ↦ ψ P.X μ t) volume (-1) 1 :=
    hsol.integrable P.X hX_mem t ht
  have h_split := boundary_moment_identity h_int
  have hμ_neg : IntervalIntegrable (fun μ ↦ μ * ψ P.X μ t) volume (-1) 0 :=
    (h_int.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right (by norm_num))).continuousOn_mul continuousOn_id
  have hμ_pos : IntervalIntegrable (fun μ ↦ μ * ψ P.X μ t) volume 0 1 :=
    (h_int.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num))).continuousOn_mul continuousOn_id
  have h_cur :
      current ψ P.X t =
        (∫ μ in (-1 : ℝ)..0, μ * ψ P.X μ t) + ∫ μ in (0 : ℝ)..1, μ * ψ P.X μ t := by
    rw [current_def, ← intervalIntegral.integral_add_adjacent_intervals hμ_neg hμ_pos]
  have h_in : (∫ μ in (-1 : ℝ)..0, μ * ψ P.X μ t) = halfCurrentRight P.psiR t := by
    rw [halfCurrentRight_def]
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun μ hμ ↦ ?_
    rw [hsol.bc_right μ ⟨hμ.1.le, hμ.2⟩ t ht]
  rw [boundaryClosurePR_def, scalarFlux_def] at *
  linarith

/-- Initial scalar flux of a classical transport solution equals `phiIni P`. -/
theorem losm_ic_phi_of_transport {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x) {x : ℝ} (hx : x ∈ Set.Icc 0 P.X) :
    scalarFlux ψ x 0 = phiIni P x := by
  rw [scalarFlux_def, phiIni_def]
  refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hμ
  exact hsol.ic x hx μ hμ

/-- Initial current of a classical transport solution equals `jIni P`. -/
theorem losm_ic_j_of_transport {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x) {x : ℝ} (hx : x ∈ Set.Icc 0 P.X) :
    current ψ x 0 = jIni P x := by
  rw [current_def, jIni_def]
  refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hμ
  rw [hsol.ic x hx μ hμ]

/-- End-to-end derivation of the continuous LOSM system from any classical transport solution. -/
theorem isClassicalLOSMSol_of_transport {P : TransportProblem} {ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalTransportSol P ψ ψ_t ψ_x) (hX : 0 ≤ P.X) :
    IsClassicalLOSMSol P (closureF ψ) (boundaryClosurePL ψ) (boundaryClosurePR P.X ψ)
      (scalarFlux ψ) (fun x t ↦ ∫ μ in (-1 : ℝ)..1, ψ_t x μ t)
      (fun x t ↦ ∫ μ in (-1 : ℝ)..1, ψ_x x μ t)
      (current ψ) (fun x t ↦ ∫ μ in (-1 : ℝ)..1, μ * ψ_t x μ t)
      (fun x t ↦ ∫ μ in (-1 : ℝ)..1, μ * ψ_x x μ t) where
  phi_hasDerivAt_t := fun _ hx _ ht ↦ scalarFlux_hasDerivAt_t hsol hx ht
  phi_hasDerivAt_x := fun _ hx _ ht ↦ scalarFlux_hasDerivAt_x hsol hx ht
  j_hasDerivAt_t := fun _ hx _ ht ↦ current_hasDerivAt_t hsol hx ht
  j_hasDerivAt_x := fun _ hx _ ht ↦ current_hasDerivAt_x hsol hx ht
  F_differentiableAt_x := fun _ hx _ ht ↦ (closureF_hasDerivAt_x hsol hx ht).differentiableAt
  balance := fun _ hx _ ht ↦ losm_balance_of_transport hsol hx ht
  moment := fun _ hx _ ht ↦ losm_moment_of_transport hsol hx ht
  bc_left := fun _ ht ↦ losm_bc_left_of_transport hsol hX ht
  bc_right := fun _ ht ↦ losm_bc_right_of_transport hsol hX ht
  ic_phi := fun _ hx ↦ losm_ic_phi_of_transport hsol hx
  ic_j := fun _ hx ↦ losm_ic_j_of_transport hsol hx

/-! ### Self-Adjointness and Positivity of the Reduced Spatial LOSM Operator -/

/-- When `D` and `u'` are separately differentiable, `losmSpatialOp` equals the expanded
second-order expression `-(D u'' + D' u') + \sigma u`. -/
theorem losmSpatialOp_eq_expanded {D D' σ u u' u'' dDu' : ℝ → ℝ} {x : ℝ}
    (hD : HasDerivAt D (D' x) x) (hu' : HasDerivAt u' (u'' x) x)
    (hDu : HasDerivAt (fun y ↦ D y * u' y) (dDu' x) x) :
    losmSpatialOp σ dDu' u x = -(D x * u'' x + D' x * u' x) + σ x * u x := by
  have hprod : HasDerivAt (fun y ↦ D y * u' y) (D' x * u' x + D x * u'' x) x := hD.mul hu'
  have hd : dDu' x = D' x * u' x + D x * u'' x := hDu.unique hprod
  rw [losmSpatialOp_def, hd]
  ring

/-- Green/bilinear energy identity for the reduced spatial LOSM operator on `[0, X]` under
homogeneous Marshak/Robin boundary conditions `D(0) u'(0) = (1/2) u(0)` and
`D(X) u'(X) = -(1/2) u(X)`. -/
theorem losmSpatialOp_bilinear {X : ℝ} (hX : 0 ≤ X)
    {D σ u u' dDu' v v' : ℝ → ℝ}
    (hv : ∀ x ∈ Set.Icc 0 X, HasDerivAt v (v' x) x)
    (hDu : ∀ x ∈ Set.Icc 0 X, HasDerivAt (fun y ↦ D y * u' y) (dDu' x) x)
    (hv' : IntervalIntegrable v' volume 0 X)
    (hdDu' : IntervalIntegrable dDu' volume 0 X)
    (hσ : IntervalIntegrable σ volume 0 X)
    (hu_cont : ContinuousOn u (Set.Icc 0 X))
    (hbc0 : D 0 * u' 0 = (1 / 2) * u 0)
    (hbcX : D X * u' X = -(1 / 2) * u X) :
    ∫ x in (0 : ℝ)..X, v x * losmSpatialOp σ dDu' u x =
      (1 / 2) * (u 0 * v 0 + u X * v X) +
        ∫ x in (0 : ℝ)..X, (D x * u' x * v' x + σ x * u x * v x) := by
  have h_uIcc : [[(0 : ℝ), X]] = Set.Icc 0 X := Set.uIcc_of_le hX
  have hv_uIcc : ∀ x ∈ [[(0 : ℝ), X]], HasDerivAt v (v' x) x := by rwa [h_uIcc]
  have hDu_uIcc : ∀ x ∈ [[(0 : ℝ), X]], HasDerivAt (fun y ↦ D y * u' y) (dDu' x) x := by
    rwa [h_uIcc]
  have hv_cont : ContinuousOn v [[(0 : ℝ), X]] := fun x hx ↦
    (hv_uIcc x hx).continuousAt.continuousWithinAt
  have hDu_cont : ContinuousOn (fun y ↦ D y * u' y) [[(0 : ℝ), X]] := fun x hx ↦
    (hDu_uIcc x hx).continuousAt.continuousWithinAt
  have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_uIcc hDu_uIcc hv' hdDu'
  have h_vdDu' : IntervalIntegrable (fun x ↦ v x * dDu' x) volume 0 X :=
    hdDu'.continuousOn_mul hv_cont
  have h_σuv : IntervalIntegrable (fun x ↦ v x * (σ x * u x)) volume 0 X := by
    have h1 : IntervalIntegrable (fun x ↦ σ x * u x) volume 0 X :=
      hσ.mul_continuousOn (h_uIcc ▸ hu_cont)
    exact h1.continuousOn_mul hv_cont
  have h_Duv : IntervalIntegrable (fun x ↦ D x * u' x * v' x) volume 0 X := by
    simpa [mul_assoc] using hv'.continuousOn_mul hDu_cont
  have h_σuv' : IntervalIntegrable (fun x ↦ σ x * u x * v x) volume 0 X := by
    have h_eq : (fun x ↦ σ x * u x * v x) = (fun x ↦ v x * (σ x * u x)) := by
      ext x
      ring
    rwa [h_eq]
  have h_split :
      ∫ x in (0 : ℝ)..X, v x * losmSpatialOp σ dDu' u x =
        -(∫ x in (0 : ℝ)..X, v x * dDu' x) + ∫ x in (0 : ℝ)..X, v x * (σ x * u x) := by
    have h1 :
        (fun x ↦ v x * losmSpatialOp σ dDu' u x) =
          fun x ↦ -(v x * dDu' x) + v x * (σ x * u x) := by
      ext x
      simp only [losmSpatialOp_def]
      ring
    have h_neg : IntervalIntegrable (fun x ↦ -(v x * dDu' x)) volume 0 X := h_vdDu'.neg
    rw [h1, intervalIntegral.integral_add h_neg h_σuv, intervalIntegral.integral_neg]
  have h_rhs :
      ∫ x in (0 : ℝ)..X, (D x * u' x * v' x + σ x * u x * v x) =
        (∫ x in (0 : ℝ)..X, v' x * (D x * u' x)) + ∫ x in (0 : ℝ)..X, v x * (σ x * u x) := by
    rw [intervalIntegral.integral_add h_Duv h_σuv']
    congr 1
    · refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    · refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
  rw [h_split, h_ibp, h_rhs, hbc0, hbcX]
  ring

/-- Symmetry (formal self-adjointness) of `losmSpatialOp` on `[0, X]` with respect to the `L^2`
inner product under homogeneous Marshak/Robin boundary conditions. -/
theorem losmSpatialOp_symmetric {X : ℝ} (hX : 0 ≤ X)
    {D σ u u' dDu' v v' dDv' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc 0 X, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Set.Icc 0 X, HasDerivAt v (v' x) x)
    (hDu : ∀ x ∈ Set.Icc 0 X, HasDerivAt (fun y ↦ D y * u' y) (dDu' x) x)
    (hDv : ∀ x ∈ Set.Icc 0 X, HasDerivAt (fun y ↦ D y * v' y) (dDv' x) x)
    (hu' : IntervalIntegrable u' volume 0 X)
    (hv' : IntervalIntegrable v' volume 0 X)
    (hdDu' : IntervalIntegrable dDu' volume 0 X)
    (hdDv' : IntervalIntegrable dDv' volume 0 X)
    (hσ : IntervalIntegrable σ volume 0 X)
    (hu_bc0 : D 0 * u' 0 = (1 / 2) * u 0)
    (hu_bcX : D X * u' X = -(1 / 2) * u X)
    (hv_bc0 : D 0 * v' 0 = (1 / 2) * v 0)
    (hv_bcX : D X * v' X = -(1 / 2) * v X) :
    ∫ x in (0 : ℝ)..X, v x * losmSpatialOp σ dDu' u x =
      ∫ x in (0 : ℝ)..X, u x * losmSpatialOp σ dDv' v x := by
  have hu_cont : ContinuousOn u (Set.Icc 0 X) := fun x hx ↦
    (hu x hx).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc 0 X) := fun x hx ↦
    (hv x hx).continuousAt.continuousWithinAt
  have h1 := losmSpatialOp_bilinear hX hv hDu hv' hdDu' hσ hu_cont hu_bc0 hu_bcX
  have h2 := losmSpatialOp_bilinear hX hu hDv hu' hdDv' hσ hv_cont hv_bc0 hv_bcX
  rw [h1, h2]
  have h_int :
      ∫ x in (0 : ℝ)..X, (D x * u' x * v' x + σ x * u x * v x) =
        ∫ x in (0 : ℝ)..X, (D x * v' x * u' x + σ x * v x * u x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [h_int]
  ring

/-- Energy identity for `losmSpatialOp` under homogeneous Marshak/Robin boundary conditions. -/
theorem losmSpatialOp_pos {X : ℝ} (hX : 0 ≤ X)
    {D σ u u' dDu' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc 0 X, HasDerivAt u (u' x) x)
    (hDu : ∀ x ∈ Set.Icc 0 X, HasDerivAt (fun y ↦ D y * u' y) (dDu' x) x)
    (hu' : IntervalIntegrable u' volume 0 X)
    (hdDu' : IntervalIntegrable dDu' volume 0 X)
    (hσ : IntervalIntegrable σ volume 0 X)
    (hbc0 : D 0 * u' 0 = (1 / 2) * u 0)
    (hbcX : D X * u' X = -(1 / 2) * u X) :
    ∫ x in (0 : ℝ)..X, u x * losmSpatialOp σ dDu' u x =
      (1 / 2) * (u 0 ^ 2 + u X ^ 2) +
        ∫ x in (0 : ℝ)..X, (D x * u' x ^ 2 + σ x * u x ^ 2) := by
  have hu_cont : ContinuousOn u (Set.Icc 0 X) := fun x hx ↦
    (hu x hx).continuousAt.continuousWithinAt
  have h := losmSpatialOp_bilinear hX hu hDu hu' hdDu' hσ hu_cont hbc0 hbcX
  rw [h]
  congr 1
  · ring
  · refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring

/-- Nonnegativity (positive semi-definiteness) of `losmSpatialOp` when `D ≥ 0` and `\sigma ≥ 0` on
`[0, X]` under homogeneous Marshak/Robin boundary conditions. -/
theorem losmSpatialOp_nonneg {X : ℝ} (hX : 0 ≤ X)
    {D σ u u' dDu' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc 0 X, HasDerivAt u (u' x) x)
    (hDu : ∀ x ∈ Set.Icc 0 X, HasDerivAt (fun y ↦ D y * u' y) (dDu' x) x)
    (hu' : IntervalIntegrable u' volume 0 X)
    (hdDu' : IntervalIntegrable dDu' volume 0 X)
    (hσ : IntervalIntegrable σ volume 0 X)
    (hD_nonneg : ∀ x ∈ Set.Icc 0 X, 0 ≤ D x)
    (hσ_nonneg : ∀ x ∈ Set.Icc 0 X, 0 ≤ σ x)
    (hbc0 : D 0 * u' 0 = (1 / 2) * u 0)
    (hbcX : D X * u' X = -(1 / 2) * u X) :
    0 ≤ ∫ x in (0 : ℝ)..X, u x * losmSpatialOp σ dDu' u x := by
  rw [losmSpatialOp_pos hX hu hDu hu' hdDu' hσ hbc0 hbcX]
  have h_bdry : 0 ≤ (1 / 2 : ℝ) * (u 0 ^ 2 + u X ^ 2) := by positivity
  have h_int : 0 ≤ ∫ x in (0 : ℝ)..X, (D x * u' x ^ 2 + σ x * u x ^ 2) := by
    refine intervalIntegral.integral_nonneg hX fun x hx ↦ ?_
    have hD := hD_nonneg x hx
    have hσx := hσ_nonneg x hx
    positivity
  linarith

/-- Non-vacuity sanity check: `u(x) = 1 + x/2 - x^2/2` satisfies the homogeneous Marshak/Robin
boundary conditions on `[0, 1]` with `D = 1` and `\sigma = 1`, yielding a positive quadratic form.
-/
theorem losmSpatialOp_witness_positive :
    let u : ℝ → ℝ := fun x ↦ 1 + (1 / 2) * x - (1 / 2) * x ^ 2
    let dDu' : ℝ → ℝ := fun _ ↦ -1
    0 < ∫ x in (0 : ℝ)..1, u x * losmSpatialOp (fun _ ↦ 1) dDu' u x := by
  intro u dDu'
  let u' : ℝ → ℝ := fun x ↦ 1 / 2 - x
  have hu : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
    intro x _
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 + (1 / 2) * y) (0 + (1 / 2) * 1) x :=
      (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (1 / 2 : ℝ))
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) ((1 / 2 : ℝ) * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))
    convert hd1.sub hd2 using 1
    simp only [u']
    ring
  have hDu : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun y ↦ (1 : ℝ) * u' y) (dDu' x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) * (1 / 2 - y)) (-1) x := by
      simpa using ((hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x)).const_mul 1
    exact h1
  have hu' : IntervalIntegrable u' volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 1
  have hdDu' : IntervalIntegrable dDu' volume 0 1 := intervalIntegrable_const
  have hσ : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hbc0 : (1 : ℝ) * u' 0 = (1 / 2) * u 0 := by norm_num [u, u']
  have hbc1 : (1 : ℝ) * u' 1 = -(1 / 2) * u 1 := by norm_num [u, u']
  have henergy := losmSpatialOp_pos (by norm_num) hu hDu hu' hdDu' hσ hbc0 hbc1
  rw [henergy]
  have h_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, ((1 : ℝ) * u' x ^ 2 + (1 : ℝ) * u x ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ by positivity
  have h_bdry : (0 : ℝ) < (1 / 2) * (u 0 ^ 2 + u 1 ^ 2) := by
    norm_num [u]
  linarith

/-- Steady-state reduction of the continuous LOSM system with vanishing closures (`F = 0`,
`P_L = 0`, `P_R = 0`) and vacuum incoming fluxes (`\psi_L = 0`, `\psi_R = 0`): defining
`D(x) = 1 / (3 \Sigma_t(x, t))` and `\sigma(x) = \Sigma_t - \Sigma_s - \nu_f \Sigma_f`,
Fick's law `D \phi_x = -J` holds on `[0, X]`, `losmSpatialOp \sigma (-J_x) \phi = q`, and
`\phi` satisfies the homogeneous Marshak/Robin boundary conditions. -/
theorem losmSpatialOp_of_steady_losm {P : TransportProblem} {φ φ_x J J_x : ℝ → ℝ → ℝ}
    (hlosm : IsClassicalLOSMSol P (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      φ (fun _ _ ↦ 0) φ_x J (fun _ _ ↦ 0) J_x)
    (hX : 0 ≤ P.X) {t : ℝ} (ht : 0 ≤ t)
    (hL : ∀ μ ∈ Set.Ioc 0 1, P.psiL μ t = 0)
    (hR : ∀ μ ∈ Set.Ico (-1) 0, P.psiR μ t = 0)
    (hσt : ∀ x ∈ Set.Icc 0 P.X, P.sigmaT x t ≠ 0) :
    let D : ℝ → ℝ := fun x ↦ 1 / (3 * P.sigmaT x t)
    let σ : ℝ → ℝ := fun x ↦ P.sigmaT x t - P.sigmaS x t - P.nuF x t * P.sigmaF x t
    (∀ x ∈ Set.Icc 0 P.X,
      D x * φ_x x t = -J x t ∧
        HasDerivWithinAt (fun y ↦ D y * φ_x y t) (-J_x x t) (Set.Icc 0 P.X) x ∧
        losmSpatialOp σ (fun y ↦ -J_x y t) (fun y ↦ φ y t) x = P.q x t) ∧
      D 0 * φ_x 0 t = (1 / 2) * φ 0 t ∧
      D P.X * φ_x P.X t = -(1 / 2) * φ P.X t := by
  intro D σ
  have h_fick : ∀ x ∈ Set.Icc 0 P.X, D x * φ_x x t = -J x t := by
    intro x hx
    have hmom := hlosm.moment x hx t ht
    simp only [mul_zero, zero_add, deriv_const'] at hmom
    have hφx : φ_x x t = -3 * (P.sigmaT x t * J x t) := by linarith
    have hne : 3 * P.sigmaT x t ≠ 0 := mul_ne_zero (by norm_num) (hσt x hx)
    calc
      D x * φ_x x t = (3 * P.sigmaT x t)⁻¹ * (-(3 * P.sigmaT x t) * J x t) := by
        simp only [D, one_div]
        rw [hφx]
        ring
      _ = -((3 * P.sigmaT x t)⁻¹ * (3 * P.sigmaT x t)) * J x t := by ring
      _ = -J x t := by rw [inv_mul_cancel₀ hne]; ring
  have hJL : halfCurrentLeft P.psiL t = 0 := by
    rw [halfCurrentLeft_def]
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun μ hμ ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hμ
    rw [hL μ hμ, mul_zero]
  have hJR : halfCurrentRight P.psiR t = 0 := by
    rw [halfCurrentRight_def]
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun μ hμ ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hμ
    rcases eq_or_lt_of_le hμ.2 with rfl | hμ_lt
    · exact zero_mul _
    · rw [hR μ ⟨hμ.1.le, hμ_lt⟩, mul_zero]
  refine ⟨fun x hx ↦ ⟨h_fick x hx, ?_, ?_⟩, ?_, ?_⟩
  · exact (hlosm.j_hasDerivAt_x x hx t ht).neg.hasDerivWithinAt.congr
      (fun y hy ↦ h_fick y hy) (h_fick x hx)
  · have hbal := hlosm.balance x hx t ht
    simp only [mul_zero, zero_add] at hbal
    simp only [losmSpatialOp_def, σ]
    linarith
  · rw [h_fick 0 ⟨le_rfl, hX⟩, hlosm.bc_left t ht, hJL]
    ring
  · rw [h_fick P.X ⟨hX, le_rfl⟩, hlosm.bc_right t ht, hJR]
    ring

/-! ### Non-Vacuity Witness and Right-Boundary Discrepancy Counterexample -/

/-- Concrete admissible pure-scattering transport problem on `[0, 1]` with `v = 1`, `X = 1`,
`\Sigma_t = \Sigma_s = 1`, `\Sigma_f = \nu_f = q = 0`, and affine incoming angular data. -/
def witnessProblem : TransportProblem where
  v := 1
  X := 1
  sigmaT := fun _ _ ↦ 1
  sigmaS := fun _ _ ↦ 1
  sigmaF := fun _ _ ↦ 0
  nuF := fun _ _ ↦ 0
  q := fun _ _ ↦ 0
  psiL := fun μ _ ↦ -μ + 2
  psiR := fun μ _ ↦ 3 - μ
  psiIni := fun x μ ↦ x - μ + 2

@[simp, grind =] theorem witnessProblem_v : witnessProblem.v = 1 := by rfl
@[simp, grind =] theorem witnessProblem_X : witnessProblem.X = 1 := by rfl
@[simp, grind =] theorem witnessProblem_sigmaT (x t : ℝ) :
    witnessProblem.sigmaT x t = 1 := by rfl
@[simp, grind =] theorem witnessProblem_sigmaS (x t : ℝ) :
    witnessProblem.sigmaS x t = 1 := by rfl
@[simp, grind =] theorem witnessProblem_sigmaF (x t : ℝ) :
    witnessProblem.sigmaF x t = 0 := by rfl
@[simp, grind =] theorem witnessProblem_nuF (x t : ℝ) : witnessProblem.nuF x t = 0 := by rfl
@[simp, grind =] theorem witnessProblem_q (x t : ℝ) : witnessProblem.q x t = 0 := by rfl
@[simp, grind =] theorem witnessProblem_psiL (μ t : ℝ) :
    witnessProblem.psiL μ t = -μ + 2 := by rfl
@[simp, grind =] theorem witnessProblem_psiR (μ t : ℝ) :
    witnessProblem.psiR μ t = 3 - μ := by rfl
@[simp, grind =] theorem witnessProblem_psiIni (x μ : ℝ) :
    witnessProblem.psiIni x μ = x - μ + 2 := by rfl

/-- Exact stationary pure-scattering transport solution `\psi(x, \mu, t) = x - \mu + 2` for
`witnessProblem`. -/
def witnessPsi (x μ _ : ℝ) : ℝ := x - μ + 2

/-- Definitional lemma for `witnessPsi`. -/
theorem witnessPsi_def (x μ t : ℝ) : witnessPsi x μ t = x - μ + 2 := by rfl

/-- Time derivative `\partial_t \psi = 0` of `witnessPsi`. -/
def witnessPsiT (_ _ _ : ℝ) : ℝ := 0

/-- Definitional lemma for `witnessPsiT`. -/
theorem witnessPsiT_def (x μ t : ℝ) : witnessPsiT x μ t = 0 := by rfl

/-- Spatial derivative `\partial_x \psi = 1` of `witnessPsi`. -/
def witnessPsiX (_ _ _ : ℝ) : ℝ := 1

/-- Definitional lemma for `witnessPsiX`. -/
theorem witnessPsiX_def (x μ t : ℝ) : witnessPsiX x μ t = 1 := by rfl

/-- `witnessProblem` satisfies all physical admissibility conditions. -/
theorem witness_isAdmissible : IsAdmissible witnessProblem where
  v_pos := by simp only [witnessProblem_v]; norm_num
  X_pos := by simp only [witnessProblem_X]; norm_num
  sigmaT_nonneg := fun _ _ _ _ ↦ by simp only [witnessProblem_sigmaT]; norm_num
  sigmaS_nonneg := fun _ _ _ _ ↦ by simp only [witnessProblem_sigmaS]; norm_num
  sigmaF_nonneg := fun _ _ _ _ ↦ by simp only [witnessProblem_sigmaF]; norm_num
  nuF_nonneg := fun _ _ _ _ ↦ by simp only [witnessProblem_nuF]; norm_num
  q_nonneg := fun _ _ _ _ ↦ by simp only [witnessProblem_q]; norm_num

/-- `witnessPsi` is strictly positive (in particular nonnegative) on `[0, 1] \times [-1, 1]`. -/
theorem witnessPsi_nonneg {x μ t : ℝ} (hx : x ∈ Set.Icc 0 1) (hμ : μ ∈ Set.Icc (-1) 1) :
    0 ≤ witnessPsi x μ t := by
  simp only [witnessPsi_def]
  linarith [hx.1, hμ.2]

/-- Closed-form scalar flux `\phi(x, t) = 2x + 4` for `witnessPsi`. -/
theorem witness_scalarFlux (x t : ℝ) : scalarFlux witnessPsi x t = 2 * x + 4 := by
  rw [scalarFlux_def]
  have h_eq : (fun μ : ℝ ↦ witnessPsi x μ t) = fun μ : ℝ ↦ (x + 2) - μ := by
    ext μ
    simp only [witnessPsi_def]
    ring
  have hμ : IntervalIntegrable (fun μ : ℝ ↦ μ) volume (-1) 1 :=
    continuous_id.intervalIntegrable (-1) 1
  rw [h_eq, intervalIntegral.integral_sub intervalIntegrable_const hμ,
    intervalIntegral.integral_const, integral_id]
  norm_num [smul_eq_mul]
  ring

/-- Closed-form particle current `J(x, t) = -2/3` for `witnessPsi`. -/
theorem witness_current (x t : ℝ) : current witnessPsi x t = -2 / 3 := by
  rw [current_def]
  have h_eq : (fun μ : ℝ ↦ μ * witnessPsi x μ t) = fun μ : ℝ ↦ (x + 2) * μ - μ ^ 2 := by
    ext μ
    simp only [witnessPsi_def]
    ring
  have h_lin : IntervalIntegrable (fun μ : ℝ ↦ (x + 2) * μ) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-1) 1
  have h_sq : IntervalIntegrable (fun μ : ℝ ↦ μ ^ 2) volume (-1) 1 :=
    (continuous_pow 2).intervalIntegrable (-1) 1
  rw [h_eq, intervalIntegral.integral_sub h_lin h_sq,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num

/-- Closed-form second-moment closure `F(x, t) = 0` for `witnessPsi`. -/
theorem witness_closureF (x t : ℝ) : closureF witnessPsi x t = 0 := by
  rw [closureF_def]
  have h_eq :
      (fun μ : ℝ ↦ (1 / 3 - μ ^ 2) * witnessPsi x μ t) =
        fun μ : ℝ ↦ (x + 2) * (1 / 3 - μ ^ 2) - ((1 / 3) * μ - μ ^ 3) := by
    ext μ
    simp only [witnessPsi_def]
    ring
  have h1 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 3 : ℝ) - μ ^ 2) volume (-1) 1 :=
    (continuous_const.sub (continuous_pow 2)).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 3 : ℝ) * μ - μ ^ 3) volume (-1) 1 :=
    ((continuous_const.mul continuous_id).sub (continuous_pow 3)).intervalIntegrable (-1) 1
  have hμ : IntervalIntegrable (fun μ : ℝ ↦ μ) volume (-1) 1 :=
    continuous_id.intervalIntegrable (-1) 1
  rw [h_eq, intervalIntegral.integral_sub (h1.const_mul _) h2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable (-1) 1),
    intervalIntegral.integral_sub (hμ.const_mul _)
      ((continuous_pow 3).intervalIntegrable (-1) 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    integral_pow, integral_id, integral_pow]
  norm_num [smul_eq_mul]

/-- Closed-form incoming left half-current `J_L(t) = 2/3` for `witnessProblem`. -/
theorem witness_halfCurrentLeft (t : ℝ) : halfCurrentLeft witnessProblem.psiL t = 2 / 3 := by
  rw [halfCurrentLeft_def]
  have h_eq : (fun μ : ℝ ↦ μ * witnessProblem.psiL μ t) = fun μ : ℝ ↦ 2 * μ - μ ^ 2 := by
    ext μ
    simp only [witnessProblem_psiL]
    ring
  have h_lin : IntervalIntegrable (fun μ : ℝ ↦ (2 : ℝ) * μ) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have h_sq : IntervalIntegrable (fun μ : ℝ ↦ μ ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  rw [h_eq, intervalIntegral.integral_sub h_lin h_sq,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num

/-- Closed-form incoming right half-current `J_R(t) = -11/6` for `witnessProblem`. -/
theorem witness_halfCurrentRight (t : ℝ) :
    halfCurrentRight witnessProblem.psiR t = -11 / 6 := by
  rw [halfCurrentRight_def]
  have h_eq : (fun μ : ℝ ↦ μ * witnessProblem.psiR μ t) = fun μ : ℝ ↦ 3 * μ - μ ^ 2 := by
    ext μ
    simp only [witnessProblem_psiR]
    ring
  have h_lin : IntervalIntegrable (fun μ : ℝ ↦ (3 : ℝ) * μ) volume (-1) 0 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-1) 0
  have h_sq : IntervalIntegrable (fun μ : ℝ ↦ μ ^ 2) volume (-1) 0 :=
    (continuous_pow 2).intervalIntegrable (-1) 0
  rw [h_eq, intervalIntegral.integral_sub h_lin h_sq,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num

private lemma boundary_closure_affine_zero (c : ℝ) :
    ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) * (c - μ) = 0 := by
  have h_cont : Continuous (fun μ : ℝ ↦ (1 / 2 - |μ|) * (c - μ)) :=
    (continuous_const.sub continuous_abs).mul (continuous_const.sub continuous_id)
  have h_neg :
      ∫ μ in (-1 : ℝ)..0, (1 / 2 - |μ|) * (c - μ) = -(1 / 12) := by
    have h_eq : (fun μ : ℝ ↦ (1 / 2 - |μ|) * (c - μ)) =ᶠ[codiscreteWithin (Ι (-1) 0)]
        fun μ : ℝ ↦ c / 2 + (c - 1 / 2) * μ - μ ^ 2 := by
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨Ι (-1) 0, self_mem_codiscreteWithin _, fun μ hμ ↦ ?_⟩
      dsimp only
      rw [Set.uIoc_of_le (by norm_num)] at hμ
      rw [abs_of_nonpos hμ.2]
      ring
    have h_lin : IntervalIntegrable (fun μ : ℝ ↦ (c - 1 / 2) * μ) volume (-1) 0 :=
      (continuous_const.mul continuous_id).intervalIntegrable (-1) 0
    have h_sq : IntervalIntegrable (fun μ : ℝ ↦ μ ^ 2) volume (-1) 0 :=
      (continuous_pow 2).intervalIntegrable (-1) 0
    rw [intervalIntegral.integral_congr_codiscreteWithin h_eq,
      intervalIntegral.integral_sub (intervalIntegrable_const.add h_lin) h_sq,
      intervalIntegral.integral_add intervalIntegrable_const h_lin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num [smul_eq_mul]
    ring
  have h_pos :
      ∫ μ in (0 : ℝ)..1, (1 / 2 - |μ|) * (c - μ) = 1 / 12 := by
    have h_eq : (fun μ : ℝ ↦ (1 / 2 - |μ|) * (c - μ)) =ᶠ[codiscreteWithin (Ι 0 1)]
        fun μ : ℝ ↦ c / 2 - (c + 1 / 2) * μ + μ ^ 2 := by
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨Ι 0 1, self_mem_codiscreteWithin _, fun μ hμ ↦ ?_⟩
      dsimp only
      rw [Set.uIoc_of_le (by norm_num)] at hμ
      rw [abs_of_nonneg hμ.1.le]
      ring
    have h_lin : IntervalIntegrable (fun μ : ℝ ↦ (c + 1 / 2) * μ) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have h_sq : IntervalIntegrable (fun μ : ℝ ↦ μ ^ 2) volume 0 1 :=
      (continuous_pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_congr_codiscreteWithin h_eq,
      intervalIntegral.integral_add (intervalIntegrable_const.sub h_lin) h_sq,
      intervalIntegral.integral_sub intervalIntegrable_const h_lin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num [smul_eq_mul]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (h_cont.intervalIntegrable (-1) 0) (h_cont.intervalIntegrable 0 1),
    h_neg, h_pos]
  norm_num

/-- Closed-form left boundary closure `P_L(t) = 0` for `witnessPsi`. -/
theorem witness_boundaryClosurePL (t : ℝ) : boundaryClosurePL witnessPsi t = 0 := by
  rw [boundaryClosurePL_def]
  have h_eq : (fun μ : ℝ ↦ (1 / 2 - |μ|) * witnessPsi 0 μ t) =
      fun μ : ℝ ↦ (1 / 2 - |μ|) * (2 - μ) := by
    ext μ
    simp only [witnessPsi_def]
    ring
  rw [h_eq]
  exact boundary_closure_affine_zero 2

/-- Closed-form right boundary closure `P_R(t) = 0` for `witnessPsi`. -/
theorem witness_boundaryClosurePR (t : ℝ) :
    boundaryClosurePR witnessProblem.X witnessPsi t = 0 := by
  rw [boundaryClosurePR_def]
  have h_eq : (fun μ : ℝ ↦ (1 / 2 - |μ|) * witnessPsi witnessProblem.X μ t) =
      fun μ : ℝ ↦ (1 / 2 - |μ|) * (3 - μ) := by
    ext μ
    simp only [witnessPsi_def, witnessProblem_X]
    ring
  rw [h_eq]
  exact boundary_closure_affine_zero 3

/-- Closed-form initial scalar flux `\phi^{\mathrm{ini}}(x) = 2x + 4` for `witnessProblem`. -/
theorem witness_phiIni (x : ℝ) : phiIni witnessProblem x = 2 * x + 4 := by
  simpa [phiIni_def, scalarFlux_def, witnessPsi_def, witnessProblem_psiIni] using
    witness_scalarFlux x 0

/-- Closed-form initial current `J^{\mathrm{ini}}(x) = -2/3` for `witnessProblem`. -/
theorem witness_jIni (x : ℝ) : jIni witnessProblem x = -2 / 3 := by
  simpa [jIni_def, current_def, witnessPsi_def, witnessProblem_psiIni] using
    witness_current x 0

/-- `witnessPsi` is a genuine classical transport solution of `witnessProblem`. -/
theorem witness_isClassicalTransportSol :
    IsClassicalTransportSol witnessProblem witnessPsi witnessPsiT witnessPsiX where
  integrable := fun x _ t _ ↦ by
    simp only [witnessPsi_def]
    exact ((continuous_const.sub continuous_id).add continuous_const).intervalIntegrable (-1) 1
  time_reg := by
    intro x _ t _
    refine ⟨Set.univ, Filter.univ_mem, ?_, ?_, fun _ ↦ 0, intervalIntegrable_const, ?_⟩
    · intro τ _
      simp only [witnessPsi_def]
      exact ((continuous_const.sub continuous_id).add continuous_const).aestronglyMeasurable
    · simp only [witnessPsiT_def]
      exact continuous_const.aestronglyMeasurable
    · intro μ _ τ _
      refine ⟨by norm_num [witnessPsiT_def], ?_⟩
      simpa only [witnessPsi_def, witnessPsiT_def] using hasDerivAt_const τ (x - μ + 2)
  space_reg := by
    intro x _ t _
    refine ⟨Set.univ, Filter.univ_mem, ?_, ?_, fun _ ↦ 1, intervalIntegrable_const, ?_⟩
    · intro y _
      simp only [witnessPsi_def]
      exact ((continuous_const.sub continuous_id).add continuous_const).aestronglyMeasurable
    · simp only [witnessPsiX_def]
      exact continuous_const.aestronglyMeasurable
    · intro μ _ y _
      refine ⟨by norm_num [witnessPsiX_def], ?_⟩
      have hd : HasDerivAt (fun z : ℝ ↦ z - μ + 2) 1 y := by
        simpa using ((hasDerivAt_id y).sub_const μ).add_const 2
      simpa only [witnessPsi_def, witnessPsiX_def] using hd
  pde := by
    intro x _ μ _ t _
    rw [witness_scalarFlux]
    simp only [witnessProblem_v, witnessProblem_sigmaT, witnessProblem_sigmaS,
      witnessProblem_nuF, witnessProblem_sigmaF, witnessProblem_q,
      witnessPsi_def, witnessPsiT_def, witnessPsiX_def]
    ring
  bc_left := fun μ _ t _ ↦ by simp [witnessPsi_def]
  bc_right := fun μ _ t _ ↦ by
    simp only [witnessPsi_def, witnessProblem_X, witnessProblem_psiR]
    ring
  ic := fun x _ μ _ ↦ by rw [witnessPsi_def, witnessProblem_psiIni]

/-- Non-vacuity witness: the explicit closed-form moments of `witnessPsi` satisfy
`IsClassicalLOSMSol witnessProblem`. -/
theorem witness_isClassicalLOSMSol :
    IsClassicalLOSMSol witnessProblem (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun x _ ↦ 2 * x + 4) (fun _ _ ↦ 0) (fun _ _ ↦ 2)
      (fun _ _ ↦ -2 / 3) (fun _ _ ↦ 0) (fun _ _ ↦ 0) where
  phi_hasDerivAt_t := fun x _ t _ ↦ hasDerivAt_const t (2 * x + 4)
  phi_hasDerivAt_x := fun x _ _ _ ↦ by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const 4
  j_hasDerivAt_t := fun _ _ t _ ↦ hasDerivAt_const t (-2 / 3 : ℝ)
  j_hasDerivAt_x := fun x _ _ _ ↦ hasDerivAt_const x (-2 / 3 : ℝ)
  F_differentiableAt_x := fun x _ _ _ ↦ differentiableAt_const (0 : ℝ)
  balance := fun x _ t _ ↦ by
    simp only [witnessProblem_v, witnessProblem_sigmaT, witnessProblem_sigmaS,
      witnessProblem_nuF, witnessProblem_sigmaF, witnessProblem_q]
    ring
  moment := fun x _ _ _ ↦ by
    simp only [witnessProblem_v, witnessProblem_sigmaT, deriv_const']
    ring
  bc_left := fun t _ ↦ by
    rw [witness_halfCurrentLeft]
    norm_num
  bc_right := fun t _ ↦ by
    rw [witness_halfCurrentRight]
    norm_num [witnessProblem_X]
  ic_phi := fun x _ ↦ by rw [witness_phiIni]
  ic_j := fun x _ ↦ by rw [witness_jIni]

/-- Explicit counterexample to the printed right-boundary LOSM condition that places `\phi(0, t)`
instead of `\phi(X, t)` in the boundary relation: on `witnessProblem` with stationary nonnegative
solution `witnessPsi`, `J(1, t) = -2/3` and the transport-consistent right-hand side
`(1/2)\phi(1, t) + 2 J_R(t) - P_R(t)` equals `-2/3`, whereas `(1/2)\phi(0, t) + 2 J_R(t) - P_R(t)`
evaluates to `-5/3 \ne -2/3`. -/
theorem losm_bc_right_printed_counterexample (t : ℝ) :
    current witnessPsi witnessProblem.X t = -2 / 3 ∧
      (1 / 2) * scalarFlux witnessPsi 0 t +
          2 * halfCurrentRight witnessProblem.psiR t -
          boundaryClosurePR witnessProblem.X witnessPsi t =
        -5 / 3 ∧
      (1 / 2) * scalarFlux witnessPsi witnessProblem.X t +
          2 * halfCurrentRight witnessProblem.psiR t -
          boundaryClosurePR witnessProblem.X witnessPsi t =
        -2 / 3 ∧
      current witnessPsi witnessProblem.X t ≠
        (1 / 2) * scalarFlux witnessPsi 0 t +
          2 * halfCurrentRight witnessProblem.psiR t -
          boundaryClosurePR witnessProblem.X witnessPsi t ∧
      current witnessPsi witnessProblem.X t =
        (1 / 2) * scalarFlux witnessPsi witnessProblem.X t +
          2 * halfCurrentRight witnessProblem.psiR t -
          boundaryClosurePR witnessProblem.X witnessPsi t := by
  rw [witness_current, witness_scalarFlux, witness_scalarFlux, witness_halfCurrentRight,
    witness_boundaryClosurePR, witnessProblem_X]
  refine ⟨rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end Papers.arxiv_2512_19925
