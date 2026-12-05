module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri, Thomas
   Kjær Rasmussen, Otto Anker Nielsen, "Using Model Predictive Control To Reduce Traffic
   Emissions on Urban Freeways", arXiv:2506.13393 (v1), https://arxiv.org/abs/2506.13393.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2506_13393.Defs

/-!
# Emission-Aware VSL Optimal Control and Receding-Horizon MPC

Formalization of Sections 3–5 of Hammerl, Seshadri, Rasmussen, and Nielsen (arXiv:2506.13393v1):
upstream point-queue boundary dynamics and mass conservation, COPERT V Tier 3 Euro 5 emission
factor positivity and running-cost positivity, triangular fundamental diagram VSL capacity
branch properties, finite-acceleration travel time and Bardos-Leroux-Nédélec (BLN) no-overtaking
speed-limit gradient cap derivation (with printed discrepancies counterexamples for printed
equations (28) and (29)), constant-acceleration Bounded-Acceleration (BA) kinematics and state ODE
derivatives in Program (30), Pontryagin-Gamkrelidze normal-cone stationarity and complementarity
on $(-\infty, h]$ via `Optimization.normalCone`, receding-horizon MPC schedule termination, and
joint non-vacuity on the Interstate I-880 N corridor parameters.

## Main declarations

* `Papers.arxiv_2506_13393.pointQueueInflow_le_supply`,
  `Papers.arxiv_2506_13393.pointQueueDeriv_nonneg_of_nonpos`,
  `Papers.arxiv_2506_13393.pointQueue_mass_conservation`: upstream point-queue bounds and
  integral mass conservation.
* `Papers.arxiv_2506_13393.copertDenom_CO_pos`, `Papers.arxiv_2506_13393.copertDenom_NOx_pos`,
  `Papers.arxiv_2506_13393.copertDenom_HC_pos`,
  `Papers.arxiv_2506_13393.emissionCO_pos_of_mem_Icc`,
  `Papers.arxiv_2506_13393.emissionNOx_pos_of_mem_Icc`,
  `Papers.arxiv_2506_13393.emissionHC_pos_of_mem_Icc`,
  `Papers.arxiv_2506_13393.runningCost_pos`: COPERT V Tier 3 Euro 5 denominator, emission, and
  running-cost positivity on $[10, 130]\,\text{km/h}$.
* `Papers.arxiv_2506_13393.vslCapacityFlow_eq_mul_vslCapacityDensity`,
  `Papers.arxiv_2506_13393.vslCapacityFlow_eq_congested_vslCapacityDensity`,
  `Papers.arxiv_2506_13393.triangularFD_vslCapacityDensity`,
  `Papers.arxiv_2506_13393.triangularFD_le_vslCapacityFlow`,
  `Papers.arxiv_2506_13393.vslCapacityFlow_mono`: triangular fundamental diagram and VSL
  capacity branch characterization.
* `Papers.arxiv_2506_13393.corridorTravelTime_eq_add_sq_of_gt`,
  `Papers.arxiv_2506_13393.hasDerivAt_corridorTravelTime_of_gt`,
  `Papers.arxiv_2506_13393.one_add_deriv_corridorTravelTime_nonneg_iff`,
  `Papers.arxiv_2506_13393.blnGradientBoundRaw_zero_eq_blnGradientCap`,
  `Papers.arxiv_2506_13393.blnGradientBoundRawPrinted_eq_neg`,
  `Papers.arxiv_2506_13393.blnGradientBoundRawPrinted_counterexample`,
  `Papers.arxiv_2506_13393.blnGradientCap_eq_mul_ApproxPrinted`,
  `Papers.arxiv_2506_13393.blnGradientBoundApproxPrinted_ne_blnGradientCap`: finite-acceleration
  travel time derivative, BLN no-overtaking gradient cap, and printed discrepancies
  counterexamples.
* `Papers.arxiv_2506_13393.half_sq_sub_sq_eq_mul_pos_of_const_accel`,
  `Papers.arxiv_2506_13393.speed_eq_constAccelSpeedAtDist`,
  `Papers.arxiv_2506_13393.hasDerivAt_constAccelDetectorFlow`,
  `Papers.arxiv_2506_13393.hasDerivAt_constAccelDetectorDensity`,
  `Papers.arxiv_2506_13393.deriv_waitingTime_of_fifo`: constant-acceleration BA kinematics and
  derivation of the flow, density, and FIFO virtual waiting-time ODEs in Program (30).
* `Papers.arxiv_2506_13393.hasDerivAt_augmentedHamiltonian_control`,
  `Papers.arxiv_2506_13393.mem_normalCone_Iic_iff_satisfiesComplementarity`,
  `Papers.arxiv_2506_13393.neg_mem_normalCone_Iic_iff_satisfiesEulerVariationalInequality`,
  `Papers.arxiv_2506_13393.not_satisfiesEulerVariationalInequality_of_pos`,
  `Papers.arxiv_2506_13393.eq_cap_of_satisfiesEulerVariationalInequality_of_neg`,
  `Papers.arxiv_2506_13393.dHda_eq_zero_of_satisfiesEulerVariationalInequality_of_lt`,
  `Papers.arxiv_2506_13393.eq_cap_of_satisfiesComplementarity_of_pos`: Pontryagin-Gamkrelidze
  normal-cone variational inequality, complementarity, and boundary vs. interior arc conditions.
* `Papers.arxiv_2506_13393.exists_not_isMPCStepActive`,
  `Papers.arxiv_2506_13393.continuousOn_i880Demand_Iic`,
  `Papers.arxiv_2506_13393.relativeRegret_lt_zero_iff`,
  `Papers.arxiv_2506_13393.i880_corridor_joint_nonvacuity`: MPC loop termination, relative regret
  sign, and I-880 N corridor benchmark non-vacuity.

## Source correspondence

* `elsarticle-template-num.tex`, lines 469–511 (`\label{section:infra_em}`,
  `\label{eq:pq_conservation}`, `\label{eq:pq_demsup}`): point queue and COPERT V Euro 5 model.
* `elsarticle-template-num.tex`, lines 512–718 (`\label{section:solution}`,
  `\label{eq:runningcost}`, `\label{eq:BLNraw}`, `\label{eq:BLNapprox}`, `\label{eq:OC-full}`,
  `\label{eq:J}`): VSL optimal control formulation and Pontryagin-Gamkrelidze necessary conditions.
* `elsarticle-template-num.tex`, lines 719–905 (`\label{sec:mpc}`, `\label{alg:mpc}`,
  `\label{section:numerical}`): receding-horizon MPC algorithm and I-880 N corridor scenario.

## Formalization notes

* Equation (28) (`\label{eq:BLNraw}`, line 533) leaves the denominator $v_{\mathrm{VSL}}^2 - v^2 -
  2 A_0 l < 0$ unflipped when dividing $1 + \dot{\tau}_f \ge 0$, yielding the negation of the true
  upper bound (`blnGradientBoundRawPrinted_eq_neg`, `blnGradientBoundRawPrinted_counterexample`).
* Equation (29) (`\label{eq:BLNapprox}`, line 538) prints $2 A_0 v_{\mathrm{VSL}}(t)$ in the
  numerator instead of $2 A_0 v_{\mathrm{VSL}}(t)^2$ used in Program (30) (`\label{eq:OC-full}`,
  line 637) (`blnGradientCap_eq_mul_ApproxPrinted`,
  `blnGradientBoundApproxPrinted_ne_blnGradientCap`).
* Section 4, item (iii) (line 703) prints $\partial_a \widetilde{H} > 0$ for the boundary arc
  $\dot{v}^*(t) = h(x(t), v^*(t))$; under the Euler variational inequality
  $(\partial_a \widetilde{H})(w - a^*) \ge 0$ for all $w \le h$ (lines 692–698), one necessarily
  has $\partial_a \widetilde{H} \le 0$ (`not_satisfiesEulerVariationalInequality_of_pos`), so the
  boundary-arc condition is $\partial_a \widetilde{H} < 0$
  (`eq_cap_of_satisfiesEulerVariationalInequality_of_neg`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_13393

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

/-! ### Section 3: Point Queue Boundary Dynamics -/

/-- The actual point-queue inflow $q(0, t)$ never exceeds the downstream supply $s$. -/
theorem pointQueueInflow_le_supply (ℓ s D : ℝ) : pointQueueInflow ℓ s D ≤ s := by
  by_cases h : 0 < ℓ
  · rw [pointQueueInflow_of_pos h]
  · rw [pointQueueInflow_of_nonpos (not_lt.mp h)]; exact min_le_left s D

/-- When the point queue is empty ($\ell \le 0$), the actual inflow $q(0, t)$ does not exceed
upstream demand $D$. -/
theorem pointQueueInflow_le_demand_of_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) (s D : ℝ) :
    pointQueueInflow ℓ s D ≤ D := by
  rw [pointQueueInflow_of_nonpos hℓ]; exact min_le_right s D

/-- When the point queue is positive ($\ell > 0$), the queue growth rate is $\dot{\ell} = D - s$. -/
theorem pointQueueDeriv_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (s D : ℝ) :
    pointQueueDeriv ℓ s D = D - s := by
  rw [pointQueueDeriv_apply, pointQueueInflow_of_pos hℓ]

/-- When the point queue is empty ($\ell \le 0$), the queue growth rate equals $\max(0, D - s)$. -/
theorem pointQueueDeriv_eq_max_of_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) (s D : ℝ) :
    pointQueueDeriv ℓ s D = max 0 (D - s) := by
  rw [pointQueueDeriv_apply, pointQueueInflow_of_nonpos hℓ]
  rcases le_total s D with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
  · rw [min_eq_right h, sub_self, max_eq_left (sub_nonpos.mpr h)]

/-- When $\ell \le 0$, the point-queue derivative is non-negative, preventing queue length from
becoming negative at the boundary $\ell = 0$. -/
theorem pointQueueDeriv_nonneg_of_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) (s D : ℝ) :
    0 ≤ pointQueueDeriv ℓ s D := by
  rw [pointQueueDeriv_eq_max_of_nonpos hℓ]; exact le_max_left 0 (D - s)

/-- Integral mass conservation for the upstream point queue: the net change in queue length over
$[0, T]$ equals cumulative upstream demand minus cumulative boundary inflow. -/
theorem pointQueue_mass_conservation (ℓ s D : ℝ → ℝ) (T : ℝ)
    (hℓ : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt ℓ (pointQueueDeriv (ℓ t) (s t) (D t)) t)
    (hD : IntervalIntegrable D volume 0 T)
    (hq : IntervalIntegrable (fun t ↦ pointQueueInflow (ℓ t) (s t) (D t)) volume 0 T) :
    ℓ T - ℓ 0 =
      (∫ t in (0 : ℝ)..T, D t) - ∫ t in (0 : ℝ)..T, pointQueueInflow (ℓ t) (s t) (D t) := by
  have hint : IntervalIntegrable (fun t ↦ pointQueueDeriv (ℓ t) (s t) (D t)) volume 0 T := by
    simpa only [pointQueueDeriv_apply] using hD.sub hq
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hℓ hint]
  simp only [pointQueueDeriv_apply]; exact intervalIntegral.integral_sub hD hq

/-! ### Section 3: COPERT V Tier 3 Euro 5 Emission Model and Running Cost -/

/-- The COPERT V Tier 3 Euro 5 CO denominator quadratic is strictly positive for all
$v \in \mathbb{R}$. -/
theorem copertDenom_CO_pos (v : ℝ) : 0 < copertDenom copertCoeffsCO v := by
  rw [copertDenom_apply]
  change 0 < (0.001621 : ℝ) * v ^ 2 + -0.437563 * v + 30.337333
  nlinarith [sq_nonneg (v - 437563 / 3242)]

/-- The COPERT V Tier 3 Euro 5 $\mathrm{NO}_x$ denominator quadratic is strictly positive for all
$v \ge 0$. -/
theorem copertDenom_NOx_pos {v : ℝ} (hv : 0 ≤ v) : 0 < copertDenom copertCoeffsNOx v := by
  rw [copertDenom_apply]
  change 0 < (0.034536 : ℝ) * v ^ 2 + 1.986013 * v + 1.263763
  nlinarith [sq_nonneg v]

/-- The COPERT V Tier 3 Euro 5 HC denominator quadratic is strictly positive on the physical speed
range $v \in [10, 130]\,\text{km/h}$. -/
theorem copertDenom_HC_pos {v : ℝ} (hv : v ∈ Icc (10 : ℝ) 130) :
    0 < copertDenom copertCoeffsHC v := by
  rw [copertDenom_apply]
  change 0 < (0.000070 : ℝ) * v ^ 2 + -0.047538 * v + 6.212053
  nlinarith [sq_nonneg v, hv.1, hv.2]

/-- On the physical speed range $v \in [10, 130]\,\text{km/h}$, the Euro 5 CO emission factor
$E_{\mathrm{CO}}(v)$ is strictly positive. -/
theorem emissionCO_pos_of_mem_Icc {v : ℝ} (hv : v ∈ Icc (10 : ℝ) 130) : 0 < emissionCO v := by
  rw [emissionCO_def, copertEmission_apply, ← copertDenom_apply]
  have hdiv : 0 < (10.383849 : ℝ) / v := div_pos (by norm_num) (by linarith [hv.1])
  have hnum : 0 < copertCoeffsCO.alpha * v ^ 2 + copertCoeffsCO.beta * v +
      copertCoeffsCO.gamma + copertCoeffsCO.delta / v := by
    change 0 < (0.000445 : ℝ) * v ^ 2 + -0.102076 * v + 6.876928 + 10.383849 / v
    nlinarith [sq_nonneg (v - 102076 / 890)]
  exact div_pos hnum (copertDenom_CO_pos v)

/-- On the physical speed range $v \in [10, 130]\,\text{km/h}$, the Euro 5 $\mathrm{NO}_x$ emission
factor $E_{\mathrm{NO}_x}(v)$ is strictly positive. -/
theorem emissionNOx_pos_of_mem_Icc {v : ℝ} (hv : v ∈ Icc (10 : ℝ) 130) : 0 < emissionNOx v := by
  rw [emissionNOx_def, copertEmission_apply, ← copertDenom_apply]
  have hquad : 0 ≤ (v - 10) * (130 - v) := mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)
  have hrec : (0.339279 : ℝ) / v ≤ 0.339279 / 10 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv.1
  have hrec' : (-0.339279 : ℝ) / v = -(0.339279 / v) := neg_div v (0.339279 : ℝ)
  have hnum : 0 < copertCoeffsNOx.alpha * v ^ 2 + copertCoeffsNOx.beta * v +
      copertCoeffsNOx.gamma + copertCoeffsNOx.delta / v := by
    change 0 < (-0.000315 : ℝ) * v ^ 2 + 0.103057 * v + 0.239057 + -0.339279 / v
    nlinarith
  exact div_pos hnum (copertDenom_NOx_pos (by linarith [hv.1]))

/-- On the physical speed range $v \in [10, 130]\,\text{km/h}$, the Euro 5 HC emission factor
$E_{\mathrm{HC}}(v)$ is strictly positive. -/
theorem emissionHC_pos_of_mem_Icc {v : ℝ} (hv : v ∈ Icc (10 : ℝ) 130) : 0 < emissionHC v := by
  rw [emissionHC_def, copertEmission_apply, ← copertDenom_apply]
  have hdiv : 0 < (0.173074 : ℝ) / v := div_pos (by norm_num) (by linarith [hv.1])
  have hnum : 0 < copertCoeffsHC.alpha * v ^ 2 + copertCoeffsHC.beta * v +
      copertCoeffsHC.gamma + copertCoeffsHC.delta / v := by
    change 0 < (0.000004 : ℝ) * v ^ 2 + -0.000707 * v + 0.045249 + 0.173074 / v
    nlinarith [sq_nonneg (v - 707 / 8)]
  exact div_pos hnum (copertDenom_HC_pos hv)

/-- For normalized non-negative weighting parameters $\mu_1 + \mu_2 = 1$ and
$\lambda_1 + \lambda_2 + \lambda_3 = 1$, positive travel time $\tau > 0$, and average speed
$l / \tau \in [10, 130]\,\text{km/h}$, the per-vehicle running cost $C(\tau)$ is strictly
positive. -/
theorem runningCost_pos {μ₁ μ₂ lam₁ lam₂ lam₃ l τ : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ_sum : μ₁ + μ₂ = 1)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hlam₃ : 0 ≤ lam₃)
    (hlam_sum : lam₁ + lam₂ + lam₃ = 1)
    (hτ : 0 < τ) (hv : l / τ ∈ Icc (10 : ℝ) 130) :
    0 < runningCost μ₁ μ₂ lam₁ lam₂ lam₃ l τ := by
  rw [runningCost_apply]
  let m := min (emissionCO (l / τ)) (min (emissionNOx (l / τ)) (emissionHC (l / τ)))
  have hm_pos : 0 < m := lt_min (emissionCO_pos_of_mem_Icc hv)
    (lt_min (emissionNOx_pos_of_mem_Icc hv) (emissionHC_pos_of_mem_Icc hv))
  have hm1 : m ≤ emissionCO (l / τ) := min_le_left _ _
  have hm2 : m ≤ emissionNOx (l / τ) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : m ≤ emissionHC (l / τ) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hem : 0 < lam₁ * emissionCO (l / τ) + lam₂ * emissionNOx (l / τ) +
      lam₃ * emissionHC (l / τ) := by nlinarith
  let c := min τ (lam₁ * emissionCO (l / τ) + lam₂ * emissionNOx (l / τ) +
    lam₃ * emissionHC (l / τ))
  have hc_pos : 0 < c := lt_min hτ hem
  have hc1 : c ≤ τ := min_le_left _ _
  have hc2 : c ≤ lam₁ * emissionCO (l / τ) + lam₂ * emissionNOx (l / τ) +
      lam₃ * emissionHC (l / τ) := min_le_right _ _
  nlinarith

/-! ### Section 4: Triangular Fundamental Diagram and VSL Capacity Branch -/

/-- The VSL capacity flow $q_{\mathrm{cap}}(v) = k_j \frac{v w}{v + w}$ lies on the speed-limit
free-flow line $q = v \cdot k_{\mathrm{cap}}(v)$. -/
theorem vslCapacityFlow_eq_mul_vslCapacityDensity (w k_j v : ℝ) :
    vslCapacityFlow w k_j v = v * vslCapacityDensity w k_j v := by
  rw [vslCapacityFlow_apply, vslCapacityDensity_apply]; ring

/-- For $v + w \ne 0$, the VSL capacity flow $q_{\mathrm{cap}}(v)$ equals the congested wave branch
$w (k_j - k_{\mathrm{cap}}(v))$ evaluated at $k_{\mathrm{cap}}(v)$. -/
theorem vslCapacityFlow_eq_congested_vslCapacityDensity {w v : ℝ} (k_j : ℝ) (hvw : v + w ≠ 0) :
    vslCapacityFlow w k_j v = w * (k_j - vslCapacityDensity w k_j v) := by
  rw [vslCapacityFlow_apply, vslCapacityDensity_apply]; field_simp [hvw]; ring

/-- For $v + w \ne 0$, the critical density $k_{\mathrm{cap}}(v) = k_j \frac{w}{v + w}$ is the
unique density $k$ where the VSL speed line $v k$ intersects the congested branch $w (k_j - k)$. -/
theorem eq_vslCapacityDensity_iff {w k_j v k : ℝ} (hvw : v + w ≠ 0) :
    v * k = w * (k_j - k) ↔ k = vslCapacityDensity w k_j v := by
  rw [vslCapacityDensity_apply]
  constructor
  · intro h
    rw [mul_div_assoc', ← show k * (v + w) = k_j * w by linarith, mul_div_cancel_right₀ k hvw]
  · rintro rfl; field_simp [hvw]; ring

/-- For $0 \le v \le v_f$, $w > 0$, and $k_j \ge 0$, the triangular fundamental diagram evaluated at
$k_{\mathrm{cap}}(v)$ equals the VSL capacity flow $q_{\mathrm{cap}}(v)$. -/
theorem triangularFD_vslCapacityDensity {v_f w k_j v : ℝ} (hv : 0 ≤ v) (hvf : v ≤ v_f)
    (hw : 0 < w) (hkj : 0 ≤ k_j) :
    triangularFD v_f w k_j (vslCapacityDensity w k_j v) = vslCapacityFlow w k_j v := by
  have hvw : 0 < v + w := by linarith
  have hk_nonneg : 0 ≤ vslCapacityDensity w k_j v := by
    rw [vslCapacityDensity_apply]
    positivity
  rw [triangularFD_apply, ← vslCapacityFlow_eq_congested_vslCapacityDensity k_j hvw.ne',
    min_eq_right]
  rw [vslCapacityFlow_eq_mul_vslCapacityDensity]
  exact mul_le_mul_of_nonneg_right hvf hk_nonneg

/-- For $v_f > 0$ and $w > 0$, the triangular fundamental diagram $q(k)$ is bounded above everywhere
by the free-flow capacity $q_{\mathrm{cap}}(v_f)$. -/
theorem triangularFD_le_vslCapacityFlow {v_f w : ℝ} (hv : 0 < v_f) (hw : 0 < w) (k_j k : ℝ) :
    triangularFD v_f w k_j k ≤ vslCapacityFlow w k_j v_f := by
  rw [triangularFD_apply, vslCapacityFlow_apply]
  have hvw : 0 < v_f + w := by linarith
  have h1 : min (v_f * k) (w * (k_j - k)) ≤ v_f * k := min_le_left _ _
  have h2 : min (v_f * k) (w * (k_j - k)) ≤ w * (k_j - k) := min_le_right _ _
  rw [mul_div_assoc', le_div_iff₀ hvw]
  nlinarith

/-- The VSL capacity branch $q_{\mathrm{cap}}(v) = k_j \frac{v w}{v + w}$ is monotone non-decreasing
in the speed limit $v \ge 0$ when $w > 0$ and $k_j \ge 0$. -/
theorem vslCapacityFlow_mono {w k_j v₁ v₂ : ℝ} (hw : 0 < w) (hkj : 0 ≤ k_j)
    (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    vslCapacityFlow w k_j v₁ ≤ vslCapacityFlow w k_j v₂ := by
  have h1 : 0 < v₁ + w := by linarith
  have h2 : 0 < v₂ + w := by linarith
  have hdiff : vslCapacityFlow w k_j v₂ - vslCapacityFlow w k_j v₁ =
      k_j * w ^ 2 * (v₂ - v₁) / ((v₁ + w) * (v₂ + w)) := by
    rw [vslCapacityFlow_apply, vslCapacityFlow_apply]
    field_simp [h1.ne', h2.ne']
    ring
  have hnonneg : 0 ≤ k_j * w ^ 2 * (v₂ - v₁) / ((v₁ + w) * (v₂ + w)) :=
    div_nonneg (mul_nonneg (mul_nonneg hkj (sq_nonneg w)) (sub_nonneg.mpr hv))
      (mul_pos h1 h2).le
  linarith

/-! ### Section 4: Finite-Acceleration Travel Time and BLN No-Overtaking Gradient Cap -/

/-- When $u_0 < v$, $v \ne 0$, and $A_0 \ne 0$, the finite-acceleration corridor travel time
simplifies to the constant-speed travel time $L / v$ plus the quadratic acceleration penalty
$\frac{(v - u_0)^2}{2 A_0 v}$. -/
theorem corridorTravelTime_eq_add_sq_of_gt (A₀ L : ℝ) {v u₀ : ℝ} (h : u₀ < v) (hv : v ≠ 0)
    (hA : A₀ ≠ 0) :
    corridorTravelTime A₀ L v u₀ = L / v + (v - u₀) ^ 2 / (2 * A₀ * v) := by
  rw [corridorTravelTime_of_gt A₀ L h]
  have h2A : 2 * A₀ ≠ 0 := mul_ne_zero two_ne_zero hA
  field_simp [hA, hv, h2A]
  ring

/-- At $u_0 = v$, the finite-acceleration corridor travel time equals $L / v$. -/
theorem corridorTravelTime_self (A₀ L v : ℝ) :
    corridorTravelTime A₀ L v v = L / v :=
  corridorTravelTime_of_le A₀ L le_rfl

/-- When $u_0 < v$, $v > 0$, and $A_0 > 0$, finite-acceleration travel time strictly exceeds the
instantaneous-acceleration travel time $L / v$. -/
theorem div_lt_corridorTravelTime_of_gt {A₀ v u₀ : ℝ} (L : ℝ) (h : u₀ < v) (hv : 0 < v)
    (hA : 0 < A₀) :
    L / v < corridorTravelTime A₀ L v u₀ := by
  rw [corridorTravelTime_eq_add_sq_of_gt A₀ L h hv.ne' hA.ne']
  have hpos : 0 < (v - u₀) ^ 2 / (2 * A₀ * v) :=
    div_pos (sq_pos_of_pos (sub_pos.mpr h)) (by positivity)
  linarith

/-- Exact time derivative of the finite-acceleration corridor travel time
$\tau(t) = \mathrm{corridorTravelTime}\;A_0\;L\;(v_{\mathrm{VSL}}(t))\;(u_0(t))$ in the
acceleration regime $u_0(t) < v_{\mathrm{VSL}}(t)$. -/
theorem hasDerivAt_corridorTravelTime_of_gt (A₀ L : ℝ) {t vVSL' u₀' : ℝ} {vVSL u₀ : ℝ → ℝ}
    (hlt : u₀ t < vVSL t) (hA : A₀ ≠ 0) (hv : vVSL t ≠ 0)
    (hv_deriv : HasDerivAt vVSL vVSL' t) (hu_deriv : HasDerivAt u₀ u₀' t) :
    HasDerivAt (fun s ↦ corridorTravelTime A₀ L (vVSL s) (u₀ s))
      ((vVSL t ^ 2 - u₀ t ^ 2 - 2 * A₀ * L) / (2 * A₀ * vVSL t ^ 2) * vVSL' -
        (vVSL t - u₀ t) / (A₀ * vVSL t) * u₀') t := by
  let g : ℝ → ℝ := fun s ↦
    (vVSL s - u₀ s) / A₀ + (L - (vVSL s ^ 2 - u₀ s ^ 2) / (2 * A₀)) / vVSL s
  have hev : (fun s ↦ corridorTravelTime A₀ L (vVSL s) (u₀ s)) =ᶠ[𝓝 t] g := by
    have hlt_ev : ∀ᶠ s in 𝓝 t, u₀ s - vVSL s < 0 :=
      (hu_deriv.continuousAt.sub hv_deriv.continuousAt).eventually
        (Iio_mem_nhds (sub_neg.mpr hlt))
    exact hlt_ev.mono fun s hs ↦ corridorTravelTime_of_gt A₀ L (sub_neg.mp hs)
  have h1 : HasDerivAt (fun s ↦ (vVSL s - u₀ s) / A₀) ((vVSL' - u₀') / A₀) t :=
    (hv_deriv.sub hu_deriv).div_const A₀
  have hv_sq : HasDerivAt (fun s ↦ vVSL s ^ 2) (vVSL' * vVSL t + vVSL t * vVSL') t := by
    rw [show (fun s ↦ vVSL s ^ 2) = fun s ↦ vVSL s * vVSL s by ext s; exact sq (vVSL s)]
    exact hv_deriv.mul hv_deriv
  have hu_sq : HasDerivAt (fun s ↦ u₀ s ^ 2) (u₀' * u₀ t + u₀ t * u₀') t := by
    rw [show (fun s ↦ u₀ s ^ 2) = fun s ↦ u₀ s * u₀ s by ext s; exact sq (u₀ s)]
    exact hu_deriv.mul hu_deriv
  have hnum := (hasDerivAt_const t L).sub ((hv_sq.sub hu_sq).div_const (2 * A₀))
  have h2 := hnum.div hv_deriv hv
  have hg : HasDerivAt g
      ((vVSL t ^ 2 - u₀ t ^ 2 - 2 * A₀ * L) / (2 * A₀ * vVSL t ^ 2) * vVSL' -
        (vVSL t - u₀ t) / (A₀ * vVSL t) * u₀') t := by
    refine (h1.add h2).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    have h2A : (2 : ℝ) * A₀ ≠ 0 := mul_ne_zero two_ne_zero hA
    have hv2 : vVSL t ^ 2 ≠ 0 := pow_ne_zero 2 hv
    field_simp [hA, hv, h2A, hv2]
    ring
  exact hg.congr_of_eventuallyEq hev

/-- In the sub-corridor acceleration regime $v_{\mathrm{VSL}}(t)^2 - u_0(t)^2 < 2 A_0 L$ with
$A_0 > 0$ and $v_{\mathrm{VSL}}(t) > u_0(t)$, the Bardos-Leroux-Nédélec (BLN) no-overtaking
condition $1 + \frac{d\tau_f}{dt}(t) \ge 0$ holds if and only if
$v'_{\mathrm{VSL}}(t) \le
\mathrm{blnGradientBoundRaw}\;A_0\;L\;(v_{\mathrm{VSL}}(t))\;(u_0(t))\;(u_0'(t))$. -/
theorem one_add_deriv_corridorTravelTime_nonneg_iff {A₀ L t vVSL' u₀' : ℝ} {vVSL u₀ : ℝ → ℝ}
    (hlt : u₀ t < vVSL t) (hA : 0 < A₀) (hv : 0 < vVSL t)
    (hsub : vVSL t ^ 2 - u₀ t ^ 2 < 2 * A₀ * L)
    (hv_deriv : HasDerivAt vVSL vVSL' t) (hu_deriv : HasDerivAt u₀ u₀' t) :
    0 ≤ 1 + deriv (fun s ↦ corridorTravelTime A₀ L (vVSL s) (u₀ s)) t ↔
      vVSL' ≤ blnGradientBoundRaw A₀ L (vVSL t) (u₀ t) u₀' := by
  have hderiv :=
    (hasDerivAt_corridorTravelTime_of_gt A₀ L hlt hA.ne' hv.ne' hv_deriv hu_deriv).deriv
  rw [hderiv, blnGradientBoundRaw_apply]
  set D := (2 * A₀ * L - (vVSL t ^ 2 - u₀ t ^ 2)) / (2 * A₀ * vVSL t ^ 2)
  set N := 1 - (vVSL t - u₀ t) / (A₀ * vVSL t) * u₀'
  have hD_pos : 0 < D := div_pos (sub_pos.mpr hsub) (by positivity)
  have halg : 1 + ((vVSL t ^ 2 - u₀ t ^ 2 - 2 * A₀ * L) / (2 * A₀ * vVSL t ^ 2) * vVSL' -
      (vVSL t - u₀ t) / (A₀ * vVSL t) * u₀') = N - D * vVSL' := by
    dsimp [N, D]
    ring
  rw [halg, sub_nonneg, le_div_iff₀' hD_pos]

/-- When $\dot{u}_0 = 0$, the exact BLN gradient bound `blnGradientBoundRaw` specializes to the
control gradient cap $h(v) = \frac{2 A_0 v^2}{2 A_0 L - (v^2 - u_0^2)}$ in Program (30)
(`\label{eq:OC-full}`). -/
theorem blnGradientBoundRaw_zero_eq_blnGradientCap (A₀ L v u₀ : ℝ) :
    blnGradientBoundRaw A₀ L v u₀ 0 = blnGradientCap A₀ L u₀ v := by
  rw [blnGradientBoundRaw_apply, blnGradientCap_apply, mul_zero, sub_zero, one_div_div]

/-- The printed formula (28) (`\label{eq:BLNraw}`, `blnGradientBoundRawPrinted`) is the exact
negation of the true BLN bound `blnGradientBoundRaw` due to the unflipped denominator sign
$v_{\mathrm{VSL}}^2 - v^2 - 2 A_0 l$. -/
theorem blnGradientBoundRawPrinted_eq_neg (A₀ L vVSL u₀ u₀' : ℝ) :
    blnGradientBoundRawPrinted A₀ L vVSL u₀ u₀' =
      -blnGradientBoundRaw A₀ L vVSL u₀ u₀' := by
  rw [blnGradientBoundRawPrinted_apply, blnGradientBoundRaw_apply]
  have hneg : (vVSL ^ 2 - u₀ ^ 2 - 2 * A₀ * L) / (2 * A₀ * vVSL ^ 2) =
      -((2 * A₀ * L - (vVSL ^ 2 - u₀ ^ 2)) / (2 * A₀ * vVSL ^ 2)) := by ring
  rw [hneg, div_neg]

/-- Concrete physical parameter counterexample ($A_0 = 5000$, $L = 10$, $v_{\mathrm{VSL}} = 100$,
$u_0 = 60$, $u_0' = 0$) in the sub-corridor acceleration regime
$v_{\mathrm{VSL}}^2 - u_0^2 < 2 A_0 L$: a stationary speed limit $v'_{\mathrm{VSL}} = 0$ satisfies
$1 + \dot{\tau}_f = 1 \ge 0$ and $0 \le \mathrm{blnGradientBoundRaw}$, yet violates
$0 \le \mathrm{blnGradientBoundRawPrinted}$ because the printed bound is strictly negative. -/
theorem blnGradientBoundRawPrinted_counterexample :
    (60 : ℝ) < 100 ∧
      (100 : ℝ) ^ 2 - 60 ^ 2 < 2 * 5000 * 10 ∧
      0 < blnGradientBoundRaw 5000 10 100 60 0 ∧
      blnGradientBoundRawPrinted 5000 10 100 60 0 < 0 := by
  rw [blnGradientBoundRaw_apply, blnGradientBoundRawPrinted_apply]
  norm_num

/-- The exact $\dot{u}_0 = 0$ BLN gradient cap `blnGradientCap` in Program (30)
(`\label{eq:OC-full}`) equals $v$ times the approximate printed formula (29)
(`\label{eq:BLNapprox}`, `blnGradientBoundApproxPrinted`). -/
theorem blnGradientCap_eq_mul_ApproxPrinted (A₀ L u₀ v : ℝ) :
    blnGradientCap A₀ L u₀ v = v * blnGradientBoundApproxPrinted A₀ L v u₀ := by
  rw [blnGradientCap_apply, blnGradientBoundApproxPrinted_apply]
  ring

/-- For any $v \notin \{0, 1\}$, $A_0 \ne 0$, and $2 A_0 L - (v^2 - u_0^2) \ne 0$, the printed
formula (29) (`\label{eq:BLNapprox}`, `blnGradientBoundApproxPrinted`, with linear numerator
$2 A_0 v$) differs from the exact $\dot{u}_0 = 0$ cap `blnGradientCap` (with quadratic numerator
$2 A_0 v^2$ in Program (30), `\label{eq:OC-full}`). -/
theorem blnGradientBoundApproxPrinted_ne_blnGradientCap {A₀ L v u₀ : ℝ}
    (hA : A₀ ≠ 0) (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hdenom : 2 * A₀ * L - (v ^ 2 - u₀ ^ 2) ≠ 0) :
    blnGradientBoundApproxPrinted A₀ L v u₀ ≠ blnGradientCap A₀ L u₀ v := by
  rw [blnGradientCap_eq_mul_ApproxPrinted]
  intro h
  have hpos : blnGradientBoundApproxPrinted A₀ L v u₀ ≠ 0 := by
    rw [blnGradientBoundApproxPrinted_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA) hv0) hdenom
  have hv_eq : (v - 1) * blnGradientBoundApproxPrinted A₀ L v u₀ = 0 := by linarith
  rcases mul_eq_zero.mp hv_eq with hv_one | hzero
  · exact hv1 (sub_eq_zero.mp hv_one)
  · exact hpos hzero

/-! ### Section 4: Constant-Acceleration Kinematics and `eq:OC-full` State ODEs -/

/-- Kinematic energy-distance conservation in the constant-acceleration BA phase: if
$\dot{x}(t) = v(t)$ and $\dot{v}(t) = A_0$ with $x(0) = 0$ and $v(0) = v_c$, then
$\frac{v(t)^2 - v_c^2}{2} = A_0 x(t)$ for all $t \in \mathbb{R}$. -/
theorem half_sq_sub_sq_eq_mul_pos_of_const_accel {x v : ℝ → ℝ} {A₀ v_c : ℝ}
    (hx : ∀ s, HasDerivAt x (v s) s) (hv : ∀ s, HasDerivAt v A₀ s)
    (hx0 : x 0 = 0) (hv0 : v 0 = v_c) (t : ℝ) :
    (v t ^ 2 - v_c ^ 2) / 2 = A₀ * x t := by
  let f : ℝ → ℝ := fun s ↦ (v s ^ 2 - v_c ^ 2) / 2 - A₀ * x s
  have hf_deriv : ∀ s, HasDerivAt f 0 s := fun s ↦ by
    have hsq : HasDerivAt (fun τ ↦ v τ ^ 2) (A₀ * v s + v s * A₀) s := by
      rw [show (fun τ ↦ v τ ^ 2) = fun τ ↦ v τ * v τ by ext τ; exact sq (v τ)]
      exact (hv s).mul (hv s)
    have h1 := (hsq.sub_const (v_c ^ 2)).div_const 2
    have h2 : HasDerivAt (fun τ ↦ A₀ * x τ) (A₀ * v s) s := (hx s).const_mul A₀
    exact (h1.sub h2).congr_deriv (by ring)
  have hf_diff : Differentiable ℝ f := fun s ↦ (hf_deriv s).differentiableAt
  have hf_const : f t = f 0 :=
    is_const_of_deriv_eq_zero hf_diff (fun s ↦ (hf_deriv s).deriv) t 0
  dsimp [f] at hf_const
  rw [hx0, hv0] at hf_const
  linarith

/-- Under constant-acceleration kinematics $\dot{x}(t) = v(t)$ and $\dot{v}(t) = A_0$ with
$x(0) = 0$, $v(0) = v_c$, and $v(t) \ge 0$, the vehicle speed at time $t$ equals
$\mathrm{constAccelSpeedAtDist}\;v_c\;A_0\;(x(t)) = \sqrt{v_c^2 + 2 A_0 x(t)}$. -/
theorem speed_eq_constAccelSpeedAtDist {x v : ℝ → ℝ} {A₀ v_c t : ℝ}
    (hx : ∀ s, HasDerivAt x (v s) s) (hv : ∀ s, HasDerivAt v A₀ s)
    (hx0 : x 0 = 0) (hv0 : v 0 = v_c) (hvt : 0 ≤ v t) :
    v t = constAccelSpeedAtDist v_c A₀ (x t) := by
  have hkin := half_sq_sub_sq_eq_mul_pos_of_const_accel hx hv hx0 hv0 t
  rw [constAccelSpeedAtDist_apply, show v_c ^ 2 + 2 * A₀ * x t = v t ^ 2 by linarith,
    Real.sqrt_sq hvt]

/-- For $v_c > 0$, $A_0 > 0$, $r > 0$, and $t \ge t_0$, the closed-form BA-phase detector flow
`constAccelDetectorFlow` has exact time derivative `accelFlowDeriv` matching the flow ODE in
Program (30) (`\label{eq:OC-full}`). -/
theorem hasDerivAt_constAccelDetectorFlow (q_s : ℝ) {r v_c A₀ t₀ t : ℝ}
    (hvc : 0 < v_c) (hA : 0 < A₀) (hr : 0 < r) (ht : t₀ ≤ t) :
    HasDerivAt (constAccelDetectorFlow q_s r v_c A₀ t₀)
      (accelFlowDeriv A₀ q_s r v_c t₀ t) t := by
  have hrad_pos : 0 < v_c ^ 2 + 2 * A₀ * r * (t - t₀) := by
    have h1 : 0 ≤ 2 * A₀ * r * (t - t₀) := mul_nonneg (by positivity) (sub_nonneg.mpr ht)
    nlinarith [sq_pos_of_pos hvc]
  let u := Real.sqrt (v_c ^ 2 + 2 * A₀ * r * (t - t₀))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hrad_pos
  have hrad_deriv : HasDerivAt (fun s ↦ v_c ^ 2 + 2 * A₀ * r * (s - t₀)) (2 * A₀ * r) t := by
    have h1 : HasDerivAt (fun s ↦ (2 * A₀ * r) * (s - t₀)) ((2 * A₀ * r) * 1) t :=
      ((hasDerivAt_id t).sub_const t₀).const_mul (2 * A₀ * r)
    exact ((hasDerivAt_const t (v_c ^ 2)).add h1).congr_deriv (by ring)
  have hu_deriv := hrad_deriv.sqrt hrad_pos.ne'
  have hquot := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_const t r).div hu_deriv hu_pos.ne')
  have hdenom_pos : 0 < 1 + r / u := by positivity
  have hflow := (hasDerivAt_const t q_s).div hquot hdenom_pos.ne'
  have hfn : constAccelDetectorFlow q_s r v_c A₀ t₀ =
      fun s ↦ q_s / (1 + r / Real.sqrt (v_c ^ 2 + 2 * A₀ * r * (s - t₀))) := by
    ext s
    exact constAccelDetectorFlow_apply q_s r v_c A₀ t₀ s
  rw [hfn, accelFlowDeriv_apply]
  refine hflow.congr_deriv ?_
  change (0 * (1 + r / u) - q_s * (0 + (0 * u - r * (2 * A₀ * r / (2 * u))) / u ^ 2)) /
      (1 + r / u) ^ 2 = A₀ * q_s * r ^ 2 / ((r + u) ^ 2 * u)
  have hru_pos : 0 < r + u := by linarith
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hru_ne : r + u ≠ 0 := hru_pos.ne'
  have hdenom_ne : 1 + r / u ≠ 0 := hdenom_pos.ne'
  field_simp [hu_ne, hru_ne, hdenom_ne]
  ring

/-- For $v_c > 0$, $A_0 > 0$, $r > 0$, and $t \ge t_0$, the affine BA-phase detector density
$k_0(t) = \frac{q_s - q_0(t)}{r}$ has exact time derivative `accelDensityDeriv` matching the
density ODE $\dot{k}_0(t) = -\frac{1}{r}\dot{q}_0(t)$ in Program (30) (`\label{eq:OC-full}`). -/
theorem hasDerivAt_constAccelDetectorDensity (q_s : ℝ) {r v_c A₀ t₀ t : ℝ}
    (hvc : 0 < v_c) (hA : 0 < A₀) (hr : 0 < r) (ht : t₀ ≤ t) :
    HasDerivAt (fun s ↦ (q_s - constAccelDetectorFlow q_s r v_c A₀ t₀ s) / r)
      (accelDensityDeriv A₀ q_s r v_c t₀ t) t := by
  have hq := hasDerivAt_constAccelDetectorFlow q_s hvc hA hr ht
  rw [accelDensityDeriv_apply]
  exact (((hasDerivAt_const t q_s).sub hq).div_const r).congr_deriv (by ring)

/-- When the upstream point queue is active ($\ell > 0$), the optimal-control queue-length ODE
right-hand side `queueLengthDeriv r_t s` coincides with `pointQueueDeriv ℓ s r_t` (Program (30),
`\label{eq:OC-full}`, line 618). -/
theorem queueLengthDeriv_eq_pointQueueDeriv {ℓ : ℝ} (hℓ : 0 < ℓ) (r_t s : ℝ) :
    queueLengthDeriv r_t s = pointQueueDeriv ℓ s r_t := by
  rw [queueLengthDeriv_apply, pointQueueDeriv_of_pos hℓ]

/-- Derivation of the FIFO virtual waiting-time ODE
$\dot{w}_q(t) = 1 - \frac{q_0(t)}{r(t - w_q(t))}$ in Program (30) (`\label{eq:OC-full}`,
line 620): if cumulative arrivals $N_{\mathrm{in}}$ and cumulative departures $N_{\mathrm{out}}$
satisfy the FIFO identity $N_{\mathrm{in}}(s - w_q(s)) = N_{\mathrm{out}}(s)$ near $t$, with
$\dot{N}_{\mathrm{in}}(t - w_q(t)) = r(t - w_q(t)) \ne 0$, $\dot{N}_{\mathrm{out}}(t) = q_0(t)$,
and $w_q$ differentiable at $t$, then
$\dot{w}_q(t) = \mathrm{waitingTimeDeriv}\;q_0(t)\;(r(t - w_q(t)))$. -/
theorem deriv_waitingTime_of_fifo {N_in N_out w_q : ℝ → ℝ} {t r_del q₀_t w' : ℝ}
    (hNin : HasDerivAt N_in r_del (t - w_q t))
    (hNout : HasDerivAt N_out q₀_t t)
    (hw : HasDerivAt w_q w' t)
    (hfifo : (fun s ↦ N_in (s - w_q s)) =ᶠ[𝓝 t] N_out)
    (hr : r_del ≠ 0) :
    w' = waitingTimeDeriv q₀_t r_del := by
  have hcomp : HasDerivAt (fun s ↦ N_in (s - w_q s)) (r_del * (1 - w')) t :=
    hNin.comp t ((hasDerivAt_id t).sub hw)
  have heq : r_del * (1 - w') = q₀_t := (hcomp.congr_of_eventuallyEq hfifo.symm).unique hNout
  rw [waitingTimeDeriv_apply]
  have h1 : 1 - w' = q₀_t / r_del := eq_div_of_mul_eq hr (by linarith)
  linarith

/-! ### Section 4: Pontryagin-Gamkrelidze Necessary Conditions, Normal Cone, and Complementarity -/

/-- The partial derivative of the augmented Pontryagin-Gamkrelidze Hamiltonian $\widetilde{H}$
with respect to the control rate $a = \dot{v}$ is $\lambda_v + \mu$. -/
theorem hasDerivAt_augmentedHamiltonian_control
    (runningTerm stateCostatePairing lam_v μ h a : ℝ) :
    HasDerivAt (augmentedHamiltonian runningTerm stateCostatePairing lam_v μ h)
      (lam_v + μ) a := by
  have hfn : augmentedHamiltonian runningTerm stateCostatePairing lam_v μ h =
      fun x ↦ runningTerm + stateCostatePairing + lam_v * x + μ * (x - h) := by
    ext x
    exact augmentedHamiltonian_apply runningTerm stateCostatePairing lam_v μ h x
  rw [hfn]
  have h1 := (hasDerivAt_const a (runningTerm + stateCostatePairing)).add
    ((hasDerivAt_id a).const_mul lam_v)
  have h2 := ((hasDerivAt_id a).sub_const h).const_mul μ
  exact (h1.add h2).congr_deriv (by ring)

/-- A multiplier $\mu \in \mathbb{R}$ belongs to the convex normal cone
`Optimization.normalCone (Set.Iic h) aStar` of the admissible half-line $(-\infty, h]$ at $a^*$ if
and only if it satisfies the Gamkrelidze sign and complementarity conditions
`SatisfiesComplementarity μ h aStar` ($\mu \ge 0$, $a^* - h \le 0$, and $\mu (a^* - h) = 0$). -/
theorem mem_normalCone_Iic_iff_satisfiesComplementarity (μ h aStar : ℝ) :
    μ ∈ Optimization.normalCone (Iic h) aStar ↔ SatisfiesComplementarity μ h aStar := by
  rw [Optimization.mem_normalCone_iff, satisfiesComplementarity_iff]
  constructor
  · rintro ⟨ha, hvi⟩
    rw [mem_Iic] at ha
    have h1 : ⟪μ, (aStar - 1) - aStar⟫_ℝ ≤ 0 := hvi (aStar - 1) (mem_Iic.mpr (by linarith))
    have h2 : ⟪μ, h - aStar⟫_ℝ ≤ 0 := hvi h (mem_Iic.mpr le_rfl)
    simp only [RCLike.inner_apply, conj_trivial] at h1 h2
    have hμ : 0 ≤ μ := by linarith
    have hgap : aStar - h ≤ 0 := by linarith
    have hprod_nonpos : μ * (aStar - h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ hgap
    exact ⟨hμ, hgap, by linarith⟩
  · rintro ⟨hμ, hgap, hcomp⟩
    refine ⟨mem_Iic.mpr (by linarith), fun y hy ↦ ?_⟩
    rw [mem_Iic] at hy
    simp only [RCLike.inner_apply, conj_trivial]
    rw [show (y - aStar) * μ = μ * (y - h) - μ * (aStar - h) by ring, hcomp, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)

/-- Equivalence of the normal-cone inclusion $-(\partial_a \widetilde{H}) \in N_{(-\infty, h]}(a^*)$
and the Euler variational inequality `SatisfiesEulerVariationalInequality dHda h aStar`. -/
theorem neg_mem_normalCone_Iic_iff_satisfiesEulerVariationalInequality (dHda h aStar : ℝ) :
    -dHda ∈ Optimization.normalCone (Iic h) aStar ↔
      SatisfiesEulerVariationalInequality dHda h aStar := by
  rw [Optimization.mem_normalCone_iff, satisfiesEulerVariationalInequality_iff, mem_Iic]
  refine and_congr_right fun _ ↦ ⟨fun hvi w hw ↦ ?_, fun hvi w hw ↦ ?_⟩
  · have h1 := hvi w hw; simp only [RCLike.inner_apply, conj_trivial] at h1; linarith
  · have h1 := hvi w hw; simp only [RCLike.inner_apply, conj_trivial]; linarith

/-- Equivalence of the Pontryagin-Gamkrelidze normal-cone stationarity condition
$0 \in \partial_a \widetilde{H} + N_{(-\infty, h]}(a^*)$ and the Euler variational inequality
`SatisfiesEulerVariationalInequality dHda h aStar`. -/
theorem zero_mem_add_normalCone_Iic_iff_satisfiesEulerVariationalInequality (dHda h aStar : ℝ) :
    (0 : ℝ) ∈ {dHda + ν | ν ∈ Optimization.normalCone (Iic h) aStar} ↔
      SatisfiesEulerVariationalInequality dHda h aStar := by
  rw [← neg_mem_normalCone_Iic_iff_satisfiesEulerVariationalInequality]
  refine ⟨?_, fun hmem ↦ ⟨-dHda, hmem, add_neg_cancel dHda⟩⟩
  rintro ⟨ν, hν, hsum⟩
  rwa [← show ν = -dHda by linarith]

/-- Under the Euler variational inequality on $(-\infty, h]$, the Hamiltonian control derivative
satisfies $\partial_a \widetilde{H} \le 0$. -/
theorem dHda_nonpos_of_satisfiesEulerVariationalInequality {dHda h aStar : ℝ}
    (hvi : SatisfiesEulerVariationalInequality dHda h aStar) :
    dHda ≤ 0 := by
  have hcomp := (mem_normalCone_Iic_iff_satisfiesComplementarity (-dHda) h aStar).mp
    ((neg_mem_normalCone_Iic_iff_satisfiesEulerVariationalInequality dHda h aStar).mpr hvi)
  rw [satisfiesComplementarity_iff] at hcomp; linarith [hcomp.1]

/-- Disproof of the printed positive-derivative regime in Section 4, item (iii) (line 703):
whenever $\partial_a \widetilde{H} > 0$, no $a^*$ satisfies the Euler variational inequality
$(\partial_a \widetilde{H})(w - a^*) \ge 0$ for all $w \le h$. -/
theorem not_satisfiesEulerVariationalInequality_of_pos {dHda : ℝ} (hpos : 0 < dHda) (h aStar : ℝ) :
    ¬ SatisfiesEulerVariationalInequality dHda h aStar :=
  fun hvi ↦ hpos.not_ge (dHda_nonpos_of_satisfiesEulerVariationalInequality hvi)

/-- Boundary-arc condition: if `SatisfiesEulerVariationalInequality dHda h aStar` and
$\partial_a \widetilde{H} \ne 0$, then the optimal control rate attains the BLN upper bound
$a^* = h$. -/
theorem eq_cap_of_satisfiesEulerVariationalInequality_of_ne_zero {dHda h aStar : ℝ}
    (hvi : SatisfiesEulerVariationalInequality dHda h aStar) (hne : dHda ≠ 0) :
    aStar = h := by
  have hcomp := (mem_normalCone_Iic_iff_satisfiesComplementarity (-dHda) h aStar).mp
    ((neg_mem_normalCone_Iic_iff_satisfiesEulerVariationalInequality dHda h aStar).mpr hvi)
  rw [satisfiesComplementarity_iff] at hcomp
  rcases mul_eq_zero.mp hcomp.2.2 with hneg | hgap
  · exact False.elim (hne (neg_eq_zero.mp hneg))
  · exact sub_eq_zero.mp hgap

/-- Repaired boundary-arc condition for Section 4, item (iii) (line 703): whenever
$\partial_a \widetilde{H} < 0$ under the Euler variational inequality on $(-\infty, h]$, the
optimal control rate saturates the BLN upper bound $a^* = h$. -/
theorem eq_cap_of_satisfiesEulerVariationalInequality_of_neg {dHda h aStar : ℝ}
    (hvi : SatisfiesEulerVariationalInequality dHda h aStar) (hneg : dHda < 0) :
    aStar = h :=
  eq_cap_of_satisfiesEulerVariationalInequality_of_ne_zero hvi hneg.ne

/-- Interior-arc condition: if `SatisfiesEulerVariationalInequality dHda h aStar` and $a^* < h$,
then $\partial_a \widetilde{H} = 0$. -/
theorem dHda_eq_zero_of_satisfiesEulerVariationalInequality_of_lt {dHda h aStar : ℝ}
    (hvi : SatisfiesEulerVariationalInequality dHda h aStar) (hlt : aStar < h) :
    dHda = 0 := by
  by_contra hne
  exact hlt.ne (eq_cap_of_satisfiesEulerVariationalInequality_of_ne_zero hvi hne)

/-- When $\partial_a \widetilde{H} = 0$, every admissible control rate $a^* \le h$ (in particular a
holding arc $a^* = 0$ whenever $0 \le h$) satisfies the Euler variational inequality. -/
theorem satisfiesEulerVariationalInequality_zero_of_le {h aStar : ℝ} (hle : aStar ≤ h) :
    SatisfiesEulerVariationalInequality 0 h aStar :=
  (satisfiesEulerVariationalInequality_iff 0 h aStar).mpr ⟨hle, fun _ _ ↦ by simp⟩

/-- Active-multiplier boundary condition: if `SatisfiesComplementarity μ h aStar` holds with
$\mu > 0$, then $a^* = h$. -/
theorem eq_cap_of_satisfiesComplementarity_of_pos {μ h aStar : ℝ}
    (hcomp : SatisfiesComplementarity μ h aStar) (hμ : 0 < μ) :
    aStar = h := by
  rw [satisfiesComplementarity_iff] at hcomp
  rcases mul_eq_zero.mp hcomp.2.2 with hzero | hgap
  · exact False.elim (hμ.ne' hzero)
  · exact sub_eq_zero.mp hgap

/-! ### Sections 4.1 & 5: MPC Horizon Schedule and I-880 N Corridor Non-Vacuity -/

/-- At initial step $k = 0$, the MPC sampling time is $t_0 = 0$. -/
theorem mpcSampleTime_zero (ΔT : ℝ) : mpcSampleTime ΔT 0 = 0 := by
  rw [mpcSampleTime_apply, Nat.cast_zero, zero_mul]

/-- The MPC sampling instants satisfy the recursion $t_{k+1} = t_k + \Delta T$. -/
theorem mpcSampleTime_succ (ΔT : ℝ) (k : ℕ) :
    mpcSampleTime ΔT (k + 1) = mpcSampleTime ΔT k + ΔT := by
  rw [mpcSampleTime_apply, mpcSampleTime_apply, Nat.cast_add, Nat.cast_one]; ring

/-- For positive sampling period $\Delta T > 0$, the MPC sampling schedule $k \mapsto t_k$ is
strictly increasing. -/
theorem mpcSampleTime_strictMono {ΔT : ℝ} (hΔT : 0 < ΔT) :
    StrictMono (mpcSampleTime ΔT) := by
  intro j k hjk
  rw [mpcSampleTime_apply, mpcSampleTime_apply]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) hΔT

/-- For any positive sampling period $\Delta T > 0$, finite horizon $T_f$, and queue trajectory
$l_q : \mathbb{N} \to \mathbb{R}$, the receding-horizon MPC loop terminates after finitely many
steps. -/
theorem exists_not_isMPCStepActive {ΔT : ℝ} (hΔT : 0 < ΔT) (T_f : ℝ) (l_q : ℕ → ℝ) :
    ∃ k : ℕ, ¬ IsMPCStepActive T_f (mpcSampleTime ΔT k) (l_q k) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (T_f / ΔT)
  refine ⟨k, ?_⟩
  rw [isMPCStepActive_iff, mpcSampleTime_apply, not_and]
  intro hlt; linarith [(div_lt_iff₀ hΔT).mp hk]

/-- The I-880 N traffic demand profile $d(t)$ is continuous on $(-\infty, 4]$, matching at the peak
transition $t = 2$. -/
theorem continuousOn_i880Demand_Iic : ContinuousOn i880Demand (Iic 4) := by
  have heq : EqOn (fun t : ℝ ↦ if t ≤ 2 then 1714.08 * t + 5571.84 else -1892.335 * t + 12784.67)
      i880Demand (Iic 4) := by
    intro t ht; rw [mem_Iic] at ht; rw [i880Demand_def]
    by_cases h2 : t ≤ 2 <;> simp [h2, ht]
  refine (Continuous.continuousOn ?_).congr heq.symm
  refine Continuous.if_le ((continuous_const.mul continuous_id).add continuous_const)
    ((continuous_const.mul continuous_id).add continuous_const) continuous_id continuous_const ?_
  rintro t rfl; norm_num

/-- At $t = 2$ hours, the I-880 N traffic demand attains its peak of $9{,}000$ vehicles/hour. -/
@[simp]
theorem i880Demand_two : i880Demand 2 = 9000 := by
  rw [i880Demand_def]; norm_num

/-- For $t > 4$ hours, the I-880 N traffic demand vanishes. -/
theorem i880Demand_eq_zero_of_gt {t : ℝ} (ht : 4 < t) : i880Demand t = 0 := by
  rw [i880Demand_def]
  have h2 : ¬ t ≤ 2 := by linarith
  have h4 : ¬ t ≤ 4 := by linarith
  simp [h2, h4]

/-- For all $t \ge 0$, the I-880 N traffic demand $d(t)$ is non-negative and bounded above by the
peak demand of $9{,}000$ vehicles/hour. -/
theorem i880Demand_bounds_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ i880Demand t ∧ i880Demand t ≤ 9000 := by
  rw [i880Demand_def]
  split_ifs with h2 h4
  · constructor <;> linarith
  · push Not at h2; constructor <;> linarith
  · constructor <;> norm_num

/-- For a strictly positive baseline cost $J_{\mathrm{base}} > 0$, the relative regret
$(J_{\mathrm{noise}} - J_{\mathrm{base}}) / J_{\mathrm{base}}$ is negative if and only if
$J_{\mathrm{noise}} < J_{\mathrm{base}}$ (Section 5, line 850). -/
theorem relativeRegret_lt_zero_iff {J_base J_noise : ℝ} (hJ : 0 < J_base) :
    relativeRegret J_base J_noise < 0 ↔ J_noise < J_base := by
  rw [relativeRegret_apply, div_lt_iff₀ hJ, zero_mul, sub_lt_zero]

/-- Joint intended-domain non-vacuity on the 10 km Interstate I-880 N freeway corridor test
scenario ($v_f = 120\,\text{km/h}$, $w = 24\,\text{km/h}$, $k_j = 420\,\text{veh/km}$,
$A_0 = 5000\,\text{km/h}^2$, $L = 10\,\text{km}$, admissible VSL range $[40, 120]\,\text{km/h}$):
the fundamental diagram achieves capacity $8{,}400\,\text{veh/h}$ at critical density
$70\,\text{veh/km}$, all Euro 5 emission factors and the BLN speed-limit gradient cap are strictly
positive across the entire admissible VSL range $[40, 120]$, and the running cost is strictly
positive for all three benchmark weighting scenarios. -/
theorem i880_corridor_joint_nonvacuity :
    vslCapacityFlow 24 420 120 = 8400 ∧
      vslCapacityDensity 24 420 120 = 70 ∧
      (∀ v ∈ Icc (40 : ℝ) 120,
        0 < emissionCO v ∧ 0 < emissionNOx v ∧ 0 < emissionHC v) ∧
      (∀ v ∈ Icc (40 : ℝ) 120, ∀ u₀ ∈ Icc (0 : ℝ) v,
        0 < blnGradientCap 5000 10 u₀ v) ∧
      (∀ τ ∈ Icc (10 / 120 : ℝ) (10 / 40),
        0 < runningCost 1 0 (1 / 3) (1 / 3) (1 / 3) 10 τ ∧
          0 < runningCost (2 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) 10 τ ∧
          0 < runningCost (1 / 3) (2 / 3) (1 / 3) (1 / 3) (1 / 3) 10 τ) := by
  refine ⟨by rw [vslCapacityFlow_apply]; norm_num,
    by rw [vslCapacityDensity_apply]; norm_num, ?_, ?_, ?_⟩
  · intro v hv
    have hv_mem : v ∈ Icc (10 : ℝ) 130 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact ⟨emissionCO_pos_of_mem_Icc hv_mem,
      emissionNOx_pos_of_mem_Icc hv_mem,
      emissionHC_pos_of_mem_Icc hv_mem⟩
  · intro v hv u₀ hu₀
    rw [blnGradientCap_apply]
    have hv_pos : 0 < v := by linarith [hv.1]
    have hv_sq : v ^ 2 ≤ 120 ^ 2 := by nlinarith [hv.1, hv.2]
    have hu_sq : 0 ≤ u₀ ^ 2 := sq_nonneg u₀
    exact div_pos (by positivity) (by linarith)
  · intro τ hτ
    have hτ_pos : 0 < τ := by linarith [hτ.1]
    have hv_mem : (10 : ℝ) / τ ∈ Icc (10 : ℝ) 130 :=
      ⟨(le_div_iff₀ hτ_pos).mpr (by linarith [hτ.2]),
        (div_le_iff₀ hτ_pos).mpr (by linarith [hτ.1])⟩
    refine ⟨runningCost_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ_pos hv_mem,
      runningCost_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ_pos hv_mem,
      runningCost_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ_pos hv_mem⟩

end Papers.arxiv_2506_13393
