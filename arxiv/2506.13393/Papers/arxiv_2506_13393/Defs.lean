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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

/-!
# Definitions for Bounded-Acceleration Traffic Flow and Emission-Aware VSL Control

Core definitions and algebraic interfaces for the two-phase Bounded-Acceleration
Lighthill-Whitham-Richards (BA-LWR) continuum traffic flow model, virtual leader-follower
kinematics, stationary detector phase-transition flow, point-queue boundary dynamics,
COPERT V Tier 3 Euro 5 emission factors, triangular fundamental diagram capacity branches,
Bardos-Leroux-Nédélec (BLN) no-overtaking speed-limit gradient caps, and the
Pontryagin-Gamkrelidze receding-horizon Model Predictive Control (MPC) program.

## Main declarations

* `Papers.arxiv_2506_13393.trafficDemand`, `Papers.arxiv_2506_13393.trafficSupply`,
  `Papers.arxiv_2506_13393.entropyFlux`: Lebacque demand, supply, and minimum entropy flux.
* `Papers.arxiv_2506_13393.convectiveAccel`, `Papers.arxiv_2506_13393.IsInEQPhase`,
  `Papers.arxiv_2506_13393.IsInBAPhase`: convective vehicle acceleration and the two-phase
  equilibrium/bounded-acceleration characterization.
* `Papers.arxiv_2506_13393.baFluxVec`, `Papers.arxiv_2506_13393.baSourceVec`,
  `Papers.arxiv_2506_13393.baFluxJacobian`: conserved flux, relaxation source, and upper-
  triangular Jacobian matrix of the BA phase system.
* `Papers.arxiv_2506_13393.avgBoundarySlope`, `Papers.arxiv_2506_13393.leaderFollowerSpacing`,
  `Papers.arxiv_2506_13393.headwaySpeedDiff`, `Papers.arxiv_2506_13393.leaderFollowerDensity`,
  `Papers.arxiv_2506_13393.leaderFollowerFlow`, `Papers.arxiv_2506_13393.dqdkRatio`:
  virtual leader-follower pair quantities and parametric $(k, q)$-plane slope.
* `Papers.arxiv_2506_13393.accelWaveSpeed`, `Papers.arxiv_2506_13393.accelEndTime`,
  `Papers.arxiv_2506_13393.downstreamEqFlow`, `Papers.arxiv_2506_13393.instantDetectorFlow`,
  `Papers.arxiv_2506_13393.stationaryDetectorFlow`,
  `Papers.arxiv_2506_13393.arrivalHeadway`: acceleration wave speed and stationary detector
  flow across an EQ-to-BA phase transition.
* `Papers.arxiv_2506_13393.pointQueueInflow`, `Papers.arxiv_2506_13393.pointQueueDeriv`,
  `Papers.arxiv_2506_13393.copertEmission`, `Papers.arxiv_2506_13393.emissionCO`,
  `Papers.arxiv_2506_13393.emissionNOx`, `Papers.arxiv_2506_13393.emissionHC`:
  upstream point-queue dynamics and COPERT V Tier 3 Euro 5 emission factors.
* `Papers.arxiv_2506_13393.triangularFD`, `Papers.arxiv_2506_13393.vslCapacityFlow`,
  `Papers.arxiv_2506_13393.runningCost`, `Papers.arxiv_2506_13393.corridorTravelTime`,
  `Papers.arxiv_2506_13393.blnGradientBoundRaw`, `Papers.arxiv_2506_13393.blnGradientCap`,
  `Papers.arxiv_2506_13393.constAccelSpeedAtDist`, `Papers.arxiv_2506_13393.accelFlowDeriv`,
  `Papers.arxiv_2506_13393.augmentedHamiltonian`,
  `Papers.arxiv_2506_13393.SatisfiesEulerVariationalInequality`,
  `Papers.arxiv_2506_13393.SatisfiesComplementarity`: optimal control and MPC definitions.

## Source correspondence

* `elsarticle-template-num.tex`, lines 142–262 (`\label{eq:integralconservation}`,
  `\label{eq:conservation}`, `\label{eq:fundamental}`, `\label{eq:differentiallwr}`,
  `\label{eq:dem}`, `\label{eq:sup}`, `\label{equation:ba}`, `\label{eq:conservative}`,
  `\label{eq:P1}`): BA-LWR model and virtual leader-follower setup.
* `elsarticle-template-num.tex`, lines 380–467 (`\label{theroem:statobs}`): acceleration wave
  propagation speed and stationary detector flow.
* `elsarticle-template-num.tex`, lines 469–511 (`\label{section:infra_em}`,
  `\label{eq:pq_conservation}`, `\label{eq:pq_demsup}`): point queue and COPERT V emissions.
* `elsarticle-template-num.tex`, lines 512–880 (`\label{section:solution}`,
  `\label{eq:runningcost}`, `\label{eq:BLNraw}`, `\label{eq:BLNapprox}`,
  `\label{eq:OC-full}`, `\label{eq:J}`, `\label{alg:mpc}`, `\label{section:numerical}`):
  optimal control formulation, Pontryagin-Gamkrelidze conditions, MPC schedule, and I-880 N
  corridor benchmark parameters.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_13393

open MeasureTheory Set

/-! ### Section 2: LWR Conservation, Demand-Supply Entropy Flux, and Two-Phase BA Model -/

/-- Traffic demand function $D(\kappa) = Q(\kappa)$ for $\kappa \le k_{\mathrm{crit}}$ and
$Q_{\max}$ for $\kappa > k_{\mathrm{crit}}$. -/
def trafficDemand (Q : ℝ → ℝ) (kCrit Qmax κ : ℝ) : ℝ :=
  if κ ≤ kCrit then Q κ else Qmax

theorem trafficDemand_def (Q : ℝ → ℝ) (kCrit Qmax κ : ℝ) :
    trafficDemand Q kCrit Qmax κ = if κ ≤ kCrit then Q κ else Qmax := (rfl)

@[simp]
theorem trafficDemand_of_le (Q : ℝ → ℝ) {kCrit Qmax κ : ℝ} (h : κ ≤ kCrit) :
    trafficDemand Q kCrit Qmax κ = Q κ := by
  simp [trafficDemand, h]

@[simp]
theorem trafficDemand_of_gt (Q : ℝ → ℝ) {kCrit Qmax κ : ℝ} (h : kCrit < κ) :
    trafficDemand Q kCrit Qmax κ = Qmax := by
  simp [trafficDemand, not_le.mpr h]

/-- Traffic supply function $S(\kappa) = Q_{\max}$ for $\kappa \le k_{\mathrm{crit}}$ and
$Q(\kappa)$ for $\kappa > k_{\mathrm{crit}}$. -/
def trafficSupply (Q : ℝ → ℝ) (kCrit Qmax κ : ℝ) : ℝ :=
  if κ ≤ kCrit then Qmax else Q κ

theorem trafficSupply_def (Q : ℝ → ℝ) (kCrit Qmax κ : ℝ) :
    trafficSupply Q kCrit Qmax κ = if κ ≤ kCrit then Qmax else Q κ := (rfl)

@[simp]
theorem trafficSupply_of_le (Q : ℝ → ℝ) {kCrit Qmax κ : ℝ} (h : κ ≤ kCrit) :
    trafficSupply Q kCrit Qmax κ = Qmax := by
  simp [trafficSupply, h]

@[simp]
theorem trafficSupply_of_gt (Q : ℝ → ℝ) {kCrit Qmax κ : ℝ} (h : kCrit < κ) :
    trafficSupply Q kCrit Qmax κ = Q κ := by
  simp [trafficSupply, not_le.mpr h]

/-- Lebacque demand-supply entropy flux $\min(D(\kappa_-), S(\kappa_+))$ across an interface with
upstream density $\kappa_-$ and downstream density $\kappa_+$. -/
def entropyFlux (D S : ℝ → ℝ) (κMinus κPlus : ℝ) : ℝ :=
  min (D κMinus) (S κPlus)

@[simp]
theorem entropyFlux_apply (D S : ℝ → ℝ) (κMinus κPlus : ℝ) :
    entropyFlux D S κMinus κPlus = min (D κMinus) (S κPlus) := (rfl)

/-- Convective acceleration $\frac{\partial v}{\partial t}(x, t) +
v(x, t) \frac{\partial v}{\partial x}(x, t)$ of a velocity field $v : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ at $(x, t)$. -/
def convectiveAccel (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ v x s) t + v x t * deriv (fun y ↦ v y t) x

@[simp]
theorem convectiveAccel_apply (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    convectiveAccel v x t = deriv (fun s ↦ v x s) t + v x t * deriv (fun y ↦ v y t) x := (rfl)

/-- Equilibrium (EQ) phase condition at $(x, t)$: velocity equals equilibrium speed $V(k(x, t))$
and convective acceleration does not exceed the maximum acceleration bound $A(v(x, t))$. -/
def IsInEQPhase (V A : ℝ → ℝ) (k v : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  v x t = V (k x t) ∧ convectiveAccel v x t ≤ A (v x t)

@[simp]
theorem isInEQPhase_iff (V A : ℝ → ℝ) (k v : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsInEQPhase V A k v x t ↔ v x t = V (k x t) ∧ convectiveAccel v x t ≤ A (v x t) :=
  (Iff.rfl)

/-- Bounded-Acceleration (BA) phase condition at $(x, t)$: velocity is bounded above by the
equilibrium speed $V(k(x, t))$ and convective acceleration equals the upper bound $A(v(x, t))$. -/
def IsInBAPhase (V A : ℝ → ℝ) (k v : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  v x t ≤ V (k x t) ∧ convectiveAccel v x t = A (v x t)

@[simp]
theorem isInBAPhase_iff (V A : ℝ → ℝ) (k v : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsInBAPhase V A k v x t ↔ v x t ≤ V (k x t) ∧ convectiveAccel v x t = A (v x t) :=
  (Iff.rfl)

/-- Flux vector $\Phi(K, V) = (K V, V^2 / 2)^T$ of the BA-phase hyperbolic conservation law with
relaxation. -/
def baFluxVec (K V : ℝ) : Fin 2 → ℝ :=
  ![K * V, V ^ 2 / 2]

@[simp]
theorem baFluxVec_zero (K V : ℝ) : baFluxVec K V 0 = K * V := (rfl)

@[simp]
theorem baFluxVec_one (K V : ℝ) : baFluxVec K V 1 = V ^ 2 / 2 := (rfl)

/-- Relaxation source vector $S(K, V) = (0, a(V))^T$ of the BA-phase conservation system. -/
def baSourceVec (a : ℝ → ℝ) (V : ℝ) : Fin 2 → ℝ :=
  ![0, a V]

@[simp]
theorem baSourceVec_zero (a : ℝ → ℝ) (V : ℝ) : baSourceVec a V 0 = 0 := (rfl)

@[simp]
theorem baSourceVec_one (a : ℝ → ℝ) (V : ℝ) : baSourceVec a V 1 = a V := (rfl)

/-- Jacobian matrix $D\Phi(K, V) = \begin{pmatrix} V & K \\ 0 & V \end{pmatrix}$ of the BA-phase
flux function $\Phi(K, V)$. -/
def baFluxJacobian (K V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![V, K], ![0, V]]

@[simp]
theorem baFluxJacobian_zero_zero (K V : ℝ) : baFluxJacobian K V 0 0 = V := (rfl)

@[simp]
theorem baFluxJacobian_zero_one (K V : ℝ) : baFluxJacobian K V 0 1 = K := (rfl)

@[simp]
theorem baFluxJacobian_one_zero (K V : ℝ) : baFluxJacobian K V 1 0 = 0 := (rfl)

@[simp]
theorem baFluxJacobian_one_one (K V : ℝ) : baFluxJacobian K V 1 1 = V := (rfl)

/-! ### Section 2: Virtual Leader-Follower Kinematics and Phase Transitions -/

/-- Average slope $c = \frac{x_0(t) - x_0(t - \tau)}{\tau}$ of the release boundary trajectory
$x_0$ over a time headway $\tau$. -/
def avgBoundarySlope (x₀ : ℝ → ℝ) (t τ : ℝ) : ℝ :=
  (x₀ t - x₀ (t - τ)) / τ

@[simp]
theorem avgBoundarySlope_apply (x₀ : ℝ → ℝ) (t τ : ℝ) :
    avgBoundarySlope x₀ t τ = (x₀ t - x₀ (t - τ)) / τ := (rfl)

/-- Spacing $\Delta x_\tau(t) = c\,\tau + \int_{t-\tau}^t v(s)\,ds$ between leader A and follower B
separated by release time headway $\tau$ with boundary release slope $c$. -/
def leaderFollowerSpacing (c : ℝ) (v : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  c * τ + ∫ s in (t - τ)..t, v s

@[simp]
theorem leaderFollowerSpacing_apply (c : ℝ) (v : ℝ → ℝ) (τ t : ℝ) :
    leaderFollowerSpacing c v τ t = c * τ + ∫ s in (t - τ)..t, v s := (rfl)

/-- Headway speed difference $\Delta v_{H,\tau}(t) = v(t) - v(t - \tau)$ between leader A and
follower B at time $t$. -/
def headwaySpeedDiff (v : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  v t - v (t - τ)

@[simp]
theorem headwaySpeedDiff_apply (v : ℝ → ℝ) (τ t : ℝ) :
    headwaySpeedDiff v τ t = v t - v (t - τ) := (rfl)

/-- Finite-headway traffic density $k_\tau(t) = \frac{1}{\Delta x_\tau(t)}$ associated with the
virtual leader-follower spacing $\Delta x_\tau(t)$. -/
def leaderFollowerDensity (c : ℝ) (v : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  (leaderFollowerSpacing c v τ t)⁻¹

@[simp]
theorem leaderFollowerDensity_apply (c : ℝ) (v : ℝ → ℝ) (τ t : ℝ) :
    leaderFollowerDensity c v τ t = (leaderFollowerSpacing c v τ t)⁻¹ := (rfl)

/-- Finite-headway traffic flow $q_\tau(t) = k_\tau(t)\,v(t)$ associated with the virtual
leader-follower pair. -/
def leaderFollowerFlow (c : ℝ) (v : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  leaderFollowerDensity c v τ t * v t

@[simp]
theorem leaderFollowerFlow_apply (c : ℝ) (v : ℝ → ℝ) (τ t : ℝ) :
    leaderFollowerFlow c v τ t = leaderFollowerDensity c v τ t * v t := (rfl)

/-- Parametric slope $\frac{dq_\tau}{dk_\tau}(t) = \frac{\dot{q}_\tau(t)}{\dot{k}_\tau(t)}$ of the
trajectory $t \mapsto (k_\tau(t), q_\tau(t))$ in the $(k, q)$-plane. -/
def dqdkRatio (c : ℝ) (v : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  deriv (leaderFollowerFlow c v τ) t / deriv (leaderFollowerDensity c v τ) t

@[simp]
theorem dqdkRatio_apply (c : ℝ) (v : ℝ → ℝ) (τ t : ℝ) :
    dqdkRatio c v τ t =
      deriv (leaderFollowerFlow c v τ) t / deriv (leaderFollowerDensity c v τ) t := (rfl)

/-- Backward propagation velocity $\rho(k) = V(k) - \frac{q_0}{k}$ of an acceleration wave leaving
a congested region. -/
def accelWaveSpeed (V : ℝ → ℝ) (q₀ k : ℝ) : ℝ :=
  V k - q₀ / k

@[simp]
theorem accelWaveSpeed_apply (V : ℝ → ℝ) (q₀ k : ℝ) :
    accelWaveSpeed V q₀ k = V k - q₀ / k := (rfl)

/-- Completion time $t_+ = t_0 + \frac{D_e}{r}$ at which the acceleration phase reaches the
stationary detector after traversing acceleration distance $D_e$ at wave speed $r$. -/
def accelEndTime (t₀ D_e r : ℝ) : ℝ :=
  t₀ + D_e / r

theorem accelEndTime_def (t₀ D_e r : ℝ) :
    accelEndTime t₀ D_e r = t₀ + D_e / r := (rfl)

/-- Asymptotic post-acceleration equilibrium flow $q_0 = \frac{q_1}{1 + r / V_e}$ at the
stationary detector once vehicles reach final speed $V_e$. -/
def downstreamEqFlow (q₁ r V_e : ℝ) : ℝ :=
  q₁ / (1 + r / V_e)

@[simp]
theorem downstreamEqFlow_apply (q₁ r V_e : ℝ) :
    downstreamEqFlow q₁ r V_e = q₁ / (1 + r / V_e) := (rfl)

/-- Instantaneous flow $q = \frac{q_1}{1 + r / v}$ observed at a stationary detector when vehicles
released at upstream rate $q_1$ from a boundary retreating at speed $r$ pass the detector with
speed $v$. -/
def instantDetectorFlow (q₁ r v : ℝ) : ℝ :=
  q₁ / (1 + r / v)

@[simp]
theorem instantDetectorFlow_apply (q₁ r v : ℝ) :
    instantDetectorFlow q₁ r v = q₁ / (1 + r / v) := (rfl)

/-- Piecewise flow $q(x_0, t)$ observed by a stationary detector at $x_0$ for $t \ge t_0$:
$\frac{q_1}{1 + r / v(t)}$ during the acceleration interval $t < t_+$ and $q_0$ for $t \ge t_+$. -/
def stationaryDetectorFlow (q₁ r V_e t₀ D_e : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < accelEndTime t₀ D_e r then instantDetectorFlow q₁ r (v t) else downstreamEqFlow q₁ r V_e

theorem stationaryDetectorFlow_def (q₁ r V_e t₀ D_e : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    stationaryDetectorFlow q₁ r V_e t₀ D_e v t =
      if t < accelEndTime t₀ D_e r then
        instantDetectorFlow q₁ r (v t)
      else
        downstreamEqFlow q₁ r V_e := (rfl)

@[simp]
theorem stationaryDetectorFlow_of_lt (q₁ r V_e t₀ D_e : ℝ) (v : ℝ → ℝ) {t : ℝ}
    (h : t < accelEndTime t₀ D_e r) :
    stationaryDetectorFlow q₁ r V_e t₀ D_e v t = instantDetectorFlow q₁ r (v t) := by
  simp only [stationaryDetectorFlow_def, h, ↓reduceIte]

@[simp]
theorem stationaryDetectorFlow_of_ge (q₁ r V_e t₀ D_e : ℝ) (v : ℝ → ℝ) {t : ℝ}
    (h : accelEndTime t₀ D_e r ≤ t) :
    stationaryDetectorFlow q₁ r V_e t₀ D_e v t = downstreamEqFlow q₁ r V_e := by
  simp only [stationaryDetectorFlow_def, not_lt.mpr h, ↓reduceIte]

/-- Travel distance $D(t_d) = r (t_d - t_0)$ from the retreating phase boundary to the detector
$x_0$ for a vehicle departing the boundary at time $t_d$. -/
def boundaryDistanceToDetector (r t₀ t_d : ℝ) : ℝ :=
  r * (t_d - t₀)

@[simp]
theorem boundaryDistanceToDetector_apply (r t₀ t_d : ℝ) :
    boundaryDistanceToDetector r t₀ t_d = r * (t_d - t₀) := (rfl)

/-- Arrival time $t_{\mathrm{arr}}(t_d) = t_d + T(r(t_d - t_0))$ at the stationary detector $x_0$
for a vehicle departing the release boundary at time $t_d$, given spatial travel-time function
$T(D)$. -/
def vehicleArrivalTime (T : ℝ → ℝ) (r t₀ t_d : ℝ) : ℝ :=
  t_d + T (boundaryDistanceToDetector r t₀ t_d)

@[simp]
theorem vehicleArrivalTime_apply (T : ℝ → ℝ) (r t₀ t_d : ℝ) :
    vehicleArrivalTime T r t₀ t_d = t_d + T (r * (t_d - t₀)) := (rfl)

/-- Arrival headway $\Delta T(t_d, \Delta t_0) = t_{\mathrm{arr}}(t_d + \Delta t_0) -
t_{\mathrm{arr}}(t_d)$ at the stationary detector between two consecutive vehicles departing the
boundary at times $t_d$ and $t_d + \Delta t_0$. -/
def arrivalHeadway (T : ℝ → ℝ) (r t₀ t_d Δt₀ : ℝ) : ℝ :=
  vehicleArrivalTime T r t₀ (t_d + Δt₀) - vehicleArrivalTime T r t₀ t_d

@[simp]
theorem arrivalHeadway_apply (T : ℝ → ℝ) (r t₀ t_d Δt₀ : ℝ) :
    arrivalHeadway T r t₀ t_d Δt₀ =
      (t_d + Δt₀ + T (r * (t_d + Δt₀ - t₀))) - (t_d + T (r * (t_d - t₀))) := (rfl)

/-! ### Section 3: Point Queue Boundary Mechanism and COPERT V Tier 3 Emission Model -/

/-- State-dependent point-queue inflow $q(0, t)$: equals downstream supply $s$ when the queue
length $\ell > 0$, and $\min(s, D)$ when $\ell \le 0$. -/
def pointQueueInflow (ℓ s D : ℝ) : ℝ :=
  if 0 < ℓ then s else min s D

theorem pointQueueInflow_def (ℓ s D : ℝ) :
    pointQueueInflow ℓ s D = if 0 < ℓ then s else min s D := (rfl)

@[simp]
theorem pointQueueInflow_of_pos {ℓ : ℝ} (h : 0 < ℓ) (s D : ℝ) :
    pointQueueInflow ℓ s D = s := by
  simp [pointQueueInflow, h]

@[simp]
theorem pointQueueInflow_of_nonpos {ℓ : ℝ} (h : ℓ ≤ 0) (s D : ℝ) :
    pointQueueInflow ℓ s D = min s D := by
  simp [pointQueueInflow, not_lt.mpr h]

/-- Rate of change $\dot{\ell}(t) = D(t) - q(0, t)$ of the upstream point queue length. -/
def pointQueueDeriv (ℓ s D : ℝ) : ℝ :=
  D - pointQueueInflow ℓ s D

@[simp]
theorem pointQueueDeriv_apply (ℓ s D : ℝ) :
    pointQueueDeriv ℓ s D = D - pointQueueInflow ℓ s D := (rfl)

/-- Pollutant-specific coefficient tuple $(\alpha, \beta, \gamma, \delta, \varepsilon, \zeta, \eta)$
for the COPERT V Tier 3 rational hot-exhaust emission formula. -/
@[ext]
structure CopertCoeffs where
  /-- Quadratic numerator coefficient $\alpha$. -/
  alpha : ℝ
  /-- Linear numerator coefficient $\beta$. -/
  beta : ℝ
  /-- Constant numerator coefficient $\gamma$. -/
  gamma : ℝ
  /-- Reciprocal-speed numerator coefficient $\delta$. -/
  delta : ℝ
  /-- Quadratic denominator coefficient $\varepsilon$. -/
  eps : ℝ
  /-- Linear denominator coefficient $\zeta$. -/
  zeta : ℝ
  /-- Constant denominator coefficient $\eta$. -/
  eta : ℝ

/-- Denominator $\varepsilon v^2 + \zeta v + \eta$ of the COPERT V Tier 3 emission function. -/
def copertDenom (c : CopertCoeffs) (v : ℝ) : ℝ :=
  c.eps * v ^ 2 + c.zeta * v + c.eta

@[simp]
theorem copertDenom_apply (c : CopertCoeffs) (v : ℝ) :
    copertDenom c v = c.eps * v ^ 2 + c.zeta * v + c.eta := (rfl)

/-- Numerator $\alpha v^2 + \beta v + \gamma + \delta / v$ of the COPERT V Tier 3 emission
function. -/
def copertNumer (c : CopertCoeffs) (v : ℝ) : ℝ :=
  c.alpha * v ^ 2 + c.beta * v + c.gamma + c.delta / v

@[simp]
theorem copertNumer_apply (c : CopertCoeffs) (v : ℝ) :
    copertNumer c v = c.alpha * v ^ 2 + c.beta * v + c.gamma + c.delta / v := (rfl)

/-- COPERT V Tier 3 speed-dependent hot-exhaust emission factor
$E(v) = \frac{\alpha v^2 + \beta v + \gamma + \delta / v}{\varepsilon v^2 + \zeta v + \eta}$
in grams per kilometer for average speed $v$ in km/h. -/
def copertEmission (c : CopertCoeffs) (v : ℝ) : ℝ :=
  copertNumer c v / copertDenom c v

@[simp]
theorem copertEmission_apply (c : CopertCoeffs) (v : ℝ) :
    copertEmission c v =
      (c.alpha * v ^ 2 + c.beta * v + c.gamma + c.delta / v) /
        (c.eps * v ^ 2 + c.zeta * v + c.eta) := (rfl)

/-- Fitted COPERT V Tier 3 Euro 5 petrol passenger car coefficients for carbon monoxide (CO). -/
@[expose]
def copertCoeffsCO : CopertCoeffs where
  alpha := 0.000445
  beta := -0.102076
  gamma := 6.876928
  delta := 10.383849
  eps := 0.001621
  zeta := -0.437563
  eta := 30.337333

/-- Fitted COPERT V Tier 3 Euro 5 petrol passenger car coefficients for nitrogen oxides
($\mathrm{NO}_x$). -/
@[expose]
def copertCoeffsNOx : CopertCoeffs where
  alpha := -0.000315
  beta := 0.103057
  gamma := 0.239057
  delta := -0.339279
  eps := 0.034536
  zeta := 1.986013
  eta := 1.263763

/-- Fitted COPERT V Tier 3 Euro 5 petrol passenger car coefficients for hydrocarbons (HC / VOC). -/
@[expose]
def copertCoeffsHC : CopertCoeffs where
  alpha := 0.000004
  beta := -0.000707
  gamma := 0.045249
  delta := 0.173074
  eps := 0.000070
  zeta := -0.047538
  eta := 6.212053

/-- Euro 5 petrol passenger car CO emission factor $E_{\mathrm{CO}}(v)$ in g/km. -/
def emissionCO (v : ℝ) : ℝ :=
  copertEmission copertCoeffsCO v

theorem emissionCO_def (v : ℝ) : emissionCO v = copertEmission copertCoeffsCO v := (rfl)

/-- Euro 5 petrol passenger car $\mathrm{NO}_x$ emission factor $E_{\mathrm{NO}_x}(v)$ in g/km. -/
def emissionNOx (v : ℝ) : ℝ :=
  copertEmission copertCoeffsNOx v

theorem emissionNOx_def (v : ℝ) : emissionNOx v = copertEmission copertCoeffsNOx v := (rfl)

/-- Euro 5 petrol passenger car HC emission factor $E_{\mathrm{HC}}(v)$ in g/km. -/
def emissionHC (v : ℝ) : ℝ :=
  copertEmission copertCoeffsHC v

theorem emissionHC_def (v : ℝ) : emissionHC v = copertEmission copertCoeffsHC v := (rfl)

/-! ### Section 4: Triangular Fundamental Diagram, BLN Gradient Cap, and Optimal Control -/

/-- Triangular fundamental diagram $q(k) = \min(v_f k, w (k_j - k))$ with free-flow speed $v_f$,
congested wave speed $w$, and jam density $k_j$. -/
def triangularFD (v_f w k_j k : ℝ) : ℝ :=
  min (v_f * k) (w * (k_j - k))

@[simp]
theorem triangularFD_apply (v_f w k_j k : ℝ) :
    triangularFD v_f w k_j k = min (v_f * k) (w * (k_j - k)) := (rfl)

/-- Critical density $k_{\mathrm{cap}}(v) = k_j \frac{w}{v + w}$ at which the speed-limit line
$q = v k$ intersects the congested branch $q = w (k_j - k)$ of the triangular fundamental
diagram. -/
def vslCapacityDensity (w k_j v : ℝ) : ℝ :=
  k_j * (w / (v + w))

@[simp]
theorem vslCapacityDensity_apply (w k_j v : ℝ) :
    vslCapacityDensity w k_j v = k_j * (w / (v + w)) := (rfl)

/-- Fundamental diagram capacity flow branch $q_{\mathrm{cap}}(v) = k_j \frac{v w}{v + w}$ governed
by posted speed limit $v$. -/
def vslCapacityFlow (w k_j v : ℝ) : ℝ :=
  k_j * (v * w / (v + w))

@[simp]
theorem vslCapacityFlow_apply (w k_j v : ℝ) :
    vslCapacityFlow w k_j v = k_j * (v * w / (v + w)) := (rfl)

/-- Combined travel-time and pollutant-emission running cost per vehicle
$C(\tau) = \mu_1 \tau + \mu_2 [\lambda_1 E_{\mathrm{CO}}(l / \tau) +
\lambda_2 E_{\mathrm{NO}_x}(l / \tau) + \lambda_3 E_{\mathrm{HC}}(l / \tau)]$ for corridor length
$l$ and travel time $\tau$. -/
def runningCost (μ₁ μ₂ lam₁ lam₂ lam₃ l τ : ℝ) : ℝ :=
  μ₁ * τ +
    μ₂ * (lam₁ * emissionCO (l / τ) + lam₂ * emissionNOx (l / τ) + lam₃ * emissionHC (l / τ))

@[simp]
theorem runningCost_apply (μ₁ μ₂ lam₁ lam₂ lam₃ l τ : ℝ) :
    runningCost μ₁ μ₂ lam₁ lam₂ lam₃ l τ =
      μ₁ * τ +
        μ₂ * (lam₁ * emissionCO (l / τ) +
          lam₂ * emissionNOx (l / τ) + lam₃ * emissionHC (l / τ)) := (rfl)

/-- Finite-acceleration free-flow segment travel time $\tau_f(v, u_0)$ over a corridor of length
$L$ with maximum acceleration $A_0$, posted speed limit $v$, and initial entry speed $u_0$. -/
def corridorTravelTime (A₀ L v u₀ : ℝ) : ℝ :=
  if u₀ < v then
    (v - u₀) / A₀ + (L - (v ^ 2 - u₀ ^ 2) / (2 * A₀)) / v
  else
    L / v

theorem corridorTravelTime_def (A₀ L v u₀ : ℝ) :
    corridorTravelTime A₀ L v u₀ =
      if u₀ < v then
        (v - u₀) / A₀ + (L - (v ^ 2 - u₀ ^ 2) / (2 * A₀)) / v
      else
        L / v := (rfl)

@[simp]
theorem corridorTravelTime_of_gt (A₀ L : ℝ) {v u₀ : ℝ} (h : u₀ < v) :
    corridorTravelTime A₀ L v u₀ =
      (v - u₀) / A₀ + (L - (v ^ 2 - u₀ ^ 2) / (2 * A₀)) / v := by
  simp [corridorTravelTime, h]

@[simp]
theorem corridorTravelTime_of_le (A₀ L : ℝ) {v u₀ : ℝ} (h : v ≤ u₀) :
    corridorTravelTime A₀ L v u₀ = L / v := by
  simp [corridorTravelTime, not_lt.mpr h]

/-- Exact Bardos-Leroux-Nédélec (BLN) no-overtaking upper bound on $v'_{\mathrm{VSL}}(t)$ derived
from $1 + \frac{d\tau_f}{dt}(t) \ge 0$ in the sub-corridor acceleration regime
$v_{\mathrm{VSL}}^2 - u_0^2 < 2 A_0 L$. -/
def blnGradientBoundRaw (A₀ L vVSL u₀ u₀' : ℝ) : ℝ :=
  (1 - (vVSL - u₀) / (A₀ * vVSL) * u₀') /
    ((2 * A₀ * L - (vVSL ^ 2 - u₀ ^ 2)) / (2 * A₀ * vVSL ^ 2))

@[simp]
theorem blnGradientBoundRaw_apply (A₀ L vVSL u₀ u₀' : ℝ) :
    blnGradientBoundRaw A₀ L vVSL u₀ u₀' =
      (1 - (vVSL - u₀) / (A₀ * vVSL) * u₀') /
        ((2 * A₀ * L - (vVSL ^ 2 - u₀ ^ 2)) / (2 * A₀ * vVSL ^ 2)) := (rfl)

/-- Raw BLN formula as printed in equation (28) (`\label{eq:BLNraw}`) of the source preprint, with
unflipped denominator sign $v_{\mathrm{VSL}}^2 - v^2 - 2 A_0 l$. -/
def blnGradientBoundRawPrinted (A₀ L vVSL u₀ u₀' : ℝ) : ℝ :=
  (1 - (vVSL - u₀) / (A₀ * vVSL) * u₀') /
    ((vVSL ^ 2 - u₀ ^ 2 - 2 * A₀ * L) / (2 * A₀ * vVSL ^ 2))

@[simp]
theorem blnGradientBoundRawPrinted_apply (A₀ L vVSL u₀ u₀' : ℝ) :
    blnGradientBoundRawPrinted A₀ L vVSL u₀ u₀' =
      (1 - (vVSL - u₀) / (A₀ * vVSL) * u₀') /
        ((vVSL ^ 2 - u₀ ^ 2 - 2 * A₀ * L) / (2 * A₀ * vVSL ^ 2)) := (rfl)

/-- Approximate BLN formula as printed in equation (29) (`\label{eq:BLNapprox}`) of the source
preprint, with linear $v_{\mathrm{VSL}}$ numerator $2 A_0 v_{\mathrm{VSL}}$. -/
def blnGradientBoundApproxPrinted (A₀ L vVSL u₀ : ℝ) : ℝ :=
  (2 * A₀ * vVSL) / (2 * A₀ * L - (vVSL ^ 2 - u₀ ^ 2))

@[simp]
theorem blnGradientBoundApproxPrinted_apply (A₀ L vVSL u₀ : ℝ) :
    blnGradientBoundApproxPrinted A₀ L vVSL u₀ =
      (2 * A₀ * vVSL) / (2 * A₀ * L - (vVSL ^ 2 - u₀ ^ 2)) := (rfl)

/-- BLN control gradient cap $h(v) = \frac{2 A_0 v^2}{2 A_0 L - (v^2 - u_0^2)}$ used in the
optimal control program (30) (`\label{eq:OC-full}`), obtained as the $\dot{u}_0 = 0$
specialization of `blnGradientBoundRaw`. -/
def blnGradientCap (A₀ L u₀ v : ℝ) : ℝ :=
  (2 * A₀ * v ^ 2) / (2 * A₀ * L - (v ^ 2 - u₀ ^ 2))

@[simp]
theorem blnGradientCap_apply (A₀ L u₀ v : ℝ) :
    blnGradientCap A₀ L u₀ v = (2 * A₀ * v ^ 2) / (2 * A₀ * L - (v ^ 2 - u₀ ^ 2)) := (rfl)

/-- Vehicle speed $v(D) = \sqrt{v_c^2 + 2 A_0 D}$ after accelerating with constant acceleration
$A_0$ over spatial distance $D$ from initial speed $v_c$. -/
def constAccelSpeedAtDist (v_c A₀ D : ℝ) : ℝ :=
  Real.sqrt (v_c ^ 2 + 2 * A₀ * D)

@[simp]
theorem constAccelSpeedAtDist_apply (v_c A₀ D : ℝ) :
    constAccelSpeedAtDist v_c A₀ D = Real.sqrt (v_c ^ 2 + 2 * A₀ * D) := (rfl)

/-- Vehicle speed $v(t) = \sqrt{v_c^2 + 2 A_0 r (t - t_0)}$ at the VSL detector at time $t$ under
constant acceleration $A_0$ and backward acceleration-wave speed $r$. -/
def constAccelSpeedAtTime (v_c A₀ r t₀ t : ℝ) : ℝ :=
  Real.sqrt (v_c ^ 2 + 2 * A₀ * r * (t - t₀))

@[simp]
theorem constAccelSpeedAtTime_apply (v_c A₀ r t₀ t : ℝ) :
    constAccelSpeedAtTime v_c A₀ r t₀ t = Real.sqrt (v_c ^ 2 + 2 * A₀ * r * (t - t₀)) := (rfl)

/-- Closed-form detector flow $q_0(t) = \frac{q_s}{1 + r / \sqrt{v_c^2 + 2 A_0 r (t - t_0)}}$
during the constant-acceleration BA phase ($t_0 \le t < t_+$). -/
def constAccelDetectorFlow (q_s r v_c A₀ t₀ t : ℝ) : ℝ :=
  instantDetectorFlow q_s r (constAccelSpeedAtTime v_c A₀ r t₀ t)

@[simp]
theorem constAccelDetectorFlow_apply (q_s r v_c A₀ t₀ t : ℝ) :
    constAccelDetectorFlow q_s r v_c A₀ t₀ t =
      q_s / (1 + r / Real.sqrt (v_c ^ 2 + 2 * A₀ * r * (t - t₀))) := (rfl)

/-- Acceleration-phase flow derivative right-hand side
$\dot{q}_0(t) = \frac{A_0 q_s r^2}{[r + \sqrt{v_c^2 + 2 A_0 r (t - t_0)}]^2
\sqrt{v_c^2 + 2 A_0 r (t - t_0)}}$ in the optimal control program (30) (`\label{eq:OC-full}`). -/
def accelFlowDeriv (A₀ q_s r v_c t₀ t : ℝ) : ℝ :=
  (A₀ * q_s * r ^ 2) /
    ((r + constAccelSpeedAtTime v_c A₀ r t₀ t) ^ 2 * constAccelSpeedAtTime v_c A₀ r t₀ t)

@[simp]
theorem accelFlowDeriv_apply (A₀ q_s r v_c t₀ t : ℝ) :
    accelFlowDeriv A₀ q_s r v_c t₀ t =
      (A₀ * q_s * r ^ 2) /
        ((r + Real.sqrt (v_c ^ 2 + 2 * A₀ * r * (t - t₀))) ^ 2 *
          Real.sqrt (v_c ^ 2 + 2 * A₀ * r * (t - t₀))) := (rfl)

/-- Acceleration-phase density derivative right-hand side
$\dot{k}_0(t) = -\frac{1}{r}\dot{q}_0(t)$ in the optimal control program (30)
(`\label{eq:OC-full}`). -/
def accelDensityDeriv (A₀ q_s r v_c t₀ t : ℝ) : ℝ :=
  -(1 / r) * accelFlowDeriv A₀ q_s r v_c t₀ t

@[simp]
theorem accelDensityDeriv_apply (A₀ q_s r v_c t₀ t : ℝ) :
    accelDensityDeriv A₀ q_s r v_c t₀ t = -(1 / r) * accelFlowDeriv A₀ q_s r v_c t₀ t := (rfl)

/-- Queue-length ODE right-hand side $\dot{l}_q(t) = r(t) - q_0(t)$ in the optimal control
program (30) (`\label{eq:OC-full}`). -/
def queueLengthDeriv (r_t q₀_t : ℝ) : ℝ :=
  r_t - q₀_t

@[simp]
theorem queueLengthDeriv_apply (r_t q₀_t : ℝ) :
    queueLengthDeriv r_t q₀_t = r_t - q₀_t := (rfl)

/-- Virtual waiting-time ODE right-hand side $\dot{w}_q(t) = 1 - \frac{q_0(t)}{r(t - w_q(t))}$ in
the optimal control program (30) (`\label{eq:OC-full}`). -/
def waitingTimeDeriv (q₀_t r_delayed : ℝ) : ℝ :=
  1 - q₀_t / r_delayed

@[simp]
theorem waitingTimeDeriv_apply (q₀_t r_delayed : ℝ) :
    waitingTimeDeriv q₀_t r_delayed = 1 - q₀_t / r_delayed := (rfl)

/-- Mixed state-control inequality constraint function $g(h, a) = a - h \le 0$ enforcing the BLN
speed-limit gradient cap $a \le h(x, v)$. -/
def blnConstraintGap (h a : ℝ) : ℝ :=
  a - h

@[simp]
theorem blnConstraintGap_apply (h a : ℝ) :
    blnConstraintGap h a = a - h := (rfl)

/-- Augmented Pontryagin-Gamkrelidze Hamiltonian
$\widetilde{H} = \ell_0 + \langle \lambda, F_x \rangle + \lambda_v a + \mu (a - h)$ with running
cost term $\ell_0$, state-costate pairing $\lambda^T F_x$, speed-limit costate $\lambda_v$,
control rate $a = \dot{v}$, BLN multiplier $\mu$, and BLN gradient cap $h$. -/
def augmentedHamiltonian (runningTerm stateCostatePairing lam_v μ h a : ℝ) : ℝ :=
  runningTerm + stateCostatePairing + lam_v * a + μ * (a - h)

@[simp]
theorem augmentedHamiltonian_apply (runningTerm stateCostatePairing lam_v μ h a : ℝ) :
    augmentedHamiltonian runningTerm stateCostatePairing lam_v μ h a =
      runningTerm + stateCostatePairing + lam_v * a + μ * (a - h) := (rfl)

/-- Euler variational inequality condition $\forall w \le h,\; (\partial_a \widetilde{H})
(w - a^*) \ge 0$ for the optimal control derivative $a^* = \dot{v}^*(t)$ on the admissible half-line
$(-\infty, h]$. -/
def SatisfiesEulerVariationalInequality (dHda h aStar : ℝ) : Prop :=
  aStar ≤ h ∧ ∀ w ≤ h, 0 ≤ dHda * (w - aStar)

@[simp]
theorem satisfiesEulerVariationalInequality_iff (dHda h aStar : ℝ) :
    SatisfiesEulerVariationalInequality dHda h aStar ↔
      aStar ≤ h ∧ ∀ w ≤ h, 0 ≤ dHda * (w - aStar) := (Iff.rfl)

/-- Gamkrelidze complementarity and sign conditions $\mu \ge 0$, $a^* - h \le 0$, and
$\mu \cdot (a^* - h) = 0$ for the mixed state-control multiplier $\mu(t)$. -/
def SatisfiesComplementarity (μ h aStar : ℝ) : Prop :=
  0 ≤ μ ∧ blnConstraintGap h aStar ≤ 0 ∧ μ * blnConstraintGap h aStar = 0

@[simp]
theorem satisfiesComplementarity_iff (μ h aStar : ℝ) :
    SatisfiesComplementarity μ h aStar ↔
      0 ≤ μ ∧ aStar - h ≤ 0 ∧ μ * (aStar - h) = 0 := (Iff.rfl)

/-- Sampling instant $t_k = k \cdot \Delta T$ at step $k \in \mathbb{N}$ of the receding-horizon
Model Predictive Control loop. -/
def mpcSampleTime (ΔT : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * ΔT

@[simp]
theorem mpcSampleTime_apply (ΔT : ℝ) (k : ℕ) :
    mpcSampleTime ΔT k = (k : ℝ) * ΔT := (rfl)

/-- Active loop guard $t_k < T_f \land l_q(t_k) > 0$ of the receding-horizon MPC algorithm. -/
def IsMPCStepActive (T_f t_k l_q : ℝ) : Prop :=
  t_k < T_f ∧ 0 < l_q

@[simp]
theorem isMPCStepActive_iff (T_f t_k l_q : ℝ) :
    IsMPCStepActive T_f t_k l_q ↔ t_k < T_f ∧ 0 < l_q := (Iff.rfl)

/-- Piecewise-linear time-dependent traffic demand $d(t)$ (in vehicles/hour) for the 10 km
Interstate I-880 N freeway corridor test scenario. -/
def i880Demand (t : ℝ) : ℝ :=
  if t ≤ 2 then
    1714.08 * t + 5571.84
  else if t ≤ 4 then
    -1892.335 * t + 12784.67
  else
    0

theorem i880Demand_def (t : ℝ) :
    i880Demand t =
      if t ≤ 2 then
        1714.08 * t + 5571.84
      else if t ≤ 4 then
        -1892.335 * t + 12784.67
      else
        0 := (rfl)

/-- Relative regret $(J_{\mathrm{noise}} - J_{\mathrm{base}}) / J_{\mathrm{base}}$ comparing the
achieved objective $J_{\mathrm{noise}}$ under stochastic demand fluctuations against the baseline
objective $J_{\mathrm{base}}$. -/
def relativeRegret (J_base J_noise : ℝ) : ℝ :=
  (J_noise - J_base) / J_base

@[simp]
theorem relativeRegret_apply (J_base J_noise : ℝ) :
    relativeRegret J_base J_noise = (J_noise - J_base) / J_base := (rfl)

end Papers.arxiv_2506_13393
