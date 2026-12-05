module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, Otto Anker Nielsen, "Improving Travel Time Reliability with Variable
Speed Limits", arXiv:2505.08059 (2025-09-15), https://arxiv.org/abs/2505.08059. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kinematic Wave Model of Capacity Drop and Minimum Corridor Travel Time

Formalization under standard Lean axioms of the macroscopic Lighthill–Whitham–Richards (LWR)
kinematic wave model, phenomenological bottleneck capacity drop, calibrated Interstate 880N
triangular fundamental diagram, Legendre–Fenchel passing-rate conjugate, variational Lax–Hopf
cumulative vehicle count, Newell bottleneck queue, and horizontal–vertical corridor travel-time
area identity from Sections 2, 3.1, and 3.4 of Hammerl, Seshadri, Rasmussen, and Nielsen
(`arXiv:2505.08059`).

## Main declarations

- **LWR conservation laws, shockwaves, and characteristic PDE**:
  - `cumulativeFlow`, `cumulativeDensity`: traffic flow $\partial_t N$ and density
    $-\partial_x N$ associated with a cumulative vehicle count $N(x, t)$.
  - `integral_density_eq_cumulative_sub`, `hasDerivAt_integral_density_of_eventuallyEq`,
    `hasDerivAt_integral_density_eq_flow_sub`: spatial integral conservation law on $[x_1, x_2]$
    for $x_1 < x_2$.
  - `deriv_neg_deriv_add_deriv_deriv_eq_zero`,
    `deriv_cumulativeDensity_add_deriv_cumulativeFlow_eq_zero`: differential conservation law
    $\partial_t k + \partial_x q = 0$ for $C^2$ cumulative counts via symmetry of second Fréchet
    derivatives.
  - `quasilinear_lwr_pde`, `quasilinear_lwr_pde_of_flux_eq`: quasilinear LWR characteristic PDE
    $\partial_t k + Q'(k)\,\partial_x k = 0$.
  - `shockSpeed`, `shockSpeed_symm`, `avgTrafficSpeed`: Rankine–Hugoniot jump speed and
    macroscopic space-mean vehicle speed.
- **Fundamental diagrams, demand/supply decomposition, and I-880N calibration**:
  - `FundamentalDiagram`, `FundamentalDiagram.IsAdmissible`: equilibrium flow-density diagram and
    its physical concavity/monotonicity admissibility predicate.
  - `FundamentalDiagram.demand`, `FundamentalDiagram.supply`,
    `FundamentalDiagram.IsAdmissible.monotoneOn_demand`,
    `FundamentalDiagram.IsAdmissible.antitoneOn_supply`,
    `FundamentalDiagram.IsAdmissible.min_demand_supply`: Cell Transmission / Godunov
    demand-supply decomposition and identity $\min\{d(k), s(k)\} = Q(k)$ on $[0, k_j]$.
  - `triangularDiagram`, `triangularDiagram_isAdmissible`, `i880Diagram`,
    `i880Diagram_isAdmissible`, `i880Diagram_critDensity`, `i880Diagram_flux_critDensity`:
    general triangular fundamental diagram and empirically calibrated Interstate 880N parameters
    ($v_f = 112$, $w = 22.4$, $k_j = 420$, $k_c = 70$, $q_{\max} = 7840$).
- **Phenomenological capacity drop and vehicle travel time**:
  - `droppedCapacity`, `capacityDropFlux`, `capacityDropFlux_eq_droppedCapacity_of_congested`,
    `capacityDropFlux_congested_lt_metered`, `capacityDropFlux_unedited_gap_witness`: Jin's
    phenomenological bottleneck capacity drop model and the strict discharge gain achieved by
    metering upstream demand to $q_{\mathrm{bn}}$.
  - `vehicleTravelTime`, `vehicleTravelTime_nonneg`, `vehicleTravelTime_eq_div_of_freeFlow`:
    first-passage vehicle travel time and its exact evaluation $l / v_f$ under free-flow
    kinematic wave translation.
- **Corridor travel time, Legendre–Fenchel passing rate, Lax–Hopf formula, and queuing area**:
  - `totalTravelTime`, `totalAdmittedFlow`, `avgCorridorTravelTime`,
    `totalTravelTime_eq_integral_cumulative_sub`, `avgCorridorTravelTime_le_iff`,
    `avgCorridorTravelTime_eq_integral_inv_sub_div`: corridor total travel time, admitted volume,
    and per-vehicle average travel time.
  - `FundamentalDiagram.passingRate`, `triangularDiagram_passingRate_of_ge`,
    `triangularDiagram_passingRate_of_mem_Icc`, `triangularDiagram_passingRate_of_le`,
    `triangularDiagram_passingRate_eq`: concave conjugate
    $f^*(p) = \sup_{k \in [0, k_j]} (Q(k) - k p)$ and its three closed-form branches on a
    triangular fundamental diagram.
  - `FundamentalDiagram.laxHopfCount`, `triangularDiagram_laxHopfCount_eq_of_freeFlow`,
    `i880Diagram_not_unedited_laxHopf_display`: Daganzo's variational Lax–Hopf unqueued vehicle
    count, exact free-flow recovery $N_0(t - l / v_f)$, and machine-checked counterexample to the
    unedited Section 3.1 display on the calibrated I-880N corridor.
  - `bottleneckQueueCount`, `bottleneckQueueCount_eq_self_of_rate_le`,
    `integral_cumulative_sub_eq_integral_inv_sub`: Newell $D/D/1$ bottleneck departure count and
    horizontal–vertical cumulative-count travel-time integral equivalence.

## Source correspondence

Correspondence to `elsarticle-template-harv.tex`
(`arXiv:2505.08059`):
- Section 2, lines 91–123 (`\label{eq:integralconservation}`, cumulative count derivatives line
  110): `cumulativeFlow`, `cumulativeDensity`,
  `integral_density_eq_cumulative_sub`, `hasDerivAt_integral_density_eq_flow_sub`,
  `deriv_neg_deriv_add_deriv_deriv_eq_zero`,
  `deriv_cumulativeDensity_add_deriv_cumulativeFlow_eq_zero`, `shockSpeed`, `avgTrafficSpeed`,
  `quasilinear_lwr_pde_of_flux_eq`.
- Section 2, lines 101–127 & Section 3.4, line 564: `FundamentalDiagram`,
  `FundamentalDiagram.IsAdmissible`, `FundamentalDiagram.demand`, `FundamentalDiagram.supply`,
  `FundamentalDiagram.IsAdmissible.min_demand_supply`, `triangularDiagram`, `i880Diagram`.
- Section 2, lines 128–146 (`\label{eq:phen_cd}`, travel time display line 144): `droppedCapacity`,
  `capacityDropFlux`, `capacityDropFlux_congested_lt_metered`, `vehicleTravelTime`,
  `vehicleTravelTime_eq_div_of_freeFlow`.
- Section 3, lines 171–218 (`\label{eq:optimization_functional}`, Lax–Hopf display line 194,
  Legendre–Fenchel conjugate line 198, minimum travel-time integral line 204):
  `totalTravelTime`, `totalAdmittedFlow`, `avgCorridorTravelTime`,
  `avgCorridorTravelTime_eq_integral_inv_sub_div`, `FundamentalDiagram.passingRate`,
  `FundamentalDiagram.laxHopfCount`, `triangularDiagram_laxHopfCount_eq_of_freeFlow`,
  `bottleneckQueueCount`, `integral_cumulative_sub_eq_integral_inv_sub`.

## Formalization Notes

Two statement discrepancies in compiled formulas of `elsarticle-template-harv.tex`
(`arXiv:2505.08059`) are noted and repaired:
1. Section 2, Equation `\label{eq:phen_cd}` (line 134): the uncongested condition writes
   $d(l^-, t) \le s(0^+, t)$ whereas the complementary congested condition on line 135 compares
   against downstream bottleneck supply $d(l^-, t) > s(l^+, t)$. Writing $s(0^+, t)$ on line 134 is
   a typographical slip for $s(l^+, t)$; `capacityDropFlux` compares upstream demand `dUp` directly
   against downstream supply `sDown`, and `capacityDropFlux_unedited_gap_witness` records the gap
   between the two printed conditions.
2. Section 3.1, unnumbered Lax–Hopf display (line 194): the integrand is written as
   $N(0, t_0) + f^*(l / (t_0 - t)) \cdot (l / (t - t_0))$ instead of Daganzo's variational term
   $N(0, t_0) + (t - t_0) \cdot f^*(l / (t - t_0))$. For $t_0 < t$, the argument $l / (t_0 - t)$
   has negative sign and the outer factor $l / (t - t_0)$ has units of speed rather than elapsed
   time; `i880Diagram_not_unedited_laxHopf_display` proves on the calibrated I-880N corridor
   ($l = 9.3$, $N_0(\tau) = 5000\,\tau$, $t = 1$, $t_0 = 1 - 9.3 / 112$) that the unedited
   integrand differs from $N_0(t - 9.3 / 112)$ by $420 \cdot 112^2$, while
   `FundamentalDiagram.laxHopfCount` and `triangularDiagram_laxHopfCount_eq_of_freeFlow` establish
   the repaired variational formula.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2505_08059

/-! ### Section 2: Cumulative Vehicle Count, Conservation Laws, and Shock Speed -/

/-- Macroscopic traffic flow $q(x, t) = \partial_t N(x, t)$ obtained as the time derivative of the
cumulative vehicle count $N(x, t)$. -/
def cumulativeFlow (N : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ N x τ) t

lemma cumulativeFlow_def (N : ℝ → ℝ → ℝ) :
    cumulativeFlow N = fun x t ↦ deriv (fun τ ↦ N x τ) t :=
  rfl

@[simp, grind =]
lemma cumulativeFlow_apply (N : ℝ → ℝ → ℝ) (x t : ℝ) :
    cumulativeFlow N x t = deriv (fun τ ↦ N x τ) t :=
  rfl

/-- Macroscopic traffic density $k(x, t) = -\partial_x N(x, t)$ obtained as the negative spatial
derivative of the cumulative vehicle count $N(x, t)$. -/
def cumulativeDensity (N : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -deriv (fun ξ ↦ N ξ t) x

lemma cumulativeDensity_def (N : ℝ → ℝ → ℝ) :
    cumulativeDensity N = fun x t ↦ -deriv (fun ξ ↦ N ξ t) x :=
  rfl

@[simp, grind =]
lemma cumulativeDensity_apply (N : ℝ → ℝ → ℝ) (x t : ℝ) :
    cumulativeDensity N x t = -deriv (fun ξ ↦ N ξ t) x :=
  rfl

/-- Spatial conservation identity: when $\partial_x N(\xi, t) = -k(\xi, t)$ for all
$\xi \in [x_1, x_2]$ with $x_1 < x_2$ and $k(\cdot, t)$ is continuous on $[x_1, x_2]$, the total
number of vehicles in $[x_1, x_2]$ equals $N(x_1, t) - N(x_2, t)$. -/
theorem integral_density_eq_cumulative_sub {N k : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ} (hx : x₁ < x₂)
    (hN : ∀ ξ ∈ Set.Icc x₁ x₂, HasDerivAt (fun x ↦ N x t) (-k ξ t) ξ)
    (hk : ContinuousOn (fun x ↦ k x t) (Set.Icc x₁ x₂)) :
    ∫ x in x₁..x₂, k x t = N x₁ t - N x₂ t := by
  have hderiv : ∀ ξ ∈ Set.uIcc x₁ x₂, HasDerivAt (fun x ↦ -N x t) (k ξ t) ξ := by
    rw [Set.uIcc_of_le hx.le]
    intro ξ hξ
    have hneg : HasDerivAt (fun x ↦ -N x t) (- -k ξ t) ξ := (hN ξ hξ).neg
    simpa only [neg_neg] using hneg
  have hint : IntervalIntegrable (fun x ↦ k x t) MeasureTheory.volume x₁ x₂ :=
    hk.intervalIntegrable_of_Icc hx.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

/-- Rate of change of vehicles on $[x_1, x_2]$ when $\int_{x_1}^{x_2} k(x, \tau)\,dx$ agrees
locally in time with $N(x_1, \tau) - N(x_2, \tau)$ and the boundary cumulative counts have time
derivatives $q(x_1, t)$ and $q(x_2, t)$. -/
theorem hasDerivAt_integral_density_of_eventuallyEq {N k q : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ}
    (hInt : (fun τ ↦ ∫ x in x₁..x₂, k x τ) =ᶠ[nhds t] fun τ ↦ N x₁ τ - N x₂ τ)
    (hq₁ : HasDerivAt (fun τ ↦ N x₁ τ) (q x₁ t) t)
    (hq₂ : HasDerivAt (fun τ ↦ N x₂ τ) (q x₂ t) t) :
    HasDerivAt (fun τ ↦ ∫ x in x₁..x₂, k x τ) (q x₁ t - q x₂ t) t :=
  (hq₁.sub hq₂).congr_of_eventuallyEq hInt

/-- Integral conservation law on $[x_1, x_2]$ for $x_1 < x_2$: if $\partial_x N = -k$ and $k$ is
spatially continuous on $[x_1, x_2]$ for times near $t$, and $\partial_t N(x_i, t) = q(x_i, t)$ at
both endpoints, then $\frac{d}{dt} \int_{x_1}^{x_2} k(x, t)\,dx = q(x_1, t) - q(x_2, t)$. -/
theorem hasDerivAt_integral_density_eq_flow_sub {N k q : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ} (hx : x₁ < x₂)
    (hNk : ∀ᶠ τ in nhds t,
      (∀ ξ ∈ Set.Icc x₁ x₂, HasDerivAt (fun x ↦ N x τ) (-k ξ τ) ξ) ∧
        ContinuousOn (fun x ↦ k x τ) (Set.Icc x₁ x₂))
    (hq₁ : HasDerivAt (fun τ ↦ N x₁ τ) (q x₁ t) t)
    (hq₂ : HasDerivAt (fun τ ↦ N x₂ τ) (q x₂ t) t) :
    HasDerivAt (fun τ ↦ ∫ x in x₁..x₂, k x τ) (q x₁ t - q x₂ t) t := by
  refine hasDerivAt_integral_density_of_eventuallyEq ?_ hq₁ hq₂
  exact hNk.mono fun τ hτ ↦ integral_density_eq_cumulative_sub hx hτ.1 hτ.2

/-- Differential conservation law for $C^2$ cumulative vehicle counts $N : \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$: $\partial_t (-\partial_x N) + \partial_x (\partial_t N) = 0$. -/
theorem deriv_neg_deriv_add_deriv_deriv_eq_zero {N : ℝ × ℝ → ℝ} (hN : ContDiff ℝ 2 N)
    (x t : ℝ) :
    deriv (fun τ ↦ -deriv (fun ξ ↦ N (ξ, τ)) x) t +
      deriv (fun ξ ↦ deriv (fun τ ↦ N (ξ, τ)) t) x = 0 := by
  have hdiff1 : Differentiable ℝ N := hN.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (fderiv ℝ N) :=
    (hN.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hx_eq : ∀ ξ τ, deriv (fun u ↦ N (u, τ)) ξ = fderiv ℝ N (ξ, τ) (1, 0) := by
    intro ξ τ
    exact ((hdiff1 (ξ, τ)).hasFDerivAt.comp_hasDerivAt ξ
      ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ τ))).deriv
  have ht_eq : ∀ ξ τ, deriv (fun s ↦ N (ξ, s)) τ = fderiv ℝ N (ξ, τ) (0, 1) := by
    intro ξ τ
    exact ((hdiff1 (ξ, τ)).hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_const τ ξ).prodMk (hasDerivAt_id τ))).deriv
  have hxt : HasDerivAt (fun τ ↦ fderiv ℝ N (x, τ) (1, 0))
      (fderiv ℝ (fderiv ℝ N) (x, t) (0, 1) (1, 0)) t := by
    have h1 := (hdiff2 (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    simpa using h1.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
  have htx : HasDerivAt (fun ξ ↦ fderiv ℝ N (ξ, t) (0, 1))
      (fderiv ℝ (fderiv ℝ N) (x, t) (1, 0) (0, 1)) x := by
    have h1 := (hdiff2 (x, t)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
    simpa using h1.clm_apply (hasDerivAt_const x ((0 : ℝ), (1 : ℝ)))
  have hsymm : fderiv ℝ (fderiv ℝ N) (x, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ N) (x, t) (1, 0) (0, 1) :=
    (hN.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hxt_neg : HasDerivAt (fun τ ↦ -fderiv ℝ N (x, τ) (1, 0))
      (-fderiv ℝ (fderiv ℝ N) (x, t) (0, 1) (1, 0)) t := hxt.neg
  simp_rw [hx_eq, ht_eq]
  rw [hxt_neg.deriv, htx.deriv, hsymm, neg_add_cancel]

/-- Differential conservation law $\partial_t k + \partial_x q = 0$ expressed in terms of
`cumulativeDensity` and `cumulativeFlow` for a $C^2$ cumulative count $N : \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$. -/
theorem deriv_cumulativeDensity_add_deriv_cumulativeFlow_eq_zero {N : ℝ × ℝ → ℝ}
    (hN : ContDiff ℝ 2 N) (x t : ℝ) :
    deriv (fun τ ↦ cumulativeDensity (Function.curry N) x τ) t +
      deriv (fun ξ ↦ cumulativeFlow (Function.curry N) ξ t) x = 0 :=
  deriv_neg_deriv_add_deriv_deriv_eq_zero hN x t

/-- Quasilinear LWR chain-rule PDE: if $\partial_t k(x, t) = k_t$, $\partial_x k(x, t) = k_x$,
$Q$ has derivative $Q'$ at $k(x, t)$, and $k_t + \partial_x (Q(k(\cdot, t)))(x) = 0$, then
$k_t + Q' \cdot k_x = 0$. -/
theorem quasilinear_lwr_pde {Q : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {x t Q' kt kx : ℝ}
    (hQ : HasDerivAt Q Q' (k x t))
    (hkx : HasDerivAt (fun ξ ↦ k ξ t) kx x)
    (hcons : kt + deriv (fun ξ ↦ Q (k ξ t)) x = 0) :
    kt + Q' * kx = 0 := by
  have hcomp : deriv (fun ξ ↦ Q (k ξ t)) x = Q' * kx := (hQ.comp x hkx).deriv
  rwa [hcomp] at hcons

/-- Full LWR substitution from conservation $\partial_t k + \partial_x q = 0$ and the equilibrium
relation $q(\xi, t) = Q(k(\xi, t))$ near $x$ to the characteristic PDE $k_t + Q' \cdot k_x = 0$. -/
theorem quasilinear_lwr_pde_of_flux_eq {Q : ℝ → ℝ} {k q : ℝ → ℝ → ℝ} {x t Q' kt kx : ℝ}
    (hfund : (fun ξ ↦ q ξ t) =ᶠ[nhds x] fun ξ ↦ Q (k ξ t))
    (hQ : HasDerivAt Q Q' (k x t))
    (hkt : HasDerivAt (fun τ ↦ k x τ) kt t)
    (hkx : HasDerivAt (fun ξ ↦ k ξ t) kx x)
    (hcons : deriv (fun τ ↦ k x τ) t + deriv (fun ξ ↦ q ξ t) x = 0) :
    kt + Q' * kx = 0 := by
  have hqx : deriv (fun ξ ↦ q ξ t) x = deriv (fun ξ ↦ Q (k ξ t)) x := hfund.deriv_eq
  rw [hkt.deriv, hqx] at hcons
  exact quasilinear_lwr_pde hQ hkx hcons

/-- Rankine–Hugoniot shockwave propagation speed $u = (q_2 - q_1) / (k_2 - k_1)$ across a
density-flow jump $(k_1, q_1) \to (k_2, q_2)$. -/
def shockSpeed (q₁ q₂ k₁ k₂ : ℝ) : ℝ :=
  (q₂ - q₁) / (k₂ - k₁)

lemma shockSpeed_def :
    shockSpeed = fun q₁ q₂ k₁ k₂ ↦ (q₂ - q₁) / (k₂ - k₁) :=
  rfl

@[simp, grind =]
lemma shockSpeed_apply (q₁ q₂ k₁ k₂ : ℝ) :
    shockSpeed q₁ q₂ k₁ k₂ = (q₂ - q₁) / (k₂ - k₁) :=
  rfl

/-- Symmetry of the Rankine–Hugoniot shock speed under swapping upstream and downstream states. -/
theorem shockSpeed_symm (q₁ q₂ k₁ k₂ : ℝ) :
    shockSpeed q₁ q₂ k₁ k₂ = shockSpeed q₂ q₁ k₂ k₁ := by
  simp only [shockSpeed_apply]
  rw [← neg_sub q₁ q₂, ← neg_sub k₁ k₂, neg_div_neg_eq]

/-- Macroscopic space-mean traffic speed $v = q / k$. -/
def avgTrafficSpeed (q k : ℝ) : ℝ :=
  q / k

lemma avgTrafficSpeed_def :
    avgTrafficSpeed = fun q k ↦ q / k :=
  rfl

@[simp, grind =]
lemma avgTrafficSpeed_apply (q k : ℝ) :
    avgTrafficSpeed q k = q / k :=
  rfl

/-! ### Section 2 & 3.4: Fundamental Diagram, Demand/Supply, and I-880N Calibration -/

/-- Macroscopic fundamental diagram specifying the jam density $k_j$, the critical density $k_c$,
and the equilibrium flow-density relation $k \mapsto Q(k)$. -/
@[ext]
structure FundamentalDiagram where
  /-- Jam density $k_j$ at which vehicles are bumper-to-bumper and flow vanishes. -/
  jamDensity : ℝ
  /-- Critical density $k_c$ separating the free-flow and congested branches. -/
  critDensity : ℝ
  /-- Equilibrium flow-density mapping $Q : \mathbb{R} \to \mathbb{R}$. -/
  flux : ℝ → ℝ

namespace FundamentalDiagram

/-- Physical admissibility of a fundamental diagram: $0 < k_c < k_j$, $Q$ is concave and
nonnegative on $[0, k_j]$ with $Q(0) = Q(k_j) = 0$, nondecreasing on $[0, k_c]$, and
nonincreasing on $[k_c, k_j]$. -/
def IsAdmissible (D : FundamentalDiagram) : Prop :=
  0 < D.critDensity ∧
    D.critDensity < D.jamDensity ∧
    ConcaveOn ℝ (Set.Icc 0 D.jamDensity) D.flux ∧
    D.flux 0 = 0 ∧
    D.flux D.jamDensity = 0 ∧
    MonotoneOn D.flux (Set.Icc 0 D.critDensity) ∧
    AntitoneOn D.flux (Set.Icc D.critDensity D.jamDensity) ∧
    ∀ k ∈ Set.Icc 0 D.jamDensity, 0 ≤ D.flux k

lemma isAdmissible_def (D : FundamentalDiagram) :
    D.IsAdmissible =
      (0 < D.critDensity ∧
        D.critDensity < D.jamDensity ∧
        ConcaveOn ℝ (Set.Icc 0 D.jamDensity) D.flux ∧
        D.flux 0 = 0 ∧
        D.flux D.jamDensity = 0 ∧
        MonotoneOn D.flux (Set.Icc 0 D.critDensity) ∧
        AntitoneOn D.flux (Set.Icc D.critDensity D.jamDensity) ∧
        ∀ k ∈ Set.Icc 0 D.jamDensity, 0 ≤ D.flux k) :=
  rfl

@[simp, grind =]
lemma isAdmissible_iff (D : FundamentalDiagram) :
    D.IsAdmissible ↔
      0 < D.critDensity ∧
        D.critDensity < D.jamDensity ∧
        ConcaveOn ℝ (Set.Icc 0 D.jamDensity) D.flux ∧
        D.flux 0 = 0 ∧
        D.flux D.jamDensity = 0 ∧
        MonotoneOn D.flux (Set.Icc 0 D.critDensity) ∧
        AntitoneOn D.flux (Set.Icc D.critDensity D.jamDensity) ∧
        ∀ k ∈ Set.Icc 0 D.jamDensity, 0 ≤ D.flux k :=
  Iff.rfl

lemma IsAdmissible.critDensity_pos {D : FundamentalDiagram} (h : D.IsAdmissible) :
    0 < D.critDensity :=
  h.1

lemma IsAdmissible.critDensity_lt_jamDensity {D : FundamentalDiagram} (h : D.IsAdmissible) :
    D.critDensity < D.jamDensity :=
  h.2.1

lemma IsAdmissible.jamDensity_pos {D : FundamentalDiagram} (h : D.IsAdmissible) :
    0 < D.jamDensity :=
  h.critDensity_pos.trans h.critDensity_lt_jamDensity

lemma IsAdmissible.concaveOn_flux {D : FundamentalDiagram} (h : D.IsAdmissible) :
    ConcaveOn ℝ (Set.Icc 0 D.jamDensity) D.flux :=
  h.2.2.1

lemma IsAdmissible.flux_zero {D : FundamentalDiagram} (h : D.IsAdmissible) :
    D.flux 0 = 0 :=
  h.2.2.2.1

lemma IsAdmissible.flux_jamDensity {D : FundamentalDiagram} (h : D.IsAdmissible) :
    D.flux D.jamDensity = 0 :=
  h.2.2.2.2.1

lemma IsAdmissible.monotoneOn_flux {D : FundamentalDiagram} (h : D.IsAdmissible) :
    MonotoneOn D.flux (Set.Icc 0 D.critDensity) :=
  h.2.2.2.2.2.1

lemma IsAdmissible.antitoneOn_flux {D : FundamentalDiagram} (h : D.IsAdmissible) :
    AntitoneOn D.flux (Set.Icc D.critDensity D.jamDensity) :=
  h.2.2.2.2.2.2.1

lemma IsAdmissible.flux_nonneg {D : FundamentalDiagram} (h : D.IsAdmissible) {k : ℝ}
    (hk : k ∈ Set.Icc 0 D.jamDensity) :
    0 ≤ D.flux k :=
  h.2.2.2.2.2.2.2 k hk

/-- On $[0, k_j]$, an admissible fundamental diagram attains its maximum at $k_c$. -/
theorem IsAdmissible.flux_le_flux_critDensity {D : FundamentalDiagram} (h : D.IsAdmissible)
    {k : ℝ} (hk : k ∈ Set.Icc 0 D.jamDensity) :
    D.flux k ≤ D.flux D.critDensity := by
  rcases le_total k D.critDensity with hkc | hkc
  · exact h.monotoneOn_flux ⟨hk.1, hkc⟩ ⟨h.critDensity_pos.le, le_rfl⟩ hkc
  · exact h.antitoneOn_flux ⟨le_rfl, h.critDensity_lt_jamDensity.le⟩ ⟨hkc, hk.2⟩ hkc

/-- Macroscopic demand function $d(k) = Q(\min\{k, k_c\})$. -/
def demand (D : FundamentalDiagram) (k : ℝ) : ℝ :=
  D.flux (min k D.critDensity)

lemma demand_def (D : FundamentalDiagram) :
    D.demand = fun k ↦ D.flux (min k D.critDensity) :=
  rfl

@[simp, grind =]
lemma demand_apply (D : FundamentalDiagram) (k : ℝ) :
    D.demand k = D.flux (min k D.critDensity) :=
  rfl

/-- Macroscopic supply function $s(k) = Q(\max\{k, k_c\})$. -/
def supply (D : FundamentalDiagram) (k : ℝ) : ℝ :=
  D.flux (max k D.critDensity)

lemma supply_def (D : FundamentalDiagram) :
    D.supply = fun k ↦ D.flux (max k D.critDensity) :=
  rfl

@[simp, grind =]
lemma supply_apply (D : FundamentalDiagram) (k : ℝ) :
    D.supply k = D.flux (max k D.critDensity) :=
  rfl

/-- At the critical density $k_c$, macroscopic demand equals $Q(k_c)$. -/
theorem demand_critDensity (D : FundamentalDiagram) :
    D.demand D.critDensity = D.flux D.critDensity := by
  simp

/-- At the critical density $k_c$, macroscopic supply equals $Q(k_c)$. -/
theorem supply_critDensity (D : FundamentalDiagram) :
    D.supply D.critDensity = D.flux D.critDensity := by
  simp

lemma demand_of_le_critDensity (D : FundamentalDiagram) {k : ℝ} (hk : k ≤ D.critDensity) :
    D.demand k = D.flux k := by
  rw [demand_apply, min_eq_left hk]

lemma demand_of_critDensity_le (D : FundamentalDiagram) {k : ℝ} (hk : D.critDensity ≤ k) :
    D.demand k = D.flux D.critDensity := by
  rw [demand_apply, min_eq_right hk]

lemma supply_of_le_critDensity (D : FundamentalDiagram) {k : ℝ} (hk : k ≤ D.critDensity) :
    D.supply k = D.flux D.critDensity := by
  rw [supply_apply, max_eq_right hk]

lemma supply_of_critDensity_le (D : FundamentalDiagram) {k : ℝ} (hk : D.critDensity ≤ k) :
    D.supply k = D.flux k := by
  rw [supply_apply, max_eq_left hk]

/-- For an admissible fundamental diagram, the demand function $d(k)$ is nondecreasing on
$[0, k_j]$. -/
theorem IsAdmissible.monotoneOn_demand {D : FundamentalDiagram} (h : D.IsAdmissible) :
    MonotoneOn D.demand (Set.Icc 0 D.jamDensity) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  simp only [demand_apply]
  refine h.monotoneOn_flux ?_ ?_ (min_le_min_right D.critDensity hk₁₂)
  · exact ⟨le_min hk₁.1 h.critDensity_pos.le, min_le_right _ _⟩
  · exact ⟨le_min hk₂.1 h.critDensity_pos.le, min_le_right _ _⟩

/-- For an admissible fundamental diagram, the supply function $s(k)$ is nonincreasing on
$[0, k_j]$. -/
theorem IsAdmissible.antitoneOn_supply {D : FundamentalDiagram} (h : D.IsAdmissible) :
    AntitoneOn D.supply (Set.Icc 0 D.jamDensity) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  simp only [supply_apply]
  refine h.antitoneOn_flux ?_ ?_ (max_le_max_right D.critDensity hk₁₂)
  · exact ⟨le_max_right _ _, max_le hk₁.2 h.critDensity_lt_jamDensity.le⟩
  · exact ⟨le_max_right _ _, max_le hk₂.2 h.critDensity_lt_jamDensity.le⟩

/-- Godunov equilibrium decomposition: for an admissible fundamental diagram,
$\min\{d(k), s(k)\} = Q(k)$ for every density $k \in [0, k_j]$. -/
theorem IsAdmissible.min_demand_supply {D : FundamentalDiagram} (h : D.IsAdmissible) {k : ℝ}
    (hk : k ∈ Set.Icc 0 D.jamDensity) :
    min (D.demand k) (D.supply k) = D.flux k := by
  rcases le_total k D.critDensity with hkc | hkc
  · rw [demand_of_le_critDensity D hkc, supply_of_le_critDensity D hkc]
    exact min_eq_left (h.flux_le_flux_critDensity hk)
  · rw [demand_of_critDensity_le D hkc, supply_of_critDensity_le D hkc]
    exact min_eq_right (h.flux_le_flux_critDensity hk)

end FundamentalDiagram

/-- Triangular fundamental diagram with free-flow speed $v_f$, backward congestion wave speed $w$,
jam density $k_j$, critical density $k_c = w k_j / (v_f + w)$, and piecewise linear flux
$Q(k) = \min\{v_f k, w(k_j - k)\}$. -/
def triangularDiagram (vf w kj : ℝ) : FundamentalDiagram where
  jamDensity := kj
  critDensity := w * kj / (vf + w)
  flux := fun k ↦ min (vf * k) (w * (kj - k))

lemma triangularDiagram_def (vf w kj : ℝ) :
    triangularDiagram vf w kj =
      { jamDensity := kj
        critDensity := w * kj / (vf + w)
        flux := fun k ↦ min (vf * k) (w * (kj - k)) } :=
  rfl

@[simp, grind =]
lemma triangularDiagram_jamDensity (vf w kj : ℝ) :
    (triangularDiagram vf w kj).jamDensity = kj :=
  rfl

@[simp, grind =]
lemma triangularDiagram_critDensity (vf w kj : ℝ) :
    (triangularDiagram vf w kj).critDensity = w * kj / (vf + w) :=
  rfl

@[simp, grind =]
lemma triangularDiagram_flux (vf w kj k : ℝ) :
    (triangularDiagram vf w kj).flux k = min (vf * k) (w * (kj - k)) :=
  rfl

/-- Free-flow branch evaluation of `triangularDiagram` for $k \le k_c$. -/
theorem triangularDiagram_flux_of_le_critDensity {vf w kj k : ℝ} (hvf : 0 < vf) (hw : 0 < w)
    (hk : k ≤ (triangularDiagram vf w kj).critDensity) :
    (triangularDiagram vf w kj).flux k = vf * k := by
  rw [triangularDiagram_critDensity] at hk
  have hvfw : 0 < vf + w := by linarith
  have hmul : k * (vf + w) ≤ w * kj := (le_div_iff₀ hvfw).mp hk
  rw [triangularDiagram_flux, min_eq_left]
  linarith

/-- Congested branch evaluation of `triangularDiagram` for $k_c \le k$. -/
theorem triangularDiagram_flux_of_critDensity_le {vf w kj k : ℝ} (hvf : 0 < vf) (hw : 0 < w)
    (hk : (triangularDiagram vf w kj).critDensity ≤ k) :
    (triangularDiagram vf w kj).flux k = w * (kj - k) := by
  rw [triangularDiagram_critDensity] at hk
  have hvfw : 0 < vf + w := by linarith
  have hmul : w * kj ≤ k * (vf + w) := (div_le_iff₀ hvfw).mp hk
  rw [triangularDiagram_flux, min_eq_right]
  linarith

/-- Capacity (maximum flux) of `triangularDiagram` at $k_c$ equals $v_f w k_j / (v_f + w)$. -/
theorem triangularDiagram_flux_critDensity {vf w kj : ℝ} (hvf : 0 < vf) (hw : 0 < w) :
    (triangularDiagram vf w kj).flux (triangularDiagram vf w kj).critDensity =
      vf * w * kj / (vf + w) := by
  rw [triangularDiagram_flux_of_le_critDensity hvf hw le_rfl, triangularDiagram_critDensity]
  ring

/-- On the free-flow branch ($k_1, k_2 \le k_c$, $k_1 \ne k_2$), the Rankine–Hugoniot speed on a
triangular fundamental diagram equals the free-flow speed $v_f$. -/
theorem triangularDiagram_shockSpeed_freeFlow {vf w kj k₁ k₂ : ℝ} (hvf : 0 < vf) (hw : 0 < w)
    (hk₁ : k₁ ≤ (triangularDiagram vf w kj).critDensity)
    (hk₂ : k₂ ≤ (triangularDiagram vf w kj).critDensity) (hne : k₁ ≠ k₂) :
    shockSpeed ((triangularDiagram vf w kj).flux k₁) ((triangularDiagram vf w kj).flux k₂)
      k₁ k₂ = vf := by
  rw [shockSpeed_apply, triangularDiagram_flux_of_le_critDensity hvf hw hk₁,
    triangularDiagram_flux_of_le_critDensity hvf hw hk₂]
  have hsub : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hsub]

/-- On the congested branch ($k_c \le k_1, k_2$, $k_1 \ne k_2$), the Rankine–Hugoniot shock speed
on a triangular fundamental diagram equals $-w$. -/
theorem triangularDiagram_shockSpeed_congested {vf w kj k₁ k₂ : ℝ} (hvf : 0 < vf) (hw : 0 < w)
    (hk₁ : (triangularDiagram vf w kj).critDensity ≤ k₁)
    (hk₂ : (triangularDiagram vf w kj).critDensity ≤ k₂) (hne : k₁ ≠ k₂) :
    shockSpeed ((triangularDiagram vf w kj).flux k₁) ((triangularDiagram vf w kj).flux k₂)
      k₁ k₂ = -w := by
  rw [shockSpeed_apply, triangularDiagram_flux_of_critDensity_le hvf hw hk₁,
    triangularDiagram_flux_of_critDensity_le hvf hw hk₂]
  have hsub : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hsub]
  ring

/-- Space-mean vehicle speed on the positive free-flow branch ($0 < k \le k_c$) equals $v_f$. -/
theorem triangularDiagram_avgTrafficSpeed_freeFlow {vf w kj k : ℝ} (hvf : 0 < vf) (hw : 0 < w)
    (hk₀ : 0 < k) (hkc : k ≤ (triangularDiagram vf w kj).critDensity) :
    avgTrafficSpeed ((triangularDiagram vf w kj).flux k) k = vf := by
  rw [avgTrafficSpeed_apply, triangularDiagram_flux_of_le_critDensity hvf hw hkc]
  exact mul_div_cancel_right₀ vf hk₀.ne'

/-- Every triangular fundamental diagram with positive speeds $v_f, w > 0$ and positive jam density
$k_j > 0$ is physically admissible. -/
theorem triangularDiagram_isAdmissible {vf w kj : ℝ} (hvf : 0 < vf) (hw : 0 < w) (hkj : 0 < kj) :
    (triangularDiagram vf w kj).IsAdmissible := by
  have hvfw : 0 < vf + w := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [triangularDiagram_critDensity]
    positivity
  · simp only [triangularDiagram_critDensity, triangularDiagram_jamDensity]
    rw [div_lt_iff₀ hvfw]
    nlinarith
  · refine ⟨convex_Icc 0 kj, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [triangularDiagram_flux, smul_eq_mul]
    refine le_min ?_ ?_
    · have hx1 : a * min (vf * x) (w * (kj - x)) ≤ a * (vf * x) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ha
      have hy1 : b * min (vf * y) (w * (kj - y)) ≤ b * (vf * y) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hb
      linarith
    · have hx2 : a * min (vf * x) (w * (kj - x)) ≤ a * (w * (kj - x)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ha
      have hy2 : b * min (vf * y) (w * (kj - y)) ≤ b * (w * (kj - y)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hb
      have hkj_ab : (a + b) * kj = kj := by rw [hab, one_mul]
      nlinarith
  · simp only [triangularDiagram_flux, mul_zero, sub_zero, min_eq_left_iff]
    positivity
  · simp only [triangularDiagram_jamDensity, triangularDiagram_flux, sub_self, mul_zero,
      min_eq_right_iff]
    positivity
  · intro k₁ hk₁ k₂ hk₂ hk₁₂
    rw [triangularDiagram_flux_of_le_critDensity hvf hw hk₁.2,
      triangularDiagram_flux_of_le_critDensity hvf hw hk₂.2]
    exact mul_le_mul_of_nonneg_left hk₁₂ hvf.le
  · intro k₁ hk₁ k₂ hk₂ hk₁₂
    rw [triangularDiagram_flux_of_critDensity_le hvf hw hk₁.1,
      triangularDiagram_flux_of_critDensity_le hvf hw hk₂.1]
    nlinarith
  · intro k hk
    simp only [triangularDiagram_flux, le_min_iff]
    exact ⟨mul_nonneg hvf.le hk.1, mul_nonneg hw.le (sub_nonneg.mpr hk.2)⟩

/-- Empirically calibrated triangular fundamental diagram for the 9.3 km Interstate 880 northbound
corridor in California ($v_f = 112\text{ km/h}$, $w = 22.4\text{ km/h}$ from branch slope ratio
$-5$, and $k_j = 420\text{ veh/km}$). -/
def i880Diagram : FundamentalDiagram :=
  triangularDiagram 112 22.4 420

lemma i880Diagram_def :
    i880Diagram = triangularDiagram 112 22.4 420 :=
  rfl

@[simp, grind =]
lemma i880Diagram_jamDensity :
    i880Diagram.jamDensity = 420 :=
  rfl

/-- The calibrated Interstate 880N fundamental diagram has critical density
$k_c = 70\text{ veh/km}$. -/
@[simp, grind =]
theorem i880Diagram_critDensity :
    i880Diagram.critDensity = 70 := by
  rw [i880Diagram_def, triangularDiagram_critDensity]
  norm_num

/-- The calibrated Interstate 880N fundamental diagram has theoretical maximum flow
$Q(70) = 7840\text{ veh/h}$. -/
@[simp, grind =]
theorem i880Diagram_flux_critDensity :
    i880Diagram.flux 70 = 7840 := by
  rw [i880Diagram_def, triangularDiagram_flux]
  norm_num

/-- Physical admissibility of the calibrated Interstate 880N triangular fundamental diagram. -/
theorem i880Diagram_isAdmissible :
    i880Diagram.IsAdmissible := by
  rw [i880Diagram_def]
  exact triangularDiagram_isAdmissible (by norm_num) (by norm_num) (by norm_num)

/-! ### Section 2: Phenomenological Capacity Drop and Vehicle Travel Time -/

/-- Congested bottleneck discharge capacity $q_{\mathrm{bn}}^* = (1 - \Delta) q_{\mathrm{bn}}$
under fractional capacity drop $\Delta$. -/
def droppedCapacity (qbn Δ : ℝ) : ℝ :=
  (1 - Δ) * qbn

lemma droppedCapacity_def :
    droppedCapacity = fun qbn Δ ↦ (1 - Δ) * qbn :=
  rfl

@[simp, grind =]
lemma droppedCapacity_apply (qbn Δ : ℝ) :
    droppedCapacity qbn Δ = (1 - Δ) * qbn :=
  rfl

/-- Nonnegativity of `droppedCapacity` when $0 \le q_{\mathrm{bn}}$ and $\Delta \le 1$. -/
theorem droppedCapacity_nonneg {qbn Δ : ℝ} (hqbn : 0 ≤ qbn) (hΔ : Δ ≤ 1) :
    0 ≤ droppedCapacity qbn Δ := by
  rw [droppedCapacity_apply]
  exact mul_nonneg (sub_nonneg.mpr hΔ) hqbn

/-- Strict positivity of `droppedCapacity` when $0 < q_{\mathrm{bn}}$ and $\Delta < 1$. -/
theorem droppedCapacity_pos {qbn Δ : ℝ} (hqbn : 0 < qbn) (hΔ : Δ < 1) :
    0 < droppedCapacity qbn Δ := by
  rw [droppedCapacity_apply]
  exact mul_pos (sub_pos.mpr hΔ) hqbn

/-- Strict loss of bottleneck capacity when $0 < q_{\mathrm{bn}}$ and $0 < \Delta$. -/
theorem droppedCapacity_lt_self {qbn Δ : ℝ} (hqbn : 0 < qbn) (hΔ : 0 < Δ) :
    droppedCapacity qbn Δ < qbn := by
  rw [droppedCapacity_apply]
  nlinarith

/-- Phenomenological capacity-drop discharge flux at a bottleneck: equals upstream demand `dUp`
when `dUp ≤ sDown`, and drops to `min sDown (droppedCapacity qbn Δ)` when upstream demand exceeds
downstream supply (`dUp > sDown`). -/
def capacityDropFlux (dUp sDown qbn Δ : ℝ) : ℝ :=
  if dUp ≤ sDown then dUp else min sDown (droppedCapacity qbn Δ)

lemma capacityDropFlux_def :
    capacityDropFlux =
      fun dUp sDown qbn Δ ↦ if dUp ≤ sDown then dUp else min sDown (droppedCapacity qbn Δ) :=
  rfl

@[simp, grind =]
lemma capacityDropFlux_apply (dUp sDown qbn Δ : ℝ) :
    capacityDropFlux dUp sDown qbn Δ =
      if dUp ≤ sDown then dUp else min sDown (droppedCapacity qbn Δ) :=
  rfl

lemma capacityDropFlux_of_le {dUp sDown qbn Δ : ℝ} (h : dUp ≤ sDown) :
    capacityDropFlux dUp sDown qbn Δ = dUp := by
  simp only [capacityDropFlux_apply, h, ↓reduceIte]

lemma capacityDropFlux_of_lt {dUp sDown qbn Δ : ℝ} (h : sDown < dUp) :
    capacityDropFlux dUp sDown qbn Δ = min sDown (droppedCapacity qbn Δ) := by
  have hle : ¬ dUp ≤ sDown := not_le.mpr h
  simp only [capacityDropFlux_apply, hle, ↓reduceIte]

/-- Nonnegativity of the bottleneck discharge flux under physical parameter bounds. -/
theorem capacityDropFlux_nonneg {dUp sDown qbn Δ : ℝ} (hd : 0 ≤ dUp) (hs : 0 ≤ sDown)
    (hqbn : 0 ≤ qbn) (hΔ : Δ ≤ 1) :
    0 ≤ capacityDropFlux dUp sDown qbn Δ := by
  rw [capacityDropFlux_apply]
  split_ifs
  · exact hd
  · exact le_min hs (droppedCapacity_nonneg hqbn hΔ)

/-- When downstream supply equals nominal bottleneck capacity $q_{\mathrm{bn}}$ and upstream demand
exceeds $q_{\mathrm{bn}}$, bottleneck discharge collapses to `droppedCapacity qbn Δ`. -/
theorem capacityDropFlux_eq_droppedCapacity_of_congested {dUp qbn Δ : ℝ} (hqbn : 0 ≤ qbn)
    (hΔ : 0 ≤ Δ) (hcong : qbn < dUp) :
    capacityDropFlux dUp qbn qbn Δ = droppedCapacity qbn Δ := by
  rw [capacityDropFlux_of_lt hcong, min_eq_right]
  rw [droppedCapacity_apply]
  nlinarith

/-- Metering upstream demand to $d_{\mathrm{up}} = q_{\mathrm{bn}}$ prevents breakdown and achieves
strictly higher bottleneck discharge than un-metered demand $d_{\mathrm{up}} > q_{\mathrm{bn}}$. -/
theorem capacityDropFlux_congested_lt_metered {dUp qbn Δ : ℝ} (hqbn : 0 < qbn) (hΔ : 0 < Δ)
    (hcong : qbn < dUp) :
    capacityDropFlux dUp qbn qbn Δ < capacityDropFlux qbn qbn qbn Δ := by
  rw [capacityDropFlux_eq_droppedCapacity_of_congested hqbn.le hΔ.le hcong,
    capacityDropFlux_of_le le_rfl]
  exact droppedCapacity_lt_self hqbn hΔ

/-- Travel time $\tau(t) = \inf \{ T \ge 0 : N(l, t + T) > N(0, t) \}$ experienced by a vehicle
entering a corridor of length $l$ at time $t$. -/
def vehicleTravelTime (N : ℝ → ℝ → ℝ) (l t : ℝ) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ N 0 t < N l (t + T)}

lemma vehicleTravelTime_def (N : ℝ → ℝ → ℝ) :
    vehicleTravelTime N = fun l t ↦ sInf {T : ℝ | 0 ≤ T ∧ N 0 t < N l (t + T)} :=
  rfl

@[simp, grind =]
lemma vehicleTravelTime_apply (N : ℝ → ℝ → ℝ) (l t : ℝ) :
    vehicleTravelTime N l t = sInf {T : ℝ | 0 ≤ T ∧ N 0 t < N l (t + T)} :=
  rfl

/-- Lower boundedness of the admissible traversal-time set defining `vehicleTravelTime`. -/
theorem bddBelow_vehicleTravelTimeSet (N : ℝ → ℝ → ℝ) (l t : ℝ) :
    BddBelow {T : ℝ | 0 ≤ T ∧ N 0 t < N l (t + T)} :=
  ⟨0, fun _ hT ↦ hT.1⟩

/-- Every vehicle travel time is nonnegative. -/
theorem vehicleTravelTime_nonneg (N : ℝ → ℝ → ℝ) (l t : ℝ) :
    0 ≤ vehicleTravelTime N l t := by
  rw [vehicleTravelTime_apply]
  exact Real.sInf_nonneg fun _ hT ↦ hT.1

/-- Under free-flow kinematic wave translation $N(l, \tau) = N(0, \tau - l / v_f)$ with strictly
increasing upstream cumulative arrivals $N(0, \cdot)$, `vehicleTravelTime` equals $l / v_f$. -/
theorem vehicleTravelTime_eq_div_of_freeFlow {N : ℝ → ℝ → ℝ} {l vf : ℝ} (hl : 0 ≤ l)
    (hvf : 0 < vf) (hmono : StrictMono (N 0)) (hshift : ∀ τ, N l τ = N 0 (τ - l / vf)) (t : ℝ) :
    vehicleTravelTime N l t = l / vf := by
  have hdiv_nonneg : 0 ≤ l / vf := div_nonneg hl hvf.le
  have hset : {T : ℝ | 0 ≤ T ∧ N 0 t < N l (t + T)} = Set.Ioi (l / vf) := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, hshift, hmono.lt_iff_lt]
    constructor
    · intro h
      linarith [h.2]
    · intro h
      exact ⟨by linarith, by linarith⟩
  rw [vehicleTravelTime_apply, hset, csInf_Ioi]

/-! ### Section 3.1: Corridor Travel Time, Passing Rate, Lax–Hopf Count, and Queuing Area -/

/-- Total corridor travel time $\mathcal{T} = \int_0^T \int_0^l k(x, t)\,dx\,dt$ accumulated over
spatial domain $[0, l]$ and time horizon $[0, T]$. -/
def totalTravelTime (k : ℝ → ℝ → ℝ) (l T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..l, k x t

lemma totalTravelTime_def (k : ℝ → ℝ → ℝ) :
    totalTravelTime k = fun l T ↦ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..l, k x t :=
  rfl

@[simp, grind =]
lemma totalTravelTime_apply (k : ℝ → ℝ → ℝ) (l T : ℝ) :
    totalTravelTime k l T = ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..l, k x t :=
  rfl

/-- Total admitted vehicle volume $\mathcal{Q} = \int_0^T q_0(t)\,dt$ over horizon $[0, T]$. -/
def totalAdmittedFlow (q₀ : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, q₀ t

lemma totalAdmittedFlow_def (q₀ : ℝ → ℝ) :
    totalAdmittedFlow q₀ = fun T ↦ ∫ t in (0 : ℝ)..T, q₀ t :=
  rfl

@[simp, grind =]
lemma totalAdmittedFlow_apply (q₀ : ℝ → ℝ) (T : ℝ) :
    totalAdmittedFlow q₀ T = ∫ t in (0 : ℝ)..T, q₀ t :=
  rfl

/-- Per-vehicle average corridor travel time
$\mathcal{T}_{\mathrm{avg}} = \mathcal{T} / \mathcal{Q}$. -/
def avgCorridorTravelTime (k : ℝ → ℝ → ℝ) (q₀ : ℝ → ℝ) (l T : ℝ) : ℝ :=
  totalTravelTime k l T / totalAdmittedFlow q₀ T

lemma avgCorridorTravelTime_def (k : ℝ → ℝ → ℝ) (q₀ : ℝ → ℝ) :
    avgCorridorTravelTime k q₀ = fun l T ↦ totalTravelTime k l T / totalAdmittedFlow q₀ T :=
  rfl

@[simp, grind =]
lemma avgCorridorTravelTime_apply (k : ℝ → ℝ → ℝ) (q₀ : ℝ → ℝ) (l T : ℝ) :
    avgCorridorTravelTime k q₀ l T = totalTravelTime k l T / totalAdmittedFlow q₀ T :=
  rfl

/-- Total admitted flow equals cumulative upstream arrivals $N_0(T) - N_0(0)$. -/
theorem totalAdmittedFlow_eq_sub {N₀ q₀ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt N₀ (q₀ t) t)
    (hcont : ContinuousOn q₀ (Set.Icc 0 T)) :
    totalAdmittedFlow q₀ T = N₀ T - N₀ 0 := by
  rw [totalAdmittedFlow_apply]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hcont.intervalIntegrable_of_Icc hT)
  rwa [Set.uIcc_of_le hT]

/-- Total corridor travel time equals $\int_0^T (N(0, t) - N(l, t))\,dt$ when $\partial_x N = -k$
along $[0, l]$. -/
theorem totalTravelTime_eq_integral_cumulative_sub {N k : ℝ → ℝ → ℝ} {l T : ℝ}
    (hl : 0 < l) (hT : 0 ≤ T)
    (hN : ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Set.Icc 0 l, HasDerivAt (fun x ↦ N x t) (-k ξ t) ξ)
    (hk : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x ↦ k x t) (Set.Icc 0 l)) :
    totalTravelTime k l T = ∫ t in (0 : ℝ)..T, (N 0 t - N l t) := by
  rw [totalTravelTime_apply]
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le hT]
  intro t ht
  exact integral_density_eq_cumulative_sub hl (hN t ht) (hk t ht)

/-- For fixed positive admitted demand $\mathcal{Q} > 0$, minimizing average corridor travel time is
order-equivalent to minimizing total corridor travel time. -/
theorem avgCorridorTravelTime_le_iff {k₁ k₂ : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {l T : ℝ}
    (hQ : 0 < totalAdmittedFlow q₀ T) :
    avgCorridorTravelTime k₁ q₀ l T ≤ avgCorridorTravelTime k₂ q₀ l T ↔
      totalTravelTime k₁ l T ≤ totalTravelTime k₂ l T := by
  simp only [avgCorridorTravelTime_apply]
  exact div_le_div_iff_of_pos_right hQ

namespace FundamentalDiagram

/-- Concave Legendre–Fenchel conjugate (maximum passing rate)
$f^*(p) = \sup_{k \in [0, k_j]} (Q(k) - k p)$ of a fundamental diagram for observer speed $p$. -/
def passingRate (D : FundamentalDiagram) (p : ℝ) : ℝ :=
  sSup ((fun k ↦ D.flux k - k * p) '' Set.Icc 0 D.jamDensity)

lemma passingRate_def (D : FundamentalDiagram) :
    D.passingRate = fun p ↦ sSup ((fun k ↦ D.flux k - k * p) '' Set.Icc 0 D.jamDensity) :=
  rfl

@[simp, grind =]
lemma passingRate_apply (D : FundamentalDiagram) (p : ℝ) :
    D.passingRate p = sSup ((fun k ↦ D.flux k - k * p) '' Set.Icc 0 D.jamDensity) :=
  rfl

/-- For an admissible fundamental diagram, the image set defining `passingRate p` is bounded
above. -/
theorem IsAdmissible.bddAbove_passingRate_image {D : FundamentalDiagram} (h : D.IsAdmissible)
    (p : ℝ) :
    BddAbove ((fun k ↦ D.flux k - k * p) '' Set.Icc 0 D.jamDensity) := by
  refine ⟨D.flux D.critDensity + D.jamDensity * |p|, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have hflux : D.flux k ≤ D.flux D.critDensity := h.flux_le_flux_critDensity hk
  have hkp : -(D.jamDensity * |p|) ≤ k * p := by
    have habs : |k * p| ≤ D.jamDensity * |p| := by
      rw [abs_mul, abs_of_nonneg hk.1]
      exact mul_le_mul_of_nonneg_right hk.2 (abs_nonneg p)
    linarith [neg_abs_le (k * p)]
  linarith

/-- Fenchel–Young inequality for an admissible fundamental diagram:
$Q(k) - k p \le f^*(p)$ for all $k \in [0, k_j]$. -/
theorem IsAdmissible.flux_sub_mul_le_passingRate {D : FundamentalDiagram} (h : D.IsAdmissible)
    {k : ℝ} (hk : k ∈ Set.Icc 0 D.jamDensity) (p : ℝ) :
    D.flux k - k * p ≤ D.passingRate p := by
  rw [passingRate_apply]
  exact le_csSup (h.bddAbove_passingRate_image p) ⟨k, hk, rfl⟩

/-- Nonnegativity of `passingRate` for any admissible fundamental diagram. -/
theorem IsAdmissible.passingRate_nonneg {D : FundamentalDiagram} (h : D.IsAdmissible) (p : ℝ) :
    0 ≤ D.passingRate p := by
  have h0 := h.flux_sub_mul_le_passingRate ⟨le_rfl, h.jamDensity_pos.le⟩ p
  simpa [h.flux_zero] using h0

/-- Daganzo's variational Lax–Hopf unqueued cumulative vehicle count at $(l, t)$:
$N^+(l, t) = \inf_{t_0 < t} \{ N_0(t_0) + (t - t_0) f^*(l / (t - t_0)) \}$. -/
def laxHopfCount (D : FundamentalDiagram) (N₀ : ℝ → ℝ) (l t : ℝ) : ℝ :=
  sInf ((fun t₀ ↦ N₀ t₀ + (t - t₀) * D.passingRate (l / (t - t₀))) '' Set.Iio t)

lemma laxHopfCount_def (D : FundamentalDiagram) (N₀ : ℝ → ℝ) :
    D.laxHopfCount N₀ =
      fun l t ↦ sInf ((fun t₀ ↦ N₀ t₀ + (t - t₀) * D.passingRate (l / (t - t₀))) '' Set.Iio t) :=
  rfl

@[simp, grind =]
lemma laxHopfCount_apply (D : FundamentalDiagram) (N₀ : ℝ → ℝ) (l t : ℝ) :
    D.laxHopfCount N₀ l t =
      sInf ((fun t₀ ↦ N₀ t₀ + (t - t₀) * D.passingRate (l / (t - t₀))) '' Set.Iio t) :=
  rfl

end FundamentalDiagram

/-- For observer speeds $p \ge v_f$ exceeding the free-flow wave speed, the passing rate of
`triangularDiagram vf w kj` vanishes. -/
theorem triangularDiagram_passingRate_of_ge {vf w kj p : ℝ} (hw : 0 ≤ w) (hkj : 0 ≤ kj)
    (hp : vf ≤ p) :
    (triangularDiagram vf w kj).passingRate p = 0 := by
  rw [FundamentalDiagram.passingRate_apply, triangularDiagram_jamDensity]
  have hmem : (0 : ℝ) ∈ (fun k ↦ (triangularDiagram vf w kj).flux k - k * p) '' Set.Icc 0 kj := by
    refine ⟨0, ⟨le_rfl, hkj⟩, ?_⟩
    dsimp only
    simp only [triangularDiagram_flux, mul_zero, zero_mul, sub_zero]
    exact min_eq_left (mul_nonneg hw hkj)
  have hub : ∀ y ∈ (fun k ↦ (triangularDiagram vf w kj).flux k - k * p) '' Set.Icc 0 kj,
      y ≤ 0 := by
    rintro _ ⟨k, hk, rfl⟩
    simp only [triangularDiagram_flux]
    have hmin : min (vf * k) (w * (kj - k)) ≤ vf * k := min_le_left _ _
    have hkp : vf * k - k * p ≤ 0 := by nlinarith [hk.1]
    linarith
  exact le_antisymm (csSup_le ⟨0, hmem⟩ hub) (le_csSup ⟨0, hub⟩ hmem)

/-- For observer speeds $p \in [-w, v_f]$ between the backward and forward characteristic speeds,
the passing rate of `triangularDiagram vf w kj` equals $w k_j (v_f - p) / (v_f + w)$. -/
theorem triangularDiagram_passingRate_of_mem_Icc {vf w kj p : ℝ} (hvf : 0 < vf) (hw : 0 < w)
    (hkj : 0 ≤ kj) (hp₁ : -w ≤ p) (hp₂ : p ≤ vf) :
    (triangularDiagram vf w kj).passingRate p = w * kj * (vf - p) / (vf + w) := by
  rw [FundamentalDiagram.passingRate_apply, triangularDiagram_jamDensity]
  have hvfw : 0 < vf + w := by linarith
  set kc := w * kj / (vf + w)
  have hkc_mem : kc ∈ Set.Icc 0 kj := by
    refine ⟨div_nonneg (mul_nonneg hw.le hkj) hvfw.le, ?_⟩
    rw [div_le_iff₀ hvfw]
    nlinarith
  have hmem : w * kj * (vf - p) / (vf + w) ∈
      (fun k ↦ (triangularDiagram vf w kj).flux k - k * p) '' Set.Icc 0 kj := by
    refine ⟨kc, hkc_mem, ?_⟩
    have hflux : (triangularDiagram vf w kj).flux kc = vf * kc :=
      triangularDiagram_flux_of_le_critDensity hvf hw le_rfl
    dsimp only
    rw [hflux]
    dsimp only [kc]
    field_simp [hvfw.ne']
  have hub : ∀ y ∈ (fun k ↦ (triangularDiagram vf w kj).flux k - k * p) '' Set.Icc 0 kj,
      y ≤ w * kj * (vf - p) / (vf + w) := by
    rintro _ ⟨k, _, rfl⟩
    simp only [triangularDiagram_flux]
    have hθ₁ : 0 ≤ (w + p) / (vf + w) := div_nonneg (by linarith) hvfw.le
    have hθ₂ : 0 ≤ (vf - p) / (vf + w) := div_nonneg (by linarith) hvfw.le
    have hb₁ : (w + p) / (vf + w) * min (vf * k) (w * (kj - k)) ≤
        (w + p) / (vf + w) * (vf * k) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hθ₁
    have hb₂ : (vf - p) / (vf + w) * min (vf * k) (w * (kj - k)) ≤
        (vf - p) / (vf + w) * (w * (kj - k)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hθ₂
    have hsum_θ : (w + p) / (vf + w) + (vf - p) / (vf + w) = 1 := by
      field_simp [hvfw.ne']
      ring
    have hcomb : min (vf * k) (w * (kj - k)) ≤
        (w + p) / (vf + w) * (vf * k) + (vf - p) / (vf + w) * (w * (kj - k)) := by
      calc
        min (vf * k) (w * (kj - k))
          = ((w + p) / (vf + w) + (vf - p) / (vf + w)) * min (vf * k) (w * (kj - k)) := by
            rw [hsum_θ, one_mul]
        _ = (w + p) / (vf + w) * min (vf * k) (w * (kj - k)) +
              (vf - p) / (vf + w) * min (vf * k) (w * (kj - k)) := by ring
        _ ≤ (w + p) / (vf + w) * (vf * k) + (vf - p) / (vf + w) * (w * (kj - k)) :=
            add_le_add hb₁ hb₂
    have hrhs : (w + p) / (vf + w) * (vf * k) + (vf - p) / (vf + w) * (w * (kj - k)) - k * p =
        w * kj * (vf - p) / (vf + w) := by
      field_simp [hvfw.ne']
      ring
    linarith
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- For observer speeds $p \le -w$ faster backward than the congestion wave speed, the passing rate
of `triangularDiagram vf w kj` equals $-k_j p$. -/
theorem triangularDiagram_passingRate_of_le {vf w kj p : ℝ} (hvf : 0 ≤ vf) (hkj : 0 ≤ kj)
    (hp : p ≤ -w) :
    (triangularDiagram vf w kj).passingRate p = -kj * p := by
  rw [FundamentalDiagram.passingRate_apply, triangularDiagram_jamDensity]
  have hmem : -kj * p ∈
      (fun k ↦ (triangularDiagram vf w kj).flux k - k * p) '' Set.Icc 0 kj := by
    refine ⟨kj, ⟨hkj, le_rfl⟩, ?_⟩
    simp only [triangularDiagram_flux, sub_self, mul_zero]
    rw [min_eq_right (mul_nonneg hvf hkj)]
    ring
  have hub : ∀ y ∈ (fun k ↦ (triangularDiagram vf w kj).flux k - k * p) '' Set.Icc 0 kj,
      y ≤ -kj * p := by
    rintro _ ⟨k, hk, rfl⟩
    simp only [triangularDiagram_flux]
    have hmin : min (vf * k) (w * (kj - k)) ≤ w * (kj - k) := min_le_right _ _
    have hkp : w * (kj - k) - k * p ≤ -kj * p := by
      have hsub : 0 ≤ kj - k := sub_nonneg.mpr hk.2
      have hwp : w + p ≤ 0 := by linarith
      nlinarith
    linarith
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- Complete three-branch formula for the passing-rate function of an admissible triangular
fundamental diagram. -/
theorem triangularDiagram_passingRate_eq {vf w kj : ℝ} (hvf : 0 < vf) (hw : 0 < w)
    (hkj : 0 < kj) (p : ℝ) :
    (triangularDiagram vf w kj).passingRate p =
      if vf ≤ p then 0
      else if -w ≤ p then w * kj * (vf - p) / (vf + w)
      else -kj * p := by
  split_ifs with hp₁ hp₂
  · exact triangularDiagram_passingRate_of_ge hw.le hkj.le hp₁
  · exact triangularDiagram_passingRate_of_mem_Icc hvf hw hkj.le hp₂ (le_of_not_ge hp₁)
  · exact triangularDiagram_passingRate_of_le hvf.le hkj.le (le_of_not_ge hp₂)

/-- On an admissible triangular fundamental diagram over a corridor of length $l > 0$, if the
upstream cumulative count $N_0$ is nondecreasing and its arrival rate never exceeds the corridor
capacity $v_f w k_j / (v_f + w)$, Daganzo's Lax–Hopf formula recovers free-flow translation
$N^+(l, t) = N_0(t - l / v_f)$. -/
theorem triangularDiagram_laxHopfCount_eq_of_freeFlow {vf w kj l : ℝ} {N₀ : ℝ → ℝ}
    (hvf : 0 < vf) (hw : 0 < w) (hkj : 0 < kj) (hl : 0 < l)
    (hN₀ : ∀ t₁ t₂, t₁ ≤ t₂ →
      0 ≤ N₀ t₂ - N₀ t₁ ∧ N₀ t₂ - N₀ t₁ ≤ (vf * w * kj / (vf + w)) * (t₂ - t₁))
    (t : ℝ) :
    (triangularDiagram vf w kj).laxHopfCount N₀ l t = N₀ (t - l / vf) := by
  rw [FundamentalDiagram.laxHopfCount_apply]
  have hD : (triangularDiagram vf w kj).IsAdmissible := triangularDiagram_isAdmissible hvf hw hkj
  have hvfw : 0 < vf + w := by linarith
  set tStar := t - l / vf
  have htStar_lt : tStar < t := by
    dsimp only [tStar]
    linarith [div_pos hl hvf]
  have hmem : N₀ tStar ∈
      (fun t₀ ↦ N₀ t₀ + (t - t₀) * (triangularDiagram vf w kj).passingRate (l / (t - t₀))) ''
        Set.Iio t := by
    refine ⟨tStar, htStar_lt, ?_⟩
    have hdiff : t - tStar = l / vf := by
      dsimp only [tStar]
      ring
    have hdiv : l / (t - tStar) = vf := by
      rw [hdiff]
      field_simp [hl.ne', hvf.ne']
    dsimp only
    rw [hdiv, triangularDiagram_passingRate_of_ge hw.le hkj.le le_rfl, mul_zero, add_zero]
  have hlb : ∀ y ∈
      (fun t₀ ↦ N₀ t₀ + (t - t₀) * (triangularDiagram vf w kj).passingRate (l / (t - t₀))) ''
        Set.Iio t,
      N₀ tStar ≤ y := by
    rintro _ ⟨t₀, ht₀ : t₀ < t, rfl⟩
    have hdt : 0 < t - t₀ := sub_pos.mpr ht₀
    rcases le_total tStar t₀ with hcase | hcase
    · have hmono : 0 ≤ N₀ t₀ - N₀ tStar := (hN₀ tStar t₀ hcase).1
      have hpr : 0 ≤ (triangularDiagram vf w kj).passingRate (l / (t - t₀)) :=
        hD.passingRate_nonneg (l / (t - t₀))
      have hprod : 0 ≤ (t - t₀) * (triangularDiagram vf w kj).passingRate (l / (t - t₀)) :=
        mul_nonneg hdt.le hpr
      linarith
    · have hp_pos : 0 < l / (t - t₀) := div_pos hl hdt
      have hp_le : l / (t - t₀) ≤ vf := by
        rw [div_le_iff₀ hdt]
        have hl_eq : l = vf * (t - tStar) := by
          dsimp only [tStar]
          field_simp [hvf.ne']
          ring
        nlinarith
      have hpr : (triangularDiagram vf w kj).passingRate (l / (t - t₀)) =
          w * kj * (vf - l / (t - t₀)) / (vf + w) :=
        triangularDiagram_passingRate_of_mem_Icc hvf hw hkj.le (by linarith) hp_le
      have hrate : N₀ tStar - N₀ t₀ ≤ (vf * w * kj / (vf + w)) * (tStar - t₀) :=
        (hN₀ t₀ tStar hcase).2
      have halg : (t - t₀) * (w * kj * (vf - l / (t - t₀)) / (vf + w)) =
          (vf * w * kj / (vf + w)) * (tStar - t₀) := by
        dsimp only [tStar]
        field_simp [hdt.ne', hvfw.ne', hvf.ne']
        ring
      dsimp only
      rw [hpr, halg]
      linarith
  exact le_antisymm (csInf_le ⟨N₀ tStar, hlb⟩ hmem) (le_csInf ⟨N₀ tStar, hmem⟩ hlb)

/-- Free-flow Lax–Hopf benchmark on the calibrated 9.3 km Interstate 880N corridor at constant
upstream inflow $5000\text{ veh/h} < 7840\text{ veh/h}$. -/
theorem i880Diagram_laxHopfCount_freeFlow_benchmark :
    i880Diagram.laxHopfCount (fun τ ↦ 5000 * τ) 9.3 1 = 5000 * (1 - 9.3 / 112) := by
  rw [i880Diagram_def]
  refine triangularDiagram_laxHopfCount_eq_of_freeFlow (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ 1
  intro t₁ t₂ ht₁₂
  constructor
  · linarith
  · have hcap : (5000 : ℝ) ≤ 112 * 22.4 * 420 / (112 + 22.4) := by norm_num
    nlinarith

/-- Exact evaluation of the unedited Lax–Hopf display integrand
$N_0(t_0) + f^*(l / (t_0 - t)) \cdot (l / (t - t_0))$ at the free-flow characteristic origin
$t_0 = 1 - 9.3 / 112$ on the calibrated Interstate 880N corridor ($l = 9.3$, $N_0(\tau) = 5000\tau$,
$t = 1$), showing an excess term $420 \cdot 112^2 = 5268480$ over the true free-flow count. -/
theorem i880Diagram_unedited_laxHopf_integrand_eq :
    5000 * (1 - 9.3 / 112) +
        i880Diagram.passingRate (9.3 / ((1 - 9.3 / 112) - 1)) * (9.3 / (1 - (1 - 9.3 / 112))) =
      5000 * (1 - 9.3 / 112) + 420 * 112 ^ 2 := by
  have harg₁ : (9.3 : ℝ) / ((1 - 9.3 / 112) - 1) = -112 := by norm_num
  have harg₂ : (9.3 : ℝ) / (1 - (1 - 9.3 / 112)) = 112 := by norm_num
  rw [harg₁, harg₂, i880Diagram_def,
    triangularDiagram_passingRate_of_le (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Counterexample showing that the unedited integrand
$N_0(t_0) + f^*(l / (t_0 - t)) \cdot (l / (t - t_0))$ on the calibrated Interstate 880N corridor
($l = 9.3$, $N_0(\tau) = 5000\,\tau$, $t = 1$, $t_0 = 1 - 9.3 / 112$) does not equal the free-flow
arrival count $N_0(1 - 9.3 / 112)$. -/
theorem i880Diagram_not_unedited_laxHopf_display :
    5000 * (1 - 9.3 / 112) +
        i880Diagram.passingRate (9.3 / ((1 - 9.3 / 112) - 1)) * (9.3 / (1 - (1 - 9.3 / 112))) ≠
      5000 * (1 - 9.3 / 112) := by
  intro h
  linarith [i880Diagram_unedited_laxHopf_integrand_eq]

/-- Newell $D/D/1$ bottleneck cumulative departure count
$N_{\min}(l, t) = \inf_{s \in [0, t]} \{ N^+(l, s) + q_{\mathrm{bn}} (t - s) \}$ for unqueued
arrival curve `NPlus` and bottleneck service rate `qbn`. -/
def bottleneckQueueCount (NPlus : ℝ → ℝ) (qbn t : ℝ) : ℝ :=
  sInf ((fun s ↦ NPlus s + qbn * (t - s)) '' Set.Icc 0 t)

lemma bottleneckQueueCount_def (NPlus : ℝ → ℝ) :
    bottleneckQueueCount NPlus =
      fun qbn t ↦ sInf ((fun s ↦ NPlus s + qbn * (t - s)) '' Set.Icc 0 t) :=
  rfl

@[simp, grind =]
lemma bottleneckQueueCount_apply (NPlus : ℝ → ℝ) (qbn t : ℝ) :
    bottleneckQueueCount NPlus qbn t = sInf ((fun s ↦ NPlus s + qbn * (t - s)) '' Set.Icc 0 t) :=
  rfl

/-- When unqueued cumulative arrivals satisfy $N^+(t_2) - N^+(t_1) \le q_{\mathrm{bn}} (t_2 - t_1)$
across $[0, t]$, no queue forms at the bottleneck and
`bottleneckQueueCount NPlus qbn t = NPlus t`. -/
theorem bottleneckQueueCount_eq_self_of_rate_le {NPlus : ℝ → ℝ} {qbn t : ℝ} (ht : 0 ≤ t)
    (hrate : ∀ s ∈ Set.Icc 0 t, NPlus t - NPlus s ≤ qbn * (t - s)) :
    bottleneckQueueCount NPlus qbn t = NPlus t := by
  rw [bottleneckQueueCount_apply]
  have hmem : NPlus t ∈ (fun s ↦ NPlus s + qbn * (t - s)) '' Set.Icc 0 t :=
    ⟨t, ⟨ht, le_rfl⟩, by ring⟩
  have hlb : ∀ y ∈ (fun s ↦ NPlus s + qbn * (t - s)) '' Set.Icc 0 t, NPlus t ≤ y := by
    rintro _ ⟨s, hs, rfl⟩
    linarith [hrate s hs]
  exact le_antisymm (csInf_le ⟨NPlus t, hlb⟩ hmem) (le_csInf ⟨NPlus t, hmem⟩ hlb)

/-- Helper identity equating the sum of the vertical integral $\int_0^T N(t)\,dt$ and the
horizontal inverse integral $\int_0^{N_{\mathrm{tot}}} N^{-1}(n)\,dn$ to the bounding rectangle
area $N_{\mathrm{tot}} \cdot T$. -/
private lemma integral_curve_add_integral_inv_eq_mul {N NInv NInv' : ℝ → ℝ} {T Ntot : ℝ}
    (hNtot : 0 ≤ Ntot) (hInv0 : NInv 0 = 0) (hInvT : NInv Ntot = T)
    (hLeftInv : ∀ n ∈ Set.Icc 0 Ntot, N (NInv n) = n)
    (hDeriv : ∀ n ∈ Set.Icc 0 Ntot, HasDerivAt NInv (NInv' n) n)
    (hCont : ContinuousOn NInv' (Set.Icc 0 Ntot))
    (hNonneg : ∀ n ∈ Set.Icc 0 Ntot, 0 ≤ NInv' n) :
    IntervalIntegrable N MeasureTheory.volume 0 T ∧
      (∫ t in (0 : ℝ)..T, N t) + (∫ n in (0 : ℝ)..Ntot, NInv n) = Ntot * T := by
  have huIcc : Set.uIcc 0 Ntot = Set.Icc 0 Ntot := Set.uIcc_of_le hNtot
  have hContInv : ContinuousOn NInv (Set.Icc 0 Ntot) :=
    fun n hn ↦ (hDeriv n hn).continuousAt.continuousWithinAt
  have hContInv_u : ContinuousOn NInv (Set.uIcc 0 Ntot) := by rwa [huIcc]
  have hDeriv_ioo : ∀ n ∈ Set.Ioo (min 0 Ntot) (max 0 Ntot), HasDerivAt NInv (NInv' n) n := by
    rw [min_eq_left hNtot, max_eq_right hNtot]
    exact fun n hn ↦ hDeriv n (Set.Ioo_subset_Icc_self hn)
  have hNonneg_ioo : ∀ n ∈ Set.Ioo (min 0 Ntot) (max 0 Ntot), 0 ≤ NInv' n := by
    rw [min_eq_left hNtot, max_eq_right hNtot]
    exact fun n hn ↦ hNonneg n (Set.Ioo_subset_Icc_self hn)
  have hInt_mul : IntervalIntegrable (fun n ↦ n * NInv' n) MeasureTheory.volume 0 Ntot :=
    (continuousOn_id.mul hCont).intervalIntegrable_of_Icc hNtot
  have hInt_comp : IntervalIntegrable (fun n ↦ (N ∘ NInv) n * NInv' n)
      MeasureTheory.volume 0 Ntot := by
    refine hInt_mul.congr ?_
    rw [Set.uIoc_of_le hNtot]
    intro n hn
    simp only [Function.comp_apply, hLeftInv n (Set.Ioc_subset_Icc_self hn)]
  have hInt_N : IntervalIntegrable N MeasureTheory.volume 0 T := by
    have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (g := N) hContInv_u hDeriv_ioo hNonneg_ioo
    rw [hInv0, hInvT] at hiff
    exact hiff.mp hInt_comp
  have hSub : (∫ t in (0 : ℝ)..T, N t) = ∫ n in (0 : ℝ)..Ntot, n * NInv' n := by
    have hchg := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := N) hContInv_u hDeriv_ioo hNonneg_ioo
    rw [hInv0, hInvT] at hchg
    rw [← hchg]
    refine intervalIntegral.integral_congr ?_
    rw [huIcc]
    intro n hn
    simp only [Function.comp_apply, hLeftInv n hn]
  have hProdDeriv : ∀ n ∈ Set.uIcc 0 Ntot,
      HasDerivAt (fun x ↦ x * NInv x) (NInv n + n * NInv' n) n := by
    rw [huIcc]
    intro n hn
    have hmul : HasDerivAt (fun x ↦ x * NInv x) (1 * NInv n + n * NInv' n) n :=
      (hasDerivAt_id' n).mul (hDeriv n hn)
    simpa only [one_mul] using hmul
  have hInt_Inv : IntervalIntegrable NInv MeasureTheory.volume 0 Ntot :=
    hContInv.intervalIntegrable_of_Icc hNtot
  have hFTC : (∫ n in (0 : ℝ)..Ntot, (NInv n + n * NInv' n)) = Ntot * T := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hProdDeriv (hInt_Inv.add hInt_mul)
    rw [hInvT] at h
    linarith
  rw [intervalIntegral.integral_add hInt_Inv hInt_mul] at hFTC
  refine ⟨hInt_N, ?_⟩
  linarith

/-- Horizontal–vertical cumulative-count travel-time area identity: for cumulative arrival and
departure curves $N_0, N_l$ over $[0, T]$ with inverse arrival/departure time curves
$N_0^{-1}, N_l^{-1}$ mapping $[0, N_{\mathrm{tot}}]$ onto $[0, T]$, the vertical vehicle-hour
integral $\int_0^T (N_0(t) - N_l(t))\,dt$ equals the horizontal travel-time integral
$\int_0^{N_{\mathrm{tot}}} (N_l^{-1}(n) - N_0^{-1}(n))\,dn$. -/
theorem integral_cumulative_sub_eq_integral_inv_sub {N₀ Nₗ N₀Inv NₗInv N₀Inv' NₗInv' : ℝ → ℝ}
    {T Ntot : ℝ} (hNtot : 0 ≤ Ntot)
    (h₀0 : N₀Inv 0 = 0) (h₀T : N₀Inv Ntot = T)
    (hₗ0 : NₗInv 0 = 0) (hₗT : NₗInv Ntot = T)
    (h₀Left : ∀ n ∈ Set.Icc 0 Ntot, N₀ (N₀Inv n) = n)
    (hₗLeft : ∀ n ∈ Set.Icc 0 Ntot, Nₗ (NₗInv n) = n)
    (h₀Deriv : ∀ n ∈ Set.Icc 0 Ntot, HasDerivAt N₀Inv (N₀Inv' n) n)
    (hₗDeriv : ∀ n ∈ Set.Icc 0 Ntot, HasDerivAt NₗInv (NₗInv' n) n)
    (h₀Cont : ContinuousOn N₀Inv' (Set.Icc 0 Ntot))
    (hₗCont : ContinuousOn NₗInv' (Set.Icc 0 Ntot))
    (h₀Nonneg : ∀ n ∈ Set.Icc 0 Ntot, 0 ≤ N₀Inv' n)
    (hₗNonneg : ∀ n ∈ Set.Icc 0 Ntot, 0 ≤ NₗInv' n) :
    ∫ t in (0 : ℝ)..T, (N₀ t - Nₗ t) = ∫ n in (0 : ℝ)..Ntot, (NₗInv n - N₀Inv n) := by
  obtain ⟨hIntN₀, hEq₀⟩ := integral_curve_add_integral_inv_eq_mul hNtot h₀0 h₀T h₀Left
    h₀Deriv h₀Cont h₀Nonneg
  obtain ⟨hIntNₗ, hEqₗ⟩ := integral_curve_add_integral_inv_eq_mul hNtot hₗ0 hₗT hₗLeft
    hₗDeriv hₗCont hₗNonneg
  have hContInv₀ : ContinuousOn N₀Inv (Set.Icc 0 Ntot) :=
    fun n hn ↦ (h₀Deriv n hn).continuousAt.continuousWithinAt
  have hContInvₗ : ContinuousOn NₗInv (Set.Icc 0 Ntot) :=
    fun n hn ↦ (hₗDeriv n hn).continuousAt.continuousWithinAt
  have hIntInv₀ : IntervalIntegrable N₀Inv MeasureTheory.volume 0 Ntot :=
    hContInv₀.intervalIntegrable_of_Icc hNtot
  have hIntInvₗ : IntervalIntegrable NₗInv MeasureTheory.volume 0 Ntot :=
    hContInvₗ.intervalIntegrable_of_Icc hNtot
  rw [intervalIntegral.integral_sub hIntN₀ hIntNₗ,
    intervalIntegral.integral_sub hIntInvₗ hIntInv₀]
  linarith

/-- Witness to the Section 2 typographical gap in `\label{eq:phen_cd}` on the calibrated
Interstate 880N fundamental diagram: upstream bottleneck approach density $k(l^-, t) = 60$ has
demand $d(l^-, t) = 6720 \le 7840 = s(0^+, t)$ at critical entry density $k(0^+, t) = 70$, yet
exceeds congested downstream supply $s(140) = 6272$, so both printed conditions hold with
distinct values ($6720 \ne 5616$). -/
theorem capacityDropFlux_unedited_gap_witness :
    let dUp := i880Diagram.demand 60
    let sUp := i880Diagram.supply 70
    let sDown := i880Diagram.supply 140
    dUp ≤ sUp ∧ sDown < dUp ∧
      dUp ≠ min sDown (droppedCapacity 6240 (1 / 10)) ∧
      capacityDropFlux dUp sDown 6240 (1 / 10) = min sDown (droppedCapacity 6240 (1 / 10)) := by
  have hd : i880Diagram.demand 60 = 6720 := by
    rw [FundamentalDiagram.demand_apply, i880Diagram_critDensity, min_eq_left (by norm_num),
      i880Diagram_def, triangularDiagram_flux]
    norm_num
  have hsup : i880Diagram.supply 70 = 7840 := by
    rw [FundamentalDiagram.supply_apply, i880Diagram_critDensity, max_self,
      i880Diagram_def, triangularDiagram_flux]
    norm_num
  have hsdown : i880Diagram.supply 140 = 6272 := by
    rw [FundamentalDiagram.supply_apply, i880Diagram_critDensity, max_eq_left (by norm_num),
      i880Diagram_def, triangularDiagram_flux]
    norm_num
  dsimp only
  rw [hd, hsup, hsdown, droppedCapacity_apply]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [capacityDropFlux_of_lt (by norm_num), droppedCapacity_apply]

/-- Average corridor travel time formula expressed via the horizontal
cumulative-count inverse integral normalized by total admitted arrivals $N(0, T) - N(0, 0)$. -/
theorem avgCorridorTravelTime_eq_integral_inv_sub_div
    {N k q₀ : ℝ → ℝ → ℝ} {N₀Inv NₗInv N₀Inv' NₗInv' : ℝ → ℝ} {l T : ℝ}
    (hl : 0 < l) (hT : 0 ≤ T)
    (hN₀_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (N 0) (q₀ 0 t) t)
    (hq₀_cont : ContinuousOn (q₀ 0) (Set.Icc 0 T))
    (hNk : ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Set.Icc 0 l, HasDerivAt (fun x ↦ N x t) (-k ξ t) ξ)
    (hk_cont : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x ↦ k x t) (Set.Icc 0 l))
    (hNtot : 0 ≤ N 0 T - N 0 0)
    (h₀0 : N₀Inv 0 = 0) (h₀T : N₀Inv (N 0 T - N 0 0) = T)
    (hₗ0 : NₗInv 0 = 0) (hₗT : NₗInv (N 0 T - N 0 0) = T)
    (h₀Left : ∀ n ∈ Set.Icc 0 (N 0 T - N 0 0), N 0 (N₀Inv n) = n)
    (hₗLeft : ∀ n ∈ Set.Icc 0 (N 0 T - N 0 0), N l (NₗInv n) = n)
    (h₀Deriv : ∀ n ∈ Set.Icc 0 (N 0 T - N 0 0), HasDerivAt N₀Inv (N₀Inv' n) n)
    (hₗDeriv : ∀ n ∈ Set.Icc 0 (N 0 T - N 0 0), HasDerivAt NₗInv (NₗInv' n) n)
    (h₀Cont : ContinuousOn N₀Inv' (Set.Icc 0 (N 0 T - N 0 0)))
    (hₗCont : ContinuousOn NₗInv' (Set.Icc 0 (N 0 T - N 0 0)))
    (h₀Nonneg : ∀ n ∈ Set.Icc 0 (N 0 T - N 0 0), 0 ≤ N₀Inv' n)
    (hₗNonneg : ∀ n ∈ Set.Icc 0 (N 0 T - N 0 0), 0 ≤ NₗInv' n) :
    avgCorridorTravelTime k (q₀ 0) l T =
      (∫ n in (0 : ℝ)..(N 0 T - N 0 0), (NₗInv n - N₀Inv n)) / (N 0 T - N 0 0) := by
  rw [avgCorridorTravelTime_apply, totalTravelTime_eq_integral_cumulative_sub hl hT hNk hk_cont,
    totalAdmittedFlow_eq_sub hT hN₀_deriv hq₀_cont,
    integral_cumulative_sub_eq_integral_inv_sub hNtot h₀0 h₀T hₗ0 hₗT h₀Left hₗLeft
      h₀Deriv hₗDeriv h₀Cont hₗCont h₀Nonneg hₗNonneg]

/-- Specialization of `avgCorridorTravelTime_eq_integral_inv_sub_div` when initial cumulative
count vanishes ($N(0, 0) = 0$), recovering $\mathcal{T}_{\min,\mathrm{avg}} =
\frac{1}{N(0, T)} \int_0^{N(0, T)} (N_l^{-1}(n) - N_0^{-1}(n))\,dn$. -/
theorem avgCorridorTravelTime_eq_integral_inv_sub_div_of_zero
    {N k q₀ : ℝ → ℝ → ℝ} {N₀Inv NₗInv N₀Inv' NₗInv' : ℝ → ℝ} {l T : ℝ}
    (hl : 0 < l) (hT : 0 ≤ T) (hN00 : N 0 0 = 0)
    (hN₀_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (N 0) (q₀ 0 t) t)
    (hq₀_cont : ContinuousOn (q₀ 0) (Set.Icc 0 T))
    (hNk : ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Set.Icc 0 l, HasDerivAt (fun x ↦ N x t) (-k ξ t) ξ)
    (hk_cont : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x ↦ k x t) (Set.Icc 0 l))
    (hNtot : 0 ≤ N 0 T)
    (h₀0 : N₀Inv 0 = 0) (h₀T : N₀Inv (N 0 T) = T)
    (hₗ0 : NₗInv 0 = 0) (hₗT : NₗInv (N 0 T) = T)
    (h₀Left : ∀ n ∈ Set.Icc 0 (N 0 T), N 0 (N₀Inv n) = n)
    (hₗLeft : ∀ n ∈ Set.Icc 0 (N 0 T), N l (NₗInv n) = n)
    (h₀Deriv : ∀ n ∈ Set.Icc 0 (N 0 T), HasDerivAt N₀Inv (N₀Inv' n) n)
    (hₗDeriv : ∀ n ∈ Set.Icc 0 (N 0 T), HasDerivAt NₗInv (NₗInv' n) n)
    (h₀Cont : ContinuousOn N₀Inv' (Set.Icc 0 (N 0 T)))
    (hₗCont : ContinuousOn NₗInv' (Set.Icc 0 (N 0 T)))
    (h₀Nonneg : ∀ n ∈ Set.Icc 0 (N 0 T), 0 ≤ N₀Inv' n)
    (hₗNonneg : ∀ n ∈ Set.Icc 0 (N 0 T), 0 ≤ NₗInv' n) :
    avgCorridorTravelTime k (q₀ 0) l T =
      (∫ n in (0 : ℝ)..(N 0 T), (NₗInv n - N₀Inv n)) / N 0 T := by
  have hsub : N 0 T - N 0 0 = N 0 T := by rw [hN00, sub_zero]
  simpa only [hsub] using avgCorridorTravelTime_eq_integral_inv_sub_div hl hT hN₀_deriv hq₀_cont
    hNk hk_cont (by rwa [hsub]) h₀0 (by rwa [hsub]) hₗ0 (by rwa [hsub])
    (by rwa [hsub]) (by rwa [hsub]) (by rwa [hsub]) (by rwa [hsub])
    (by rwa [hsub]) (by rwa [hsub]) (by rwa [hsub]) (by rwa [hsub])

end Papers.arxiv_2505_08059
end
end
