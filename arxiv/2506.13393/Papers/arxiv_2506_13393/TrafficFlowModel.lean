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

public import Papers.arxiv_2506_13393.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.NumericalAnalysis.FiniteVolume.GodunovFlux

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Bounded-Acceleration Traffic Flow Model (Section 2)

Formalizes Section 2 of Hammerl, Seshadri, Rasmussen, and Nielsen (arXiv:2506.13393v1):
* Integral and differential vehicle conservation laws (`\label{eq:integralconservation}`,
  `\label{eq:conservation}`, `integral_dt_density_eq_neg_flow_diff`,
  `deriv_integral_density_eq_neg_flow_diff`) and equivalence between the LWR state law
  (`\label{eq:fundamental}`) and the quasilinear LWR transport PDE (`\label{eq:differentiallwr}`,
  `lwr_pointwise_conservation_iff_quasilinear`, `lwr_conservation_iff_quasilinear`).
* Lebacque's demand-supply minimum entropy flux (`\label{eq:dem}`, `\label{eq:sup}`), equilibrium
  consistency, monotonicity/antitonicity, and exact equivalence with Godunov's Riemann numerical
  flux `NumericalAnalysis.FiniteVolume.godunovFlux` for unimodal fundamental diagrams.
* Convective vehicle acceleration along trajectories (`\label{equation:ba}`) and the BA-phase
  hyperbolic conservation system with relaxation (`\label{eq:conservative}`), its upper-triangular
  flux Jacobian `baFluxJacobian`, characteristic polynomial $(X - V)^2$, and repeated characteristic
  eigenvalue $\lambda_1 = \lambda_2 = V$.
* Virtual leader-follower Taylor asymptotics (Lemma 1, `\label{eq:L1.1}`–`\label{eq:L1.3}`),
  density and flow rate-of-change identities (Lemma 2, `\label{eq:kdot}`, `\label{eq:qdot}`,
  `\label{eq:L2}`), and straight-line $(k, q)$-plane trajectories (Theorem 1,
  `\label{theorem:qklinearity}`).
* Backward propagation velocity of the acceleration wave, stationary detector flow evolution across
  an EQ-to-BA phase transition (Theorem 2, `\label{theroem:statobs}`), and the linear $(k, q)$
  stationary detector relation with slope $-r$ (Corollary 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_13393

open Filter Topology MeasureTheory Set Asymptotics

/-! ### 2.1 Integral and Differential Conservation Laws and LWR Transport Equivalence -/

/-- If density $k(x, t)$ and flow $q(x, t)$ satisfy the pointwise differential conservation law
$\frac{\partial k}{\partial t}(x, t) + \frac{\partial q}{\partial x}(x, t) = 0$ on the segment
between $x_1$ and $x_2$, and $x \mapsto q(x, t)$ is differentiable on that segment with
interval-integrable spatial derivative, then the integral of $\frac{\partial k}{\partial t}(x, t)$
over $[x_1, x_2]$ equals the net outflow $-(q(x_2, t) - q(x_1, t))$
(`\label{eq:integralconservation}`, `\label{eq:conservation}`). -/
theorem integral_dt_density_eq_neg_flow_diff {k q : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ}
    (hq_diff : ∀ x ∈ uIcc x₁ x₂, DifferentiableAt ℝ (fun y ↦ q y t) x)
    (hq_int : IntervalIntegrable (fun x ↦ deriv (fun y ↦ q y t) x) volume x₁ x₂)
    (hcons : ∀ x ∈ uIcc x₁ x₂, deriv (fun s ↦ k x s) t + deriv (fun y ↦ q y t) x = 0) :
    ∫ x in x₁..x₂, deriv (fun s ↦ k x s) t = -(q x₂ t - q x₁ t) := by
  have hcongr : ∫ x in x₁..x₂, deriv (fun s ↦ k x s) t =
      ∫ x in x₁..x₂, -deriv (fun y ↦ q y t) x :=
    intervalIntegral.integral_congr fun x hx ↦ by linarith [hcons x hx]
  rw [hcongr, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ (hq_diff x hx).hasDerivAt) hq_int]

/-- When differentiation under the spatial integral sign holds for the total vehicle count
$s \mapsto \int_{x_1}^{x_2} k(x, s)\,dx$, the differential conservation law implies the integral
conservation law $\frac{d}{dt} \int_{x_1}^{x_2} k(x, t)\,dx = -(q(x_2, t) - q(x_1, t))$
(`\label{eq:integralconservation}`). -/
theorem deriv_integral_density_eq_neg_flow_diff {k q : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ}
    (hk_leibniz : HasDerivAt (fun s ↦ ∫ x in x₁..x₂, k x s)
      (∫ x in x₁..x₂, deriv (fun s ↦ k x s) t) t)
    (hq_diff : ∀ x ∈ uIcc x₁ x₂, DifferentiableAt ℝ (fun y ↦ q y t) x)
    (hq_int : IntervalIntegrable (fun x ↦ deriv (fun y ↦ q y t) x) volume x₁ x₂)
    (hcons : ∀ x ∈ uIcc x₁ x₂, deriv (fun s ↦ k x s) t + deriv (fun y ↦ q y t) x = 0) :
    deriv (fun s ↦ ∫ x in x₁..x₂, k x s) t = -(q x₂ t - q x₁ t) := by
  rw [hk_leibniz.deriv, integral_dt_density_eq_neg_flow_diff hq_diff hq_int hcons]

/-- Conversely, if the integral conservation balance
$\int_{x_1}^{x} \frac{\partial k}{\partial t}(y, t)\,dy = -(q(x, t) - q(x_1, t))$ holds for all
$x \in \mathbb{R}$, with continuous $y \mapsto \frac{\partial k}{\partial t}(y, t)$ and
differentiable $y \mapsto q(y, t)$, then differentiating with respect to the upper endpoint yields
the pointwise conservation law $\frac{\partial k}{\partial t}(x, t) +
\frac{\partial q}{\partial x}(x, t) = 0$ (`\label{eq:integralconservation}`,
`\label{eq:conservation}`, lines 147–151). -/
theorem deriv_conservation_of_integral_conservation {k q : ℝ → ℝ → ℝ} {x₁ x t : ℝ}
    (hkt_cont : Continuous fun y ↦ deriv (fun s ↦ k y s) t)
    (hq_diff : DifferentiableAt ℝ (fun y ↦ q y t) x)
    (hint : ∀ y, ∫ z in x₁..y, deriv (fun s ↦ k z s) t = -(q y t - q x₁ t)) :
    deriv (fun s ↦ k x s) t + deriv (fun y ↦ q y t) x = 0 := by
  have hL : HasDerivAt (fun y ↦ ∫ z in x₁..y, deriv (fun s ↦ k z s) t)
      (deriv (fun s ↦ k x s) t) x :=
    intervalIntegral.integral_hasDerivAt_right (hkt_cont.intervalIntegrable x₁ x)
      (hkt_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hkt_cont.continuousAt
  have hR : HasDerivAt (fun y ↦ -(q y t - q x₁ t)) (-deriv (fun y ↦ q y t) x) x :=
    (hq_diff.hasDerivAt.sub_const (q x₁ t)).neg
  have heq : deriv (fun s ↦ k x s) t = -deriv (fun y ↦ q y t) x :=
    (hL.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hint y).symm)).unique hR
  linarith

/-- Under the LWR fundamental state relationship $q(x, t) = Q(k(x, t))$
(`\label{eq:fundamental}`), the spatial flow derivative satisfies the chain rule
$\frac{\partial q}{\partial x}(x, t) = Q'(k(x, t)) \frac{\partial k}{\partial x}(x, t)$, so the
pointwise conservation law (`\label{eq:conservation}`) is equivalent to the quasilinear LWR
equation $\frac{\partial k}{\partial t} + \frac{dQ}{dk} \frac{\partial k}{\partial x} = 0$
(`\label{eq:differentiallwr}`). -/
theorem lwr_pointwise_conservation_iff_quasilinear {Q : ℝ → ℝ} {k q : ℝ → ℝ → ℝ} {x t : ℝ}
    (hfund : ∀ y, q y t = Q (k y t)) (hQ : DifferentiableAt ℝ Q (k x t))
    (hkx : DifferentiableAt ℝ (fun y ↦ k y t) x) :
    deriv (fun s ↦ k x s) t + deriv (fun y ↦ q y t) x = 0 ↔
      deriv (fun s ↦ k x s) t + deriv Q (k x t) * deriv (fun y ↦ k y t) x = 0 := by
  have hcomp : HasDerivAt (fun y ↦ Q (k y t)) (deriv Q (k x t) * deriv (fun y ↦ k y t) x) x :=
    hQ.hasDerivAt.comp x hkx.hasDerivAt
  rw [show (fun y ↦ q y t) = fun y ↦ Q (k y t) from funext hfund, hcomp.deriv]

/-- Global equivalence between the classical LWR conservation law
`TauCeti.PDE.IsClassicalConservationSolution Q I Ω` and the quasilinear LWR transport equation
`TauCeti.PDE.IsQuasilinearTransportSolution Q I Ω` (`\label{eq:conservation}`,
`\label{eq:fundamental}`, `\label{eq:differentiallwr}`). -/
theorem lwr_conservation_iff_quasilinear {Q : ℝ → ℝ} {I Ω : Set ℝ} {k : ℝ → ℝ → ℝ}
    (hQ : Differentiable ℝ Q)
    (hkx : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ k y t) x) :
    TauCeti.PDE.IsClassicalConservationSolution Q I Ω (fun p ↦ k p.2 p.1) ↔
      TauCeti.PDE.IsQuasilinearTransportSolution Q I Ω (fun p ↦ k p.2 p.1) :=
  TauCeti.PDE.isClassicalConservationSolution_iff_isQuasilinearTransportSolution hQ hkx

/-! ### 2.2 Lebacque Demand-Supply Entropy Flux and Godunov Flux Equivalence -/

/-- Consistency of Lebacque's demand-supply entropy flux on homogeneous states: when
$Q(\kappa) \le Q_{\max}$, $\min(D(\kappa), S(\kappa)) = Q(\kappa)$. -/
theorem entropyFlux_self (Q : ℝ → ℝ) (kCrit Qmax κ : ℝ) (hQ : Q κ ≤ Qmax) :
    entropyFlux (trafficDemand Q kCrit Qmax) (trafficSupply Q kCrit Qmax) κ κ = Q κ := by
  rw [entropyFlux_apply]
  by_cases h : κ ≤ kCrit
  · rw [trafficDemand_of_le Q h, trafficSupply_of_le Q h, min_eq_left hQ]
  · rw [trafficDemand_of_gt Q (not_le.mp h), trafficSupply_of_gt Q (not_le.mp h), min_eq_right hQ]

/-- If the fundamental diagram $Q$ is non-decreasing on $(-\infty, k_{\mathrm{crit}}]$ with
$Q(k_{\mathrm{crit}}) = Q_{\max}$, then the traffic demand function
`trafficDemand Q kCrit Qmax` (`\label{eq:dem}`) is monotone non-decreasing on $\mathbb{R}$. -/
theorem monotone_trafficDemand {Q : ℝ → ℝ} {kCrit Qmax : ℝ}
    (hmono : MonotoneOn Q (Iic kCrit)) (hmax : Q kCrit = Qmax) :
    Monotone (trafficDemand Q kCrit Qmax) := by
  intro a b hab
  by_cases hb : b ≤ kCrit
  · rw [trafficDemand_of_le Q (hab.trans hb), trafficDemand_of_le Q hb]
    exact hmono (hab.trans hb) hb hab
  · rw [trafficDemand_of_gt Q (not_le.mp hb)]
    by_cases ha : a ≤ kCrit
    · rw [trafficDemand_of_le Q ha, ← hmax]; exact hmono ha le_rfl ha
    · rw [trafficDemand_of_gt Q (not_le.mp ha)]

/-- If the fundamental diagram $Q$ is non-increasing on $[k_{\mathrm{crit}}, \infty)$ with
$Q(k_{\mathrm{crit}}) = Q_{\max}$, then the traffic supply function
`trafficSupply Q kCrit Qmax` (`\label{eq:sup}`) is antitone non-increasing on $\mathbb{R}$. -/
theorem antitone_trafficSupply {Q : ℝ → ℝ} {kCrit Qmax : ℝ}
    (hanti : AntitoneOn Q (Ici kCrit)) (hmax : Q kCrit = Qmax) :
    Antitone (trafficSupply Q kCrit Qmax) := by
  intro a b hab
  by_cases ha : kCrit < a
  · rw [trafficSupply_of_gt Q ha, trafficSupply_of_gt Q (ha.trans_le hab)]
    exact hanti ha.le (ha.trans_le hab).le hab
  · rw [trafficSupply_of_le Q (not_lt.mp ha)]
    by_cases hb : kCrit < b
    · rw [trafficSupply_of_gt Q hb, ← hmax]; exact hanti le_rfl hb.le hb.le
    · rw [trafficSupply_of_le Q (not_lt.mp hb)]

private lemma le_Qmax_of_unimodal {Q : ℝ → ℝ} {kCrit Qmax : ℝ}
    (hmono : MonotoneOn Q (Iic kCrit)) (hanti : AntitoneOn Q (Ici kCrit))
    (hmax : Q kCrit = Qmax) (κ : ℝ) : Q κ ≤ Qmax := by
  rw [← hmax]
  rcases le_total κ kCrit with h | h
  · exact hmono h le_rfl h
  · exact hanti le_rfl h h

/-- **Lebacque Demand-Supply Flux Equals Godunov's Exact Riemann Numerical Flux**:
for any unimodal fundamental diagram $Q$ that is non-decreasing on $(-\infty, k_{\mathrm{crit}}]$
and non-increasing on $[k_{\mathrm{crit}}, \infty)$ with maximum $Q(k_{\mathrm{crit}}) = Q_{\max}$,
Lebacque's demand-supply minimum entropy flux $\min(D(\kappa_-), S(\kappa_+))$ coincides
identically with Godunov's variational numerical flux
`NumericalAnalysis.FiniteVolume.godunovFlux Q κMinus κPlus`. -/
theorem entropyFlux_eq_godunovFlux {Q : ℝ → ℝ} {kCrit Qmax : ℝ}
    (hmono : MonotoneOn Q (Iic kCrit)) (hanti : AntitoneOn Q (Ici kCrit))
    (hmax : Q kCrit = Qmax) (κMinus κPlus : ℝ) :
    entropyFlux (trafficDemand Q kCrit Qmax) (trafficSupply Q kCrit Qmax) κMinus κPlus =
      NumericalAnalysis.FiniteVolume.godunovFlux Q κMinus κPlus := by
  rw [entropyFlux_apply]; symm
  by_cases hle : κMinus ≤ κPlus
  · rw [NumericalAnalysis.FiniteVolume.godunovFlux_of_le Q hle]
    by_cases hPlus : κPlus ≤ kCrit
    · have hMinus : κMinus ≤ kCrit := hle.trans hPlus
      rw [trafficDemand_of_le Q hMinus, trafficSupply_of_le Q hPlus,
        min_eq_left (le_Qmax_of_unimodal hmono hanti hmax κMinus)]
      refine IsLeast.csInf_eq ⟨⟨κMinus, left_mem_Icc.mpr hle, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩; exact hmono hMinus (hx.2.trans hPlus) hx.1
    · have hPlus' : kCrit < κPlus := not_le.mp hPlus
      rw [trafficSupply_of_gt Q hPlus']
      by_cases hMinus : κMinus ≤ kCrit
      · rw [trafficDemand_of_le Q hMinus]
        refine IsLeast.csInf_eq ⟨?_, ?_⟩
        · rcases le_total (Q κMinus) (Q κPlus) with hQ | hQ
          · exact ⟨κMinus, left_mem_Icc.mpr hle, (min_eq_left hQ).symm⟩
          · exact ⟨κPlus, right_mem_Icc.mpr hle, (min_eq_right hQ).symm⟩
        · rintro _ ⟨x, hx, rfl⟩
          rcases le_total x kCrit with hxC | hxC
          · exact (min_le_left _ _).trans (hmono hMinus hxC hx.1)
          · exact (min_le_right _ _).trans (hanti hxC hPlus'.le hx.2)
      · have hMinus' : kCrit < κMinus := not_le.mp hMinus
        rw [trafficDemand_of_gt Q hMinus',
          min_eq_right (le_Qmax_of_unimodal hmono hanti hmax κPlus)]
        refine IsLeast.csInf_eq ⟨⟨κPlus, right_mem_Icc.mpr hle, rfl⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩; exact hanti (hMinus'.le.trans hx.1) hPlus'.le hx.2
  · have hgt : κPlus < κMinus := not_le.mp hle
    rw [NumericalAnalysis.FiniteVolume.godunovFlux_of_lt Q hgt]
    by_cases hMinus : κMinus ≤ kCrit
    · have hPlus : κPlus ≤ kCrit := hgt.le.trans hMinus
      rw [trafficDemand_of_le Q hMinus, trafficSupply_of_le Q hPlus,
        min_eq_left (le_Qmax_of_unimodal hmono hanti hmax κMinus)]
      refine IsGreatest.csSup_eq ⟨⟨κMinus, right_mem_Icc.mpr hgt.le, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩; exact hmono (hx.2.trans hMinus) hMinus hx.2
    · have hMinus' : kCrit < κMinus := not_le.mp hMinus
      rw [trafficDemand_of_gt Q hMinus']
      by_cases hPlus : κPlus ≤ kCrit
      · rw [trafficSupply_of_le Q hPlus, min_self]
        refine IsGreatest.csSup_eq ⟨⟨kCrit, ⟨hPlus, hMinus'.le⟩, hmax⟩, ?_⟩
        rintro _ ⟨x, _, rfl⟩; exact le_Qmax_of_unimodal hmono hanti hmax x
      · have hPlus' : kCrit < κPlus := not_le.mp hPlus
        rw [trafficSupply_of_gt Q hPlus',
          min_eq_right (le_Qmax_of_unimodal hmono hanti hmax κPlus)]
        refine IsGreatest.csSup_eq ⟨⟨κPlus, left_mem_Icc.mpr hgt.le, rfl⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩; exact hanti hPlus'.le (hPlus'.le.trans hx.1) hx.1

/-- Lebacque's entropy flux is monotone non-decreasing in the upstream density $\kappa_-$. -/
theorem entropyFlux_mono_left {Q : ℝ → ℝ} {kCrit Qmax : ℝ}
    (hmono : MonotoneOn Q (Iic kCrit)) (hmax : Q kCrit = Qmax) (κPlus : ℝ) :
    Monotone fun κMinus ↦
      entropyFlux (trafficDemand Q kCrit Qmax) (trafficSupply Q kCrit Qmax) κMinus κPlus := by
  intro a b hab; simp only [entropyFlux_apply]
  exact min_le_min_right _ (monotone_trafficDemand hmono hmax hab)

/-- Lebacque's entropy flux is antitone non-increasing in the downstream density $\kappa_+$. -/
theorem entropyFlux_anti_right {Q : ℝ → ℝ} {kCrit Qmax : ℝ}
    (hanti : AntitoneOn Q (Ici kCrit)) (hmax : Q kCrit = Qmax) (κMinus : ℝ) :
    Antitone fun κPlus ↦
      entropyFlux (trafficDemand Q kCrit Qmax) (trafficSupply Q kCrit Qmax) κMinus κPlus := by
  intro a b hab; simp only [entropyFlux_apply]
  exact min_le_min_left _ (antitone_trafficSupply hanti hmax hab)

/-! ### 2.3 Convective Acceleration and BA-Phase Hyperbolic Relaxation System -/

/-- **Convective Acceleration Chain Rule**: along any vehicle trajectory $x : \mathbb{R} \to
\mathbb{R}$ satisfying $\dot{x}(t) = v(x(t), t)$ for a jointly differentiable velocity field
$(y, s) \mapsto v(y, s)$, the material acceleration $\frac{d}{dt} v(x(t), t)$ equals
`convectiveAccel v (x t) t` (`\label{equation:ba}`). -/
theorem hasDerivAt_velocity_along_trajectory {v : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ v p.1 p.2) (x t, t))
    (hx : HasDerivAt x (v (x t) t) t) :
    HasDerivAt (fun s ↦ v (x s) s) (convectiveAccel v (x t) t) t := by
  let u : ℝ × ℝ → ℝ := fun p ↦ v p.1 p.2
  have hcurve0 : HasDerivAt (fun s : ℝ ↦ (x s, s)) (v (x t) t, (1 : ℝ)) t :=
    hx.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s ↦ v (x s) s) (fderiv ℝ u (x t, t) (v (x t) t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x s, s)) t hv.hasFDerivAt hcurve0
  have h1 : HasDerivAt (fun y ↦ v y t) (fderiv ℝ u (x t, t) (1, 0)) (x t) := by
    have hcurve : HasDerivAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) (x t) :=
      (hasDerivAt_id (x t)).prodMk (hasDerivAt_const (x t) t)
    exact HasFDerivAt.comp_hasDerivAt (x t) hv.hasFDerivAt hcurve
  have h2 : HasDerivAt (fun s ↦ v (x t) s) (fderiv ℝ u (x t, t) (0, 1)) t := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ (x t, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t (x t)).prodMk (hasDerivAt_id t)
    exact HasFDerivAt.comp_hasDerivAt t hv.hasFDerivAt hcurve
  have hdecomp :
      (v (x t) t, (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) + v (x t) t • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  have hval : fderiv ℝ u (x t, t) (v (x t) t, 1) = convectiveAccel v (x t) t := by
    rw [hdecomp, map_add, map_smul, smul_eq_mul, ← h2.deriv, ← h1.deriv, convectiveAccel_apply]
  rwa [hval] at hcomp

/-- A traffic state $(k, v)$ lies simultaneously on the EQ/BA phase transition boundary at $(x, t)$
if and only if $v(x, t) = V(k(x, t))$ and the convective acceleration saturates the upper bound
$A(v(x, t))$ (`\label{equation:ba}`). -/
theorem isInEQPhase_and_isInBAPhase_iff (V A : ℝ → ℝ) (k v : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsInEQPhase V A k v x t ∧ IsInBAPhase V A k v x t ↔
      v x t = V (k x t) ∧ convectiveAccel v x t = A (v x t) := by
  rw [isInEQPhase_iff, isInBAPhase_iff]
  constructor
  · rintro ⟨⟨heq, _⟩, ⟨_, hacc⟩⟩; exact ⟨heq, hacc⟩
  · rintro ⟨heq, hacc⟩; exact ⟨⟨heq, le_of_eq hacc⟩, ⟨le_of_eq heq, hacc⟩⟩

/-- Counterexample to the printed Equation (8) (`\label{equation:ba}`, line 200) BA-phase
left-hand side $\frac{\partial v}{\partial x} + v \frac{\partial v}{\partial x} = A(v)$: for any
spatially uniform constant-acceleration flow $v(x, t) = v_0 + A_0 t$ with $A_0 > 0$, the true
convective acceleration `convectiveAccel v x t` equals $A_0$, whereas the printed expression
$\frac{\partial v}{\partial x} + v \frac{\partial v}{\partial x}$ vanishes identically and
therefore differs from $A_0$. -/
theorem printedBAPhase_eq8_counterexample {v₀ A₀ : ℝ} (hA : 0 < A₀) (x t : ℝ) :
    let v : ℝ → ℝ → ℝ := fun _ s ↦ v₀ + A₀ * s
    convectiveAccel v x t = A₀ ∧
      deriv (fun y ↦ v y t) x + v x t * deriv (fun y ↦ v y t) x = 0 ∧
      deriv (fun y ↦ v y t) x + v x t * deriv (fun y ↦ v y t) x ≠ A₀ := by
  intro v
  have hdt : HasDerivAt (fun s ↦ v x s) A₀ t := by
    simpa [v] using ((hasDerivAt_id t).const_mul A₀).const_add v₀
  have hdx : HasDerivAt (fun y ↦ v y t) 0 x := hasDerivAt_const x (v₀ + A₀ * t)
  rw [convectiveAccel_apply, hdt.deriv, hdx.deriv]
  exact ⟨by ring, by ring, by linarith⟩

/-- Equivalence of the BA-phase hyperbolic conservation law with relaxation
$\partial_t U + \partial_x \Phi(U) = S(U)$ (`\label{eq:conservative}`, Equation (9)) and the
coupled vehicle-conservation and convective-acceleration equations
$\partial_t K + \partial_x (K V) = 0$ and $\partial_t V + V\,\partial_x V = a(V)$. -/
theorem baConservative_iff_conservation_and_convective {a : ℝ → ℝ} {K V : ℝ → ℝ → ℝ} {x t : ℝ}
    (hVx : DifferentiableAt ℝ (fun y ↦ V y t) x) :
    (deriv (fun s ↦ K x s) t + deriv (fun y ↦ baFluxVec (K y t) (V y t) 0) x =
        baSourceVec a (V x t) 0 ∧
      deriv (fun s ↦ V x s) t + deriv (fun y ↦ baFluxVec (K y t) (V y t) 1) x =
        baSourceVec a (V x t) 1) ↔
      (deriv (fun s ↦ K x s) t + deriv (fun y ↦ K y t * V y t) x = 0 ∧
        convectiveAccel V x t = a (V x t)) := by
  have hflux0 : (fun y ↦ baFluxVec (K y t) (V y t) 0) = fun y ↦ K y t * V y t :=
    funext fun y ↦ baFluxVec_zero (K y t) (V y t)
  have hflux1 : HasDerivAt (fun y ↦ baFluxVec (K y t) (V y t) 1)
      (V x t * deriv (fun y ↦ V y t) x) x := by
    rw [show (fun y ↦ baFluxVec (K y t) (V y t) 1) = fun y ↦ V y t ^ 2 / 2 from
      funext fun y ↦ baFluxVec_one (K y t) (V y t)]
    have hsq : HasDerivAt (fun y ↦ V y t ^ 2)
        (deriv (fun y ↦ V y t) x * V x t + V x t * deriv (fun y ↦ V y t) x) x := by
      rw [show (fun y ↦ V y t ^ 2) = fun y ↦ V y t * V y t from funext fun y ↦ sq (V y t)]
      exact hVx.hasDerivAt.mul hVx.hasDerivAt
    exact (hsq.div_const 2).congr_deriv (by ring)
  rw [hflux0, hflux1.deriv, baSourceVec_zero, baSourceVec_one, convectiveAccel_apply]

/-- Partial derivative $\frac{\partial (K V)}{\partial K} = V$ of `baFluxVec` component $0$. -/
theorem hasDerivAt_baFluxVec_zero_K (K V : ℝ) :
    HasDerivAt (fun K' ↦ baFluxVec K' V 0) V K := by
  rw [show (fun K' ↦ baFluxVec K' V 0) = fun K' ↦ K' * V from funext fun K' ↦ baFluxVec_zero K' V]
  simpa using (hasDerivAt_id K).mul_const V

/-- Partial derivative $\frac{\partial (K V)}{\partial V} = K$ of `baFluxVec` component $0$. -/
theorem hasDerivAt_baFluxVec_zero_V (K V : ℝ) :
    HasDerivAt (fun V' ↦ baFluxVec K V' 0) K V := by
  rw [show (fun V' ↦ baFluxVec K V' 0) = fun V' ↦ K * V' from funext fun V' ↦ baFluxVec_zero K V']
  simpa using (hasDerivAt_id V).const_mul K

/-- Partial derivative $\frac{\partial (V^2 / 2)}{\partial K} = 0$ of `baFluxVec` component $1$. -/
theorem hasDerivAt_baFluxVec_one_K (K V : ℝ) :
    HasDerivAt (fun K' ↦ baFluxVec K' V 1) 0 K := by
  rw [show (fun K' ↦ baFluxVec K' V 1) = fun _ ↦ V ^ 2 / 2 from
    funext fun K' ↦ baFluxVec_one K' V]
  exact hasDerivAt_const K (V ^ 2 / 2)

/-- Partial derivative $\frac{\partial (V^2 / 2)}{\partial V} = V$ of `baFluxVec` component $1$. -/
theorem hasDerivAt_baFluxVec_one_V (K V : ℝ) :
    HasDerivAt (fun V' ↦ baFluxVec K V' 1) V V := by
  rw [show (fun V' ↦ baFluxVec K V' 1) = fun V' ↦ V' ^ 2 / 2 from
    funext fun V' ↦ baFluxVec_one K V']
  convert (hasDerivAt_pow 2 V).div_const 2 using 1; ring

/-- The partial derivatives of `baFluxVec K V` assemble into the entries of `baFluxJacobian K V`. -/
theorem deriv_baFluxVec_eq_baFluxJacobian (K V : ℝ) :
    deriv (fun K' ↦ baFluxVec K' V 0) K = baFluxJacobian K V 0 0 ∧
      deriv (fun V' ↦ baFluxVec K V' 0) V = baFluxJacobian K V 0 1 ∧
      deriv (fun K' ↦ baFluxVec K' V 1) K = baFluxJacobian K V 1 0 ∧
      deriv (fun V' ↦ baFluxVec K V' 1) V = baFluxJacobian K V 1 1 := by
  rw [baFluxJacobian_zero_zero, baFluxJacobian_zero_one,
    baFluxJacobian_one_zero, baFluxJacobian_one_one]
  exact ⟨(hasDerivAt_baFluxVec_zero_K K V).deriv, (hasDerivAt_baFluxVec_zero_V K V).deriv,
    (hasDerivAt_baFluxVec_one_K K V).deriv, (hasDerivAt_baFluxVec_one_V K V).deriv⟩

/-- The BA-phase flux Jacobian $D\Phi(K, V) = \begin{pmatrix} V & K \\ 0 & V \end{pmatrix}$ is
upper triangular (`Matrix.BlockTriangular _ id`). -/
theorem blockTriangular_baFluxJacobian (K V : ℝ) :
    (baFluxJacobian K V).BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact absurd hij (by decide)
  · exact baFluxJacobian_one_zero K V
  · exact absurd hij (lt_irrefl _)

/-- Determinant $\det D\Phi(K, V) = V^2$ of the BA-phase flux Jacobian. -/
@[simp]
theorem det_baFluxJacobian (K V : ℝ) : (baFluxJacobian K V).det = V ^ 2 := by
  rw [Matrix.det_fin_two, baFluxJacobian_zero_zero, baFluxJacobian_zero_one,
    baFluxJacobian_one_zero, baFluxJacobian_one_one]; ring

/-- Trace $\mathrm{tr}\,D\Phi(K, V) = 2 V$ of the BA-phase flux Jacobian. -/
@[simp]
theorem trace_baFluxJacobian (K V : ℝ) : (baFluxJacobian K V).trace = 2 * V := by
  rw [Matrix.trace_fin_two, baFluxJacobian_zero_zero, baFluxJacobian_one_one]; ring

/-- Characteristic polynomial $\det(X I - D\Phi(K, V)) = (X - V)^2$ of the upper-triangular
BA-phase flux Jacobian (`\label{eq:conservative}`, lines 230–233). -/
theorem baFluxJacobian_charpoly (K V : ℝ) :
    (baFluxJacobian K V).charpoly = (Polynomial.X - Polynomial.C V) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix, sq]

/-- Both characteristic speeds (eigenvalues) of the BA-phase flux Jacobian equal the vehicle
speed $V$: a scalar $\lambda \in \mathbb{R}$ is a root of `(baFluxJacobian K V).charpoly` if and
only if $\lambda = V$. -/
theorem isRoot_charpoly_baFluxJacobian_iff (K V lam : ℝ) :
    (baFluxJacobian K V).charpoly.IsRoot lam ↔ lam = V := by
  rw [baFluxJacobian_charpoly, Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sq_eq_zero_iff, sub_eq_zero]

/-! ### 2.4 Lemma 1: Virtual Leader-Follower Taylor Asymptotics (`eq:L1.1`, `eq:L1.2`, `eq:L1.3`) -/

private lemma taylorWithinEval_two_eq (f : ℝ → ℝ) (s : Set ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 2 s x₀ x =
      f x₀ + (x - x₀) * iteratedDerivWithin 1 f s x₀ +
        (1 / 2 : ℝ) * (x - x₀) ^ 2 * iteratedDerivWithin 2 f s x₀ := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, smul_eq_mul]; ring

private lemma taylorWithinEval_three_univ_sub (f : ℝ → ℝ) (t τ : ℝ) :
    taylorWithinEval f 3 univ t (t - τ) =
      f t - deriv f t * τ + (1 / 2 : ℝ) * iteratedDeriv 2 f t * τ ^ 2 -
        (1 / 6 : ℝ) * iteratedDeriv 3 f t * τ ^ 3 := by
  rw [taylorWithinEval_succ, taylorWithinEval_two_eq]
  simp only [iteratedDerivWithin_univ, iteratedDeriv_one, Nat.factorial_two, Nat.cast_ofNat,
    smul_eq_mul]; ring

/-- **Exact Lagrange Remainder for Headway Speed Difference** (`\label{eq:L1.1}`, proof lines
277–288): for any $C^3$ velocity trajectory $v : \mathbb{R} \to \mathbb{R}$ and headway $\tau > 0$,
there exists $\xi_1 \in (t - \tau, t)$ such that
$\Delta v_{H,\tau}(t) = \dot{v}(t)\,\tau - \frac{1}{2}\ddot{v}(t)\,\tau^2 +
\frac{1}{6} v^{(3)}(\xi_1)\,\tau^3$. -/
theorem exists_headwaySpeedDiff_taylor_lagrange {v : ℝ → ℝ} {t τ : ℝ}
    (hv : ContDiff ℝ 3 v) (hτ : 0 < τ) :
    ∃ ξ₁ ∈ Ioo (t - τ) t,
      headwaySpeedDiff v τ t =
        deriv v t * τ - (1 / 2 : ℝ) * iteratedDeriv 2 v t * τ ^ 2 +
          (1 / 6 : ℝ) * iteratedDeriv 3 v ξ₁ * τ ^ 3 := by
  have hlt : t - τ < t := by linarith
  have hu : UniqueDiffOn ℝ (uIcc t (t - τ)) :=
    uIcc_of_ge hlt.le ▸ uniqueDiffOn_Icc hlt
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := v) (x₀ := t) (x := t - τ) (n := 2)
      hlt.ne' hv.contDiffOn
  rw [uIoo_of_ge hlt.le] at hξ₁_mem
  refine ⟨ξ₁, hξ₁_mem, ?_⟩
  have h1 : iteratedDerivWithin 1 v (uIcc t (t - τ)) t = deriv v t := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hv.contDiffAt.of_le (by decide)) left_mem_uIcc,
      iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 v (uIcc t (t - τ)) t = iteratedDeriv 2 v t :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hv.contDiffAt.of_le (by decide)) left_mem_uIcc
  have hfac : ((Nat.factorial (2 + 1) : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [taylorWithinEval_two_eq, h1, h2, hfac] at hξ₁_eq
  rw [headwaySpeedDiff_apply]; linarith

/-- **Lemma 1, Equation (11) (`\label{eq:L1.1}`)**: for any $C^3$ velocity profile $v$,
$\Delta v_{H,\tau}(t) = \dot{v}(t)\,\tau - \frac{1}{2}\ddot{v}(t)\,\tau^2 + O(\tau^3)$ as
$\tau \to 0$. -/
theorem headwaySpeedDiff_sub_quadratic_isBigO {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (t : ℝ) :
    (fun τ ↦ headwaySpeedDiff v τ t -
      (deriv v t * τ - (1 / 2 : ℝ) * iteratedDeriv 2 v t * τ ^ 2)) =O[𝓝 0]
      (fun τ ↦ τ ^ 3) := by
  have hcont_sub : Continuous fun τ : ℝ ↦ t - τ := continuous_const.sub continuous_id
  have htend : Tendsto (fun τ : ℝ ↦ t - τ) (𝓝 0) (𝓝 t) := by
    simpa using hcont_sub.tendsto 0
  have hlo : (fun τ ↦ v (t - τ) - taylorWithinEval v 3 univ t (t - τ)) =O[𝓝 0]
      (fun τ ↦ ((t - τ) - t) ^ 3) :=
    ((taylor_isLittleO_univ (x₀ := t) (n := 3) hv).isBigO).comp_tendsto htend
  have hneg_pow : (fun τ : ℝ ↦ ((t - τ) - t) ^ 3) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 3) := by
    rw [show (fun τ : ℝ ↦ ((t - τ) - t) ^ 3) = fun τ : ℝ ↦ -(τ ^ 3) by ext τ; ring]
    exact (isBigO_refl (fun τ : ℝ ↦ τ ^ 3) (𝓝 0)).neg_left
  have hcubic :
      (fun τ : ℝ ↦ (1 / 6 : ℝ) * iteratedDeriv 3 v t * τ ^ 3) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 3) := by
    simpa [mul_assoc] using (isBigO_refl (fun τ : ℝ ↦ τ ^ 3) (𝓝 0)).const_mul_left
      ((1 / 6 : ℝ) * iteratedDeriv 3 v t)
  refine (hcubic.sub (hlo.trans hneg_pow)).congr'
    (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [taylorWithinEval_three_univ_sub, headwaySpeedDiff_apply]; ring

/-- **Lemma 1, Equation (12) (`\label{eq:L1.2}`)**: for any $C^2$ velocity profile $v$,
$\Delta x_\tau(t) = (c + v(t))\,\tau - \frac{1}{2}\dot{v}(t)\,\tau^2 + O(\tau^3)$ as
$\tau \to 0$. -/
theorem leaderFollowerSpacing_sub_quadratic_isBigO {v : ℝ → ℝ} (c : ℝ)
    (hv : ContDiff ℝ 2 v) (t : ℝ) :
    (fun τ ↦ leaderFollowerSpacing c v τ t -
      ((c + v t) * τ - (1 / 2 : ℝ) * deriv v t * τ ^ 2)) =O[𝓝 0]
      (fun τ ↦ τ ^ 3) := by
  let V : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, v s
  have hV_hasDeriv : ∀ x : ℝ, HasDerivAt V (v x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hv.continuous.intervalIntegrable 0 x)
      (hv.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hv.continuous.continuousAt
  have hV_deriv : deriv V = v := funext fun x ↦ (hV_hasDeriv x).deriv
  have hV_contDiff : ContDiff ℝ 3 V :=
    contDiff_succ_iff_deriv.mpr
      ⟨fun x ↦ (hV_hasDeriv x).differentiableAt, by simp, hV_deriv.symm ▸ hv⟩
  have hV_iter2 : iteratedDeriv 2 V t = deriv v t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hV_deriv]
  refine (headwaySpeedDiff_sub_quadratic_isBigO hV_contDiff t).congr'
    (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  have hint : ∫ s in (t - τ)..t, v s = headwaySpeedDiff V τ t := by
    rw [headwaySpeedDiff_apply]; dsimp only [V]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hv.continuous.intervalIntegrable 0 (t - τ))
      (hv.continuous.intervalIntegrable (t - τ) t)]; ring
  dsimp only
  rw [leaderFollowerSpacing_apply, hint, hV_iter2, show deriv V t = v t from congrFun hV_deriv t]
  ring

private lemma isBigO_pow_three_pow_two :
    (fun τ : ℝ ↦ τ ^ 3) =O[𝓝[≠] 0] (fun τ : ℝ ↦ τ ^ 2) := by
  have h1 : (fun τ : ℝ ↦ τ) =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  refine (h1.mul (isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] 0))).congr'
    (Eventually.of_forall fun τ ↦ by dsimp only; ring)
    (Eventually.of_forall fun τ ↦ by dsimp only; ring)

private lemma leaderFollowerSpacing_div_sub_isBigO {v : ℝ → ℝ} (c : ℝ)
    (hv : ContDiff ℝ 2 v) (t : ℝ) :
    (fun τ ↦ leaderFollowerSpacing c v τ t / τ - (c + v t)) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hrem :=
    (leaderFollowerSpacing_sub_quadratic_isBigO c hv t).mono (l := 𝓝[≠] 0) nhdsWithin_le_nhds
  have hquad :
      (fun τ : ℝ ↦ -(1 / 2 : ℝ) * deriv v t * τ ^ 2) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 2) := by
    simpa [mul_assoc] using
      (isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] 0)).const_mul_left (-(1 / 2 : ℝ) * deriv v t)
  have hsum := (hrem.trans isBigO_pow_three_pow_two).add hquad
  rw [isBigO_iff] at hsum ⊢
  obtain ⟨C, hC⟩ := hsum
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with τ hτ (hτ_ne : τ ≠ 0)
  have hident : leaderFollowerSpacing c v τ t / τ - (c + v t) =
      ((leaderFollowerSpacing c v τ t - ((c + v t) * τ - (1 / 2 : ℝ) * deriv v t * τ ^ 2)) +
        (-(1 / 2 : ℝ) * deriv v t * τ ^ 2)) / τ := by field_simp; ring
  rw [hident, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr hτ_ne)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hτ
  exact hτ.trans_eq (by rw [abs_pow, sq]; ring)

private lemma tendsto_leaderFollowerSpacing_div {v : ℝ → ℝ} (c : ℝ)
    (hv : ContDiff ℝ 2 v) (t : ℝ) :
    Tendsto (fun τ ↦ leaderFollowerSpacing c v τ t / τ) (𝓝[≠] 0) (𝓝 (c + v t)) :=
  tendsto_sub_nhds_zero_iff.mp
    ((leaderFollowerSpacing_div_sub_isBigO c hv t).trans_tendsto
      (tendsto_id.mono_left nhdsWithin_le_nhds))

/-- **Refined Lemma 1, Equation (13) (`\label{eq:L1.3}`, proof lines 312–318)**: for any $C^2$
velocity profile $v$ and release slope $c$ with $c + v(t) \ne 0$,
$k_\tau(t) = \frac{1}{\tau (c + v(t))} + \frac{\dot{v}(t)}{2 (c + v(t))^2} + O(\tau)$ as
$\tau \to 0$ ($\tau \ne 0$). -/
theorem leaderFollowerDensity_sub_refined_isBigO {v : ℝ → ℝ} {c t : ℝ}
    (hv : ContDiff ℝ 2 v) (hc : c + v t ≠ 0) :
    (fun τ ↦ leaderFollowerDensity c v τ t -
      (1 / (τ * (c + v t)) + deriv v t / (2 * (c + v t) ^ 2))) =O[𝓝[≠] 0]
      (fun τ ↦ τ) := by
  set A := c + v t
  set R : ℝ → ℝ := fun τ ↦
    leaderFollowerSpacing c v τ t - (A * τ - (1 / 2 : ℝ) * deriv v t * τ ^ 2)
  have hR : R =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3) :=
    (leaderFollowerSpacing_sub_quadratic_isBigO c hv t).mono nhdsWithin_le_nhds
  have hR_div : (fun τ ↦ R τ / τ ^ 2) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
    rw [isBigO_iff] at hR ⊢
    obtain ⟨C, hC⟩ := hR
    refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with τ hτ (hτ_ne : τ ≠ 0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      div_le_iff₀ (abs_pos.mpr (pow_ne_zero 2 hτ_ne))]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hτ
    exact hτ.trans_eq (by rw [abs_pow, abs_pow]; ring)
  have hlin_bdd : (fun τ : ℝ ↦ 2 * A + deriv v t * τ) =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hcont : Continuous fun τ : ℝ ↦ 2 * A + deriv v t * τ :=
      continuous_const.add (continuous_const.mul continuous_id)
    have ht : Tendsto (fun τ : ℝ ↦ 2 * A + deriv v t * τ) (𝓝[≠] 0) (𝓝 (2 * A)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ht.isBigO_one ℝ
  have hterm2 :
      (fun τ : ℝ ↦ (R τ / τ ^ 2) * (2 * A + deriv v t * τ)) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
    simpa using hR_div.mul hlin_bdd
  have hnum : (fun τ : ℝ ↦ (1 / 2 : ℝ) * deriv v t ^ 2 * τ -
      (R τ / τ ^ 2) * (2 * A + deriv v t * τ)) =O[𝓝[≠] 0] (fun τ ↦ τ) :=
    ((isBigO_refl (fun τ : ℝ ↦ τ) (𝓝[≠] 0)).const_mul_left
      ((1 / 2 : ℝ) * deriv v t ^ 2)).sub hterm2
  have hden_tendsto :
      Tendsto (fun τ ↦ ((leaderFollowerSpacing c v τ t / τ) * (2 * A ^ 2))⁻¹)
        (𝓝[≠] 0) (𝓝 ((A * (2 * A ^ 2))⁻¹)) :=
    ((tendsto_leaderFollowerSpacing_div c hv t).mul_const (2 * A ^ 2)).inv₀
      (mul_ne_zero hc (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)))
  have hprod : (fun τ ↦ ((leaderFollowerSpacing c v τ t / τ) * (2 * A ^ 2))⁻¹ *
      ((1 / 2 : ℝ) * deriv v t ^ 2 * τ - (R τ / τ ^ 2) * (2 * A + deriv v t * τ))) =O[𝓝[≠] 0]
      (fun τ ↦ τ) := by
    simpa using (hden_tendsto.isBigO_one ℝ).mul hnum
  have hS_ne : ∀ᶠ τ in 𝓝[≠] 0, leaderFollowerSpacing c v τ t ≠ 0 := by
    filter_upwards [(tendsto_leaderFollowerSpacing_div c hv t).eventually_ne hc] with τ hτ hS0
    rw [hS0, zero_div] at hτ; exact hτ rfl
  refine hprod.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hS_ne, self_mem_nhdsWithin] with τ hS (hτ_ne : τ ≠ 0)
  dsimp only [R]; rw [leaderFollowerDensity_apply]; field_simp; ring

/-- **Lemma 1, Equation (13) (`\label{eq:L1.3}`)**: for any $C^2$ velocity profile $v$ and
release slope $c$ with $c + v(t) \ne 0$,
$k_\tau(t) = \frac{1}{\tau (c + v(t))} + O(1)$ as $\tau \to 0$ ($\tau \ne 0$). -/
theorem leaderFollowerDensity_sub_principal_isBigO {v : ℝ → ℝ} {c t : ℝ}
    (hv : ContDiff ℝ 2 v) (hc : c + v t ≠ 0) :
    (fun τ ↦ leaderFollowerDensity c v τ t - 1 / (τ * (c + v t))) =O[𝓝[≠] 0]
      (fun _ ↦ (1 : ℝ)) := by
  have href := (leaderFollowerDensity_sub_refined_isBigO hv hc).trans
    ((tendsto_id.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)
  have hconst :
      (fun _ : ℝ ↦ deriv v t / (2 * (c + v t) ^ 2)) =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_const (deriv v t / (2 * (c + v t) ^ 2)) one_ne_zero (𝓝[≠] 0)
  refine (href.add hconst).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-! ### 2.5 Lemma 2: Virtual Leader-Follower Derivatives and $(k, q)$-Slope (`eq:L2`) -/

/-- The time derivative of the virtual leader-follower spacing
$\Delta x_\tau(t) = c\,\tau + \int_{t-\tau}^t v(s)\,ds$ is the headway speed difference
$\Delta v_{H,\tau}(t) = v(t) - v(t - \tau)$ (`\label{eq:P1}`, line 333). -/
theorem hasDerivAt_leaderFollowerSpacing {v : ℝ → ℝ} (hv : Continuous v) (c τ t : ℝ) :
    HasDerivAt (leaderFollowerSpacing c v τ) (headwaySpeedDiff v τ t) t := by
  let V : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, v s
  have hV : ∀ x : ℝ, HasDerivAt V (v x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 x)
      (hv.stronglyMeasurableAtFilter volume (𝓝 x)) hv.continuousAt
  have hV_shift : HasDerivAt (fun s ↦ V (s - τ)) (v (t - τ)) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hV (t - τ)).comp t ((hasDerivAt_id t).sub_const τ)
  have hfn : leaderFollowerSpacing c v τ = fun s ↦ c * τ + (V s - V (s - τ)) := by
    ext s; rw [leaderFollowerSpacing_apply]; dsimp only [V]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hv.intervalIntegrable 0 (s - τ)) (hv.intervalIntegrable (s - τ) s)]; ring
  rw [hfn, headwaySpeedDiff_apply]
  simpa using ((hV t).sub hV_shift).const_add (c * τ)

/-- **Lemma 2, Equation (15) (`\label{eq:kdot}`)**: when $\Delta x_\tau(t) \ne 0$, the time
derivative of the finite-headway density $k_\tau(t) = 1 / \Delta x_\tau(t)$ is
$\dot{k}_\tau(t) = -k_\tau(t)^2 \cdot \Delta v_{H,\tau}(t)$. -/
theorem hasDerivAt_leaderFollowerDensity {v : ℝ → ℝ} (hv : Continuous v)
    {c τ t : ℝ} (hΔx : leaderFollowerSpacing c v τ t ≠ 0) :
    HasDerivAt (leaderFollowerDensity c v τ)
      (-leaderFollowerDensity c v τ t ^ 2 * headwaySpeedDiff v τ t) t := by
  rw [show leaderFollowerDensity c v τ = fun s ↦ (leaderFollowerSpacing c v τ s)⁻¹ from
    funext (leaderFollowerDensity_apply c v τ)]
  convert (hasDerivAt_leaderFollowerSpacing hv c τ t).inv hΔx using 1
  dsimp only; ring

/-- `deriv` form of `\label{eq:kdot}`:
$\dot{k}_\tau(t) = -k_\tau(t)^2 \cdot \Delta v_{H,\tau}(t)$. -/
theorem deriv_leaderFollowerDensity {v : ℝ → ℝ} (hv : Continuous v)
    {c τ t : ℝ} (hΔx : leaderFollowerSpacing c v τ t ≠ 0) :
    deriv (leaderFollowerDensity c v τ) t =
      -leaderFollowerDensity c v τ t ^ 2 * headwaySpeedDiff v τ t :=
  (hasDerivAt_leaderFollowerDensity hv hΔx).deriv

/-- **Lemma 2, Equation (16) (`\label{eq:qdot}`)**: when $\Delta x_\tau(t) \ne 0$ and $v$ is
differentiable at $t$, the time derivative of the finite-headway flow
$q_\tau(t) = k_\tau(t)\,v(t)$ satisfies the product rule
$\dot{q}_\tau(t) = \dot{k}_\tau(t)\,v(t) + k_\tau(t)\,\dot{v}(t)$. -/
theorem hasDerivAt_leaderFollowerFlow {v : ℝ → ℝ} (hv : Continuous v)
    {c τ t v' : ℝ} (hΔx : leaderFollowerSpacing c v τ t ≠ 0) (hv' : HasDerivAt v v' t) :
    HasDerivAt (leaderFollowerFlow c v τ)
      (deriv (leaderFollowerDensity c v τ) t * v t +
        leaderFollowerDensity c v τ t * v') t := by
  have hk := hasDerivAt_leaderFollowerDensity hv hΔx
  rw [show leaderFollowerFlow c v τ = fun s ↦ leaderFollowerDensity c v τ s * v s from
    funext (leaderFollowerFlow_apply c v τ), hk.deriv]
  exact hk.mul hv'

/-- `deriv` form of `\label{eq:qdot}`:
$\dot{q}_\tau(t) = \dot{k}_\tau(t)\,v(t) + k_\tau(t)\,\dot{v}(t)$. -/
theorem deriv_leaderFollowerFlow {v : ℝ → ℝ} (hv : Continuous v)
    {c τ t : ℝ} (hΔx : leaderFollowerSpacing c v τ t ≠ 0) (hv' : DifferentiableAt ℝ v t) :
    deriv (leaderFollowerFlow c v τ) t =
      deriv (leaderFollowerDensity c v τ) t * v t +
        leaderFollowerDensity c v τ t * deriv v t :=
  (hasDerivAt_leaderFollowerFlow hv hΔx hv'.hasDerivAt).deriv

/-- **Lemma 2 (`\label{eq:L2}`)**: for every headway $\tau$ at which $\Delta x_\tau(t) \ne 0$
and $\Delta v_{H,\tau}(t) \ne 0$, the parametric $(k, q)$-plane slope
$\frac{dq_\tau}{dk_\tau}(t) = \frac{\dot{q}_\tau(t)}{\dot{k}_\tau(t)}$ satisfies
$\frac{dq_\tau}{dk_\tau}(t) = v(t) - \frac{\dot{v}(t)}{k_\tau(t)\,\Delta v_{H,\tau}(t)}$. -/
theorem dqdkRatio_eq {v : ℝ → ℝ} (hv : Continuous v) {c τ t : ℝ}
    (hΔx : leaderFollowerSpacing c v τ t ≠ 0) (hΔv : headwaySpeedDiff v τ t ≠ 0)
    (hv' : DifferentiableAt ℝ v t) :
    dqdkRatio c v τ t =
      v t - deriv v t / (leaderFollowerDensity c v τ t * headwaySpeedDiff v τ t) := by
  have hk_ne : leaderFollowerDensity c v τ t ≠ 0 := by
    rw [leaderFollowerDensity_apply]; exact inv_ne_zero hΔx
  rw [dqdkRatio_apply, deriv_leaderFollowerFlow hv hΔx hv',
    deriv_leaderFollowerDensity hv hΔx]
  field_simp; ring

/-! ### 2.6 Theorem 1: Linear $(k, q)$-Plane Trajectories (`theorem:qklinearity`) -/

private lemma headwaySpeedDiff_div_sub_isBigO {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (t : ℝ) :
    (fun τ ↦ headwaySpeedDiff v τ t / τ - deriv v t) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hrem := (headwaySpeedDiff_sub_quadratic_isBigO hv t).mono (l := 𝓝[≠] 0) nhdsWithin_le_nhds
  have hquad :
      (fun τ : ℝ ↦ -(1 / 2 : ℝ) * iteratedDeriv 2 v t * τ ^ 2) =O[𝓝[≠] 0]
        (fun τ ↦ τ ^ 2) := by
    simpa [mul_assoc] using (isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] 0)).const_mul_left
      (-(1 / 2 : ℝ) * iteratedDeriv 2 v t)
  have hsum := (hrem.trans isBigO_pow_three_pow_two).add hquad
  rw [isBigO_iff] at hsum ⊢
  obtain ⟨C, hC⟩ := hsum
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with τ hτ (hτ_ne : τ ≠ 0)
  have hident : headwaySpeedDiff v τ t / τ - deriv v t =
      ((headwaySpeedDiff v τ t -
        (deriv v t * τ - (1 / 2 : ℝ) * iteratedDeriv 2 v t * τ ^ 2)) +
        (-(1 / 2 : ℝ) * iteratedDeriv 2 v t * τ ^ 2)) / τ := by field_simp; ring
  rw [hident, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr hτ_ne)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hτ
  exact hτ.trans_eq (by rw [abs_pow, sq]; ring)

/-- Product expansion from the proof of Theorem 1 (`\label{theorem:qklinearity}`, lines 366–370):
for any $C^3$ velocity profile $v$ and release slope $c$ with $c + v(t) \ne 0$,
$k_\tau(t)\,\Delta v_{H,\tau}(t) = \frac{\dot{v}(t)}{c + v(t)} + O(\tau)$ as
$\tau \to 0$ ($\tau \ne 0$). -/
theorem leaderFollowerDensity_mul_headwaySpeedDiff_sub_isBigO {v : ℝ → ℝ} {c t : ℝ}
    (hv : ContDiff ℝ 3 v) (hc : c + v t ≠ 0) :
    (fun τ ↦ leaderFollowerDensity c v τ t * headwaySpeedDiff v τ t -
      deriv v t / (c + v t)) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by decide)
  have hnum : (fun τ ↦ (c + v t) * (headwaySpeedDiff v τ t / τ - deriv v t) -
      deriv v t * (leaderFollowerSpacing c v τ t / τ - (c + v t))) =O[𝓝[≠] 0] (fun τ ↦ τ) :=
    ((headwaySpeedDiff_div_sub_isBigO hv t).const_mul_left (c + v t)).sub
      ((leaderFollowerSpacing_div_sub_isBigO c hv2 t).const_mul_left (deriv v t))
  have hden_tendsto :
      Tendsto (fun τ ↦ ((c + v t) * (leaderFollowerSpacing c v τ t / τ))⁻¹)
        (𝓝[≠] 0) (𝓝 (((c + v t) * (c + v t))⁻¹)) :=
    ((tendsto_leaderFollowerSpacing_div c hv2 t).const_mul (c + v t)).inv₀ (mul_ne_zero hc hc)
  have hprod : (fun τ ↦ ((c + v t) * (leaderFollowerSpacing c v τ t / τ))⁻¹ *
      ((c + v t) * (headwaySpeedDiff v τ t / τ - deriv v t) -
        deriv v t * (leaderFollowerSpacing c v τ t / τ - (c + v t)))) =O[𝓝[≠] 0]
      (fun τ ↦ τ) := by
    simpa using (hden_tendsto.isBigO_one ℝ).mul hnum
  have hS_ne : ∀ᶠ τ in 𝓝[≠] 0, leaderFollowerSpacing c v τ t ≠ 0 := by
    filter_upwards [(tendsto_leaderFollowerSpacing_div c hv2 t).eventually_ne hc] with τ hτ hS0
    rw [hS0, zero_div] at hτ; exact hτ rfl
  refine hprod.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hS_ne, self_mem_nhdsWithin] with τ hS (hτ_ne : τ ≠ 0)
  rw [leaderFollowerDensity_apply]; field_simp; ring

/-- Limit of the product $k_\tau(t)\,\Delta v_{H,\tau}(t) \to \frac{\dot{v}(t)}{c + v(t)}$ as
$\tau \to 0$ ($\tau \ne 0$). -/
theorem tendsto_leaderFollowerDensity_mul_headwaySpeedDiff {v : ℝ → ℝ} {c t : ℝ}
    (hv : ContDiff ℝ 3 v) (hc : c + v t ≠ 0) :
    Tendsto (fun τ ↦ leaderFollowerDensity c v τ t * headwaySpeedDiff v τ t)
      (𝓝[≠] 0) (𝓝 (deriv v t / (c + v t))) :=
  tendsto_sub_nhds_zero_iff.mp
    ((leaderFollowerDensity_mul_headwaySpeedDiff_sub_isBigO hv hc).trans_tendsto
      (tendsto_id.mono_left nhdsWithin_le_nhds))

/-- **Theorem 1 Asymptotic Slope Expansion (`\label{theorem:qklinearity}`, proof lines 371–376)**:
for any $C^3$ velocity profile $v$ with $\dot{v}(t) \ne 0$ and release slope $c$ with
$c + v(t) \ne 0$,
$\frac{dq_\tau}{dk_\tau}(t) = -c + O(\tau)$ as $\tau \to 0$ ($\tau \ne 0$). -/
theorem dqdkRatio_sub_neg_slope_isBigO {v : ℝ → ℝ} {c t : ℝ}
    (hv : ContDiff ℝ 3 v) (hc : c + v t ≠ 0) (hv' : deriv v t ≠ 0) :
    (fun τ ↦ dqdkRatio c v τ t - (-c)) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hprod_big := leaderFollowerDensity_mul_headwaySpeedDiff_sub_isBigO hv hc
  have hprod_tendsto := tendsto_leaderFollowerDensity_mul_headwaySpeedDiff hv hc
  have hlim_ne : deriv v t / (c + v t) ≠ 0 := div_ne_zero hv' hc
  have hscaled : (fun τ ↦ (leaderFollowerDensity c v τ t * headwaySpeedDiff v τ t)⁻¹ *
      ((c + v t) * (leaderFollowerDensity c v τ t * headwaySpeedDiff v τ t -
        deriv v t / (c + v t)))) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
    simpa using ((hprod_tendsto.inv₀ hlim_ne).isBigO_one ℝ).mul
      (hprod_big.const_mul_left (c + v t))
  refine hscaled.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hprod_tendsto.eventually_ne hlim_ne] with τ hne
  have hk_ne : leaderFollowerDensity c v τ t ≠ 0 := left_ne_zero_of_mul hne
  have hΔv_ne : headwaySpeedDiff v τ t ≠ 0 := right_ne_zero_of_mul hne
  have hΔx_ne : leaderFollowerSpacing c v τ t ≠ 0 :=
    fun h0 ↦ hk_ne (by rw [leaderFollowerDensity_apply, h0, inv_zero])
  rw [dqdkRatio_eq hv.continuous hΔx_ne hΔv_ne ((hv.differentiable (by decide)).differentiableAt)]
  field_simp; ring

/-- **Theorem 1 Limit (`\label{theorem:qklinearity}`)**: as the release headway $\tau \to 0$
($\tau \ne 0$), the $(k, q)$-plane slope $\frac{dq_\tau}{dk_\tau}(t)$ converges to $-c$. -/
theorem tendsto_dqdkRatio {v : ℝ → ℝ} {c t : ℝ}
    (hv : ContDiff ℝ 3 v) (hc : c + v t ≠ 0) (hv' : deriv v t ≠ 0) :
    Tendsto (fun τ ↦ dqdkRatio c v τ t) (𝓝[≠] 0) (𝓝 (-c)) :=
  tendsto_sub_nhds_zero_iff.mp
    ((dqdkRatio_sub_neg_slope_isBigO hv hc hv').trans_tendsto
      (tendsto_id.mono_left nhdsWithin_le_nhds))

private lemma tendsto_sub_div_of_hasDerivAt {f : ℝ → ℝ} {t₀ f' : ℝ} (hf : HasDerivAt f f' t₀) :
    Tendsto (fun τ : ℝ ↦ (f t₀ - f (t₀ - τ)) / τ) (𝓝[≠] 0) (𝓝 f') := by
  have hnhds : Tendsto (fun τ : ℝ ↦ -τ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hτ ↦ neg_ne_zero.mpr hτ)
  refine (hf.tendsto_slope_zero.comp hnhds).congr fun τ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [smul_eq_mul, ← sub_eq_add_neg, inv_mul_eq_div, div_neg, ← neg_div, neg_sub]

/-- **Theorem 1 with Moving Boundary Trajectory $x_0(t)$ (`\label{theorem:qklinearity}`)**: if the
release boundary $x_0 : \mathbb{R} \to \mathbb{R}$ has derivative $\dot{x}_0(t_0) = r_0$,
$v$ is continuous on $\mathbb{R}$ and differentiable at $t$ with $\dot{v}(t) \ne 0$, and
$r_0 + v(t) \ne 0$, then with the secant boundary slope
$c(\tau) = \frac{x_0(t_0) - x_0(t_0 - \tau)}{\tau}$ (`avgBoundarySlope x₀ t₀ τ`), the
$(k, q)$-plane slope $\frac{dq_\tau}{dk_\tau}(t)$ converges as $\tau \to 0$ ($\tau \ne 0$) to
$-\dot{x}_0(t_0) = -r_0$. -/
theorem tendsto_dqdkRatio_avgBoundarySlope {x₀ v : ℝ → ℝ} {t₀ r₀ t : ℝ}
    (hx₀ : HasDerivAt x₀ r₀ t₀) (hv : Continuous v)
    (hvt : DifferentiableAt ℝ v t) (hr : r₀ + v t ≠ 0) (hv' : deriv v t ≠ 0) :
    Tendsto (fun τ ↦ dqdkRatio (avgBoundarySlope x₀ t₀ τ) v τ t) (𝓝[≠] 0) (𝓝 (-r₀)) := by
  have hc_tendsto : Tendsto (avgBoundarySlope x₀ t₀) (𝓝[≠] 0) (𝓝 r₀) :=
    (tendsto_sub_div_of_hasDerivAt hx₀).congr fun τ ↦ (avgBoundarySlope_apply x₀ t₀ τ).symm
  have hΔv_tendsto : Tendsto (fun τ ↦ headwaySpeedDiff v τ t / τ) (𝓝[≠] 0) (𝓝 (deriv v t)) :=
    (tendsto_sub_div_of_hasDerivAt hvt.hasDerivAt).congr fun τ ↦ by rw [headwaySpeedDiff_apply]
  let V : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, v s
  have hV_deriv : HasDerivAt V (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      (hv.stronglyMeasurableAtFilter volume (𝓝 t)) hv.continuousAt
  have hint_tendsto : Tendsto (fun τ ↦ (∫ s in (t - τ)..t, v s) / τ) (𝓝[≠] 0) (𝓝 (v t)) := by
    refine (tendsto_sub_div_of_hasDerivAt hV_deriv).congr fun τ ↦ ?_
    dsimp only [V]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hv.intervalIntegrable 0 (t - τ)) (hv.intervalIntegrable (t - τ) t), add_sub_cancel_left]
  have hΔx_tendsto :
      Tendsto (fun τ ↦ leaderFollowerSpacing (avgBoundarySlope x₀ t₀ τ) v τ t / τ)
        (𝓝[≠] 0) (𝓝 (r₀ + v t)) := by
    refine (hc_tendsto.add hint_tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ_ne : τ ≠ 0)
    rw [leaderFollowerSpacing_apply]; field_simp
  have hprod_tendsto :
      Tendsto (fun τ ↦ leaderFollowerDensity (avgBoundarySlope x₀ t₀ τ) v τ t *
        headwaySpeedDiff v τ t) (𝓝[≠] 0) (𝓝 (deriv v t / (r₀ + v t))) := by
    refine (hΔv_tendsto.div hΔx_tendsto hr).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ_ne : τ ≠ 0)
    simp only [Pi.div_apply, leaderFollowerDensity_apply,
      div_div_div_cancel_right₀ hτ_ne, inv_mul_eq_div]
  have hlim_ne : deriv v t / (r₀ + v t) ≠ 0 := div_ne_zero hv' hr
  have hfinal :
      Tendsto (fun τ ↦ v t - deriv v t /
        (leaderFollowerDensity (avgBoundarySlope x₀ t₀ τ) v τ t * headwaySpeedDiff v τ t))
        (𝓝[≠] 0) (𝓝 (v t - deriv v t / (deriv v t / (r₀ + v t)))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div hprod_tendsto hlim_ne)
  rw [show v t - deriv v t / (deriv v t / (r₀ + v t)) = -r₀ by field_simp; ring] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [hprod_tendsto.eventually_ne hlim_ne] with τ hne
  have hk_ne : leaderFollowerDensity (avgBoundarySlope x₀ t₀ τ) v τ t ≠ 0 := left_ne_zero_of_mul hne
  have hΔv_ne : headwaySpeedDiff v τ t ≠ 0 := right_ne_zero_of_mul hne
  have hΔx_ne : leaderFollowerSpacing (avgBoundarySlope x₀ t₀ τ) v τ t ≠ 0 :=
    fun h0 ↦ hk_ne (by rw [leaderFollowerDensity_apply, h0, inv_zero])
  exact (dqdkRatio_eq hv hΔx_ne hΔv_ne hvt).symm

/-- **Integrated Straight-Line Theorem in the $(k, q)$-Plane (`\label{theorem:qklinearity}`, line
377)**: if density and flow trajectories $k, q : \mathbb{R} \to \mathbb{R}$ are differentiable on a
convex time set $I \subseteq \mathbb{R}$ and satisfy the differential slope relation
$\dot{q}(t) = -c \cdot \dot{k}(t)$ for all $t \in I$, then $(k(t), q(t))$ lies on a straight line
of slope $-c$: for all $t_1, t_2 \in I$,
$q(t_2) - q(t_1) = -c \cdot (k(t_2) - k(t_1))$ and $q(t_2) + c \cdot k(t_2) = q(t_1) + c \cdot
k(t_1)$. -/
theorem qk_trajectory_straight_line {k q : ℝ → ℝ} {I : Set ℝ} {c : ℝ} (hI : Convex ℝ I)
    (hk : ∀ t ∈ I, DifferentiableAt ℝ k t) (hq : ∀ t ∈ I, DifferentiableAt ℝ q t)
    (hslope : ∀ t ∈ I, deriv q t = -c * deriv k t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    q t₂ - q t₁ = -c * (k t₂ - k t₁) ∧ q t₂ + c * k t₂ = q t₁ + c * k t₁ := by
  let g : ℝ → ℝ := fun t ↦ q t + c * k t
  have hg : ∀ t ∈ I, HasDerivAt g 0 t := fun t ht ↦ by
    convert (hq t ht).hasDerivAt.add ((hk t ht).hasDerivAt.const_mul c) using 1
    linarith [hslope t ht]
  have hb : ∀ t ∈ I, ‖deriv g t‖ ≤ 0 := fun t ht ↦ by simp [(hg t ht).deriv]
  have hle := hI.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hg t ht).differentiableAt) hb ht₁ ht₂
  have hconst : q t₂ + c * k t₂ = q t₁ + c * k t₁ := by
    simpa [g, sub_eq_zero] using norm_le_zero_iff.mp (hle.trans_eq (zero_mul _))
  exact ⟨by linarith, hconst⟩

/-! ### 2.7 Acceleration Wave Speed, Theorem 2 (`theroem:statobs`), and Corollary 1 -/

/-- When $q_0 = Q_{\max}$, density $k > 0$, and the equilibrium flow satisfies
$V(k)\,k \le Q_{\max}$, the acceleration wave speed $\rho(k) = V(k) - Q_{\max} / k$ is
non-positive (lines 384–387). -/
theorem accelWaveSpeed_nonpos {V : ℝ → ℝ} {Qmax k : ℝ} (hk : 0 < k) (hQ : V k * k ≤ Qmax) :
    accelWaveSpeed V Qmax k ≤ 0 := by
  rw [accelWaveSpeed_apply, sub_nonpos, le_div_iff₀ hk]; exact hQ

/-- At the acceleration completion time $t_+ = t_0 + D_e / r$ (`accelEndTime t₀ D_e r`) with
$r \ne 0$, the boundary-to-detector distance $D(t_+) = r (t_+ - t_0)$ equals the full acceleration
distance $D_e$ (Theorem 2, `\label{theroem:statobs}`, lines 396–414). -/
theorem boundaryDistanceToDetector_accelEndTime {r : ℝ} (hr : r ≠ 0) (t₀ D_e : ℝ) :
    boundaryDistanceToDetector r t₀ (accelEndTime t₀ D_e r) = D_e := by
  rw [boundaryDistanceToDetector_apply, accelEndTime_def, add_sub_cancel_left, mul_div_cancel₀ _ hr]

/-- **Arrival-Time Derivative at the Stationary Detector (Theorem 2, `\label{theroem:statobs}`,
proof lines 417–433)**: if the spatial travel-time function $T : \mathbb{R} \to \mathbb{R}$ has
derivative $T'(D(t_d)) = 1 / v(D(t_d))$ at $D(t_d) = r (t_d - t_0)$ with $v(D(t_d)) \ne 0$, then
the arrival time $t_{\mathrm{arr}}(t_d) = t_d + T(r (t_d - t_0))$ has derivative
$1 + r / v(D(t_d))$ with respect to departure time $t_d$. -/
theorem hasDerivAt_vehicleArrivalTime {T v : ℝ → ℝ} {r t₀ t_d : ℝ}
    (hT : HasDerivAt T (1 / v (boundaryDistanceToDetector r t₀ t_d))
      (boundaryDistanceToDetector r t₀ t_d))
    (hv : v (boundaryDistanceToDetector r t₀ t_d) ≠ 0) :
    HasDerivAt (vehicleArrivalTime T r t₀)
      (1 + r / v (boundaryDistanceToDetector r t₀ t_d)) t_d := by
  have hD : HasDerivAt (boundaryDistanceToDetector r t₀) r t_d := by
    rw [show boundaryDistanceToDetector r t₀ = fun s ↦ r * (s - t₀) from
      funext (boundaryDistanceToDetector_apply r t₀)]
    simpa using ((hasDerivAt_id t_d).sub_const t₀).const_mul r
  rw [show vehicleArrivalTime T r t₀ = fun s ↦ s + T (boundaryDistanceToDetector r t₀ s) from
    funext fun s ↦ by rw [vehicleArrivalTime_apply, boundaryDistanceToDetector_apply]]
  have hsum : HasDerivAt (fun s ↦ s + T (boundaryDistanceToDetector r t₀ s))
      (1 + 1 / v (boundaryDistanceToDetector r t₀ t_d) * r) t_d :=
    (hasDerivAt_id t_d).add (hT.comp t_d hD)
  convert hsum using 1
  field_simp [hv]

/-- **Arrival-Headway Scaling Limit (Theorem 2, `\label{theroem:statobs}`, line 433)**: assuming
$v(D(t_d)) \ne 0$ and $T'(D(t_d)) = 1 / v(D(t_d))$ at $D(t_d) = r (t_d - t_0)$, as the release
headway $\Delta t_0 \to 0$ ($\Delta t_0 \ne 0$), the arrival-headway ratio
$\frac{\Delta T(t_d, \Delta t_0)}{\Delta t_0}$ converges to $1 + r / v(D(t_d))$. -/
theorem tendsto_arrivalHeadway_div {T v : ℝ → ℝ} {r t₀ t_d : ℝ}
    (hT : HasDerivAt T (1 / v (boundaryDistanceToDetector r t₀ t_d))
      (boundaryDistanceToDetector r t₀ t_d))
    (hv : v (boundaryDistanceToDetector r t₀ t_d) ≠ 0) :
    Tendsto (fun Δt₀ ↦ arrivalHeadway T r t₀ t_d Δt₀ / Δt₀)
      (𝓝[≠] 0) (𝓝 (1 + r / v (boundaryDistanceToDetector r t₀ t_d))) :=
  (hasDerivAt_vehicleArrivalTime hT hv).tendsto_slope_zero.congr fun Δt₀ ↦ by
    rw [smul_eq_mul, inv_mul_eq_div, arrivalHeadway_apply, vehicleArrivalTime_apply,
      vehicleArrivalTime_apply]

/-- **Theorem 2 Instantaneous Detector Flow Limit (`\label{theroem:statobs}`, lines 435–440)**:
for upstream boundary release flow $q_1 = 1 / \Delta t_0$, assuming $v(D(t_d)) \ne 0$,
$T'(D(t_d)) = 1 / v(D(t_d))$, and $1 + r / v(D(t_d)) \ne 0$, the finite-headway detector flow
$\frac{q_1}{\Delta T(t_d, \Delta t_0) / \Delta t_0}$ converges as $\Delta t_0 \to 0$
($\Delta t_0 \ne 0$) to `instantDetectorFlow q₁ r (v (boundaryDistanceToDetector r t₀ t_d))`
$= \frac{q_1}{1 + r / v(D(t_d))}$. -/
theorem tendsto_finiteHeadwayDetectorFlow {T v : ℝ → ℝ} {q₁ r t₀ t_d : ℝ}
    (hT : HasDerivAt T (1 / v (boundaryDistanceToDetector r t₀ t_d))
      (boundaryDistanceToDetector r t₀ t_d))
    (hv : v (boundaryDistanceToDetector r t₀ t_d) ≠ 0)
    (hden : 1 + r / v (boundaryDistanceToDetector r t₀ t_d) ≠ 0) :
    Tendsto (fun Δt₀ ↦ q₁ / (arrivalHeadway T r t₀ t_d Δt₀ / Δt₀))
      (𝓝[≠] 0) (𝓝 (instantDetectorFlow q₁ r (v (boundaryDistanceToDetector r t₀ t_d)))) := by
  rw [instantDetectorFlow_apply]
  exact tendsto_const_nhds.div (tendsto_arrivalHeadway_div hT hv) hden

/-- **Theorem 2 Piecewise Stationary Detector Formula (`\label{theroem:statobs}`, lines 399–406)**:
if $r \ne 0$, $V_e \ne 0$, $v(t) \ne 0$, $1 + r / V_e \ne 0$, $1 + r / v(t) \ne 0$, and vehicles
passing the stationary detector at $x_0$ have achieved the final BA equilibrium speed
$v(s) = V_e$ for all $s \ge t_+ = t_0 + D_e / r$, then
`stationaryDetectorFlow q₁ r V_e t₀ D_e v t` equals the instantaneous detector flow
$\frac{q_1}{1 + r / v(t)}$. -/
theorem stationaryDetectorFlow_eq_instantDetectorFlow_of_const_after
    {q₁ r V_e t₀ D_e : ℝ} {v : ℝ → ℝ}
    (hv_after : ∀ t ≥ accelEndTime t₀ D_e r, v t = V_e) (t : ℝ)
    (hr : r ≠ 0) (hVe : V_e ≠ 0) (hvt : v t ≠ 0)
    (hden_Ve : 1 + r / V_e ≠ 0) (hden_vt : 1 + r / v t ≠ 0) :
    stationaryDetectorFlow q₁ r V_e t₀ D_e v t = instantDetectorFlow q₁ r (v t) := by
  have hge_eq : accelEndTime t₀ D_e r ≤ t →
      stationaryDetectorFlow q₁ r V_e t₀ D_e v t = instantDetectorFlow q₁ r (v t) := by
    intro hge
    have hv_eq : v t = V_e := hv_after t hge
    have hsum_Ve : V_e + r ≠ 0 := by
      simpa [add_mul, div_mul_cancel₀ _ hVe] using mul_ne_zero hden_Ve hVe
    have hsum_vt : v t + r ≠ 0 := by
      simpa [add_mul, div_mul_cancel₀ _ hvt] using mul_ne_zero hden_vt hvt
    rw [stationaryDetectorFlow_of_ge q₁ r V_e t₀ D_e v hge,
      downstreamEqFlow_apply, instantDetectorFlow_apply]
    field_simp
    rw [hv_eq]; ring
  have hD_end : boundaryDistanceToDetector r t₀ (accelEndTime t₀ D_e r) = D_e :=
    boundaryDistanceToDetector_accelEndTime hr t₀ D_e
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · rcases lt_or_ge D_e (boundaryDistanceToDetector r t₀ t) with hD | hD
    · exact stationaryDetectorFlow_of_lt q₁ r V_e t₀ D_e v (by
        rw [← hD_end, boundaryDistanceToDetector_apply, boundaryDistanceToDetector_apply] at hD
        nlinarith)
    · exact hge_eq (by
        rw [← hD_end, boundaryDistanceToDetector_apply, boundaryDistanceToDetector_apply] at hD
        nlinarith)
  · rcases lt_or_ge (boundaryDistanceToDetector r t₀ t) D_e with hD | hD
    · exact stationaryDetectorFlow_of_lt q₁ r V_e t₀ D_e v (by
        rw [← hD_end, boundaryDistanceToDetector_apply, boundaryDistanceToDetector_apply] at hD
        nlinarith)
    · exact hge_eq (by
        rw [← hD_end, boundaryDistanceToDetector_apply, boundaryDistanceToDetector_apply] at hD
        nlinarith)

/-- **Corollary 1, Step 1 (lines 450–455)**: from the detector flow relation
$q = \frac{q_1}{1 + r / v}$ (`instantDetectorFlow q₁ r v`), solving for the vehicle speed $v$
yields $v = \frac{r\,q}{q_1 - q}$. -/
theorem velocity_eq_of_instantDetectorFlow {q₁ r v q : ℝ}
    (hq : q = instantDetectorFlow q₁ r v)
    (hv : v ≠ 0) (hden : 1 + r / v ≠ 0) (hq_ne : q₁ - q ≠ 0) :
    v = r * q / (q₁ - q) := by
  rw [instantDetectorFlow_apply] at hq
  have hmul : q * (1 + r / v) = q₁ := by rw [hq, div_mul_cancel₀ _ hden]
  have hmul2 : (q₁ - q) * v = r * q := by
    calc (q₁ - q) * v = (q * (1 + r / v) - q) * v := by rw [hmul]
      _ = q * (r / v * v) := by ring
      _ = r * q := by rw [div_mul_cancel₀ _ hv]; ring
  exact eq_div_of_mul_eq hq_ne (by linarith)

/-- **Corollary 1, Step 2 (lines 457–460)**: substituting $v = \frac{r\,q}{q_1 - q}$ into the
fundamental identity $k = q / v$ yields the density formula $k = \frac{q_1 - q}{r}$. -/
theorem density_eq_of_instantDetectorFlow {q₁ r v q k : ℝ}
    (hq : q = instantDetectorFlow q₁ r v) (hk : k = q / v)
    (hv : v ≠ 0) (hr : r ≠ 0) (hden : 1 + r / v ≠ 0)
    (hq_ne : q ≠ 0) (hdiff_ne : q₁ - q ≠ 0) :
    k = (q₁ - q) / r := by
  rw [hk, velocity_eq_of_instantDetectorFlow hq hv hden hdiff_ne]; field_simp

/-- **Corollary 1, Step 3 (lines 462–466)**: along an acceleration wave passing over a stationary
detector at $x_0$, the observed state $(k, q) = (q / v, q)$ lies on the straight line
$q = q_1 - r\,k$ with slope $-r$. -/
theorem flow_eq_linear_of_instantDetectorFlow {q₁ r v q k : ℝ}
    (hq : q = instantDetectorFlow q₁ r v) (hk : k = q / v)
    (hv : v ≠ 0) (hden : 1 + r / v ≠ 0) :
    q = q₁ - r * k := by
  rw [instantDetectorFlow_apply] at hq
  have hmul : q * (1 + r / v) = q₁ := by rw [hq, div_mul_cancel₀ _ hden]
  have hkv : k * v = q := by rw [hk, div_mul_cancel₀ _ hv]
  have hrv : q * (r / v) = r * k := by rw [← hkv]; field_simp
  linarith

/-- Monotonicity of `instantDetectorFlow q₁ r v` with respect to positive speed $v > 0$ when
$q_1 \ge 0$ and $r \ge 0$. -/
theorem instantDetectorFlow_mono_of_pos {q₁ r v₁ v₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hr : 0 ≤ r) (hv₁ : 0 < v₁) (hv : v₁ ≤ v₂) :
    instantDetectorFlow q₁ r v₁ ≤ instantDetectorFlow q₁ r v₂ := by
  have hv₂ : 0 < v₂ := hv₁.trans_le hv
  rw [instantDetectorFlow_apply, instantDetectorFlow_apply]
  refine div_le_div_of_nonneg_left hq₁ (by positivity) ?_; gcongr

/-- **Corollary 1, Flow Range Bound (line 466)**: for speeds $v$ between a lower speed $V_e > 0$
and the free-flow limit ($V_e \le v$), with $q_1 \ge 0$ and $r > 0$, the instantaneous detector
flow `instantDetectorFlow q₁ r v` lies in the interval $[q_0, q_1]$ where
$q_0 = \text{downstreamEqFlow } q_1\ r\ V_e = \frac{q_1}{1 + r / V_e}$; symmetrically, for
accelerating speeds $0 < v \le V_e$, `instantDetectorFlow q₁ r v` lies in $[0, q_0]$. -/
theorem instantDetectorFlow_mem_Icc {q₁ r V_e v : ℝ}
    (hq₁ : 0 ≤ q₁) (hr : 0 < r) (hVe : 0 < V_e) (hv : 0 < v) :
    (v ≤ V_e → instantDetectorFlow q₁ r v ∈ Icc 0 (downstreamEqFlow q₁ r V_e)) ∧
      (V_e ≤ v → instantDetectorFlow q₁ r v ∈ Icc (downstreamEqFlow q₁ r V_e) q₁) := by
  refine ⟨fun hle ↦ ⟨?_, ?_⟩, fun hge ↦ ⟨?_, ?_⟩⟩
  · rw [instantDetectorFlow_apply]; positivity
  · rw [downstreamEqFlow_apply, ← instantDetectorFlow_apply]
    exact instantDetectorFlow_mono_of_pos hq₁ hr.le hv hle
  · rw [downstreamEqFlow_apply, ← instantDetectorFlow_apply]
    exact instantDetectorFlow_mono_of_pos hq₁ hr.le hVe hge
  · rw [instantDetectorFlow_apply]; exact div_le_self hq₁ (by linarith [div_pos hr hv])

end Papers.arxiv_2506_13393
