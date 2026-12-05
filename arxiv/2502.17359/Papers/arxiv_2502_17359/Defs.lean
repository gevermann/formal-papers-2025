module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri, Thomas
   Kjær Rasmussen, Otto Anker Nielsen, "Travel Time Reliability in Stochastic Kinematic Flow
   Models", arXiv:2502.17359 (v1), https://arxiv.org/abs/2502.17359v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TrafficNetwork.ConcaveFlux
public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Moments.Variance

/-!
# Definitions for Travel Time Reliability in Stochastic Kinematic Wave Models

Core structures and mathematical definitions for Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, and Otto Anker Nielsen,
*Travel Time Reliability in Stochastic Kinematic Wave Models* (`arXiv:2502.17359v1`).
-/

namespace Papers.arxiv_2502_17359

noncomputable section

@[expose] public section

/-- Homogeneous freeway corridor with concave fundamental diagram `q : ℝ → ℝ` on `[0, kj]`
and downstream bottleneck capacity `qbn` (`Reliability_KinematicFlow.tex:92-130`). -/
structure FundamentalDiagramData where
  /-- Jam density `k_j > 0`. -/
  kj : ℝ
  /-- Fundamental flow-density diagram `Q(k)`. -/
  q : ℝ → ℝ
  /-- Concavity and boundary conditions `Q(0) = Q(k_j) = 0`. -/
  hk : TrafficNetwork.IsConcaveTrafficFlux kj q
  /-- Corridor length `l > 0`. -/
  l : ℝ
  hl : 0 < l
  /-- Downstream bottleneck capacity `q_{bn} > 0`. -/
  qbn : ℝ
  hqbn : 0 < qbn

/-- Critical density `k_crit = argmax_{k ∈ [0, k_j]} Q(k)` (`Reliability_KinematicFlow.tex:102`). -/
def FundamentalDiagramData.kCrit (D : FundamentalDiagramData) : ℝ :=
  TrafficNetwork.fluxMaximizer D.q D.kj

@[simp]
theorem FundamentalDiagramData.kCrit_def (D : FundamentalDiagramData) :
    D.kCrit = TrafficNetwork.fluxMaximizer D.q D.kj := rfl

/-- Maximum capacity flow `q_max = Q(k_crit)`. -/
def FundamentalDiagramData.qMax (D : FundamentalDiagramData) : ℝ :=
  D.q D.kCrit

@[simp]
theorem FundamentalDiagramData.qMax_def (D : FundamentalDiagramData) :
    D.qMax = D.q D.kCrit := rfl

/-- Uncongested inverse density `k(q)` on `[0, k_crit]` (`Reliability_KinematicFlow.tex:928`). -/
def FundamentalDiagramData.freeFlowDensity (D : FundamentalDiagramData) (γ : ℝ) : ℝ :=
  TrafficNetwork.freeFlowInv D.q D.kj γ

@[simp]
theorem FundamentalDiagramData.freeFlowDensity_def (D : FundamentalDiagramData) (γ : ℝ) :
    D.freeFlowDensity γ = TrafficNetwork.freeFlowInv D.q D.kj γ := rfl

/-- Space-mean speed `v(k) = Q(k) / k` (`Reliability_KinematicFlow.tex:125`). -/
def FundamentalDiagramData.avgSpeed (D : FundamentalDiagramData) (k : ℝ) : ℝ :=
  D.q k / k

@[simp]
theorem FundamentalDiagramData.avgSpeed_def (D : FundamentalDiagramData) (k : ℝ) :
    D.avgSpeed k = D.q k / k := rfl

/-- Aggressive driving behavior on the uncongested branch: `v''(k) ≤ 0` on `(0, k_crit)`
(`Reliability_KinematicFlow.tex:125, 204, 246`). -/
def IsAggressiveDriving (D : FundamentalDiagramData) : Prop :=
  ContDiffOn ℝ 2 D.avgSpeed (Set.Ioo 0 D.kCrit) ∧
    ∀ k ∈ Set.Ioo 0 D.kCrit, iteratedDeriv 2 D.avgSpeed k ≤ 0

@[simp]
theorem isAggressiveDriving_iff (D : FundamentalDiagramData) :
    IsAggressiveDriving D ↔
      ContDiffOn ℝ 2 D.avgSpeed (Set.Ioo 0 D.kCrit) ∧
        ∀ k ∈ Set.Ioo 0 D.kCrit, iteratedDeriv 2 D.avgSpeed k ≤ 0 :=
  Iff.rfl

/-- Change in cumulative count per unit distance `dN/dx = q / q'(k) - k` along a characteristic
carrying flow `q` and density `k` (`Reliability_KinematicFlow.tex:352`). -/
def charFluxChange (qVal kVal qDeriv : ℝ) : ℝ :=
  qVal / qDeriv - kVal

@[simp]
theorem charFluxChange_apply (qVal kVal qDeriv : ℝ) :
    charFluxChange qVal kVal qDeriv = qVal / qDeriv - kVal := rfl

/-- Change in cumulative count per unit distance `dN/dx(q) = q k'(q) - k(q)` written in terms
of the inverse density function `k(q)` (`Reliability_KinematicFlow.tex:352`). -/
def charFluxChangeInv (kInv kInvDeriv : ℝ → ℝ) (qVal : ℝ) : ℝ :=
  qVal * kInvDeriv qVal - kInv qVal

@[simp]
theorem charFluxChangeInv_apply (kInv kInvDeriv : ℝ → ℝ) (qVal : ℝ) :
    charFluxChangeInv kInv kInvDeriv qVal = qVal * kInvDeriv qVal - kInv qVal := rfl

/-- Denormalization residual travel-time function `Λ(q, τ)` defined in Eq. (10)
(`\label{eq:trti_denorm}`, `Reliability_KinematicFlow.tex:747-750`). -/
def denormResidual (kInv kInvDeriv : ℝ → ℝ) (qb qVal tau : ℝ) : ℝ :=
  kInvDeriv (qVal + qb) - kInvDeriv qVal -
    ((charFluxChangeInv kInv kInvDeriv (qVal + qb) - charFluxChangeInv kInv kInvDeriv qVal -
      qb * (kInvDeriv qVal - tau)) / (qVal + qb)) + tau

@[simp]
theorem denormResidual_apply (kInv kInvDeriv : ℝ → ℝ) (qb qVal tau : ℝ) :
    denormResidual kInv kInvDeriv qb qVal tau =
      kInvDeriv (qVal + qb) - kInvDeriv qVal -
        ((charFluxChangeInv kInv kInvDeriv (qVal + qb) - charFluxChangeInv kInv kInvDeriv qVal -
          qb * (kInvDeriv qVal - tau)) / (qVal + qb)) + tau := rfl

/-- Differential cumulative flow bound `E` defined in the unnumbered display
(`Reliability_KinematicFlow.tex:592-595`). -/
def fluxDiffE (kInv kInvDeriv : ℝ → ℝ) (qBc qBar qBarStar : ℝ) : ℝ :=
  (kInvDeriv qBc * (qBc - qBarStar) - kInvDeriv qBc * (qBc - qBar)) -
    (kInv qBarStar - kInv qBar)

@[simp]
theorem fluxDiffE_apply (kInv kInvDeriv : ℝ → ℝ) (qBc qBar qBarStar : ℝ) :
    fluxDiffE kInv kInvDeriv qBc qBar qBarStar =
      (kInvDeriv qBc * (qBc - qBarStar) - kInvDeriv qBc * (qBc - qBar)) -
        (kInv qBarStar - kInv qBar) := rfl

/-- Parameters of the trapezoidal upstream boundary demand profile
(`Reliability_KinematicFlow.tex:135-144`). -/
structure TrapezoidalDemandParams where
  /-- Initial pre-peak flow `q_b ≥ 0`. -/
  qb : ℝ
  hqb : 0 ≤ qb
  /-- Post-peak end flow `q_e ≥ 0`. -/
  qe : ℝ
  hqe : 0 ≤ qe
  /-- End time of peak plateau `t_{pe} ≥ 0`. -/
  tpe : ℝ
  htpe : 0 ≤ tpe
  /-- Auxiliary offset parameter `t_e` appearing in literal Eq. (9). -/
  te : ℝ
  /-- Ramp-up rate `a > 0`. -/
  a : ℝ
  ha : 0 < a
  /-- Ramp-down rate `b > 0`. -/
  b : ℝ
  hb : 0 < b

/-- Literal 4-branch upstream boundary flow formula written in Eq. (9)
(`Reliability_KinematicFlow.tex:135-142`). -/
def eq9LiteralInflow (P : TrapezoidalDemandParams) (qp t : ℝ) : ℝ :=
  if t ≤ (qp - P.qb) / P.a then
    P.qb + P.a * t
  else if t ≤ P.tpe then
    qp
  else if t ≤ qp / (P.qe * P.b) + P.tpe then
    qp - P.b * (P.te - t)
  else
    P.qe

@[simp]
theorem eq9LiteralInflow_apply (P : TrapezoidalDemandParams) (qp t : ℝ) :
    eq9LiteralInflow P qp t =
      if t ≤ (qp - P.qb) / P.a then
        P.qb + P.a * t
      else if t ≤ P.tpe then
        qp
      else if t ≤ qp / (P.qe * P.b) + P.tpe then
        qp - P.b * (P.te - t)
      else
        P.qe := rfl

/-- Repaired continuous trapezoidal upstream boundary flow `q(0, t)` for `t ≥ 0`,
extended by `q_b` for `t < 0` (`Reliability_KinematicFlow.tex:135-144`, see `README.md`). -/
def repairedTrapezoidalInflow (P : TrapezoidalDemandParams) (qp t : ℝ) : ℝ :=
  if t ≤ 0 then
    P.qb
  else if t ≤ (qp - P.qb) / P.a then
    P.qb + P.a * t
  else if t ≤ P.tpe then
    qp
  else if t ≤ P.tpe + (qp - P.qe) / P.b then
    qp - P.b * (t - P.tpe)
  else
    P.qe

@[simp]
theorem repairedTrapezoidalInflow_apply (P : TrapezoidalDemandParams) (qp t : ℝ) :
    repairedTrapezoidalInflow P qp t =
      if t ≤ 0 then
        P.qb
      else if t ≤ (qp - P.qb) / P.a then
        P.qb + P.a * t
      else if t ≤ P.tpe then
        qp
      else if t ≤ P.tpe + (qp - P.qe) / P.b then
        qp - P.b * (t - P.tpe)
      else
        P.qe := rfl

/-- Exact cumulative upstream inflow `N(0, t) = ∫_0^t q(0, s) ds` for the repaired
trapezoidal inflow profile when `q_b ≤ q_p`, `(q_p - q_b)/a ≤ t_{pe}`, and `q_e ≤ q_p`. -/
def repairedCumInflow (P : TrapezoidalDemandParams) (qp t : ℝ) : ℝ :=
  let t1 := (qp - P.qb) / P.a
  let t2 := P.tpe + (qp - P.qe) / P.b
  if t ≤ 0 then
    P.qb * t
  else if t ≤ t1 then
    P.qb * t + P.a * t ^ 2 / 2
  else if t ≤ P.tpe then
    P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (t - t1)
  else if t ≤ t2 then
    P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
      qp * (t - P.tpe) - P.b * (t - P.tpe) ^ 2 / 2
  else
    P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
      qp * (t2 - P.tpe) - P.b * (t2 - P.tpe) ^ 2 / 2 + P.qe * (t - t2)

@[simp]
theorem repairedCumInflow_apply (P : TrapezoidalDemandParams) (qp t : ℝ) :
    repairedCumInflow P qp t =
      let t1 := (qp - P.qb) / P.a
      let t2 := P.tpe + (qp - P.qe) / P.b
      if t ≤ 0 then
        P.qb * t
      else if t ≤ t1 then
        P.qb * t + P.a * t ^ 2 / 2
      else if t ≤ P.tpe then
        P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (t - t1)
      else if t ≤ t2 then
        P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
          qp * (t - P.tpe) - P.b * (t - P.tpe) ^ 2 / 2
      else
        P.qb * t1 + P.a * t1 ^ 2 / 2 + qp * (P.tpe - t1) +
          qp * (t2 - P.tpe) - P.b * (t2 - P.tpe) ^ 2 / 2 + P.qe * (t - t2) := rfl

/-- Legendre-Fenchel rate `R(w) = sup_{k ∈ [0, 1]} (k(1 - k) - w k)` (for `w ≥ -1`) in the
normalized Greenshields fundamental diagram `Q(k) = k(1 - k)`. -/
def greenshieldsLegendreFlux (w : ℝ) : ℝ :=
  if w ≤ 1 then (1 - w) ^ 2 / 4 else 0

@[simp]
theorem greenshieldsLegendreFlux_apply (w : ℝ) :
    greenshieldsLegendreFlux w = if w ≤ 1 then (1 - w) ^ 2 / 4 else 0 := rfl

/-- Newell-Lax-Hopf candidate cumulative count `N(0, s) + (t - s) R(x / (t - s))`
emanating from upstream time `s < t` to `(x, t)` (`Reliability_KinematicFlow.tex:154-157`). -/
def newellCharCount (N0 : ℝ → ℝ) (x t s : ℝ) : ℝ :=
  N0 s + (t - s) * greenshieldsLegendreFlux (x / (t - s))

@[simp]
theorem newellCharCount_apply (N0 : ℝ → ℝ) (x t s : ℝ) :
    newellCharCount N0 x t s = N0 s + (t - s) * greenshieldsLegendreFlux (x / (t - s)) := rfl

/-- Newell-Lax-Hopf variational cumulative count `N(x, t)` at spacetime point `(x, t)`
(`Reliability_KinematicFlow.tex:154-157`, Lemma 2.1). -/
def newellVariationalCount (N0 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  sInf { y : ℝ | ∃ s < t, y = newellCharCount N0 x t s }

@[simp]
theorem newellVariationalCount_apply (N0 : ℝ → ℝ) (x t : ℝ) :
    newellVariationalCount N0 x t = sInf { y : ℝ | ∃ s < t, y = newellCharCount N0 x t s } := rfl

/-- Vehicle travel time `τ(t) = inf { T ≥ 0 : N(l, t + T) > N(0, t) }` from Eq. (8)
(`Reliability_KinematicFlow.tex:128-130`). -/
def vehicleTravelTime (N0 Ndown : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf { T : ℝ | 0 ≤ T ∧ N0 t < Ndown (t + T) }

@[simp]
theorem vehicleTravelTime_apply (N0 Ndown : ℝ → ℝ) (t : ℝ) :
    vehicleTravelTime N0 Ndown t = sInf { T : ℝ | 0 ≤ T ∧ N0 t < Ndown (t + T) } := rfl

end

end

end Papers.arxiv_2502_17359
