module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Xia, Yihong Zhou, Iacopo Savelli,
   Thomas Morstyn, "Bilevel Transmission Expansion Planning with Joint Chance-Constrained
   Dispatch", arXiv:2505.11273, https://arxiv.org/abs/2505.11273. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Bilevel Transmission Expansion Planning (TEP) Definitions

Complete formalization of the bilevel transmission expansion planning (TEP) model with dynamic
volumetric and capacity-based network tariffs and lower-level RHS-WDRJCC market clearing under
SLA, LA, and W-CVaR convex approximations (`arXiv:2505.11273`, Section 2 and Appendices F–G).

## Main declarations

* `Papers.arxiv_2505_11273.TransmissionNetwork`: Network topology, participant sets, bids,
  capacity limits, investment costs, PTDF matrices, wind forecast errors, and SLA/W-CVaR
  parameters.
* `Papers.arxiv_2505_11273.UpperLevelDecision`, `MarketDispatch`, `SLAAuxiliary`,
  `WCVaRAuxiliary`, `MarketDuals`, `SLADuals`, `WCVaRDuals`: Primal and dual variable structures
  for upper-level planning and lower-level market clearing.
* `Papers.arxiv_2505_11273.upperLevelObj`, `investmentCost`, `volumetricRevenueR`,
  `volumetricRevenueP`, `volumetricRevenue`, `capacityRevenue`, `merchandisingSurplus`,
  `grossMerchandisingSurplus`: Upper-level financial quantities (eqs. `eq:upper_obj`,
  `eq:uppere`–`eq:upperl`, `eq:MIQCPSLAg`).
* `Papers.arxiv_2505_11273.lowerLevelObj`, `netFlow`, `lineCapacity`, `IsLowerLevelBaseFeasible`,
  `IsLowerLevelSLAFeasible`, `IsLowerLevelLAFeasible`, `IsLowerLevelWCVaRFeasible`: Lower-level
  market-clearing objective and feasible regions (eqs. `eq:lower`, `eq:bilevel:SLA`,
  `eq:bilevel:LA`, `eq:WCVARa`–`eq:WCVARf`).
* `Papers.arxiv_2505_11273.congestionDualSLA`, `congestionDualLA`, `congestionDualWCVaR`,
  `lmp`, `IsKKTSLA`, `IsKKTLA`, `IsKKTWCVaR`: KKT optimality conditions and locational marginal
  prices (Appendices F.2 and G).
-/

public section

namespace Papers.arxiv_2505_11273

open scoped BigOperators

section NetworkStructures

/-- Specification of a transmission expansion planning (TEP) network and market clearing
environment (`manuscript.tex`, Section 2 and Nomenclature). Investment periods are indexed by
`Fin nT` (0-indexed, corresponding to `t = 1, ..., T`), and wind error samples by `Fin N`. -/
structure TransmissionNetwork (nT N : ℕ) (S B L C ΩG ΩD ΩW : Type*)
    [Fintype S] [Fintype B] [Fintype L] [Fintype C] where
  /-- Eligible transmission lines for reconductoring (`L^R ⊆ L`). -/
  linesR : Finset L
  /-- Eligible transmission corridors for parallel expansion (`L^P ⊆ L`). -/
  linesP : Finset L
  /-- Discrete lumpy capacity expansion factors `J` for reconductoring. -/
  capFactors : Finset ℝ
  /-- Discrete candidate circuit counts `M` for parallel line expansion. -/
  circuitCounts : Finset ℕ
  /-- Generators located at bus `b` in investment period `t` and scenario `s` (`Ω^G_{t,s,b}`). -/
  genAt : Fin nT → S → B → Finset ΩG
  /-- Consumers located at bus `b` in investment period `t` and scenario `s` (`Ω^D_{t,s,b}`). -/
  demAt : Fin nT → S → B → Finset ΩD
  /-- Wind farms located at bus `b` in investment period `t` and scenario `s` (`Ω^W_{t,s,b}`). -/
  windAt : Fin nT → S → B → Finset ΩW
  /-- Number of parallel circuits installed on corridor `l` under configuration `c` (`I_{c,l}`). -/
  circuitsOf : C → L → ℕ
  /-- Discount rate `r`. -/
  discountRate : ℝ
  /-- Operational-to-investment scaling factor `Ψ`. -/
  scaleFactor : ℝ
  /-- Gross demand bid prices `c^d_{t,s,k,b}`. -/
  demBid : Fin nT → S → B → ΩD → ℝ
  /-- Gross generator marginal costs `c^g_{t,s,k,b}`. -/
  genCost : Fin nT → S → B → ΩG → ℝ
  /-- Wind curtailment costs `c^{cur}_{t,s,k,b}`. -/
  curtailCost : Fin nT → S → B → ΩW → ℝ
  /-- Fixed investment cost `K^{fix}_l` for reconductoring or parallel line expansion. -/
  fixedCost : L → ℝ
  /-- Variable reconductoring investment cost `K^{var}_l`. -/
  varCost : L → ℝ
  /-- Existing thermal capacity `F^0_l` of line `l`. -/
  baseCap : L → ℝ
  /-- Candidate parallel line thermal capacity `F^C_l` of corridor `l`. -/
  candCap : L → ℝ
  /-- Network cost allocation factor `δ_{l,b}`. -/
  allocFactor : L → B → ℝ
  /-- Capacity-to-volumetric revenue ratio `ρ^{VC}`. -/
  capToVolRatio : ℝ
  /-- Minimum generation limit `g^{min}`. -/
  gMin : Fin nT → S → B → ΩG → ℝ
  /-- Maximum generation limit `g^{max}`. -/
  gMax : Fin nT → S → B → ΩG → ℝ
  /-- Minimum demand limit `d^{min}`. -/
  dMin : Fin nT → S → B → ΩD → ℝ
  /-- Maximum demand limit `d^{max}`. -/
  dMax : Fin nT → S → B → ΩD → ℝ
  /-- Maximum installed wind capacity `p^{w,max}`. -/
  pwMax : Fin nT → S → B → ΩW → ℝ
  /-- Forecasted wind power `p^{w,fore}`. -/
  pwFore : Fin nT → S → B → ΩW → ℝ
  /-- Power Transfer Distribution Factor `s_{b,l,c}`. -/
  ptdf : B → L → C → ℝ
  /-- Wind forecast error samples `e_{t,s,k,b,i}` for `i ∈ Fin N`. -/
  windErr : Fin nT → S → B → ΩW → Fin N → ℝ
  /-- Pre-computed upper-flow quantile `Q^{max}_{t,s,l,c}` for SLA. -/
  qMax : Fin nT → S → L → C → ℝ
  /-- Pre-computed lower-flow quantile `Q^{min}_{t,s,l,c}` for SLA. -/
  qMin : Fin nT → S → L → C → ℝ
  /-- Risk tolerance `ε ∈ (0, 1)`. -/
  riskLevel : ℝ
  /-- Wasserstein ball radius `θ > 0`. -/
  wassRadius : ℝ
  /-- SLA/LA slope parameter vector `κ_i ∈ [0, 1]`. -/
  kappa : Fin N → ℝ
  /-- W-CVaR upper-flow weight `w^{max}_{t,s,l}`. -/
  wMax : Fin nT → S → L → ℝ
  /-- W-CVaR lower-flow weight `w^{min}_{t,s,l}`. -/
  wMin : Fin nT → S → L → ℝ

/-- Upper-level planning decisions `Ξ_{UL}` (`manuscript.tex`, Section 2.1). -/
structure UpperLevelDecision (nT : ℕ) (S B L C ΩG ΩD ΩW : Type*) where
  /-- Binary lumpy reconductoring investment indicator `b^R_{t,l,j}`. -/
  bR : Fin nT → L → ℝ → ℝ
  /-- Cumulative binary reconductoring activation `z^R_{t,l}`. -/
  zR : Fin nT → L → ℝ
  /-- Binary configuration activation indicator `o_{t,c}`. -/
  o : Fin nT → C → ℝ
  /-- Binary parallel expansion circuit indicator `z^P_{t,l,m}`. -/
  zP : Fin nT → L → ℕ → ℝ
  /-- Capacity-based network tariff `τ^C`. -/
  tauC : ℝ
  /-- Volumetric network tariff `τ^V_l`. -/
  tauV : L → ℝ
  /-- Actual consumer marginal benefit `c_hat^d_{t,s,k,b}`. -/
  demBidHat : Fin nT → S → B → ΩD → ℝ
  /-- Actual generator marginal cost `c_hat^g_{t,s,k,b}`. -/
  genCostHat : Fin nT → S → B → ΩG → ℝ
  /-- Actual wind marginal cost `c_hat^w_{t,s,k,b}`. -/
  windCostHat : Fin nT → S → B → ΩW → ℝ

/-- Lower-level market dispatch primal variables (`manuscript.tex`, Section 2.2). -/
structure MarketDispatch (nT : ℕ) (S B ΩG ΩD ΩW : Type*) where
  /-- Cleared demand quantity `d_{t,s,k,b}`. -/
  dem : Fin nT → S → B → ΩD → ℝ
  /-- Cleared conventional generation quantity `g_{t,s,k,b}`. -/
  gen : Fin nT → S → B → ΩG → ℝ
  /-- Scheduled wind generation `p^{w,sch}_{t,s,k,b}`. -/
  pwSch : Fin nT → S → B → ΩW → ℝ
  /-- Scheduled wind curtailment `p^{w,cur}_{t,s,k,b}`. -/
  pwCur : Fin nT → S → B → ΩW → ℝ

/-- Auxiliary lower-level variables `(u_{t,s}, v_{t,s,i})` for SLA and LA
(`manuscript.tex`, eq. `eq:bilevel:SLA`). -/
structure SLAAuxiliary (nT N : ℕ) (S : Type*) where
  /-- Ancillary scalar variable `u_{t,s}`. -/
  u : Fin nT → S → ℝ
  /-- Ancillary per-sample slack `v_{t,s,i}`. -/
  v : Fin nT → S → Fin N → ℝ

/-- Auxiliary lower-level variables `(α_{t,s,i}, β_{t,s}, τ_{t,s})` for W-CVaR
(`manuscript.tex`, Appendix G.2). -/
structure WCVaRAuxiliary (nT N : ℕ) (S : Type*) where
  /-- Ancillary per-sample variable `α_{t,s,i}`. -/
  alpha : Fin nT → S → Fin N → ℝ
  /-- Ancillary norm-bound variable `β_{t,s}`. -/
  beta : Fin nT → S → ℝ
  /-- Ancillary VaR shift variable `τ_{t,s}`. -/
  tau : Fin nT → S → ℝ

/-- Common lower-level market-clearing dual variables (`manuscript.tex`, Section 2.2). -/
structure MarketDuals (nT : ℕ) (S B ΩG ΩD ΩW : Type*) where
  /-- Power balance dual variable `π_{t,s}`. -/
  pi : Fin nT → S → ℝ
  /-- Lower generation bound dual `φ^{G,min}_{t,s,k,b}`. -/
  phiGMin : Fin nT → S → B → ΩG → ℝ
  /-- Upper generation bound dual `φ^{G,max}_{t,s,k,b}`. -/
  phiGMax : Fin nT → S → B → ΩG → ℝ
  /-- Lower demand bound dual `φ^{D,min}_{t,s,k,b}`. -/
  phiDMin : Fin nT → S → B → ΩD → ℝ
  /-- Upper demand bound dual `φ^{D,max}_{t,s,k,b}`. -/
  phiDMax : Fin nT → S → B → ΩD → ℝ
  /-- Wind balance equality dual `φ^{W,sch}_{t,s,k,b}`. -/
  phiWSch : Fin nT → S → B → ΩW → ℝ
  /-- Lower wind curtailment bound dual `φ^{W,cur,min}_{t,s,k,b}`. -/
  phiWCurMin : Fin nT → S → B → ΩW → ℝ
  /-- Upper wind curtailment bound dual `φ^{W,cur,max}_{t,s,k,b}`. -/
  phiWCurMax : Fin nT → S → B → ΩW → ℝ

/-- SLA/LA chance-constraint dual variables (`manuscript.tex`, eq. `eq:bilevel:SLA`). -/
structure SLADuals (nT N : ℕ) (S L : Type*) where
  /-- Dual for `-u_{t,s} ≤ 0`. -/
  muUMin : Fin nT → S → ℝ
  /-- Dual for `-v_{t,s,i} ≤ 0`. -/
  muVMin : Fin nT → S → Fin N → ℝ
  /-- Dual for the Wasserstein budget constraint `eq:SLAb`. -/
  mu1 : Fin nT → S → ℝ
  /-- Dual for the upper-flow sample constraint `eq:SLAc`. -/
  mu2 : Fin nT → S → L → Fin N → ℝ
  /-- Dual for the lower-flow sample constraint `eq:SLAd`. -/
  mu3 : Fin nT → S → L → Fin N → ℝ
  /-- Dual for the upper-flow quantile strengthening constraint `eq:SLAe`. -/
  mu4 : Fin nT → S → L → ℝ
  /-- Dual for the lower-flow quantile strengthening constraint `eq:SLAf`. -/
  mu5 : Fin nT → S → L → ℝ

/-- W-CVaR chance-constraint dual variables (`manuscript.tex`, Appendix G.2). -/
structure WCVaRDuals (nT N : ℕ) (S L : Type*) where
  /-- Dual for `-α_{t,s,i} ≤ 0`. -/
  muAlphaMin : Fin nT → S → Fin N → ℝ
  /-- Dual for the CVaR budget constraint `eq:WCVARb`. -/
  mu1 : Fin nT → S → ℝ
  /-- Dual for the upper-flow constraint `eq:WCVARc`. -/
  mu2 : Fin nT → S → L → Fin N → ℝ
  /-- Dual for the lower-flow constraint `eq:WCVARd`. -/
  mu3 : Fin nT → S → L → Fin N → ℝ
  /-- Dual for `w^{max}_{t,s,l} - β_{t,s} ≤ 0` (`eq:WCVARe`). -/
  mu4 : Fin nT → S → L → ℝ
  /-- Dual for `w^{min}_{t,s,l} - β_{t,s} ≤ 0` (`eq:WCVARf`). -/
  mu5 : Fin nT → S → L → ℝ

end NetworkStructures

section UpperAndLowerFormulation

variable {nT N : ℕ} {S B L C ΩG ΩD ΩW : Type*}
variable [Fintype S] [Fintype B] [Fintype L] [Fintype C]

/-- Per-bus volumetric tariff surcharge in period `t`:
`∑_{l ∈ L^R} z^R_{t,l} τ^V_l δ_{l,b} + ∑_{l ∈ L^P} ∑_{m ∈ M} z^P_{t,l,m} τ^V_l δ_{l,b}`
(`manuscript.tex`, eqs. `eq:upperb`–`eq:upperd`). -/
def busVolumetricTariff (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (t : Fin nT) (b : B) : ℝ :=
  (∑ l ∈ net.linesR, ul.zR t l * ul.tauV l * net.allocFactor l b) +
  (∑ l ∈ net.linesP, ∑ m ∈ net.circuitCounts, ul.zP t l m * ul.tauV l * net.allocFactor l b)

theorem busVolumetricTariff_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (t : Fin nT) (b : B) :
    busVolumetricTariff net ul t b =
      (∑ l ∈ net.linesR, ul.zR t l * ul.tauV l * net.allocFactor l b) +
      (∑ l ∈ net.linesP, ∑ m ∈ net.circuitCounts,
        ul.zP t l m * ul.tauV l * net.allocFactor l b) := by
  rfl

/-- Actual marginal benefit and cost equations (`manuscript.tex`, eqs. `eq:upperb`–`eq:upperd`). -/
def HasActualBids (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) : Prop :=
  (∀ t s b, ∀ k ∈ net.demAt t s b,
    ul.demBidHat t s b k = net.demBid t s b k - busVolumetricTariff net ul t b) ∧
  (∀ t s b, ∀ k ∈ net.genAt t s b,
    ul.genCostHat t s b k = net.genCost t s b k + busVolumetricTariff net ul t b) ∧
  (∀ t s b, ∀ k ∈ net.windAt t s b,
    ul.windCostHat t s b k = busVolumetricTariff net ul t b)

theorem hasActualBids_iff (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) :
    HasActualBids net ul ↔
      (∀ t s b, ∀ k ∈ net.demAt t s b,
        ul.demBidHat t s b k = net.demBid t s b k - busVolumetricTariff net ul t b) ∧
      (∀ t s b, ∀ k ∈ net.genAt t s b,
        ul.genCostHat t s b k = net.genCost t s b k + busVolumetricTariff net ul t b) ∧
      (∀ t s b, ∀ k ∈ net.windAt t s b,
        ul.windCostHat t s b k = busVolumetricTariff net ul t b) := by
  rfl

/-- Total investment cost `C_t` in period `t` (`manuscript.tex`, eq. `eq:upperf`). -/
noncomputable def investmentCost (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (t : Fin nT) : ℝ :=
  by
    classical
    exact
      (∑ l ∈ net.linesR, ∑ j ∈ net.capFactors.erase 0,
        (net.fixedCost l * ul.bR t l j + net.varCost l * j * ul.bR t l j * net.baseCap l)) +
      (∑ l ∈ net.linesP, net.fixedCost l *
        ((∑ m ∈ net.circuitCounts, (m : ℝ) * ul.zP t l m) -
          if h : 0 < (t : ℕ) then
            ∑ m ∈ net.circuitCounts, (m : ℝ) * ul.zP ⟨(t : ℕ) - 1, by omega⟩ l m
          else 0))

theorem investmentCost_def [DecidableEq ℝ] (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (t : Fin nT) :
    investmentCost net ul t =
      (∑ l ∈ net.linesR, ∑ j ∈ net.capFactors.erase 0,
        (net.fixedCost l * ul.bR t l j + net.varCost l * j * ul.bR t l j * net.baseCap l)) +
      (∑ l ∈ net.linesP, net.fixedCost l *
        ((∑ m ∈ net.circuitCounts, (m : ℝ) * ul.zP t l m) -
          if h : 0 < (t : ℕ) then
            ∑ m ∈ net.circuitCounts, (m : ℝ) * ul.zP ⟨(t : ℕ) - 1, by omega⟩ l m
          else 0)) := by
  unfold investmentCost
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_erase]

/-- Discount factor `1 / (1 + r)^t` for 0-indexed period `t : Fin nT`
(corresponding to `1 / (1 + r)^(t - 1)` for 1-indexed `t ∈ {1, ..., T}`). -/
noncomputable def discountFactor (r : ℝ) (t : Fin nT) : ℝ :=
  1 / (1 + r) ^ (t : ℕ)

theorem discountFactor_def (r : ℝ) (t : Fin nT) :
    discountFactor r t = 1 / (1 + r) ^ (t : ℕ) := by
  rfl

/-- Upper-level long-term social welfare objective (`manuscript.tex`, eq. `eq:upper_obj`). -/
noncomputable def upperLevelObj (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) : ℝ :=
  ∑ t : Fin nT, discountFactor net.discountRate t *
    ((∑ s : S, ∑ b : B, net.scaleFactor *
      ((∑ k ∈ net.demAt t s b, net.demBid t s b k * disp.dem t s b k) -
       (∑ k ∈ net.genAt t s b, net.genCost t s b k * disp.gen t s b k) -
       (∑ k ∈ net.windAt t s b, net.curtailCost t s b k * disp.pwCur t s b k))) -
      investmentCost net ul t)

theorem upperLevelObj_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) :
    upperLevelObj net ul disp =
      ∑ t : Fin nT, discountFactor net.discountRate t *
        ((∑ s : S, ∑ b : B, net.scaleFactor *
          ((∑ k ∈ net.demAt t s b, net.demBid t s b k * disp.dem t s b k) -
           (∑ k ∈ net.genAt t s b, net.genCost t s b k * disp.gen t s b k) -
           (∑ k ∈ net.windAt t s b, net.curtailCost t s b k * disp.pwCur t s b k))) -
          investmentCost net ul t) := by
  rfl

/-- Volumetric charge revenue from reconductored line `l` (`manuscript.tex`, eq. `eq:upperg`). -/
def volumetricRevenueR (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) (l : L) : ℝ :=
  net.scaleFactor * ∑ s : S, ∑ b : B,
    ul.zR t l * ul.tauV l * net.allocFactor l b *
      ((∑ k ∈ net.genAt t s b, disp.gen t s b k) +
       (∑ k ∈ net.demAt t s b, disp.dem t s b k) +
       (∑ k ∈ net.windAt t s b, disp.pwSch t s b k))

theorem volumetricRevenueR_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) (l : L) :
    volumetricRevenueR net ul disp t l =
      net.scaleFactor * ∑ s : S, ∑ b : B,
        ul.zR t l * ul.tauV l * net.allocFactor l b *
          ((∑ k ∈ net.genAt t s b, disp.gen t s b k) +
           (∑ k ∈ net.demAt t s b, disp.dem t s b k) +
           (∑ k ∈ net.windAt t s b, disp.pwSch t s b k)) := by
  rfl

/-- Volumetric charge revenue from parallel-expanded corridor `l`
(`manuscript.tex`, eq. `eq:upperh`). -/
def volumetricRevenueP (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) (l : L) : ℝ :=
  net.scaleFactor * ∑ s : S, ∑ b : B, ∑ m ∈ net.circuitCounts,
    ul.zP t l m * ul.tauV l * net.allocFactor l b *
      ((∑ k ∈ net.genAt t s b, disp.gen t s b k) +
       (∑ k ∈ net.demAt t s b, disp.dem t s b k) +
       (∑ k ∈ net.windAt t s b, disp.pwSch t s b k))

theorem volumetricRevenueP_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) (l : L) :
    volumetricRevenueP net ul disp t l =
      net.scaleFactor * ∑ s : S, ∑ b : B, ∑ m ∈ net.circuitCounts,
        ul.zP t l m * ul.tauV l * net.allocFactor l b *
          ((∑ k ∈ net.genAt t s b, disp.gen t s b k) +
           (∑ k ∈ net.demAt t s b, disp.dem t s b k) +
           (∑ k ∈ net.windAt t s b, disp.pwSch t s b k)) := by
  rfl

/-- Total volumetric network charge revenue `VC_t` (`manuscript.tex`, eq. `eq:upperi`). -/
def volumetricRevenue (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) : ℝ :=
  (∑ l ∈ net.linesR, volumetricRevenueR net ul disp t l) +
  (∑ l ∈ net.linesP, volumetricRevenueP net ul disp t l)

theorem volumetricRevenue_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) :
    volumetricRevenue net ul disp t =
      (∑ l ∈ net.linesR, volumetricRevenueR net ul disp t l) +
      (∑ l ∈ net.linesP, volumetricRevenueP net ul disp t l) := by
  rfl

/-- Capacity-based network charge revenue `CC_t` (`manuscript.tex`, eq. `eq:upperj`). -/
def capacityRevenue (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (t : Fin nT) : ℝ :=
  net.scaleFactor * ∑ s : S, ∑ b : B, ul.tauC *
    ((∑ k ∈ net.genAt t s b, net.gMax t s b k) +
     (∑ k ∈ net.demAt t s b, net.dMax t s b k) +
     (∑ k ∈ net.windAt t s b, net.pwMax t s b k))

theorem capacityRevenue_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (t : Fin nT) :
    capacityRevenue net ul t =
      net.scaleFactor * ∑ s : S, ∑ b : B, ul.tauC *
        ((∑ k ∈ net.genAt t s b, net.gMax t s b k) +
         (∑ k ∈ net.demAt t s b, net.dMax t s b k) +
         (∑ k ∈ net.windAt t s b, net.pwMax t s b k)) := by
  rfl

/-- Merchandising surplus `MS_t` at period `t` given nodal locational marginal prices `π_{t,s,b}`
(`manuscript.tex`, eq. `eq:uppere`). -/
def merchandisingSurplus (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (price : Fin nT → S → B → ℝ) (t : Fin nT) : ℝ :=
  net.scaleFactor * ∑ s : S, ∑ b : B,
    ((∑ k ∈ net.demAt t s b, price t s b * disp.dem t s b k) -
     (∑ k ∈ net.genAt t s b, price t s b * disp.gen t s b k) -
     (∑ k ∈ net.windAt t s b, price t s b * disp.pwSch t s b k))

theorem merchandisingSurplus_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (price : Fin nT → S → B → ℝ) (t : Fin nT) :
    merchandisingSurplus net disp price t =
      net.scaleFactor * ∑ s : S, ∑ b : B,
        ((∑ k ∈ net.demAt t s b, price t s b * disp.dem t s b k) -
         (∑ k ∈ net.genAt t s b, price t s b * disp.gen t s b k) -
         (∑ k ∈ net.windAt t s b, price t s b * disp.pwSch t s b k)) := by
  rfl

/-- Linearized gross merchandising surplus `MS_t + VC_t` appearing in the single-level revenue
adequacy constraint (`manuscript.tex`, eq. `eq:MIQCPSLAg`). -/
def grossMerchandisingSurplus (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (t : Fin nT) : ℝ :=
  net.scaleFactor * ∑ s : S, ∑ b : B,
    ((∑ k ∈ net.demAt t s b,
        (net.demBid t s b k * disp.dem t s b k -
         md.phiDMax t s b k * net.dMax t s b k +
         md.phiDMin t s b k * net.dMin t s b k)) -
     (∑ k ∈ net.genAt t s b,
        (net.genCost t s b k * disp.gen t s b k +
         md.phiGMax t s b k * net.gMax t s b k -
         md.phiGMin t s b k * net.gMin t s b k)) -
     (∑ k ∈ net.windAt t s b,
        (md.phiWSch t s b k * net.pwFore t s b k +
         md.phiWCurMax t s b k * net.pwFore t s b k +
         net.curtailCost t s b k * disp.pwCur t s b k)))

theorem grossMerchandisingSurplus_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (t : Fin nT) :
    grossMerchandisingSurplus net disp md t =
      net.scaleFactor * ∑ s : S, ∑ b : B,
        ((∑ k ∈ net.demAt t s b,
            (net.demBid t s b k * disp.dem t s b k -
             md.phiDMax t s b k * net.dMax t s b k +
             md.phiDMin t s b k * net.dMin t s b k)) -
         (∑ k ∈ net.genAt t s b,
            (net.genCost t s b k * disp.gen t s b k +
             md.phiGMax t s b k * net.gMax t s b k -
             md.phiGMin t s b k * net.gMin t s b k)) -
         (∑ k ∈ net.windAt t s b,
            (md.phiWSch t s b k * net.pwFore t s b k +
             md.phiWCurMax t s b k * net.pwFore t s b k +
             net.curtailCost t s b k * disp.pwCur t s b k))) := by
  rfl

/-- Logical investment and tariff non-negativity constraints (`manuscript.tex`,
eqs. `eq:upperm`–`eq:uppert`). -/
def IsUpperLevelLogicalFeasible (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) : Prop :=
  by
    classical
    exact
      (∀ l ∈ net.linesR, ∑ t : Fin nT, ∑ j ∈ net.capFactors, ul.bR t l j ≤ 1) ∧
      (∀ t : Fin nT, ∀ l ∈ net.linesR,
        ul.zR t l = ∑ tHat ∈ Finset.univ.filter (· ≤ t),
          ∑ j ∈ net.capFactors.erase 0, ul.bR tHat l j) ∧
      (∀ t : Fin nT, ∀ l ∈ net.linesP, ∀ m ∈ net.circuitCounts,
        ul.zP t l m = ∑ c ∈ Finset.univ.filter (fun c ↦ net.circuitsOf c l = m), ul.o t c) ∧
      (∀ t : Fin nT, ∀ l ∈ net.linesP, ∑ m ∈ net.circuitCounts, ul.zP t l m ≤ 1) ∧
      (∀ t : Fin nT, (h : 0 < (t : ℕ)) → ∀ l ∈ net.linesP,
        0 ≤ ∑ m ∈ net.circuitCounts,
          (m : ℝ) * (ul.zP t l m - ul.zP ⟨(t : ℕ) - 1, by omega⟩ l m)) ∧
      (∀ t : Fin nT, ∀ l ∈ net.linesP ∩ net.linesR,
        ul.zR t l + ∑ m ∈ net.circuitCounts, ul.zP t l m ≤ 1) ∧
      (∀ l, 0 ≤ ul.tauV l) ∧ 0 ≤ ul.tauC ∧
      (∀ t l, Optimization.IsBinary (ul.zR t l)) ∧
      (∀ t l m, Optimization.IsBinary (ul.zP t l m)) ∧
      (∀ t c, Optimization.IsBinary (ul.o t c))

theorem isUpperLevelLogicalFeasible_iff [DecidableEq L] [DecidableEq ℝ]
    (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) :
    IsUpperLevelLogicalFeasible net ul ↔
      (∀ l ∈ net.linesR, ∑ t : Fin nT, ∑ j ∈ net.capFactors, ul.bR t l j ≤ 1) ∧
      (∀ t : Fin nT, ∀ l ∈ net.linesR,
        ul.zR t l = ∑ tHat ∈ Finset.univ.filter (· ≤ t),
          ∑ j ∈ net.capFactors.erase 0, ul.bR tHat l j) ∧
      (∀ t : Fin nT, ∀ l ∈ net.linesP, ∀ m ∈ net.circuitCounts,
        ul.zP t l m = ∑ c ∈ Finset.univ.filter (fun c ↦ net.circuitsOf c l = m), ul.o t c) ∧
      (∀ t : Fin nT, ∀ l ∈ net.linesP, ∑ m ∈ net.circuitCounts, ul.zP t l m ≤ 1) ∧
      (∀ t : Fin nT, (h : 0 < (t : ℕ)) → ∀ l ∈ net.linesP,
        0 ≤ ∑ m ∈ net.circuitCounts,
          (m : ℝ) * (ul.zP t l m - ul.zP ⟨(t : ℕ) - 1, by omega⟩ l m)) ∧
      (∀ t : Fin nT, ∀ l ∈ net.linesP ∩ net.linesR,
        ul.zR t l + ∑ m ∈ net.circuitCounts, ul.zP t l m ≤ 1) ∧
      (∀ l, 0 ≤ ul.tauV l) ∧ 0 ≤ ul.tauC ∧
      (∀ t l, Optimization.IsBinary (ul.zR t l)) ∧
      (∀ t l m, Optimization.IsBinary (ul.zP t l m)) ∧
      (∀ t c, Optimization.IsBinary (ul.o t c)) := by
  unfold IsUpperLevelLogicalFeasible
  convert Iff.rfl
  simp only [Finset.mem_inter]

/-- Lower-level market-clearing objective function (`manuscript.tex`, eq. `eq:lower_obj`). -/
def lowerLevelObj (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) : ℝ :=
  ∑ t : Fin nT, ∑ s : S, ∑ b : B,
    ((∑ k ∈ net.demAt t s b, ul.demBidHat t s b k * disp.dem t s b k) -
     (∑ k ∈ net.genAt t s b, ul.genCostHat t s b k * disp.gen t s b k) -
     (∑ k ∈ net.windAt t s b, ul.windCostHat t s b k * disp.pwSch t s b k) -
     (∑ k ∈ net.windAt t s b, net.curtailCost t s b k * disp.pwCur t s b k))

theorem lowerLevelObj_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) :
    lowerLevelObj net ul disp =
      ∑ t : Fin nT, ∑ s : S, ∑ b : B,
        ((∑ k ∈ net.demAt t s b, ul.demBidHat t s b k * disp.dem t s b k) -
         (∑ k ∈ net.genAt t s b, ul.genCostHat t s b k * disp.gen t s b k) -
         (∑ k ∈ net.windAt t s b, ul.windCostHat t s b k * disp.pwSch t s b k) -
         (∑ k ∈ net.windAt t s b, net.curtailCost t s b k * disp.pwCur t s b k)) := by
  rfl

/-- Scheduled deterministic power flow `Λ_{t,s,l}` on line `l` (`manuscript.tex`, eq. `eq:Xi`). -/
def netFlow (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) (s : S) (l : L) : ℝ :=
  ∑ c : C, ∑ b : B, net.ptdf b l c * ul.o t c *
    ((∑ k ∈ net.genAt t s b, disp.gen t s b k) +
     (∑ k ∈ net.windAt t s b, disp.pwSch t s b k) -
     (∑ k ∈ net.demAt t s b, disp.dem t s b k))

theorem netFlow_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) (s : S) (l : L) :
    netFlow net ul disp t s l =
      ∑ c : C, ∑ b : B, net.ptdf b l c * ul.o t c *
        ((∑ k ∈ net.genAt t s b, disp.gen t s b k) +
         (∑ k ∈ net.windAt t s b, disp.pwSch t s b k) -
         (∑ k ∈ net.demAt t s b, disp.dem t s b k)) := by
  rfl

/-- Wind-forecast-error induced flow on line `l` in sample `i`:
`∑_c ∑_b ∑_{k ∈ Ω^W} s_{b,l,c} o_{t,c} e_{t,s,k,b,i}` (`manuscript.tex`, eq. `eq:SLAc`). -/
def windErrorFlow (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (t : Fin nT) (s : S) (l : L) (i : Fin N) : ℝ :=
  ∑ c : C, ∑ b : B, ∑ k ∈ net.windAt t s b,
    net.ptdf b l c * ul.o t c * net.windErr t s b k i

theorem windErrorFlow_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (t : Fin nT) (s : S) (l : L) (i : Fin N) :
    windErrorFlow net ul t s l i =
      ∑ c : C, ∑ b : B, ∑ k ∈ net.windAt t s b,
        net.ptdf b l c * ul.o t c * net.windErr t s b k i := by
  rfl

/-- Effective thermal capacity of line `l` in investment period `t` after reconductoring and
parallel line expansion (`manuscript.tex`, eq. `eq:ll:jcc1`). -/
def lineCapacity (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (t : Fin nT) (l : L) : ℝ :=
  net.baseCap l *
    (1 + ∑ tHat ∈ Finset.univ.filter (· ≤ t), ∑ j ∈ net.capFactors, j * ul.bR tHat l j) +
  ∑ m ∈ net.circuitCounts, (m : ℝ) * ul.zP t l m * net.candCap l

theorem lineCapacity_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (t : Fin nT) (l : L) :
    lineCapacity net ul t l =
      net.baseCap l *
        (1 + ∑ tHat ∈ Finset.univ.filter (· ≤ t), ∑ j ∈ net.capFactors, j * ul.bR tHat l j) +
      ∑ m ∈ net.circuitCounts, (m : ℝ) * ul.zP t l m * net.candCap l := by
  rfl

/-- Base lower-level power balance, generation/demand limits, and wind curtailment constraints
(`manuscript.tex`, eqs. `eq:lowerb`–`eq:lowerf`). -/
def IsLowerLevelBaseFeasible (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) : Prop :=
  (∀ t s, ∑ b : B, ((∑ k ∈ net.demAt t s b, disp.dem t s b k) -
      (∑ k ∈ net.genAt t s b, disp.gen t s b k) -
      (∑ k ∈ net.windAt t s b, disp.pwSch t s b k)) = 0) ∧
  (∀ t s b, ∀ k ∈ net.genAt t s b,
    net.gMin t s b k ≤ disp.gen t s b k ∧ disp.gen t s b k ≤ net.gMax t s b k) ∧
  (∀ t s b, ∀ k ∈ net.demAt t s b,
    net.dMin t s b k ≤ disp.dem t s b k ∧ disp.dem t s b k ≤ net.dMax t s b k) ∧
  (∀ t s b, ∀ k ∈ net.windAt t s b,
    disp.pwSch t s b k = net.pwFore t s b k - disp.pwCur t s b k) ∧
  (∀ t s b, ∀ k ∈ net.windAt t s b,
    0 ≤ disp.pwCur t s b k ∧ disp.pwCur t s b k ≤ net.pwFore t s b k)

theorem isLowerLevelBaseFeasible_iff (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) :
    IsLowerLevelBaseFeasible net disp ↔
      (∀ t s, ∑ b : B, ((∑ k ∈ net.demAt t s b, disp.dem t s b k) -
          (∑ k ∈ net.genAt t s b, disp.gen t s b k) -
          (∑ k ∈ net.windAt t s b, disp.pwSch t s b k)) = 0) ∧
      (∀ t s b, ∀ k ∈ net.genAt t s b,
        net.gMin t s b k ≤ disp.gen t s b k ∧ disp.gen t s b k ≤ net.gMax t s b k) ∧
      (∀ t s b, ∀ k ∈ net.demAt t s b,
        net.dMin t s b k ≤ disp.dem t s b k ∧ disp.dem t s b k ≤ net.dMax t s b k) ∧
      (∀ t s b, ∀ k ∈ net.windAt t s b,
        disp.pwSch t s b k = net.pwFore t s b k - disp.pwCur t s b k) ∧
      (∀ t s b, ∀ k ∈ net.windAt t s b,
        0 ≤ disp.pwCur t s b k ∧ disp.pwCur t s b k ≤ net.pwFore t s b k) := by
  rfl

/-- Lower-level SLA chance-constraint inequalities (`manuscript.tex`, eq. `eq:bilevel:SLA`). -/
def IsLowerLevelSLAFeasible (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : SLAAuxiliary nT N S) : Prop :=
  IsLowerLevelBaseFeasible net disp ∧
  (∀ t s, 0 ≤ aux.u t s) ∧
  (∀ t s i, 0 ≤ aux.v t s i) ∧
  (∀ t s, net.wassRadius * (N : ℝ) ≤
    net.riskLevel * (N : ℝ) * aux.u t s - ∑ i : Fin N, aux.v t s i) ∧
  (∀ t s l i, aux.u t s - aux.v t s i + net.kappa i * netFlow net ul disp t s l ≤
    net.kappa i * lineCapacity net ul t l - net.kappa i * windErrorFlow net ul t s l i) ∧
  (∀ t s l i, aux.u t s - aux.v t s i - net.kappa i * netFlow net ul disp t s l ≤
    net.kappa i * lineCapacity net ul t l + net.kappa i * windErrorFlow net ul t s l i) ∧
  (∀ t s l, aux.u t s + netFlow net ul disp t s l ≤
    lineCapacity net ul t l + ∑ c : C, ul.o t c * net.qMax t s l c) ∧
  (∀ t s l, aux.u t s - netFlow net ul disp t s l ≤
    lineCapacity net ul t l + ∑ c : C, ul.o t c * net.qMin t s l c)

theorem isLowerLevelSLAFeasible_iff (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : SLAAuxiliary nT N S) :
    IsLowerLevelSLAFeasible net ul disp aux ↔
      IsLowerLevelBaseFeasible net disp ∧
      (∀ t s, 0 ≤ aux.u t s) ∧
      (∀ t s i, 0 ≤ aux.v t s i) ∧
      (∀ t s, net.wassRadius * (N : ℝ) ≤
        net.riskLevel * (N : ℝ) * aux.u t s - ∑ i : Fin N, aux.v t s i) ∧
      (∀ t s l i, aux.u t s - aux.v t s i + net.kappa i * netFlow net ul disp t s l ≤
        net.kappa i * lineCapacity net ul t l - net.kappa i * windErrorFlow net ul t s l i) ∧
      (∀ t s l i, aux.u t s - aux.v t s i - net.kappa i * netFlow net ul disp t s l ≤
        net.kappa i * lineCapacity net ul t l + net.kappa i * windErrorFlow net ul t s l i) ∧
      (∀ t s l, aux.u t s + netFlow net ul disp t s l ≤
        lineCapacity net ul t l + ∑ c : C, ul.o t c * net.qMax t s l c) ∧
      (∀ t s l, aux.u t s - netFlow net ul disp t s l ≤
        lineCapacity net ul t l + ∑ c : C, ul.o t c * net.qMin t s l c) := by
  rfl

/-- Lower-level LA chance-constraint inequalities (`manuscript.tex`, eq. `eq:bilevel:LA`). -/
def IsLowerLevelLAFeasible (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : SLAAuxiliary nT N S) : Prop :=
  IsLowerLevelBaseFeasible net disp ∧
  (∀ t s, 0 ≤ aux.u t s) ∧
  (∀ t s i, 0 ≤ aux.v t s i) ∧
  (∀ t s, net.wassRadius * (N : ℝ) ≤
    net.riskLevel * (N : ℝ) * aux.u t s - ∑ i : Fin N, aux.v t s i) ∧
  (∀ t s l i, aux.u t s - aux.v t s i + net.kappa i * netFlow net ul disp t s l ≤
    net.kappa i * lineCapacity net ul t l - net.kappa i * windErrorFlow net ul t s l i) ∧
  (∀ t s l i, aux.u t s - aux.v t s i - net.kappa i * netFlow net ul disp t s l ≤
    net.kappa i * lineCapacity net ul t l + net.kappa i * windErrorFlow net ul t s l i)

theorem isLowerLevelLAFeasible_iff (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : SLAAuxiliary nT N S) :
    IsLowerLevelLAFeasible net ul disp aux ↔
      IsLowerLevelBaseFeasible net disp ∧
      (∀ t s, 0 ≤ aux.u t s) ∧
      (∀ t s i, 0 ≤ aux.v t s i) ∧
      (∀ t s, net.wassRadius * (N : ℝ) ≤
        net.riskLevel * (N : ℝ) * aux.u t s - ∑ i : Fin N, aux.v t s i) ∧
      (∀ t s l i, aux.u t s - aux.v t s i + net.kappa i * netFlow net ul disp t s l ≤
        net.kappa i * lineCapacity net ul t l - net.kappa i * windErrorFlow net ul t s l i) ∧
      (∀ t s l i, aux.u t s - aux.v t s i - net.kappa i * netFlow net ul disp t s l ≤
        net.kappa i * lineCapacity net ul t l + net.kappa i * windErrorFlow net ul t s l i) := by
  rfl

/-- Lower-level W-CVaR chance-constraint inequalities
(`manuscript.tex`, Appendix G.2, eqs. `eq:WCVARa`–`eq:WCVARf`). -/
def IsLowerLevelWCVaRFeasible (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : WCVaRAuxiliary nT N S) : Prop :=
  IsLowerLevelBaseFeasible net disp ∧
  (∀ t s i, 0 ≤ aux.alpha t s i) ∧
  (∀ t s, aux.tau t s +
    (net.riskLevel)⁻¹ * (net.wassRadius * aux.beta t s +
      (N : ℝ)⁻¹ * ∑ i : Fin N, aux.alpha t s i) ≤ 0) ∧
  (∀ t s l i, -aux.tau t s - aux.alpha t s i +
      net.wMax t s l * netFlow net ul disp t s l ≤
    net.wMax t s l * (lineCapacity net ul t l - windErrorFlow net ul t s l i)) ∧
  (∀ t s l i, -aux.tau t s - aux.alpha t s i -
      net.wMin t s l * netFlow net ul disp t s l ≤
    net.wMin t s l * (lineCapacity net ul t l + windErrorFlow net ul t s l i)) ∧
  (∀ t s l, net.wMax t s l - aux.beta t s ≤ 0) ∧
  (∀ t s l, net.wMin t s l - aux.beta t s ≤ 0)

theorem isLowerLevelWCVaRFeasible_iff (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : WCVaRAuxiliary nT N S) :
    IsLowerLevelWCVaRFeasible net ul disp aux ↔
      IsLowerLevelBaseFeasible net disp ∧
      (∀ t s i, 0 ≤ aux.alpha t s i) ∧
      (∀ t s, aux.tau t s +
        (net.riskLevel)⁻¹ * (net.wassRadius * aux.beta t s +
          (N : ℝ)⁻¹ * ∑ i : Fin N, aux.alpha t s i) ≤ 0) ∧
      (∀ t s l i, -aux.tau t s - aux.alpha t s i +
          net.wMax t s l * netFlow net ul disp t s l ≤
        net.wMax t s l * (lineCapacity net ul t l - windErrorFlow net ul t s l i)) ∧
      (∀ t s l i, -aux.tau t s - aux.alpha t s i -
          net.wMin t s l * netFlow net ul disp t s l ≤
        net.wMin t s l * (lineCapacity net ul t l + windErrorFlow net ul t s l i)) ∧
      (∀ t s l, net.wMax t s l - aux.beta t s ≤ 0) ∧
      (∀ t s l, net.wMin t s l - aux.beta t s ≤ 0) := by
  rfl

end UpperAndLowerFormulation

section KKTConditions

variable {nT N : ℕ} {S B L C ΩG ΩD ΩW : Type*}
variable [Fintype S] [Fintype B] [Fintype L] [Fintype C]

/-- Nodal congestion dual term `Λ^{SLA}_{t,s,b}` (`manuscript.tex`, eq. `eq:Xi_SLA_original`). -/
def congestionDualSLA (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (sd : SLADuals nT N S L)
    (t : Fin nT) (s : S) (b : B) : ℝ :=
  (∑ i : Fin N, net.kappa i * ∑ c : C, ∑ l : L,
    net.ptdf b l c * ul.o t c * (sd.mu2 t s l i - sd.mu3 t s l i)) +
  (∑ c : C, ∑ l : L, net.ptdf b l c * ul.o t c * (sd.mu4 t s l - sd.mu5 t s l))

theorem congestionDualSLA_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (sd : SLADuals nT N S L)
    (t : Fin nT) (s : S) (b : B) :
    congestionDualSLA net ul sd t s b =
      (∑ i : Fin N, net.kappa i * ∑ c : C, ∑ l : L,
        net.ptdf b l c * ul.o t c * (sd.mu2 t s l i - sd.mu3 t s l i)) +
      (∑ c : C, ∑ l : L, net.ptdf b l c * ul.o t c * (sd.mu4 t s l - sd.mu5 t s l)) := by
  rfl

/-- Nodal congestion dual term `Λ^{LA}_{t,s,b}` (`manuscript.tex`, eq. `eq:Xi_LA_original`). -/
def congestionDualLA (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (sd : SLADuals nT N S L)
    (t : Fin nT) (s : S) (b : B) : ℝ :=
  ∑ i : Fin N, net.kappa i * ∑ c : C, ∑ l : L,
    net.ptdf b l c * ul.o t c * (sd.mu2 t s l i - sd.mu3 t s l i)

theorem congestionDualLA_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (sd : SLADuals nT N S L)
    (t : Fin nT) (s : S) (b : B) :
    congestionDualLA net ul sd t s b =
      ∑ i : Fin N, net.kappa i * ∑ c : C, ∑ l : L,
        net.ptdf b l c * ul.o t c * (sd.mu2 t s l i - sd.mu3 t s l i) := by
  rfl

/-- Nodal congestion dual term `Λ^{WCVaR}_{t,s,b}` (`manuscript.tex`, Appendix G.2). -/
def congestionDualWCVaR (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (wd : WCVaRDuals nT N S L)
    (t : Fin nT) (s : S) (b : B) : ℝ :=
  ∑ i : Fin N, ∑ c : C, ∑ l : L,
    net.ptdf b l c * ul.o t c *
      (net.wMax t s l * wd.mu2 t s l i - net.wMin t s l * wd.mu3 t s l i)

theorem congestionDualWCVaR_def (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW) (wd : WCVaRDuals nT N S L)
    (t : Fin nT) (s : S) (b : B) :
    congestionDualWCVaR net ul wd t s b =
      ∑ i : Fin N, ∑ c : C, ∑ l : L,
        net.ptdf b l c * ul.o t c *
          (net.wMax t s l * wd.mu2 t s l i - net.wMin t s l * wd.mu3 t s l i) := by
  rfl

omit [Fintype S] [Fintype B] in
/-- Locational marginal price `π_{t,s,b} = π_{t,s} - Λ_{t,s,b}`
(`manuscript.tex`, eqs. `SLA:LMP`, `LA:LMP`, `WCVAR:LMP`). -/
def lmp (pi : Fin nT → S → ℝ) (congDual : Fin nT → S → B → ℝ)
    (t : Fin nT) (s : S) (b : B) : ℝ :=
  pi t s - congDual t s b

omit [Fintype S] [Fintype B] in
theorem lmp_def (pi : Fin nT → S → ℝ) (congDual : Fin nT → S → B → ℝ)
    (t : Fin nT) (s : S) (b : B) :
    lmp pi congDual t s b = pi t s - congDual t s b := by
  rfl

/-- Common market-clearing stationarity and complementarity conditions parameterized by the nodal
congestion dual term `congDual` (`manuscript.tex`, eqs. `KKT:SLAb`–`KKT:SLAe`,
`KKT:SLAh`–`KKT:SLAm`). -/
def IsMarketKKT (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (md : MarketDuals nT S B ΩG ΩD ΩW)
    (congDual : Fin nT → S → B → ℝ) : Prop :=
  IsLowerLevelBaseFeasible net disp ∧
  (∀ t s b, ∀ k ∈ net.genAt t s b,
    ul.genCostHat t s b k - md.pi t s + md.phiGMax t s b k - md.phiGMin t s b k +
      congDual t s b = 0) ∧
  (∀ t s b, ∀ k ∈ net.demAt t s b,
    -ul.demBidHat t s b k + md.pi t s + md.phiDMax t s b k - md.phiDMin t s b k -
      congDual t s b = 0) ∧
  (∀ t s b, ∀ k ∈ net.windAt t s b,
    ul.windCostHat t s b k - md.pi t s + md.phiWSch t s b k + congDual t s b = 0) ∧
  (∀ t s b, ∀ k ∈ net.windAt t s b,
    net.curtailCost t s b k + md.phiWSch t s b k + md.phiWCurMax t s b k -
      md.phiWCurMin t s b k = 0) ∧
  (∀ t s b, ∀ k ∈ net.genAt t s b,
    0 ≤ md.phiGMin t s b k ∧ (disp.gen t s b k - net.gMin t s b k) * md.phiGMin t s b k = 0) ∧
  (∀ t s b, ∀ k ∈ net.genAt t s b,
    0 ≤ md.phiGMax t s b k ∧ (net.gMax t s b k - disp.gen t s b k) * md.phiGMax t s b k = 0) ∧
  (∀ t s b, ∀ k ∈ net.demAt t s b,
    0 ≤ md.phiDMin t s b k ∧ (disp.dem t s b k - net.dMin t s b k) * md.phiDMin t s b k = 0) ∧
  (∀ t s b, ∀ k ∈ net.demAt t s b,
    0 ≤ md.phiDMax t s b k ∧ (net.dMax t s b k - disp.dem t s b k) * md.phiDMax t s b k = 0) ∧
  (∀ t s b, ∀ k ∈ net.windAt t s b,
    0 ≤ md.phiWCurMin t s b k ∧ disp.pwCur t s b k * md.phiWCurMin t s b k = 0) ∧
  (∀ t s b, ∀ k ∈ net.windAt t s b,
    0 ≤ md.phiWCurMax t s b k ∧
      (net.pwFore t s b k - disp.pwCur t s b k) * md.phiWCurMax t s b k = 0)

theorem isMarketKKT_iff (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (md : MarketDuals nT S B ΩG ΩD ΩW)
    (congDual : Fin nT → S → B → ℝ) :
    IsMarketKKT net ul disp md congDual ↔
      IsLowerLevelBaseFeasible net disp ∧
      (∀ t s b, ∀ k ∈ net.genAt t s b,
        ul.genCostHat t s b k - md.pi t s + md.phiGMax t s b k - md.phiGMin t s b k +
          congDual t s b = 0) ∧
      (∀ t s b, ∀ k ∈ net.demAt t s b,
        -ul.demBidHat t s b k + md.pi t s + md.phiDMax t s b k - md.phiDMin t s b k -
          congDual t s b = 0) ∧
      (∀ t s b, ∀ k ∈ net.windAt t s b,
        ul.windCostHat t s b k - md.pi t s + md.phiWSch t s b k + congDual t s b = 0) ∧
      (∀ t s b, ∀ k ∈ net.windAt t s b,
        net.curtailCost t s b k + md.phiWSch t s b k + md.phiWCurMax t s b k -
          md.phiWCurMin t s b k = 0) ∧
      (∀ t s b, ∀ k ∈ net.genAt t s b,
        0 ≤ md.phiGMin t s b k ∧
          (disp.gen t s b k - net.gMin t s b k) * md.phiGMin t s b k = 0) ∧
      (∀ t s b, ∀ k ∈ net.genAt t s b,
        0 ≤ md.phiGMax t s b k ∧
          (net.gMax t s b k - disp.gen t s b k) * md.phiGMax t s b k = 0) ∧
      (∀ t s b, ∀ k ∈ net.demAt t s b,
        0 ≤ md.phiDMin t s b k ∧
          (disp.dem t s b k - net.dMin t s b k) * md.phiDMin t s b k = 0) ∧
      (∀ t s b, ∀ k ∈ net.demAt t s b,
        0 ≤ md.phiDMax t s b k ∧
          (net.dMax t s b k - disp.dem t s b k) * md.phiDMax t s b k = 0) ∧
      (∀ t s b, ∀ k ∈ net.windAt t s b,
        0 ≤ md.phiWCurMin t s b k ∧ disp.pwCur t s b k * md.phiWCurMin t s b k = 0) ∧
      (∀ t s b, ∀ k ∈ net.windAt t s b,
        0 ≤ md.phiWCurMax t s b k ∧
          (net.pwFore t s b k - disp.pwCur t s b k) * md.phiWCurMax t s b k = 0) := by
  rfl

/-- Full KKT conditions for the lower-level SLA market-clearing LP
(`manuscript.tex`, eq. `KKT:SLA`). -/
def IsKKTSLA (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : SLAAuxiliary nT N S)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (sd : SLADuals nT N S L) : Prop :=
  IsLowerLevelSLAFeasible net ul disp aux ∧
  IsMarketKKT net ul disp md (congestionDualSLA net ul sd) ∧
  (∀ t s i, -sd.muVMin t s i + sd.mu1 t s -
    ∑ l : L, sd.mu2 t s l i - ∑ l : L, sd.mu3 t s l i = 0) ∧
  (∀ t s, -sd.muUMin t s - net.riskLevel * (N : ℝ) * sd.mu1 t s +
    ∑ l : L, ((∑ i : Fin N, sd.mu2 t s l i) + (∑ i : Fin N, sd.mu3 t s l i) +
      sd.mu4 t s l + sd.mu5 t s l) = 0) ∧
  (∀ t s, 0 ≤ sd.muUMin t s ∧ aux.u t s * sd.muUMin t s = 0) ∧
  (∀ t s i, 0 ≤ sd.muVMin t s i ∧ aux.v t s i * sd.muVMin t s i = 0) ∧
  (∀ t s, 0 ≤ sd.mu1 t s ∧
    (-net.wassRadius * (N : ℝ) + net.riskLevel * (N : ℝ) * aux.u t s -
      ∑ i : Fin N, aux.v t s i) * sd.mu1 t s = 0) ∧
  (∀ t s l i, 0 ≤ sd.mu2 t s l i ∧
    (net.kappa i * lineCapacity net ul t l - net.kappa i * windErrorFlow net ul t s l i -
      (aux.u t s - aux.v t s i) - net.kappa i * netFlow net ul disp t s l) *
      sd.mu2 t s l i = 0) ∧
  (∀ t s l i, 0 ≤ sd.mu3 t s l i ∧
    (net.kappa i * lineCapacity net ul t l + net.kappa i * windErrorFlow net ul t s l i -
      (aux.u t s - aux.v t s i) + net.kappa i * netFlow net ul disp t s l) *
      sd.mu3 t s l i = 0) ∧
  (∀ t s l, 0 ≤ sd.mu4 t s l ∧
    (lineCapacity net ul t l + (∑ c : C, ul.o t c * net.qMax t s l c) -
      aux.u t s - netFlow net ul disp t s l) * sd.mu4 t s l = 0) ∧
  (∀ t s l, 0 ≤ sd.mu5 t s l ∧
    (lineCapacity net ul t l + (∑ c : C, ul.o t c * net.qMin t s l c) -
      aux.u t s + netFlow net ul disp t s l) * sd.mu5 t s l = 0)

theorem isKKTSLA_iff (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : SLAAuxiliary nT N S)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (sd : SLADuals nT N S L) :
    IsKKTSLA net ul disp aux md sd ↔
      IsLowerLevelSLAFeasible net ul disp aux ∧
      IsMarketKKT net ul disp md (congestionDualSLA net ul sd) ∧
      (∀ t s i, -sd.muVMin t s i + sd.mu1 t s -
        ∑ l : L, sd.mu2 t s l i - ∑ l : L, sd.mu3 t s l i = 0) ∧
      (∀ t s, -sd.muUMin t s - net.riskLevel * (N : ℝ) * sd.mu1 t s +
        ∑ l : L, ((∑ i : Fin N, sd.mu2 t s l i) + (∑ i : Fin N, sd.mu3 t s l i) +
          sd.mu4 t s l + sd.mu5 t s l) = 0) ∧
      (∀ t s, 0 ≤ sd.muUMin t s ∧ aux.u t s * sd.muUMin t s = 0) ∧
      (∀ t s i, 0 ≤ sd.muVMin t s i ∧ aux.v t s i * sd.muVMin t s i = 0) ∧
      (∀ t s, 0 ≤ sd.mu1 t s ∧
        (-net.wassRadius * (N : ℝ) + net.riskLevel * (N : ℝ) * aux.u t s -
          ∑ i : Fin N, aux.v t s i) * sd.mu1 t s = 0) ∧
      (∀ t s l i, 0 ≤ sd.mu2 t s l i ∧
        (net.kappa i * lineCapacity net ul t l - net.kappa i * windErrorFlow net ul t s l i -
          (aux.u t s - aux.v t s i) - net.kappa i * netFlow net ul disp t s l) *
          sd.mu2 t s l i = 0) ∧
      (∀ t s l i, 0 ≤ sd.mu3 t s l i ∧
        (net.kappa i * lineCapacity net ul t l + net.kappa i * windErrorFlow net ul t s l i -
          (aux.u t s - aux.v t s i) + net.kappa i * netFlow net ul disp t s l) *
          sd.mu3 t s l i = 0) ∧
      (∀ t s l, 0 ≤ sd.mu4 t s l ∧
        (lineCapacity net ul t l + (∑ c : C, ul.o t c * net.qMax t s l c) -
          aux.u t s - netFlow net ul disp t s l) * sd.mu4 t s l = 0) ∧
      (∀ t s l, 0 ≤ sd.mu5 t s l ∧
        (lineCapacity net ul t l + (∑ c : C, ul.o t c * net.qMin t s l c) -
          aux.u t s + netFlow net ul disp t s l) * sd.mu5 t s l = 0) := by
  rfl

/-- Full KKT conditions for the lower-level LA market-clearing LP
(`manuscript.tex`, Appendix G.1, eq. `KKT:LA`). -/
def IsKKTLA (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : SLAAuxiliary nT N S)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (sd : SLADuals nT N S L) : Prop :=
  IsLowerLevelLAFeasible net ul disp aux ∧
  IsMarketKKT net ul disp md (congestionDualLA net ul sd) ∧
  (∀ t s i, -sd.muVMin t s i + sd.mu1 t s -
    ∑ l : L, sd.mu2 t s l i - ∑ l : L, sd.mu3 t s l i = 0) ∧
  (∀ t s, -sd.muUMin t s - net.riskLevel * (N : ℝ) * sd.mu1 t s +
    ∑ l : L, ∑ i : Fin N, (sd.mu2 t s l i + sd.mu3 t s l i) = 0) ∧
  (∀ t s, 0 ≤ sd.muUMin t s ∧ aux.u t s * sd.muUMin t s = 0) ∧
  (∀ t s i, 0 ≤ sd.muVMin t s i ∧ aux.v t s i * sd.muVMin t s i = 0) ∧
  (∀ t s, 0 ≤ sd.mu1 t s ∧
    (-net.wassRadius * (N : ℝ) + net.riskLevel * (N : ℝ) * aux.u t s -
      ∑ i : Fin N, aux.v t s i) * sd.mu1 t s = 0) ∧
  (∀ t s l i, 0 ≤ sd.mu2 t s l i ∧
    (net.kappa i * lineCapacity net ul t l - net.kappa i * windErrorFlow net ul t s l i -
      (aux.u t s - aux.v t s i) - net.kappa i * netFlow net ul disp t s l) *
      sd.mu2 t s l i = 0) ∧
  (∀ t s l i, 0 ≤ sd.mu3 t s l i ∧
    (net.kappa i * lineCapacity net ul t l + net.kappa i * windErrorFlow net ul t s l i -
      (aux.u t s - aux.v t s i) + net.kappa i * netFlow net ul disp t s l) *
      sd.mu3 t s l i = 0)

theorem isKKTLA_iff (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : SLAAuxiliary nT N S)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (sd : SLADuals nT N S L) :
    IsKKTLA net ul disp aux md sd ↔
      IsLowerLevelLAFeasible net ul disp aux ∧
      IsMarketKKT net ul disp md (congestionDualLA net ul sd) ∧
      (∀ t s i, -sd.muVMin t s i + sd.mu1 t s -
        ∑ l : L, sd.mu2 t s l i - ∑ l : L, sd.mu3 t s l i = 0) ∧
      (∀ t s, -sd.muUMin t s - net.riskLevel * (N : ℝ) * sd.mu1 t s +
        ∑ l : L, ∑ i : Fin N, (sd.mu2 t s l i + sd.mu3 t s l i) = 0) ∧
      (∀ t s, 0 ≤ sd.muUMin t s ∧ aux.u t s * sd.muUMin t s = 0) ∧
      (∀ t s i, 0 ≤ sd.muVMin t s i ∧ aux.v t s i * sd.muVMin t s i = 0) ∧
      (∀ t s, 0 ≤ sd.mu1 t s ∧
        (-net.wassRadius * (N : ℝ) + net.riskLevel * (N : ℝ) * aux.u t s -
          ∑ i : Fin N, aux.v t s i) * sd.mu1 t s = 0) ∧
      (∀ t s l i, 0 ≤ sd.mu2 t s l i ∧
        (net.kappa i * lineCapacity net ul t l - net.kappa i * windErrorFlow net ul t s l i -
          (aux.u t s - aux.v t s i) - net.kappa i * netFlow net ul disp t s l) *
          sd.mu2 t s l i = 0) ∧
      (∀ t s l i, 0 ≤ sd.mu3 t s l i ∧
        (net.kappa i * lineCapacity net ul t l + net.kappa i * windErrorFlow net ul t s l i -
          (aux.u t s - aux.v t s i) + net.kappa i * netFlow net ul disp t s l) *
          sd.mu3 t s l i = 0) := by
  rfl

/-- Full KKT conditions for the lower-level W-CVaR market-clearing LP
(`manuscript.tex`, Appendix G.2, eq. `KKT:WCVAR`). -/
def IsKKTWCVaR (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : WCVaRAuxiliary nT N S)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (wd : WCVaRDuals nT N S L) : Prop :=
  IsLowerLevelWCVaRFeasible net ul disp aux ∧
  IsMarketKKT net ul disp md (congestionDualWCVaR net ul wd) ∧
  (∀ t s i, -wd.muAlphaMin t s i + (net.riskLevel * (N : ℝ))⁻¹ * wd.mu1 t s -
    ∑ l : L, (wd.mu2 t s l i + wd.mu3 t s l i) = 0) ∧
  (∀ t s, (net.wassRadius / net.riskLevel) * wd.mu1 t s -
    ∑ l : L, (wd.mu4 t s l + wd.mu5 t s l) = 0) ∧
  (∀ t s, wd.mu1 t s - ∑ i : Fin N, ∑ l : L, (wd.mu2 t s l i + wd.mu3 t s l i) = 0) ∧
  (∀ t s i, 0 ≤ wd.muAlphaMin t s i ∧ aux.alpha t s i * wd.muAlphaMin t s i = 0) ∧
  (∀ t s, 0 ≤ wd.mu1 t s ∧
    (-(aux.tau t s + (net.riskLevel)⁻¹ *
      (net.wassRadius * aux.beta t s + (N : ℝ)⁻¹ * ∑ i : Fin N, aux.alpha t s i))) *
      wd.mu1 t s = 0) ∧
  (∀ t s l i, 0 ≤ wd.mu2 t s l i ∧
    (net.wMax t s l * (lineCapacity net ul t l - windErrorFlow net ul t s l i) +
      aux.tau t s + aux.alpha t s i - net.wMax t s l * netFlow net ul disp t s l) *
      wd.mu2 t s l i = 0) ∧
  (∀ t s l i, 0 ≤ wd.mu3 t s l i ∧
    (net.wMin t s l * (lineCapacity net ul t l + windErrorFlow net ul t s l i) +
      aux.tau t s + aux.alpha t s i + net.wMin t s l * netFlow net ul disp t s l) *
      wd.mu3 t s l i = 0) ∧
  (∀ t s l, 0 ≤ wd.mu4 t s l ∧ (-net.wMax t s l + aux.beta t s) * wd.mu4 t s l = 0) ∧
  (∀ t s l, 0 ≤ wd.mu5 t s l ∧ (-net.wMin t s l + aux.beta t s) * wd.mu5 t s l = 0)

theorem isKKTWCVaR_iff (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (aux : WCVaRAuxiliary nT N S)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (wd : WCVaRDuals nT N S L) :
    IsKKTWCVaR net ul disp aux md wd ↔
      IsLowerLevelWCVaRFeasible net ul disp aux ∧
      IsMarketKKT net ul disp md (congestionDualWCVaR net ul wd) ∧
      (∀ t s i, -wd.muAlphaMin t s i + (net.riskLevel * (N : ℝ))⁻¹ * wd.mu1 t s -
        ∑ l : L, (wd.mu2 t s l i + wd.mu3 t s l i) = 0) ∧
      (∀ t s, (net.wassRadius / net.riskLevel) * wd.mu1 t s -
        ∑ l : L, (wd.mu4 t s l + wd.mu5 t s l) = 0) ∧
      (∀ t s, wd.mu1 t s - ∑ i : Fin N, ∑ l : L, (wd.mu2 t s l i + wd.mu3 t s l i) = 0) ∧
      (∀ t s i, 0 ≤ wd.muAlphaMin t s i ∧ aux.alpha t s i * wd.muAlphaMin t s i = 0) ∧
      (∀ t s, 0 ≤ wd.mu1 t s ∧
        (-(aux.tau t s + (net.riskLevel)⁻¹ *
          (net.wassRadius * aux.beta t s + (N : ℝ)⁻¹ * ∑ i : Fin N, aux.alpha t s i))) *
          wd.mu1 t s = 0) ∧
      (∀ t s l i, 0 ≤ wd.mu2 t s l i ∧
        (net.wMax t s l * (lineCapacity net ul t l - windErrorFlow net ul t s l i) +
          aux.tau t s + aux.alpha t s i - net.wMax t s l * netFlow net ul disp t s l) *
          wd.mu2 t s l i = 0) ∧
      (∀ t s l i, 0 ≤ wd.mu3 t s l i ∧
        (net.wMin t s l * (lineCapacity net ul t l + windErrorFlow net ul t s l i) +
          aux.tau t s + aux.alpha t s i + net.wMin t s l * netFlow net ul disp t s l) *
          wd.mu3 t s l i = 0) ∧
      (∀ t s l, 0 ≤ wd.mu4 t s l ∧ (-net.wMax t s l + aux.beta t s) * wd.mu4 t s l = 0) ∧
      (∀ t s l, 0 ≤ wd.mu5 t s l ∧ (-net.wMin t s l + aux.beta t s) * wd.mu5 t s l = 0) := by
  rfl

end KKTConditions

end Papers.arxiv_2505_11273

end
