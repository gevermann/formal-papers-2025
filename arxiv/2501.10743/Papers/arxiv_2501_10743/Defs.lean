module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songita Das and Gourab Ghatak, "Analysis of Age-Energy Trade-off in IoT Networks Using Stochastic
Geometry", arXiv:2501.10743 (v1), https://arxiv.org/abs/2501.10743. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real

/-!
# System Model, Energy Harvesting, SIR, and Joint Success Probability Definitions

This module defines the physical and stochastic-geometric system model for downlink wireless
power transfer and information transmission in a planar IoT network:

- `Papers.arxiv_2501_10743.NetworkParams` and `NetworkParams.IsPositive`: network,
  channel, slot-partitioning, and threshold parameters, together with the baseline simulation
  configuration `defaultNetworkParams`.
- `Papers.arxiv_2501_10743.FadingDiskState`: planar transmitter locations in
  `EuclideanSpace ℝ (Fin 2)`, typical IoT receiver location, and per-link small-scale fading
  gains.
- `Papers.arxiv_2501_10743.signalPower`, `interferencePower`, `totalReceivedPower`,
  `linearHarvestedEnergy`, `nonlinearHarvestedEnergyLiteral`,
  `nonlinearHarvestedEnergyThreshold`, `sir`, `requiredRate`, `sirThreshold`: received signal
  and interference powers, linear and piecewise-saturated non-linear harvested energy, SIR, and
  rate-dependent Shannon SIR threshold.
- `Papers.arxiv_2501_10743.minReceivedPower`, `maxReceivedPower`,
  `minHarvestedEnergy`, `maxHarvestedEnergy`, `minSir`, `maxSir`: extremal harvested energy and
  SIR bounds obtained by placing all interfering transmitters at the farthest or nearest
  transmitter distance, along with pathwise sandwich inequalities.
- `Papers.arxiv_2501_10743.jointSuccessProb`, `jointSuccessProbLower`,
  `jointSuccessProbUpper`, `jointSuccessProbNonlinear`: joint success probability (JSP) of
  simultaneously exceeding the energy and SIR thresholds.

## Main declarations

- `Papers.arxiv_2501_10743.NetworkParams`
- `Papers.arxiv_2501_10743.FadingDiskState`
- `Papers.arxiv_2501_10743.linearHarvestedEnergy`
- `Papers.arxiv_2501_10743.nonlinearHarvestedEnergyLiteral`
- `Papers.arxiv_2501_10743.nonlinearHarvestedEnergyThreshold`
- `Papers.arxiv_2501_10743.sir`
- `Papers.arxiv_2501_10743.sirThreshold`
- `Papers.arxiv_2501_10743.minHarvestedEnergy`
- `Papers.arxiv_2501_10743.maxHarvestedEnergy`
- `Papers.arxiv_2501_10743.minSir`
- `Papers.arxiv_2501_10743.maxSir`
- `Papers.arxiv_2501_10743.jointSuccessProb`

## Source correspondence

All references below correspond to `Main_Document_Double_Column.tex`
(`arXiv:2501.10743v1`):

- Section II-A (`Network Geometry`): `FadingDiskState`, `txDist`, `nearestIdx`, `nearestDist`,
  `farthestDist`, `InDisk`.
- Section II-B (`Propagation Model`, `\eqref{eq1}`, `\eqref{e2_lower}`, `\eqref{eq2}`):
  `NetworkParams`, `signalPower`, `interferencePower`, `totalReceivedPower`,
  `linearHarvestedEnergy`, `minReceivedPower`, `maxReceivedPower`,
  `nonlinearHarvestedEnergyLiteral`, `nonlinearHarvestedEnergyThreshold`, `sir`,
  `requiredRate`, `sirThreshold`.
- Section II-C (`Performance Metrics of Interest`, Definition 1, `\eqref{alpha}`):
  `jointSuccessProb`, `jointSuccessProbNonlinear`.
- Section III (`\eqref{e11_lower}`–`\eqref{SII_max}`): `minHarvestedEnergy`,
  `maxHarvestedEnergy`, `minSir`, `maxSir`, `minHarvestedEnergy_le_linearHarvestedEnergy`,
  `linearHarvestedEnergy_le_maxHarvestedEnergy`, `minSir_le_sir`, `sir_le_maxSir`, and the
  radial forms `minHarvestedEnergyRadial`, `maxHarvestedEnergyRadial`, `minSirRadial`,
  `maxSirRadial`.

## Source formalization notes

In Section II-B (`\eqref{e2_lower}`), defining the circuit thresholds $P_{r,\min}$ and
$P_{r,\max}$ as the spatial extremal received powers forces $P_{r,\min} \le P_r \le P_{r,\max}$
pathwise (proven here as `minReceivedPower_le_totalReceivedPower` and
`totalReceivedPower_le_maxReceivedPower`). Both the literal expression
`nonlinearHarvestedEnergyLiteral` and the fixed-threshold circuit model
`nonlinearHarvestedEnergyThreshold` are provided here.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_10743

open Finset MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators

/-- Physical, geometric, and link-layer parameters of the energy-harvesting IoT network. -/
@[ext]
structure NetworkParams where
  /-- Homogeneous Poisson point process intensity $\lambda$ (transmitters per unit area). -/
  lam : ℝ
  /-- Radius $R$ of the circular deployment disk centered at the typical IoT receiver. -/
  radius : ℝ
  /-- Path-loss exponent $\alpha$. -/
  pathLoss : ℝ
  /-- Effective transmit power $P_t$ (incorporating the path-loss constant). -/
  txPower : ℝ
  /-- RF-to-DC energy conversion efficiency $\eta \in (0, 1]$. -/
  efficiency : ℝ
  /-- Total time-slot duration $\tau$. -/
  slotDuration : ℝ
  /-- Fraction $\xi \in (0, 1)$ of each slot dedicated to energy harvesting. -/
  slotFraction : ℝ
  /-- Channel bandwidth $B$. -/
  bandwidth : ℝ
  /-- Payload size $\sigma$ (in bits) to be transmitted per packet. -/
  packetBits : ℝ
  /-- Minimum harvested energy $E_{\mathrm{th}}$ required to power the receiver circuitry. -/
  energyThreshold : ℝ

/-- Positivity and physical range conditions on `NetworkParams`. -/
def NetworkParams.IsPositive (p : NetworkParams) : Prop :=
  0 < p.lam ∧ 0 < p.radius ∧ 0 < p.pathLoss ∧ 0 < p.txPower ∧
    0 < p.efficiency ∧ p.efficiency ≤ 1 ∧ 0 < p.slotDuration ∧
    0 < p.slotFraction ∧ p.slotFraction < 1 ∧ 0 < p.bandwidth ∧
    0 < p.packetBits ∧ 0 < p.energyThreshold

/-- Unfolding lemma for `NetworkParams.IsPositive`. -/
lemma networkParams_isPositive_iff (p : NetworkParams) :
    p.IsPositive ↔
      0 < p.lam ∧ 0 < p.radius ∧ 0 < p.pathLoss ∧ 0 < p.txPower ∧
        0 < p.efficiency ∧ p.efficiency ≤ 1 ∧ 0 < p.slotDuration ∧
        0 < p.slotFraction ∧ p.slotFraction < 1 ∧ 0 < p.bandwidth ∧
        0 < p.packetBits ∧ 0 < p.energyThreshold := Iff.rfl

/-- Baseline parameter configuration matching the numerical study
($E_{\mathrm{th}} = 10\,\mathrm{mJ}$, $\alpha = 3$, $\sigma = 10\,\mathrm{bits}$,
$\eta = 0.9$, $\xi = 0.4$, $\tau = 1\,\mathrm{s}$, $\lambda = 0.003\,\mathrm{m}^{-2}$,
$R = 60\,\mathrm{m}$, $B = 10\,\mathrm{kHz}$, $P_t = 1\,\mathrm{W}$). -/
def defaultNetworkParams : NetworkParams where
  lam := 3 / 1000
  radius := 60
  pathLoss := 3
  txPower := 1
  efficiency := 9 / 10
  slotDuration := 1
  slotFraction := 2 / 5
  bandwidth := 10000
  packetBits := 10
  energyThreshold := 1 / 100

/-- The baseline parameter configuration satisfies `NetworkParams.IsPositive`. -/
theorem defaultNetworkParams_isPositive : defaultNetworkParams.IsPositive := by
  rw [networkParams_isPositive_iff]
  dsimp [defaultNetworkParams]
  norm_num

/-- Update the slot-partitioning fraction $\xi$ of a parameter tuple while keeping all other
network parameters fixed. -/
def NetworkParams.withSlotFraction (p : NetworkParams) (ξ : ℝ) : NetworkParams :=
  { p with slotFraction := ξ }

@[simp, grind =]
lemma NetworkParams.withSlotFraction_slotFraction (p : NetworkParams) (ξ : ℝ) :
    (p.withSlotFraction ξ).slotFraction = ξ := rfl

@[simp, grind =]
lemma NetworkParams.withSlotFraction_lam (p : NetworkParams) (ξ : ℝ) :
    (p.withSlotFraction ξ).lam = p.lam := rfl

@[simp, grind =]
lemma NetworkParams.withSlotFraction_radius (p : NetworkParams) (ξ : ℝ) :
    (p.withSlotFraction ξ).radius = p.radius := rfl

@[simp, grind =]
lemma NetworkParams.withSlotFraction_pathLoss (p : NetworkParams) (ξ : ℝ) :
    (p.withSlotFraction ξ).pathLoss = p.pathLoss := rfl

@[simp, grind =]
lemma NetworkParams.withSlotFraction_txPower (p : NetworkParams) (ξ : ℝ) :
    (p.withSlotFraction ξ).txPower = p.txPower := rfl

@[simp, grind =]
lemma NetworkParams.withSlotFraction_efficiency (p : NetworkParams) (ξ : ℝ) :
    (p.withSlotFraction ξ).efficiency = p.efficiency := rfl

@[simp, grind =]
lemma NetworkParams.withSlotFraction_slotDuration (p : NetworkParams) (ξ : ℝ) :
    (p.withSlotFraction ξ).slotDuration = p.slotDuration := rfl

@[simp, grind =]
lemma NetworkParams.withSlotFraction_bandwidth (p : NetworkParams) (ξ : ℝ) :
    (p.withSlotFraction ξ).bandwidth = p.bandwidth := rfl

@[simp, grind =]
lemma NetworkParams.withSlotFraction_packetBits (p : NetworkParams) (ξ : ℝ) :
    (p.withSlotFraction ξ).packetBits = p.packetBits := rfl

@[simp, grind =]
lemma NetworkParams.withSlotFraction_energyThreshold (p : NetworkParams) (ξ : ℝ) :
    (p.withSlotFraction ξ).energyThreshold = p.energyThreshold := rfl

/-- Updating $\xi$ to a value in $(0, 1)$ preserves `NetworkParams.IsPositive`. -/
theorem NetworkParams.IsPositive.withSlotFraction {p : NetworkParams} (hp : p.IsPositive)
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) : (p.withSlotFraction ξ).IsPositive := by
  rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, _, _, h10, h11, h12⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hξ0, hξ1, h10, h11, h12⟩

/-- Update the transmit power $P_t$ of a parameter tuple while keeping all other parameters
fixed. -/
def NetworkParams.withTxPower (p : NetworkParams) (Pt : ℝ) : NetworkParams :=
  { p with txPower := Pt }

@[simp, grind =]
lemma NetworkParams.withTxPower_txPower (p : NetworkParams) (Pt : ℝ) :
    (p.withTxPower Pt).txPower = Pt := rfl

/-- Updating $P_t$ to a positive value preserves `NetworkParams.IsPositive`. -/
theorem NetworkParams.IsPositive.withTxPower {p : NetworkParams} (hp : p.IsPositive)
    {Pt : ℝ} (hPt : 0 < Pt) : (p.withTxPower Pt).IsPositive := by
  rcases hp with ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨h1, h2, h3, hPt, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Spatial and small-scale fading realization of the transmitters in a planar disk around the
typical IoT receiver `receiverPos : EuclideanSpace ℝ (Fin 2)`. -/
@[ext]
structure FadingDiskState where
  /-- Number $K$ of active transmitters in the disk. -/
  count : ℕ
  /-- Planar coordinates $r_k \in \mathbb{R}^2$ of the $K$ transmitters. -/
  txPositions : Fin count → EuclideanSpace ℝ (Fin 2)
  /-- Planar coordinate $s_1 \in \mathbb{R}^2$ of the typical IoT receiver. -/
  receiverPos : EuclideanSpace ℝ (Fin 2)
  /-- Small-scale Rayleigh fading power gains $g_k^j$ of the $K$ links in the current slot. -/
  fadingGains : Fin count → ℝ

/-- Euclidean distance $d_k = \|s_1 - r_k\|$ from the typical IoT receiver to transmitter `i`. -/
def txDist (s : FadingDiskState) (i : Fin s.count) : ℝ :=
  dist s.receiverPos (s.txPositions i)

/-- Definitional equation for `txDist`. -/
lemma txDist_def (s : FadingDiskState) (i : Fin s.count) :
    txDist s i = dist s.receiverPos (s.txPositions i) := rfl

/-- Every transmitter distance is nonnegative. -/
theorem txDist_nonneg (s : FadingDiskState) (i : Fin s.count) : 0 ≤ txDist s i :=
  dist_nonneg

/-- Predicate asserting that all transmitters lie inside the closed disk $\mathcal{B}(s_1, R)$
at positive distance from the receiver and have positive small-scale fading gains. -/
def FadingDiskState.InDisk (s : FadingDiskState) (R : ℝ) : Prop :=
  (∀ i : Fin s.count, 0 < txDist s i ∧ txDist s i ≤ R) ∧
    (∀ i : Fin s.count, 0 < s.fadingGains i)

/-- Unfolding lemma for `FadingDiskState.InDisk`. -/
lemma fadingDiskState_inDisk_iff (s : FadingDiskState) (R : ℝ) :
    s.InDisk R ↔
      (∀ i : Fin s.count, 0 < txDist s i ∧ txDist s i ≤ R) ∧
        (∀ i : Fin s.count, 0 < s.fadingGains i) := Iff.rfl

/-- Index of a nearest transmitter to `s.receiverPos` when `0 < s.count`. -/
def nearestIdx (s : FadingDiskState) (h : 0 < s.count) : Fin s.count :=
  (Finset.exists_min_image Finset.univ (txDist s)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))).choose

/-- Minimality property of `nearestIdx`: no transmitter is strictly closer to `s.receiverPos`. -/
theorem nearestIdx_spec (s : FadingDiskState) (h : 0 < s.count) (i : Fin s.count) :
    txDist s (nearestIdx s h) ≤ txDist s i :=
  (Finset.exists_min_image Finset.univ (txDist s)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))).choose_spec.2
    i (Finset.mem_univ i)

/-- Nearest transmitter distance $d_1 = \min_k \|s_1 - r_k\|$. -/
def nearestDist (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  txDist s (nearestIdx s h)

/-- Definitional equation for `nearestDist`. -/
lemma nearestDist_def (s : FadingDiskState) (h : 0 < s.count) :
    nearestDist s h = txDist s (nearestIdx s h) := rfl

/-- Farthest transmitter distance $d_K = \max_k \|s_1 - r_k\|$. -/
def farthestDist (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) (txDist s)

/-- Definitional equation for `farthestDist`. -/
lemma farthestDist_def (s : FadingDiskState) (h : 0 < s.count) :
    farthestDist s h =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) (txDist s) := rfl

/-- Every transmitter distance is at least `nearestDist`. -/
theorem nearestDist_le_txDist (s : FadingDiskState) (h : 0 < s.count) (i : Fin s.count) :
    nearestDist s h ≤ txDist s i :=
  nearestIdx_spec s h i

/-- Every transmitter distance is at most `farthestDist`. -/
theorem txDist_le_farthestDist (s : FadingDiskState) (h : 0 < s.count) (i : Fin s.count) :
    txDist s i ≤ farthestDist s h :=
  Finset.le_sup' (txDist s) (Finset.mem_univ i)

/-- The nearest transmitter distance never exceeds the farthest transmitter distance. -/
theorem nearestDist_le_farthestDist (s : FadingDiskState) (h : 0 < s.count) :
    nearestDist s h ≤ farthestDist s h :=
  (nearestDist_le_txDist s h ⟨0, h⟩).trans (txDist_le_farthestDist s h ⟨0, h⟩)

/-- For a strictly distance-ordered state, `nearestIdx` is index `0`. -/
theorem nearestIdx_eq_zero_of_strictMono (s : FadingDiskState) (h : 0 < s.count)
    (hmono : StrictMono (txDist s)) : nearestIdx s h = ⟨0, h⟩ := by
  have hle : txDist s (nearestIdx s h) ≤ txDist s ⟨0, h⟩ := nearestIdx_spec s h ⟨0, h⟩
  by_contra hne
  have hpos : (⟨0, h⟩ : Fin s.count) < nearestIdx s h :=
    lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hne)
  exact not_lt_of_ge hle (hmono hpos)

/-- Received signal power $P_{R_1} = P_t g_1^j d_1^{-\alpha}$ from the nearest transmitter. -/
def signalPower (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  p.txPower * s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss)

/-- Definitional equation for `signalPower`. -/
lemma signalPower_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    signalPower p s h =
      p.txPower * s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss) := rfl

/-- Aggregate interference power $P_{R_k} = P_t \sum_{k=2}^K g_k^j d_k^{-\alpha}$ from all
non-serving transmitters. -/
def interferencePower (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  p.txPower * ∑ i ∈ Finset.univ.erase (nearestIdx s h),
    s.fadingGains i * (txDist s i) ^ (-p.pathLoss)

/-- Definitional equation for `interferencePower`. -/
lemma interferencePower_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    interferencePower p s h = p.txPower * ∑ i ∈ Finset.univ.erase (nearestIdx s h),
      s.fadingGains i * (txDist s i) ^ (-p.pathLoss) := rfl

/-- Total incident RF power $P_r = P_{R_1} + P_{R_k}$ at the typical IoT device. -/
def totalReceivedPower (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  signalPower p s h + interferencePower p s h

/-- Definitional equation for `totalReceivedPower`. -/
lemma totalReceivedPower_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    totalReceivedPower p s h = signalPower p s h + interferencePower p s h := rfl

/-- Spatial lower-bound received power $P_{r,\min} = P_t (g_1 d_1^{-\alpha} + d_K^{-\alpha}
\sum_{k=2}^K g_k)$. -/
def minReceivedPower (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  p.txPower * (s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss) +
    (farthestDist s h) ^ (-p.pathLoss) *
      ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i)

/-- Definitional equation for `minReceivedPower`. -/
lemma minReceivedPower_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    minReceivedPower p s h =
      p.txPower * (s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss) +
        (farthestDist s h) ^ (-p.pathLoss) *
          ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i) := rfl

/-- Spatial upper-bound received power $P_{r,\max} = P_t (g_1 d_1^{-\alpha} + d_1^{-\alpha}
\sum_{k=2}^K g_k)$. -/
def maxReceivedPower (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  p.txPower * (s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss) +
    (nearestDist s h) ^ (-p.pathLoss) *
      ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i)

/-- Definitional equation for `maxReceivedPower`. -/
lemma maxReceivedPower_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    maxReceivedPower p s h =
      p.txPower * (s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss) +
        (nearestDist s h) ^ (-p.pathLoss) *
          ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i) := rfl

/-- Linear energy harvesting model $E_1^j = \eta \xi \tau P_r$. -/
def linearHarvestedEnergy (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  p.efficiency * p.slotFraction * p.slotDuration * totalReceivedPower p s h

/-- Definitional equation for `linearHarvestedEnergy`. -/
lemma linearHarvestedEnergy_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    linearHarvestedEnergy p s h =
      p.efficiency * p.slotFraction * p.slotDuration * totalReceivedPower p s h := rfl

/-- Literal non-linear energy harvesting piecewise formula using the spatial extremal thresholds
`minReceivedPower` and `maxReceivedPower`. -/
def nonlinearHarvestedEnergyLiteral (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    ℝ :=
  let pr := totalReceivedPower p s h
  let prMin := minReceivedPower p s h
  let prMax := maxReceivedPower p s h
  if pr < prMin then 0
  else if pr < prMax then p.efficiency * p.slotFraction * p.slotDuration * pr
  else p.efficiency * p.slotFraction * p.slotDuration * prMax

/-- Definitional equation for `nonlinearHarvestedEnergyLiteral`. -/
lemma nonlinearHarvestedEnergyLiteral_def (p : NetworkParams) (s : FadingDiskState)
    (h : 0 < s.count) :
    nonlinearHarvestedEnergyLiteral p s h =
      let pr := totalReceivedPower p s h
      let prMin := minReceivedPower p s h
      let prMax := maxReceivedPower p s h
      if pr < prMin then 0
      else if pr < prMax then p.efficiency * p.slotFraction * p.slotDuration * pr
      else p.efficiency * p.slotFraction * p.slotDuration * prMax := rfl

/-- Fixed-threshold non-linear energy harvesting circuit model with sensitivity threshold
$P_{\mathrm{sens}}$ and saturation threshold $P_{\mathrm{sat}}$. -/
def nonlinearHarvestedEnergyThreshold (p : NetworkParams) (pSens pSat : ℝ)
    (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  let pr := totalReceivedPower p s h
  if pr < pSens then 0
  else if pr < pSat then p.efficiency * p.slotFraction * p.slotDuration * pr
  else p.efficiency * p.slotFraction * p.slotDuration * pSat

/-- Definitional equation for `nonlinearHarvestedEnergyThreshold`. -/
lemma nonlinearHarvestedEnergyThreshold_def (p : NetworkParams) (pSens pSat : ℝ)
    (s : FadingDiskState) (h : 0 < s.count) :
    nonlinearHarvestedEnergyThreshold p pSens pSat s h =
      let pr := totalReceivedPower p s h
      if pr < pSens then 0
      else if pr < pSat then p.efficiency * p.slotFraction * p.slotDuration * pr
      else p.efficiency * p.slotFraction * p.slotDuration * pSat := rfl

/-- Downlink signal-to-interference ratio $\Upsilon_1^j = P_{R_1} / P_{R_k}$. -/
def sir (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  signalPower p s h / interferencePower p s h

/-- Definitional equation for `sir`. -/
lemma sir_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    sir p s h = signalPower p s h / interferencePower p s h := rfl

/-- Required link transmission rate $r = \sigma / ((1 - \xi)\tau)$ during the information
reception phase. -/
def requiredRate (p : NetworkParams) : ℝ :=
  p.packetBits / ((1 - p.slotFraction) * p.slotDuration)

/-- Definitional equation for `requiredRate`. -/
lemma requiredRate_def (p : NetworkParams) :
    requiredRate p = p.packetBits / ((1 - p.slotFraction) * p.slotDuration) := rfl

/-- Shannon-Hartley SIR decoding threshold $\beta(\xi) = 2^{r / B} - 1$. -/
def sirThreshold (p : NetworkParams) : ℝ :=
  (2 : ℝ) ^ (requiredRate p / p.bandwidth) - 1

/-- Definitional equation for `sirThreshold`. -/
lemma sirThreshold_def (p : NetworkParams) :
    sirThreshold p = (2 : ℝ) ^ (requiredRate p / p.bandwidth) - 1 := rfl

/-- For positive parameters, `sirThreshold p` is strictly positive. -/
theorem sirThreshold_pos {p : NetworkParams} (hp : p.IsPositive) : 0 < sirThreshold p := by
  rcases hp with ⟨_, _, _, _, _, _, hτ, _, hξ1, hB, hσ, _⟩
  rw [sirThreshold_def, requiredRate_def, sub_pos]
  have hden : 0 < (1 - p.slotFraction) * p.slotDuration := mul_pos (sub_pos.mpr hξ1) hτ
  have hexp : 0 < p.packetBits / ((1 - p.slotFraction) * p.slotDuration) / p.bandwidth :=
    div_pos (div_pos hσ hden) hB
  exact Real.one_lt_rpow (by norm_num) hexp

/-- Minimum harvested energy $E_1^{j,\min} = \eta \xi \tau P_t (g_1^j d_1^{-\alpha} +
d_K^{-\alpha} \sum_{k=2}^K g_k^j)$ obtained by placing all interferers at $d_K$. -/
def minHarvestedEnergy (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  p.efficiency * p.slotFraction * p.slotDuration * minReceivedPower p s h

/-- Definitional equation for `minHarvestedEnergy`. -/
lemma minHarvestedEnergy_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    minHarvestedEnergy p s h =
      p.efficiency * p.slotFraction * p.slotDuration * minReceivedPower p s h := rfl

/-- Maximum harvested energy $E_1^{j,\max} = \eta \xi \tau P_t (g_1^j d_1^{-\alpha} +
d_1^{-\alpha} \sum_{k=2}^K g_k^j)$ obtained by placing all interferers at $d_1$. -/
def maxHarvestedEnergy (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  p.efficiency * p.slotFraction * p.slotDuration * maxReceivedPower p s h

/-- Definitional equation for `maxHarvestedEnergy`. -/
lemma maxHarvestedEnergy_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    maxHarvestedEnergy p s h =
      p.efficiency * p.slotFraction * p.slotDuration * maxReceivedPower p s h := rfl

/-- Minimum SIR $\Upsilon_1^{j,\min} = \frac{P_t g_1^j d_1^{-\alpha}}{d_1^{-\alpha}
\sum_{k=2}^K P_t g_k^j}$ obtained by placing all interferers at $d_1$. -/
def minSir (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  signalPower p s h /
    ((nearestDist s h) ^ (-p.pathLoss) *
      ∑ i ∈ Finset.univ.erase (nearestIdx s h), p.txPower * s.fadingGains i)

/-- Definitional equation for `minSir`. -/
lemma minSir_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    minSir p s h = signalPower p s h /
      ((nearestDist s h) ^ (-p.pathLoss) *
        ∑ i ∈ Finset.univ.erase (nearestIdx s h), p.txPower * s.fadingGains i) := rfl

/-- Maximum SIR $\Upsilon_1^{j,\max} = \frac{P_t g_1^j d_1^{-\alpha}}{d_K^{-\alpha}
\sum_{k=2}^K P_t g_k^j}$ obtained by placing all interferers at $d_K$. -/
def maxSir (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) : ℝ :=
  signalPower p s h /
    ((farthestDist s h) ^ (-p.pathLoss) *
      ∑ i ∈ Finset.univ.erase (nearestIdx s h), p.txPower * s.fadingGains i)

/-- Definitional equation for `maxSir`. -/
lemma maxSir_def (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    maxSir p s h = signalPower p s h /
      ((farthestDist s h) ^ (-p.pathLoss) *
        ∑ i ∈ Finset.univ.erase (nearestIdx s h), p.txPower * s.fadingGains i) := rfl

private lemma rpow_neg_antitone {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) :
    b ^ (-α) ≤ a ^ (-α) := by
  rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha α) (Real.rpow_le_rpow ha.le hab hα.le)

/-- Pathwise lower bound `minReceivedPower ≤ totalReceivedPower` for positive distances,
fading gains, transmit power, and path-loss exponent. -/
theorem minReceivedPower_le_totalReceivedPower {p : NetworkParams} (hp : p.IsPositive)
    {s : FadingDiskState} (hs : s.InDisk p.radius) (h : 0 < s.count) :
    minReceivedPower p s h ≤ totalReceivedPower p s h := by
  rcases hp with ⟨_, _, hα, hPt, _, _, _, _, _, _, _, _⟩
  rw [minReceivedPower_def, totalReceivedPower_def, signalPower_def, interferencePower_def,
    mul_add, ← mul_assoc, add_le_add_iff_left]
  refine mul_le_mul_of_nonneg_left ?_ hPt.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (rpow_neg_antitone (hs.1 i).1 (txDist_le_farthestDist s h i) hα) (hs.2 i).le

/-- Pathwise upper bound `totalReceivedPower ≤ maxReceivedPower` for positive distances,
fading gains, transmit power, and path-loss exponent. -/
theorem totalReceivedPower_le_maxReceivedPower {p : NetworkParams} (hp : p.IsPositive)
    {s : FadingDiskState} (hs : s.InDisk p.radius) (h : 0 < s.count) :
    totalReceivedPower p s h ≤ maxReceivedPower p s h := by
  rcases hp with ⟨_, _, hα, hPt, _, _, _, _, _, _, _, _⟩
  rw [maxReceivedPower_def, totalReceivedPower_def, signalPower_def, interferencePower_def,
    mul_add, ← mul_assoc, add_le_add_iff_left]
  refine mul_le_mul_of_nonneg_left ?_ hPt.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (rpow_neg_antitone (hs.1 (nearestIdx s h)).1 (nearestDist_le_txDist s h i) hα) (hs.2 i).le

/-- Pathwise lower bound `minHarvestedEnergy ≤ linearHarvestedEnergy`. -/
theorem minHarvestedEnergy_le_linearHarvestedEnergy {p : NetworkParams} (hp : p.IsPositive)
    {s : FadingDiskState} (hs : s.InDisk p.radius) (h : 0 < s.count) :
    minHarvestedEnergy p s h ≤ linearHarvestedEnergy p s h := by
  have hc : 0 ≤ p.efficiency * p.slotFraction * p.slotDuration := by
    rcases hp with ⟨_, _, _, _, hη, _, hτ, hξ, _, _, _, _⟩
    positivity
  exact mul_le_mul_of_nonneg_left (minReceivedPower_le_totalReceivedPower hp hs h) hc

/-- Pathwise upper bound `linearHarvestedEnergy ≤ maxHarvestedEnergy`. -/
theorem linearHarvestedEnergy_le_maxHarvestedEnergy {p : NetworkParams} (hp : p.IsPositive)
    {s : FadingDiskState} (hs : s.InDisk p.radius) (h : 0 < s.count) :
    linearHarvestedEnergy p s h ≤ maxHarvestedEnergy p s h := by
  have hc : 0 ≤ p.efficiency * p.slotFraction * p.slotDuration := by
    rcases hp with ⟨_, _, _, _, hη, _, hτ, hξ, _, _, _, _⟩
    positivity
  exact mul_le_mul_of_nonneg_left (totalReceivedPower_le_maxReceivedPower hp hs h) hc

/-- Under the spatial definitions of $P_{r,\min}$ and $P_{r,\max}$, the literal piecewise
expression `nonlinearHarvestedEnergyLiteral` (`\eqref{e2_lower}`) coincides identically with
`linearHarvestedEnergy` on every valid disk realization because
$P_{r,\min} \le P_r \le P_{r,\max}$. -/
theorem nonlinearHarvestedEnergyLiteral_eq_linearHarvestedEnergy {p : NetworkParams}
    (hp : p.IsPositive) {s : FadingDiskState} (hs : s.InDisk p.radius) (h : 0 < s.count) :
    nonlinearHarvestedEnergyLiteral p s h = linearHarvestedEnergy p s h := by
  have hmin := minReceivedPower_le_totalReceivedPower hp hs h
  have hmax := totalReceivedPower_le_maxReceivedPower hp hs h
  rw [nonlinearHarvestedEnergyLiteral_def, linearHarvestedEnergy_def]
  dsimp only
  rw [ite_eq_right (not_lt.mpr hmin)]
  by_cases hlt : totalReceivedPower p s h < maxReceivedPower p s h
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt, le_antisymm (not_lt.mp hlt) hmax]

/-- Under the fixed-threshold circuit model `nonlinearHarvestedEnergyThreshold`, the harvested
energy never exceeds `linearHarvestedEnergy` on any valid disk realization. -/
theorem nonlinearHarvestedEnergyThreshold_le_linearHarvestedEnergy {p : NetworkParams}
    (hp : p.IsPositive) (pSens pSat : ℝ) {s : FadingDiskState} (hs : s.InDisk p.radius)
    (h : 0 < s.count) :
    nonlinearHarvestedEnergyThreshold p pSens pSat s h ≤ linearHarvestedEnergy p s h := by
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, _⟩
  have hc : 0 ≤ p.efficiency * p.slotFraction * p.slotDuration := by positivity
  have hpr : 0 ≤ totalReceivedPower p s h := by
    rw [totalReceivedPower_def, signalPower_def, interferencePower_def]
    refine add_nonneg (mul_nonneg (mul_nonneg hPt.le (hs.2 _).le)
      (Real.rpow_nonneg (txDist_nonneg s _) _))
      (mul_nonneg hPt.le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hs.2 i).le (Real.rpow_nonneg (txDist_nonneg s _) _)))
  rw [nonlinearHarvestedEnergyThreshold_def, linearHarvestedEnergy_def]
  dsimp only
  split_ifs with h1 h2
  · exact mul_nonneg hc hpr
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (not_lt.mp h2) hc

/-- Pathwise SIR lower bound `minSir ≤ sir` when at least two transmitters are present. -/
theorem minSir_le_sir {p : NetworkParams} (hp : p.IsPositive)
    {s : FadingDiskState} (hs : s.InDisk p.radius) (h2 : 2 ≤ s.count) :
    minSir p s (by omega) ≤ sir p s (by omega) := by
  have h1 : 0 < s.count := by omega
  rcases hp with ⟨_, _, hα, hPt, _, _, _, _, _, _, _, _⟩
  rw [minSir_def, sir_def, interferencePower_def]
  have hsig : 0 ≤ signalPower p s h1 := by
    rw [signalPower_def]
    exact mul_nonneg (mul_nonneg hPt.le (hs.2 _).le)
      (Real.rpow_nonneg (txDist_nonneg s _) _)
  have hint_pos : 0 < p.txPower * ∑ i ∈ Finset.univ.erase (nearestIdx s h1),
      s.fadingGains i * (txDist s i) ^ (-p.pathLoss) := by
    refine mul_pos hPt (Finset.sum_pos (fun i _ ↦ mul_pos (hs.2 i)
      (Real.rpow_pos_of_pos (hs.1 i).1 _)) ?_)
    have hcard : 1 < (Finset.univ : Finset (Fin s.count)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; omega)
  have hden_le : p.txPower * ∑ i ∈ Finset.univ.erase (nearestIdx s h1),
      s.fadingGains i * (txDist s i) ^ (-p.pathLoss) ≤
      (nearestDist s h1) ^ (-p.pathLoss) *
        ∑ i ∈ Finset.univ.erase (nearestIdx s h1), p.txPower * s.fadingGains i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpow := rpow_neg_antitone (hs.1 (nearestIdx s h1)).1 (nearestDist_le_txDist s h1 i) hα
    calc p.txPower * (s.fadingGains i * (txDist s i) ^ (-p.pathLoss))
        = (p.txPower * s.fadingGains i) * (txDist s i) ^ (-p.pathLoss) := by ring
      _ ≤ (p.txPower * s.fadingGains i) * (nearestDist s h1) ^ (-p.pathLoss) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hPt.le (hs.2 i).le)
      _ = (nearestDist s h1) ^ (-p.pathLoss) * (p.txPower * s.fadingGains i) := by ring
  exact div_le_div_of_nonneg_left hsig hint_pos hden_le

/-- Pathwise SIR upper bound `sir ≤ maxSir` when at least two transmitters are present. -/
theorem sir_le_maxSir {p : NetworkParams} (hp : p.IsPositive)
    {s : FadingDiskState} (hs : s.InDisk p.radius) (h2 : 2 ≤ s.count) :
    sir p s (by omega) ≤ maxSir p s (by omega) := by
  have h1 : 0 < s.count := by omega
  rcases hp with ⟨_, _, hα, hPt, _, _, _, _, _, _, _, _⟩
  rw [maxSir_def, sir_def, interferencePower_def]
  have hsig : 0 ≤ signalPower p s h1 := by
    rw [signalPower_def]
    exact mul_nonneg (mul_nonneg hPt.le (hs.2 _).le)
      (Real.rpow_nonneg (txDist_nonneg s _) _)
  have hden_pos : 0 < (farthestDist s h1) ^ (-p.pathLoss) *
      ∑ i ∈ Finset.univ.erase (nearestIdx s h1), p.txPower * s.fadingGains i := by
    refine mul_pos (Real.rpow_pos_of_pos ((hs.1 (nearestIdx s h1)).1.trans_le
      (nearestDist_le_farthestDist s h1)) _) (Finset.sum_pos (fun i _ ↦ mul_pos hPt (hs.2 i)) ?_)
    have hcard : 1 < (Finset.univ : Finset (Fin s.count)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; omega)
  have hden_le : (farthestDist s h1) ^ (-p.pathLoss) *
      ∑ i ∈ Finset.univ.erase (nearestIdx s h1), p.txPower * s.fadingGains i ≤
      p.txPower * ∑ i ∈ Finset.univ.erase (nearestIdx s h1),
        s.fadingGains i * (txDist s i) ^ (-p.pathLoss) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpow := rpow_neg_antitone (hs.1 i).1 (txDist_le_farthestDist s h1 i) hα
    calc (farthestDist s h1) ^ (-p.pathLoss) * (p.txPower * s.fadingGains i)
        = (p.txPower * s.fadingGains i) * (farthestDist s h1) ^ (-p.pathLoss) := by ring
      _ ≤ (p.txPower * s.fadingGains i) * (txDist s i) ^ (-p.pathLoss) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hPt.le (hs.2 i).le)
      _ = p.txPower * (s.fadingGains i * (txDist s i) ^ (-p.pathLoss)) := by ring
  exact div_le_div_of_nonneg_left hsig hden_pos hden_le

/-- Simplification of `minSir` to the scale-free ratio $g_1^j / \sum_{k=2}^K g_k^j$. -/
theorem minSir_eq_div {p : NetworkParams} (hp : p.IsPositive)
    {s : FadingDiskState} (hs : s.InDisk p.radius) (h : 0 < s.count) :
    minSir p s h = s.fadingGains (nearestIdx s h) /
      ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i := by
  rcases hp with ⟨_, _, _, hPt, _, _, _, _, _, _, _, _⟩
  rw [minSir_def, signalPower_def, ← Finset.mul_sum]
  have hd : (nearestDist s h) ^ (-p.pathLoss) ≠ 0 :=
    (Real.rpow_pos_of_pos (hs.1 (nearestIdx s h)).1 _).ne'
  have hPt0 : p.txPower ≠ 0 := hPt.ne'
  calc p.txPower * s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss) /
        ((nearestDist s h) ^ (-p.pathLoss) *
          (p.txPower * ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i))
      = (p.txPower * (nearestDist s h) ^ (-p.pathLoss) * s.fadingGains (nearestIdx s h)) /
        (p.txPower * (nearestDist s h) ^ (-p.pathLoss) *
          ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i) := by ring
    _ = s.fadingGains (nearestIdx s h) /
          ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i :=
        mul_div_mul_left _ _ (mul_ne_zero hPt0 hd)

/-- Simplification of `maxSir` to $(g_1^j d_1^{-\alpha}) / (d_K^{-\alpha} \sum_{k=2}^K g_k^j)$. -/
theorem maxSir_eq_div {p : NetworkParams} (hp : p.IsPositive)
    (s : FadingDiskState) (h : 0 < s.count) :
    maxSir p s h = (s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss)) /
      ((farthestDist s h) ^ (-p.pathLoss) *
        ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i) := by
  rcases hp with ⟨_, _, _, hPt, _, _, _, _, _, _, _, _⟩
  rw [maxSir_def, signalPower_def, ← Finset.mul_sum]
  have hPt0 : p.txPower ≠ 0 := hPt.ne'
  calc p.txPower * s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss) /
        ((farthestDist s h) ^ (-p.pathLoss) *
          (p.txPower * ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i))
      = (p.txPower * (s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss))) /
        (p.txPower * ((farthestDist s h) ^ (-p.pathLoss) *
          ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i)) := by ring
    _ = (s.fadingGains (nearestIdx s h) * (nearestDist s h) ^ (-p.pathLoss)) /
          ((farthestDist s h) ^ (-p.pathLoss) *
            ∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i) :=
        mul_div_mul_left _ _ hPt0

/-- Radial formula for $E_1^{j,\min}$ given nearest distance `d₁`, farthest distance `dK`,
signal gain `g₁`, and total interferer fading gain `z`. -/
def minHarvestedEnergyRadial (p : NetworkParams) (d₁ dK g₁ z : ℝ) : ℝ :=
  p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
    (g₁ * d₁ ^ (-p.pathLoss) + dK ^ (-p.pathLoss) * z)

/-- Definitional equation for `minHarvestedEnergyRadial`. -/
lemma minHarvestedEnergyRadial_def (p : NetworkParams) (d₁ dK g₁ z : ℝ) :
    minHarvestedEnergyRadial p d₁ dK g₁ z =
      p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
        (g₁ * d₁ ^ (-p.pathLoss) + dK ^ (-p.pathLoss) * z) := rfl

/-- Radial formula for $E_1^{j,\max}$ given nearest distance `d₁`, signal gain `g₁`, and total
interferer fading gain `z`. -/
def maxHarvestedEnergyRadial (p : NetworkParams) (d₁ g₁ z : ℝ) : ℝ :=
  p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
    (g₁ * d₁ ^ (-p.pathLoss) + d₁ ^ (-p.pathLoss) * z)

/-- Definitional equation for `maxHarvestedEnergyRadial`. -/
lemma maxHarvestedEnergyRadial_def (p : NetworkParams) (d₁ g₁ z : ℝ) :
    maxHarvestedEnergyRadial p d₁ g₁ z =
      p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
        (g₁ * d₁ ^ (-p.pathLoss) + d₁ ^ (-p.pathLoss) * z) := rfl

/-- Radial formula for $\Upsilon_1^{j,\min}$ given signal gain `g₁` and total interferer fading
gain `z`. -/
def minSirRadial (g₁ z : ℝ) : ℝ := g₁ / z

/-- Definitional equation for `minSirRadial`. -/
lemma minSirRadial_def (g₁ z : ℝ) : minSirRadial g₁ z = g₁ / z := rfl

/-- Radial formula for $\Upsilon_1^{j,\max}$ given nearest distance `d₁`, farthest distance `dK`,
signal gain `g₁`, and total interferer fading gain `z`. -/
def maxSirRadial (p : NetworkParams) (d₁ dK g₁ z : ℝ) : ℝ :=
  (g₁ * d₁ ^ (-p.pathLoss)) / (dK ^ (-p.pathLoss) * z)

/-- Definitional equation for `maxSirRadial`. -/
lemma maxSirRadial_def (p : NetworkParams) (d₁ dK g₁ z : ℝ) :
    maxSirRadial p d₁ dK g₁ z = (g₁ * d₁ ^ (-p.pathLoss)) / (dK ^ (-p.pathLoss) * z) := rfl

/-- Bridge equating `minHarvestedEnergy` on `FadingDiskState` with `minHarvestedEnergyRadial`. -/
theorem minHarvestedEnergy_eq_radial (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    minHarvestedEnergy p s h = minHarvestedEnergyRadial p (nearestDist s h) (farthestDist s h)
      (s.fadingGains (nearestIdx s h))
      (∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i) := by
  rw [minHarvestedEnergy_def, minReceivedPower_def, minHarvestedEnergyRadial_def]
  ring

/-- Bridge equating `maxHarvestedEnergy` on `FadingDiskState` with `maxHarvestedEnergyRadial`. -/
theorem maxHarvestedEnergy_eq_radial (p : NetworkParams) (s : FadingDiskState) (h : 0 < s.count) :
    maxHarvestedEnergy p s h = maxHarvestedEnergyRadial p (nearestDist s h)
      (s.fadingGains (nearestIdx s h))
      (∑ i ∈ Finset.univ.erase (nearestIdx s h), s.fadingGains i) := by
  rw [maxHarvestedEnergy_def, maxReceivedPower_def, maxHarvestedEnergyRadial_def]
  ring

/-- Joint success probability (JSP) $\mu_\phi = \mathbb{P}[E_1^j > E_{\mathrm{th}},
\Upsilon_1^j > \beta]$ under linear energy harvesting on realizations with at least two
transmitters. -/
def jointSuccessProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) : ℝ :=
  P.real {ω | ∃ h : 2 ≤ (state ω).count,
    p.energyThreshold < linearHarvestedEnergy p (state ω) (by omega) ∧
      sirThreshold p < sir p (state ω) (by omega)}

/-- Definitional equation for `jointSuccessProb`. -/
lemma jointSuccessProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) :
    jointSuccessProb P state p = P.real {ω | ∃ h : 2 ≤ (state ω).count,
      p.energyThreshold < linearHarvestedEnergy p (state ω) (by omega) ∧
        sirThreshold p < sir p (state ω) (by omega)} := rfl

/-- Joint success probability lower bound $\mu_{\phi,L} = \mathbb{P}[E_1^{j,\min} > E_{\mathrm{th}},
\Upsilon_1^{j,\min} > \beta]$ on realizations with at least two transmitters. -/
def jointSuccessProbLower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) : ℝ :=
  P.real {ω | ∃ h : 2 ≤ (state ω).count,
    p.energyThreshold < minHarvestedEnergy p (state ω) (by omega) ∧
      sirThreshold p < minSir p (state ω) (by omega)}

/-- Definitional equation for `jointSuccessProbLower`. -/
lemma jointSuccessProbLower_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) :
    jointSuccessProbLower P state p = P.real {ω | ∃ h : 2 ≤ (state ω).count,
      p.energyThreshold < minHarvestedEnergy p (state ω) (by omega) ∧
        sirThreshold p < minSir p (state ω) (by omega)} := rfl

/-- Joint success probability upper bound $\mu_{\phi,U} = \mathbb{P}[E_1^{j,\max} > E_{\mathrm{th}},
\Upsilon_1^{j,\max} > \beta]$ on realizations with at least two transmitters. -/
def jointSuccessProbUpper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) : ℝ :=
  P.real {ω | ∃ h : 2 ≤ (state ω).count,
    p.energyThreshold < maxHarvestedEnergy p (state ω) (by omega) ∧
      sirThreshold p < maxSir p (state ω) (by omega)}

/-- Definitional equation for `jointSuccessProbUpper`. -/
lemma jointSuccessProbUpper_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) :
    jointSuccessProbUpper P state p = P.real {ω | ∃ h : 2 ≤ (state ω).count,
      p.energyThreshold < maxHarvestedEnergy p (state ω) (by omega) ∧
        sirThreshold p < maxSir p (state ω) (by omega)} := rfl

/-- Joint success probability under the fixed-threshold non-linear energy harvesting model. -/
def jointSuccessProbNonlinear {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) (pSens pSat : ℝ) : ℝ :=
  P.real {ω | ∃ h : 2 ≤ (state ω).count,
    p.energyThreshold < nonlinearHarvestedEnergyThreshold p pSens pSat (state ω) (by omega) ∧
      sirThreshold p < sir p (state ω) (by omega)}

/-- Definitional equation for `jointSuccessProbNonlinear`. -/
lemma jointSuccessProbNonlinear_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (state : Ω → FadingDiskState) (p : NetworkParams) (pSens pSat : ℝ) :
    jointSuccessProbNonlinear P state p pSens pSat = P.real {ω | ∃ h : 2 ≤ (state ω).count,
      p.energyThreshold < nonlinearHarvestedEnergyThreshold p pSens pSat (state ω) (by omega) ∧
        sirThreshold p < sir p (state ω) (by omega)} := rfl

/-- Pathwise sandwich inequality $\mu_{\phi,L} \le \mu_\phi \le \mu_{\phi,U}$ for any
disk-supported random state under a finite measure `P`. -/
theorem jointSuccessProb_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {state : Ω → FadingDiskState} {p : NetworkParams} (hp : p.IsPositive)
    (hdisk : ∀ ω, (state ω).InDisk p.radius) :
    jointSuccessProbLower P state p ≤ jointSuccessProb P state p ∧
      jointSuccessProb P state p ≤ jointSuccessProbUpper P state p := by
  constructor
  · rw [jointSuccessProbLower_def, jointSuccessProb_def]
    refine measureReal_mono fun ω ⟨h2, hE, hS⟩ ↦ ⟨h2, ?_, ?_⟩
    · exact hE.trans_le (minHarvestedEnergy_le_linearHarvestedEnergy hp (hdisk ω) (by omega))
    · exact hS.trans_le (minSir_le_sir hp (hdisk ω) h2)
  · rw [jointSuccessProb_def, jointSuccessProbUpper_def]
    refine measureReal_mono fun ω ⟨h2, hE, hS⟩ ↦ ⟨h2, ?_, ?_⟩
    · exact hE.trans_le (linearHarvestedEnergy_le_maxHarvestedEnergy hp (hdisk ω) (by omega))
    · exact hS.trans_le (sir_le_maxSir hp (hdisk ω) h2)

/-- Shannon-Hartley downlink channel capacity $C = B \log_2(1 + \Upsilon)$ for bandwidth $B$ and
signal-to-interference ratio `sirVal`. -/
def channelCapacity (p : NetworkParams) (sirVal : ℝ) : ℝ :=
  p.bandwidth * Real.logb 2 (1 + sirVal)

/-- Definitional equation for `channelCapacity`. -/
lemma channelCapacity_def (p : NetworkParams) (sirVal : ℝ) :
    channelCapacity p sirVal = p.bandwidth * Real.logb 2 (1 + sirVal) := rfl

/-- Shannon-Hartley decoding equivalence: the link capacity exceeds `requiredRate p` if and only
if the signal-to-interference ratio exceeds `sirThreshold p`. -/
theorem channelCapacity_gt_requiredRate_iff {p : NetworkParams} (hp : p.IsPositive)
    {sirVal : ℝ} (hγ : -1 < sirVal) :
    requiredRate p < channelCapacity p sirVal ↔ sirThreshold p < sirVal := by
  rcases hp with ⟨_, _, _, _, _, _, _, _, _, hB, _, _⟩
  have h1 : 0 < 1 + sirVal := by linarith
  rw [channelCapacity_def, sirThreshold_def, ← div_lt_iff₀' hB,
    Real.lt_logb_iff_rpow_lt (by norm_num) h1, sub_lt_iff_lt_add']

/-- Exact radial signal-gain equivalence for simultaneously exceeding the linear harvested-energy
threshold and the Shannon-Hartley SIR threshold. -/
theorem linearHarvestedEnergy_gt_and_sir_gt_iff {p : NetworkParams} (hp : p.IsPositive)
    {s : FadingDiskState} (hs : s.InDisk p.radius) (h2 : 2 ≤ s.count) :
    (p.energyThreshold < linearHarvestedEnergy p s (by omega) ∧
        sirThreshold p < sir p s (by omega)) ↔
      ((nearestDist s (by omega)) ^ p.pathLoss *
          (p.energyThreshold / (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) -
            ∑ i ∈ Finset.univ.erase (nearestIdx s (by omega)),
              s.fadingGains i * (txDist s i) ^ (-p.pathLoss)) <
          s.fadingGains (nearestIdx s (by omega)) ∧
        sirThreshold p * (nearestDist s (by omega)) ^ p.pathLoss *
            ∑ i ∈ Finset.univ.erase (nearestIdx s (by omega)),
              s.fadingGains i * (txDist s i) ^ (-p.pathLoss) <
          s.fadingGains (nearestIdx s (by omega))) := by
  have h1 : 0 < s.count := by omega
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, _⟩
  set d₁ : ℝ := nearestDist s h1
  set g₁ : ℝ := s.fadingGains (nearestIdx s h1)
  set I : ℝ := ∑ i ∈ Finset.univ.erase (nearestIdx s h1),
    s.fadingGains i * (txDist s i) ^ (-p.pathLoss)
  have hd₁ : 0 < d₁ := (hs.1 (nearestIdx s h1)).1
  have hdPow : 0 < d₁ ^ p.pathLoss := Real.rpow_pos_of_pos hd₁ p.pathLoss
  have hdCancel : d₁ ^ p.pathLoss * (g₁ * d₁ ^ (-p.pathLoss)) = g₁ := by
    rw [Real.rpow_neg hd₁.le]
    field_simp [hdPow.ne']
  have hc : 0 < p.efficiency * p.slotFraction * p.slotDuration * p.txPower := by positivity
  have hI : 0 < I := by
    refine Finset.sum_pos (fun i _ ↦ mul_pos (hs.2 i) (Real.rpow_pos_of_pos (hs.1 i).1 _)) ?_
    have hcard : 1 < (Finset.univ : Finset (Fin s.count)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; omega)
  refine and_congr ?_ ?_
  · have hE : linearHarvestedEnergy p s h1 =
        p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
          (g₁ * d₁ ^ (-p.pathLoss) + I) := by
      rw [linearHarvestedEnergy_def, totalReceivedPower_def, signalPower_def,
        interferencePower_def]
      ring
    rw [hE, ← div_lt_iff₀' hc, ← sub_lt_iff_lt_add, ← mul_lt_mul_iff_right₀ hdPow, hdCancel]
  · have hS : sir p s h1 = g₁ * d₁ ^ (-p.pathLoss) / I := by
      rw [sir_def, signalPower_def, interferencePower_def]
      have hPt0 : p.txPower ≠ 0 := hPt.ne'
      calc p.txPower * g₁ * d₁ ^ (-p.pathLoss) / (p.txPower * I)
          = (p.txPower * (g₁ * d₁ ^ (-p.pathLoss))) / (p.txPower * I) := by ring
        _ = g₁ * d₁ ^ (-p.pathLoss) / I := mul_div_mul_left _ _ hPt0
    rw [hS, lt_div_iff₀ hI, ← mul_lt_mul_iff_right₀ hdPow, hdCancel]
    have hmul : d₁ ^ p.pathLoss * (sirThreshold p * I) =
        sirThreshold p * d₁ ^ p.pathLoss * I := by ring
    rw [hmul]

/-- Concrete deterministic two-transmitter disk realization with transmitters at $(1, 0)$ and
$(2, 0)$, receiver at the origin, and fading gains $1$ and $1/10$. -/
def defaultFadingDiskState : FadingDiskState where
  count := 2
  txPositions := ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(2 : ℝ), 0]]
  receiverPos := 0
  fadingGains := ![1, 1 / 10]

private lemma defaultFadingDiskState_txDist (i : Fin defaultFadingDiskState.count) :
    txDist defaultFadingDiskState i = if i.1 = 0 then 1 else 2 := by
  rw [txDist_def]
  rcases i with ⟨_ | _ | n, hn⟩
  · simp [defaultFadingDiskState, dist_zero_left, EuclideanSpace.norm_eq]
  · simp [defaultFadingDiskState, dist_zero_left, EuclideanSpace.norm_eq]
  · exfalso
    dsimp [defaultFadingDiskState] at hn
    omega

/-- The deterministic configuration `defaultFadingDiskState` lies strictly inside the disk of
radius `defaultNetworkParams.radius` with positive fading gains. -/
theorem defaultFadingDiskState_inDisk :
    defaultFadingDiskState.InDisk defaultNetworkParams.radius := by
  rw [fadingDiskState_inDisk_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [defaultFadingDiskState_txDist]
    split_ifs <;> dsimp [defaultNetworkParams] <;> norm_num
  · rcases i with ⟨_ | _ | n, hn⟩
    · simp [defaultFadingDiskState]
    · simp [defaultFadingDiskState]
    · exfalso
      dsimp [defaultFadingDiskState] at hn
      omega

private lemma defaultFadingDiskState_nearestIdx (h1 : 0 < defaultFadingDiskState.count) :
    nearestIdx defaultFadingDiskState h1 = ⟨0, h1⟩ := by
  apply nearestIdx_eq_zero_of_strictMono
  intro i j hij
  rw [defaultFadingDiskState_txDist, defaultFadingDiskState_txDist]
  rcases i with ⟨_ | _ | n, hi⟩ <;> rcases j with ⟨_ | _ | m, hj⟩ <;>
    dsimp [defaultFadingDiskState] at hi hj <;> first | omega | simp_all [Fin.lt_def]

private lemma defaultFadingDiskState_farthestDist (h1 : 0 < defaultFadingDiskState.count) :
    farthestDist defaultFadingDiskState h1 = 2 := by
  apply le_antisymm
  · rw [farthestDist_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [defaultFadingDiskState_txDist]
    split_ifs <;> norm_num
  · have h := txDist_le_farthestDist defaultFadingDiskState h1
      ⟨1, by dsimp [defaultFadingDiskState]; omega⟩
    rw [defaultFadingDiskState_txDist] at h
    simpa using h

/-- Under a point mass at `defaultFadingDiskState` with baseline parameters, the lower-bound
joint success probability is strictly positive. -/
theorem jointSuccessProbLower_defaultFadingDiskState_pos :
    0 < jointSuccessProbLower (Measure.dirac ()) (fun _ ↦ defaultFadingDiskState)
      defaultNetworkParams := by
  have h1 : 0 < defaultFadingDiskState.count := by dsimp [defaultFadingDiskState]; omega
  have hidx : nearestIdx defaultFadingDiskState h1 = ⟨0, h1⟩ :=
    defaultFadingDiskState_nearestIdx h1
  have hdist0 : nearestDist defaultFadingDiskState h1 = 1 := by
    rw [nearestDist_def, hidx, defaultFadingDiskState_txDist]
    simp
  have hdistMax : farthestDist defaultFadingDiskState h1 = 2 :=
    defaultFadingDiskState_farthestDist h1
  have h1lt : 1 < defaultFadingDiskState.count := by dsimp [defaultFadingDiskState]; omega
  have herase : Finset.univ.erase (⟨0, h1⟩ : Fin defaultFadingDiskState.count) =
      {⟨1, h1lt⟩} := by
    ext ⟨n, hn⟩
    have hn2 : n < 2 := hn
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton, ne_eq,
      Fin.mk.injEq]
    omega
  have hg0 : defaultFadingDiskState.fadingGains ⟨0, h1⟩ = 1 := rfl
  have hg1 : defaultFadingDiskState.fadingGains ⟨1, h1lt⟩ = 1 / 10 := rfl
  have hE : defaultNetworkParams.energyThreshold <
      minHarvestedEnergy defaultNetworkParams defaultFadingDiskState h1 := by
    rw [minHarvestedEnergy_def, minReceivedPower_def, hidx, hdist0, hdistMax, herase,
      Finset.sum_singleton, hg0, hg1]
    dsimp [defaultNetworkParams]
    norm_num
  have hS : sirThreshold defaultNetworkParams <
      minSir defaultNetworkParams defaultFadingDiskState h1 := by
    rw [minSir_eq_div defaultNetworkParams_isPositive defaultFadingDiskState_inDisk h1,
      hidx, herase, Finset.sum_singleton, hg0, hg1]
    have hthr : sirThreshold defaultNetworkParams < 1 := by
      rw [sirThreshold_def, requiredRate_def]
      dsimp [defaultNetworkParams]
      have hexp : (10 : ℝ) / ((1 - 2 / 5) * 1) / 10000 < 1 := by norm_num
      have hpow : (2 : ℝ) ^ ((10 : ℝ) / ((1 - 2 / 5) * 1) / 10000) < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      rw [Real.rpow_one] at hpow
      linarith
    linarith
  have hset : {ω : Unit | ∃ h : 2 ≤ defaultFadingDiskState.count,
      defaultNetworkParams.energyThreshold <
          minHarvestedEnergy defaultNetworkParams defaultFadingDiskState (by omega) ∧
        sirThreshold defaultNetworkParams <
          minSir defaultNetworkParams defaultFadingDiskState (by omega)} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨by dsimp [defaultFadingDiskState]; omega, hE, hS⟩
  rw [jointSuccessProbLower_def, hset, Measure.real_def, Measure.dirac_apply () Set.univ]
  simp

/-- Non-vacuity witness for `jointSuccessProb_sandwich` on a concrete disk-supported realization
with strictly positive joint success probability. -/
theorem jointSuccessProb_defaultFadingDiskState_witness :
    (∀ _ : Unit, defaultFadingDiskState.InDisk defaultNetworkParams.radius) ∧
      0 < jointSuccessProb (Measure.dirac ()) (fun _ ↦ defaultFadingDiskState)
        defaultNetworkParams ∧
      jointSuccessProbLower (Measure.dirac ()) (fun _ ↦ defaultFadingDiskState)
          defaultNetworkParams ≤
        jointSuccessProb (Measure.dirac ()) (fun _ ↦ defaultFadingDiskState)
          defaultNetworkParams ∧
      jointSuccessProb (Measure.dirac ()) (fun _ ↦ defaultFadingDiskState)
          defaultNetworkParams ≤
        jointSuccessProbUpper (Measure.dirac ()) (fun _ ↦ defaultFadingDiskState)
          defaultNetworkParams := by
  have : IsFiniteMeasure (Measure.dirac ()) :=
    ⟨by rw [Measure.dirac_apply () Set.univ]; simp⟩
  have hdisk : ∀ _ : Unit, defaultFadingDiskState.InDisk defaultNetworkParams.radius :=
    fun _ ↦ defaultFadingDiskState_inDisk
  have hsand := jointSuccessProb_sandwich (P := Measure.dirac ())
    defaultNetworkParams_isPositive hdisk
  exact ⟨hdisk, jointSuccessProbLower_defaultFadingDiskState_pos.trans_le hsand.1,
    hsand.1, hsand.2⟩

end Papers.arxiv_2501_10743
