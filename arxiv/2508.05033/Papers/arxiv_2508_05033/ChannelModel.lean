module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Yuping Zhao,
   Bingli Jiao, "Energy Efficiency Optimization for Movable Antenna-Aided Communication
   Systems", arXiv:2508.05033 (v1), https://arxiv.org/abs/2508.05033v1, DOI:
   https://doi.org/10.1109/iWRFAT65352.2025.11103250. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Movable Antenna Field-Response Channel Model and Energy Efficiency Formulation

This module formalizes Section II (System Model, Field-Response Channel, Energy Efficiency
Formulation, and Joint Optimization Problem) together with the closed-form channel gain expansion
from `arXiv:2508.05033v1` ("Energy Efficiency Optimization for Movable Antenna-Aided Communication
Systems" by Jingze Ding, Zijian Zhou, Yuping Zhao, and Bingli Jiao) under standard Lean axioms.

## Main declarations

- **Field-response channel model**:
  - `Papers.arxiv_2508_05033.virtualAoA`: virtual angle of arrival
    $\vartheta_l = \sin \theta_l \cos \phi_l$ with bounds `abs_virtualAoA_le_one` and
    `abs_virtualAoA_sub_le_two`.
  - `Papers.arxiv_2508_05033.fieldResponseVec`: receive field-response vector
    $\mathbf{f}(x) \in \mathbb{C}^L$ with unit-modulus entry lemmas and `normSq_fieldResponseVec`.
  - `Papers.arxiv_2508_05033.channelVec`: downlink channel vector
    $\mathbf{h}(x) = \mathbf{G}^H \mathbf{f}(x) \in \mathbb{C}^N$ on `EuclideanSpace ℂ (Fin N)`
    with coordinate formula `channelVec_apply` and continuity `continuous_channelVec`,
    `continuous_normSq_channelVec`.
- **Movable antenna link configuration and energy efficiency**:
  - `Papers.arxiv_2508_05033.movingRegion`: one-dimensional moving interval $[0, A]$ with
    compactness, nonemptiness, and convexity.
  - `Papers.arxiv_2508_05033.DownlinkConfig`: physical link parameters $(N, L, \mathbf{G},
    \lambda, \vartheta, \sigma^2, E_0, v, T, P_{\mathrm{t}}, R_{\mathrm{TH}}, A, x^0)$,
    together with `driverPower`, `snr`, `movementEnergy`, `commDuration`, `totalEnergy`,
    `throughput`, `energyEfficiency`, and `IsJointFeasible`.
  - Sign, positivity, and Cauchy–Schwarz SNR lemmas (`snr_nonneg`, `movementEnergy_nonneg`,
    `totalEnergy_pos`, `commDuration_pos_of_isJointFeasible`, `energyEfficiency_nonneg`,
    `snr_le_mul_normSq_channelVec`).
- **Closed-form channel gain expansion**:
  - `Papers.arxiv_2508_05033.totalChannelEnergy`, `Papers.arxiv_2508_05033.pathCrossCorr`,
    `Papers.arxiv_2508_05033.channelGainClosedForm`, and `normSq_channelVec_eq_closedForm`:
    exact expansion of $\|\mathbf{h}(x)\|_2^2$ into total path energy $X$ plus pairwise
    cross-correlation cosine harmonics.
- **Concrete intended-domain witnesses**:
  - `Papers.arxiv_2508_05033.twoPathLinkConfig` and
    `Papers.arxiv_2508_05033.table1SimConfig` with parameter positivity and `IsJointFeasible`
    inhabitation theorems.

## Source correspondence

Formalizes Section II (`MA_EE.tex`, Section II-A and Section II-B),
the closed-form channel gain identity in Section III, and the simulation parameter configuration in
Table I of `arXiv:2508.05033v1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2508_05033

/-! ### Field-Response Channel Model -/

/-- Virtual angle of arrival $\vartheta_l = \sin \theta_l \cos \phi_l$ of the $l$-th receive path
from elevation angle $\theta_l$ and azimuth angle $\phi_l$. -/
noncomputable def virtualAoA {L : ℕ} (theta phi : Fin L → ℝ) (l : Fin L) : ℝ :=
  Real.sin (theta l) * Real.cos (phi l)

/-- Definitional unfolding lemma for `virtualAoA`. -/
lemma virtualAoA_def {L : ℕ} (theta phi : Fin L → ℝ) (l : Fin L) :
    virtualAoA theta phi l = Real.sin (theta l) * Real.cos (phi l) :=
  rfl

/-- Every virtual angle of arrival satisfies $|\vartheta_l| \le 1$. -/
lemma abs_virtualAoA_le_one {L : ℕ} (theta phi : Fin L → ℝ) (l : Fin L) :
    |virtualAoA theta phi l| ≤ 1 := by
  rw [virtualAoA_def, abs_mul]
  have hs : |Real.sin (theta l)| ≤ 1 := Real.abs_sin_le_one (theta l)
  have hc : |Real.cos (phi l)| ≤ 1 := Real.abs_cos_le_one (phi l)
  nlinarith [abs_nonneg (Real.sin (theta l)), abs_nonneg (Real.cos (phi l))]

/-- The virtual angle-of-arrival difference $\vartheta_b - \vartheta_a$ satisfies
$|\vartheta_b - \vartheta_a| \le 2$. -/
lemma abs_virtualAoA_sub_le_two {L : ℕ} (theta phi : Fin L → ℝ) (a b : Fin L) :
    |virtualAoA theta phi b - virtualAoA theta phi a| ≤ 2 := by
  have h1 := abs_virtualAoA_le_one theta phi b
  have h2 := abs_virtualAoA_le_one theta phi a
  linarith [abs_sub (virtualAoA theta phi b) (virtualAoA theta phi a)]

/-- Receive field-response vector $\mathbf{f}(x) \in \mathbb{C}^L$ at movable antenna position
$x$, with $l$-th coordinate $\exp(\mathrm{j} \frac{2\pi}{\lambda} x \vartheta_l)$. -/
noncomputable def fieldResponseVec {L : ℕ} (lam : ℝ) (vartheta : Fin L → ℝ) (x : ℝ) :
    Fin L → ℂ :=
  fun l => Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x * vartheta l))

/-- Definitional unfolding lemma for `fieldResponseVec`. -/
lemma fieldResponseVec_def {L : ℕ} (lam : ℝ) (vartheta : Fin L → ℝ) (x : ℝ) :
    fieldResponseVec lam vartheta x =
      fun l => Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x * vartheta l)) :=
  rfl

/-- Entrywise evaluation of `fieldResponseVec`. -/
lemma fieldResponseVec_apply {L : ℕ} (lam : ℝ) (vartheta : Fin L → ℝ) (x : ℝ) (l : Fin L) :
    fieldResponseVec lam vartheta x l =
      Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x * vartheta l)) :=
  rfl

/-- Each entry of the field-response vector has unit modulus. -/
@[simp]
lemma norm_fieldResponseVec_apply {L : ℕ} (lam : ℝ) (vartheta : Fin L → ℝ) (x : ℝ) (l : Fin L) :
    ‖fieldResponseVec lam vartheta x l‖ = 1 := by
  rw [fieldResponseVec_apply, Complex.norm_exp]
  simp

/-- The squared Euclidean norm of `fieldResponseVec` equals the number of paths $L$. -/
lemma normSq_fieldResponseVec {L : ℕ} (lam : ℝ) (vartheta : Fin L → ℝ) (x : ℝ) :
    ∑ l : Fin L, ‖fieldResponseVec lam vartheta x l‖ ^ 2 = L := by
  simp_rw [norm_fieldResponseVec_apply]
  simp

/-- The field-response vector `fieldResponseVec lam vartheta` depends continuously on $x$. -/
lemma continuous_fieldResponseVec {L : ℕ} (lam : ℝ) (vartheta : Fin L → ℝ) :
    Continuous (fieldResponseVec lam vartheta) := by
  refine continuous_pi fun l => Complex.continuous_exp.comp ?_
  refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  exact (continuous_const.mul continuous_id).mul continuous_const

/-- Downlink channel vector $\mathbf{h}(x) = \mathbf{G}^H \mathbf{f}(x) \in \mathbb{C}^N$ on
`EuclideanSpace ℂ (Fin N)` from path-response matrix $\mathbf{G} \in \mathbb{C}^{L \times N}$
and movable antenna position $x \in \mathbb{R}$. -/
noncomputable def channelVec {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (lam : ℝ)
    (vartheta : Fin L → ℝ) (x : ℝ) : EuclideanSpace ℂ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℂ)).symm (Matrix.conjTranspose G *ᵥ fieldResponseVec lam vartheta x)

/-- Definitional unfolding lemma for `channelVec`. -/
lemma channelVec_def {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (lam : ℝ)
    (vartheta : Fin L → ℝ) (x : ℝ) :
    channelVec G lam vartheta x =
      (WithLp.equiv 2 (Fin N → ℂ)).symm
        (Matrix.conjTranspose G *ᵥ fieldResponseVec lam vartheta x) :=
  rfl

/-- Coordinate expansion of `channelVec G lam vartheta x` at base-station antenna index $n$. -/
lemma channelVec_apply {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (lam : ℝ)
    (vartheta : Fin L → ℝ) (x : ℝ) (n : Fin N) :
    channelVec G lam vartheta x n =
      ∑ l : Fin L,
        star (G l n) * Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x * vartheta l)) := by
  rw [channelVec_def]
  change (Matrix.conjTranspose G *ᵥ fieldResponseVec lam vartheta x) n = _
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, fieldResponseVec_apply]

private lemma continuous_finset_sum_fun {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The downlink channel vector `channelVec G lam vartheta` is continuous in $x$. -/
lemma continuous_channelVec {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (lam : ℝ)
    (vartheta : Fin L → ℝ) :
    Continuous (channelVec G lam vartheta) := by
  have hpi :
      Continuous fun x : ℝ => Matrix.conjTranspose G *ᵥ fieldResponseVec lam vartheta x := by
    refine continuous_pi fun n => ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum_fun Finset.univ _ fun l _ => ?_
    exact continuous_const.mul
      ((continuous_apply l).comp (continuous_fieldResponseVec lam vartheta))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N => ℂ)).comp hpi

/-- The squared channel norm `‖channelVec G lam vartheta x‖ ^ 2` is continuous in $x$. -/
lemma continuous_normSq_channelVec {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (lam : ℝ)
    (vartheta : Fin L → ℝ) :
    Continuous fun x : ℝ => ‖channelVec G lam vartheta x‖ ^ 2 :=
  (continuous_norm.comp (continuous_channelVec G lam vartheta)).pow 2

/-! ### Movable Antenna Link Configuration and Energy Efficiency -/

/-- One-dimensional movable antenna region $\mathcal{A} = [0, A]$. -/
def movingRegion (A : ℝ) : Set ℝ :=
  Set.Icc 0 A

/-- Definitional unfolding lemma for `movingRegion`. -/
lemma movingRegion_def (A : ℝ) : movingRegion A = Set.Icc 0 A :=
  rfl

/-- Membership characterization for `movingRegion`. -/
@[simp]
lemma mem_movingRegion_iff (A x : ℝ) : x ∈ movingRegion A ↔ 0 ≤ x ∧ x ≤ A :=
  Set.mem_Icc

/-- The moving region $[0, A]$ is compact. -/
lemma isCompact_movingRegion (A : ℝ) : IsCompact (movingRegion A) :=
  isCompact_Icc

/-- The moving region $[0, A]$ is nonempty whenever $0 \le A$. -/
lemma nonempty_movingRegion {A : ℝ} (hA : 0 ≤ A) : (movingRegion A).Nonempty :=
  Set.nonempty_Icc.mpr hA

/-- The moving region $[0, A]$ is convex. -/
lemma convex_movingRegion (A : ℝ) : Convex ℝ (movingRegion A) :=
  convex_Icc 0 A

/-- Physical parameters of a single-user movable-antenna MISO downlink communication link. -/
@[ext]
structure DownlinkConfig where
  /-- Number of fixed-position antennas $N$ at the base station. -/
  N : ℕ
  /-- Number of propagation paths $L$ between base station and user. -/
  L : ℕ
  /-- Path-response matrix $\mathbf{G} \in \mathbb{C}^{L \times N}$. -/
  G : Matrix (Fin L) (Fin N) ℂ
  /-- Carrier wavelength $\lambda$ in meters. -/
  lam : ℝ
  /-- Virtual angles of arrival $\vartheta_l = \sin \theta_l \cos \phi_l$ for
  $l \in \mathrm{Fin}\,L$. -/
  vartheta : Fin L → ℝ
  /-- Additive white Gaussian noise power $\sigma^2$. -/
  sigmaSq : ℝ
  /-- Movement energy consumption rate $E_0$ in Joules per meter. -/
  E0 : ℝ
  /-- Constant moving speed $v$ of the movable antenna in meters per second. -/
  v : ℝ
  /-- Total transmission block duration $T$ in seconds. -/
  T : ℝ
  /-- Maximum base-station transmit power budget $P_{\mathrm{t}}$. -/
  Pt : ℝ
  /-- Minimum required achievable throughput $R_{\mathrm{TH}}$ in bits/Hz. -/
  Rth : ℝ
  /-- Length $A$ of the one-dimensional moving interval $[0, A]$ in meters. -/
  A : ℝ
  /-- Initial movable antenna position $x^0 \in [0, A]$. -/
  x0 : ℝ

namespace DownlinkConfig

/-- Driver power consumption $P = E_0 v$ during movable antenna repositioning. -/
def driverPower (cfg : DownlinkConfig) : ℝ :=
  cfg.E0 * cfg.v

/-- Definitional unfolding lemma for `DownlinkConfig.driverPower`. -/
lemma driverPower_def (cfg : DownlinkConfig) : cfg.driverPower = cfg.E0 * cfg.v :=
  rfl

/-- User signal-to-noise ratio $\Gamma(\mathbf{w}, x) = |\mathbf{h}(x)^H \mathbf{w}|^2 / \sigma^2$
for transmit beamformer $\mathbf{w}$ and movable antenna position $x$. -/
noncomputable def snr (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) : ℝ :=
  ‖⟪channelVec cfg.G cfg.lam cfg.vartheta x, w⟫_ℂ‖ ^ 2 / cfg.sigmaSq

/-- Definitional unfolding lemma for `DownlinkConfig.snr`. -/
lemma snr_def (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) :
    cfg.snr w x = ‖⟪channelVec cfg.G cfg.lam cfg.vartheta x, w⟫_ℂ‖ ^ 2 / cfg.sigmaSq :=
  rfl

/-- Movement-related energy consumption $E_{\mathrm{MA}}(x) = E_0 |x - x^0|$. -/
def movementEnergy (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  cfg.E0 * |x - cfg.x0|

/-- Definitional unfolding lemma for `DownlinkConfig.movementEnergy`. -/
lemma movementEnergy_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.movementEnergy x = cfg.E0 * |x - cfg.x0| :=
  rfl

/-- Remaining communication phase duration $T - |x - x^0| / v$ within the block. -/
noncomputable def commDuration (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  cfg.T - |x - cfg.x0| / cfg.v

/-- Definitional unfolding lemma for `DownlinkConfig.commDuration`. -/
lemma commDuration_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.commDuration x = cfg.T - |x - cfg.x0| / cfg.v :=
  rfl

/-- Total energy consumption
$E(\mathbf{w}, x) = E_0 |x - x^0| + \|\mathbf{w}\|_2^2 (T - |x - x^0| / v)$. -/
noncomputable def totalEnergy (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N))
    (x : ℝ) : ℝ :=
  cfg.movementEnergy x + ‖w‖ ^ 2 * cfg.commDuration x

/-- Definitional unfolding lemma for `DownlinkConfig.totalEnergy`. -/
lemma totalEnergy_def (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) :
    cfg.totalEnergy w x = cfg.movementEnergy x + ‖w‖ ^ 2 * cfg.commDuration x :=
  rfl

/-- Achievable throughput
$R(\mathbf{w}, x) = (T - |x - x^0| / v) \log_2(1 + \Gamma(\mathbf{w}, x))$. -/
noncomputable def throughput (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N))
    (x : ℝ) : ℝ :=
  cfg.commDuration x * Real.logb 2 (1 + cfg.snr w x)

/-- Definitional unfolding lemma for `DownlinkConfig.throughput`. -/
lemma throughput_def (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) :
    cfg.throughput w x = cfg.commDuration x * Real.logb 2 (1 + cfg.snr w x) :=
  rfl

/-- System energy efficiency $\mathrm{EE}(\mathbf{w}, x) = R(\mathbf{w}, x) / E(\mathbf{w}, x)$. -/
noncomputable def energyEfficiency (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N))
    (x : ℝ) : ℝ :=
  cfg.throughput w x / cfg.totalEnergy w x

/-- Definitional unfolding lemma for `DownlinkConfig.energyEfficiency`. -/
lemma energyEfficiency_def (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) :
    cfg.energyEfficiency w x = cfg.throughput w x / cfg.totalEnergy w x :=
  rfl

/-- Joint feasibility predicate combining the minimum throughput requirement, transmit power
budget, and one-dimensional moving region constraint. -/
noncomputable def IsJointFeasible (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N))
    (x : ℝ) : Prop :=
  cfg.Rth ≤ cfg.throughput w x ∧ ‖w‖ ^ 2 ≤ cfg.Pt ∧ x ∈ movingRegion cfg.A

/-- Definitional unfolding lemma for `DownlinkConfig.IsJointFeasible`. -/
lemma isJointFeasible_def (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) :
    cfg.IsJointFeasible w x =
      (cfg.Rth ≤ cfg.throughput w x ∧ ‖w‖ ^ 2 ≤ cfg.Pt ∧ x ∈ movingRegion cfg.A) :=
  rfl

/-- Componentwise characterization of `DownlinkConfig.IsJointFeasible`. -/
lemma isJointFeasible_iff (cfg : DownlinkConfig) (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) :
    cfg.IsJointFeasible w x ↔
      cfg.Rth ≤ cfg.throughput w x ∧ ‖w‖ ^ 2 ≤ cfg.Pt ∧ 0 ≤ x ∧ x ≤ cfg.A := by
  rw [isJointFeasible_def, mem_movingRegion_iff]

/-- Signal-to-noise ratio is nonnegative whenever $\sigma^2 \ge 0$. -/
lemma snr_nonneg (cfg : DownlinkConfig) (hsigma : 0 ≤ cfg.sigmaSq)
    (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) :
    0 ≤ cfg.snr w x :=
  div_nonneg (sq_nonneg _) hsigma

/-- Cauchy–Schwarz upper bound
$\Gamma(\mathbf{w}, x) \le \|\mathbf{w}\|_2^2 \|\mathbf{h}(x)\|_2^2 / \sigma^2$ whenever
$\sigma^2 \ge 0$. -/
lemma snr_le_mul_normSq_channelVec (cfg : DownlinkConfig) (hsigma : 0 ≤ cfg.sigmaSq)
    (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) :
    cfg.snr w x ≤ ‖w‖ ^ 2 * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 / cfg.sigmaSq := by
  rw [snr_def]
  refine div_le_div_of_nonneg_right ?_ hsigma
  have hcs : ‖⟪channelVec cfg.G cfg.lam cfg.vartheta x, w⟫_ℂ‖ ≤
      ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ * ‖w‖ :=
    norm_inner_le_norm _ _
  have hsq : ‖⟪channelVec cfg.G cfg.lam cfg.vartheta x, w⟫_ℂ‖ ^ 2 ≤
      (‖channelVec cfg.G cfg.lam cfg.vartheta x‖ * ‖w‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg ⟪channelVec cfg.G cfg.lam cfg.vartheta x, w⟫_ℂ]) hcs
  calc
    ‖⟪channelVec cfg.G cfg.lam cfg.vartheta x, w⟫_ℂ‖ ^ 2
        ≤ (‖channelVec cfg.G cfg.lam cfg.vartheta x‖ * ‖w‖) ^ 2 := hsq
    _ = ‖w‖ ^ 2 * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 := by ring

/-- Movement energy is nonnegative whenever $E_0 \ge 0$. -/
lemma movementEnergy_nonneg (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0) (x : ℝ) :
    0 ≤ cfg.movementEnergy x :=
  mul_nonneg hE0 (abs_nonneg _)

/-- Total energy is nonnegative whenever $E_0 \ge 0$ and the communication duration is
nonnegative. -/
lemma totalEnergy_nonneg (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0)
    (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) (hcomm : 0 ≤ cfg.commDuration x) :
    0 ≤ cfg.totalEnergy w x :=
  add_nonneg (cfg.movementEnergy_nonneg hE0 x) (mul_nonneg (sq_nonneg _) hcomm)

/-- Achievable throughput is nonnegative whenever $\sigma^2 \ge 0$ and the communication duration
is nonnegative. -/
lemma throughput_nonneg (cfg : DownlinkConfig) (hsigma : 0 ≤ cfg.sigmaSq)
    (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ) (hcomm : 0 ≤ cfg.commDuration x) :
    0 ≤ cfg.throughput w x := by
  rw [throughput_def]
  refine mul_nonneg hcomm ?_
  exact Real.logb_nonneg (by norm_num) (by linarith [cfg.snr_nonneg hsigma w x])

/-- Total energy is strictly positive when $E_0 \ge 0$, the communication duration is strictly
positive, and either $\|\mathbf{w}\| > 0$ or the antenna moves ($x \ne x^0$) with $E_0 > 0$. -/
lemma totalEnergy_pos (cfg : DownlinkConfig) (hE0 : 0 ≤ cfg.E0)
    {w : EuclideanSpace ℂ (Fin cfg.N)} {x : ℝ} (hcomm : 0 < cfg.commDuration x)
    (hw : 0 < ‖w‖ ∨ (0 < cfg.E0 ∧ x ≠ cfg.x0)) :
    0 < cfg.totalEnergy w x := by
  rw [totalEnergy_def]
  rcases hw with hw_pos | ⟨hE0_pos, hx_ne⟩
  · exact add_pos_of_nonneg_of_pos (cfg.movementEnergy_nonneg hE0 x)
      (mul_pos (sq_pos_of_pos hw_pos) hcomm)
  · have hmov : 0 < cfg.movementEnergy x :=
      mul_pos hE0_pos (abs_sub_pos.mpr hx_ne)
    exact add_pos_of_pos_of_nonneg hmov (mul_nonneg (sq_nonneg _) hcomm.le)

/-- Joint feasibility with $R_{\mathrm{TH}} > 0$ and $\sigma^2 > 0$ forces the communication
duration $T - |x - x^0| / v$ to be strictly positive. -/
lemma commDuration_pos_of_isJointFeasible (cfg : DownlinkConfig) (hRth : 0 < cfg.Rth)
    (hsigma : 0 < cfg.sigmaSq) {w : EuclideanSpace ℂ (Fin cfg.N)} {x : ℝ}
    (hfeas : cfg.IsJointFeasible w x) :
    0 < cfg.commDuration x := by
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 + cfg.snr w x) :=
    Real.logb_nonneg (by norm_num) (by linarith [cfg.snr_nonneg hsigma.le w x])
  have hprod_pos : 0 < cfg.commDuration x * Real.logb 2 (1 + cfg.snr w x) :=
    lt_of_lt_of_le hRth hfeas.1
  by_contra hle
  push Not at hle
  have hprod_nonpos : cfg.commDuration x * Real.logb 2 (1 + cfg.snr w x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle hlog_nonneg
  linarith

/-- Joint feasibility with $R_{\mathrm{TH}} > 0$ forces $\|\mathbf{w}\| > 0$. -/
lemma norm_pos_of_isJointFeasible (cfg : DownlinkConfig) (hRth : 0 < cfg.Rth)
    {w : EuclideanSpace ℂ (Fin cfg.N)} {x : ℝ}
    (hfeas : cfg.IsJointFeasible w x) :
    0 < ‖w‖ := by
  by_contra hle
  push Not at hle
  have hw0 : w = 0 := norm_le_zero_iff.mp hle
  have hthru0 : cfg.throughput w x = 0 := by
    simp [throughput_def, snr_def, hw0]
  linarith [hfeas.1]

/-- Joint feasibility with $R_{\mathrm{TH}} > 0$, $\sigma^2 > 0$, and $E_0 \ge 0$ guarantees
strictly positive total energy $E(\mathbf{w}, x) > 0$. -/
lemma totalEnergy_pos_of_isJointFeasible (cfg : DownlinkConfig) (hRth : 0 < cfg.Rth)
    (hsigma : 0 < cfg.sigmaSq) (hE0 : 0 ≤ cfg.E0) {w : EuclideanSpace ℂ (Fin cfg.N)} {x : ℝ}
    (hfeas : cfg.IsJointFeasible w x) :
    0 < cfg.totalEnergy w x :=
  cfg.totalEnergy_pos hE0 (cfg.commDuration_pos_of_isJointFeasible hRth hsigma hfeas)
    (Or.inl (cfg.norm_pos_of_isJointFeasible hRth hfeas))

/-- Energy efficiency is nonnegative whenever $\sigma^2 \ge 0$, $E_0 \ge 0$, and the
communication duration is nonnegative. -/
lemma energyEfficiency_nonneg (cfg : DownlinkConfig) (hsigma : 0 ≤ cfg.sigmaSq)
    (hE0 : 0 ≤ cfg.E0) (w : EuclideanSpace ℂ (Fin cfg.N)) (x : ℝ)
    (hcomm : 0 ≤ cfg.commDuration x) :
    0 ≤ cfg.energyEfficiency w x :=
  div_nonneg (cfg.throughput_nonneg hsigma w x hcomm) (cfg.totalEnergy_nonneg hE0 w x hcomm)

end DownlinkConfig

/-! ### Closed-Form Channel Gain Expansion -/

/-- Total path energy $X = \sum_{l=1}^L \sum_{n=1}^N |g_{l,n}|^2$ of path-response matrix
$\mathbf{G} \in \mathbb{C}^{L \times N}$. -/
noncomputable def totalChannelEnergy {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) : ℝ :=
  ∑ l : Fin L, ∑ n : Fin N, ‖G l n‖ ^ 2

/-- Definitional unfolding lemma for `totalChannelEnergy`. -/
lemma totalChannelEnergy_def {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) :
    totalChannelEnergy G = ∑ l : Fin L, ∑ n : Fin N, ‖G l n‖ ^ 2 :=
  rfl

/-- Total path energy `totalChannelEnergy G` is nonnegative. -/
lemma totalChannelEnergy_nonneg {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) :
    0 ≤ totalChannelEnergy G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Pairwise path cross-correlation $Y_{ab} = \sum_{n=1}^N g_{a,n} g_{b,n}^*$ between paths $a$
and $b$. -/
noncomputable def pathCrossCorr {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (a b : Fin L) : ℂ :=
  ∑ n : Fin N, G a n * star (G b n)

/-- Definitional unfolding lemma for `pathCrossCorr`. -/
lemma pathCrossCorr_def {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (a b : Fin L) :
    pathCrossCorr G a b = ∑ n : Fin N, G a n * star (G b n) :=
  rfl

/-- Diagonal path cross-correlation $Y_{aa}$ equals the real path energy $\sum_n |g_{a,n}|^2$. -/
lemma pathCrossCorr_self {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L) :
    pathCrossCorr G a a = ↑(∑ n : Fin N, ‖G a n‖ ^ 2) := by
  rw [pathCrossCorr_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.normSq_eq_norm_sq]
  exact Complex.mul_conj (G a n)

/-- Swapping path indices conjugates the cross-correlation: $Y_{ba} = Y_{ab}^*$. -/
lemma pathCrossCorr_symm {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (a b : Fin L) :
    pathCrossCorr G b a = star (pathCrossCorr G a b) := by
  rw [pathCrossCorr_def, pathCrossCorr_def]
  change ∑ n : Fin N, G b n * starRingEnd ℂ (G a n) =
    starRingEnd ℂ (∑ n : Fin N, G a n * starRingEnd ℂ (G b n))
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- Closed-form trigonometric expansion of the squared channel norm
$\|\mathbf{h}(x)\|_2^2 = X + \sum_{a < b} 2 |Y_{ab}|
\cos(\frac{2\pi}{\lambda} x (\vartheta_b - \vartheta_a) + \angle Y_{ab})$. -/
noncomputable def channelGainClosedForm {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (lam : ℝ)
    (vartheta : Fin L → ℝ) (x : ℝ) : ℝ :=
  totalChannelEnergy G +
    ∑ a : Fin L, ∑ b ∈ Finset.Ioi a,
      2 * ‖pathCrossCorr G a b‖ *
        Real.cos (2 * Real.pi / lam * x * (vartheta b - vartheta a) +
          Complex.arg (pathCrossCorr G a b))

/-- Definitional unfolding lemma for `channelGainClosedForm`. -/
lemma channelGainClosedForm_def {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (lam : ℝ)
    (vartheta : Fin L → ℝ) (x : ℝ) :
    channelGainClosedForm G lam vartheta x =
      totalChannelEnergy G +
        ∑ a : Fin L, ∑ b ∈ Finset.Ioi a,
          2 * ‖pathCrossCorr G a b‖ *
            Real.cos (2 * Real.pi / lam * x * (vartheta b - vartheta a) +
              Complex.arg (pathCrossCorr G a b)) :=
  rfl

private lemma sum_univ_eq_sum_Iio_add_self_add_sum_Ioi {L : ℕ} (a : Fin L) (g : Fin L → ℂ) :
    ∑ b : Fin L, g b = (∑ b ∈ Finset.Iio a, g b) + g a + (∑ b ∈ Finset.Ioi a, g b) := by
  rw [← Finset.sum_add_sum_compl (Finset.Iio a) g]
  have hcompl : (Finset.Iio a)ᶜ = insert a (Finset.Ioi a) := by
    ext b
    simp [le_iff_lt_or_eq]
  rw [hcompl, Finset.sum_insert Finset.notMem_Ioi_self]
  ring

private lemma sum_sum_fin_eq_diag_add_offDiag {L : ℕ} (F : Fin L → Fin L → ℂ) :
    ∑ a : Fin L, ∑ b : Fin L, F a b =
      (∑ a : Fin L, F a a) + ∑ a : Fin L, ∑ b ∈ Finset.Ioi a, (F b a + F a b) := by
  have hsplit : ∀ a : Fin L,
      ∑ b : Fin L, F a b = (∑ b ∈ Finset.Iio a, F a b) + F a a + (∑ b ∈ Finset.Ioi a, F a b) :=
    fun a => sum_univ_eq_sum_Iio_add_self_add_sum_Ioi a (F a)
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      ∑ a : Fin L, ∑ b ∈ Finset.Iio a, F a b = ∑ a : Fin L, ∑ b ∈ Finset.Ioi a, F b a := by
    have h1 : ∀ a : Fin L,
        ∑ b ∈ Finset.Iio a, F a b = ∑ b : Fin L, if b < a then F a b else 0 := by
      intro a
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext b
      simp
    have h2 : ∀ b : Fin L,
        ∑ a ∈ Finset.Ioi b, F a b = ∑ a : Fin L, if b < a then F a b else 0 := by
      intro b
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => (h2 b).symm
  rw [hswap]
  ring

private lemma fieldResponseVec_mul_star {L : ℕ} (lam : ℝ) (vartheta : Fin L → ℝ) (x : ℝ)
    (a b : Fin L) :
    fieldResponseVec lam vartheta x b * star (fieldResponseVec lam vartheta x a) =
      Complex.exp (↑(2 * Real.pi / lam * x * (vartheta b - vartheta a)) * Complex.I) := by
  rw [fieldResponseVec_apply, fieldResponseVec_apply]
  change Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x * vartheta b)) *
      starRingEnd ℂ (Complex.exp (Complex.I * ↑(2 * Real.pi / lam * x * vartheta a))) = _
  rw [← Complex.exp_conj]
  have hstar :
      starRingEnd ℂ (Complex.I * ↑(2 * Real.pi / lam * x * vartheta a)) =
        -(Complex.I * ↑(2 * Real.pi / lam * x * vartheta a)) := by
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hstar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma pathCrossCorr_mul_phase_re {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (lam : ℝ)
    (vartheta : Fin L → ℝ) (x : ℝ) (a b : Fin L) :
    (pathCrossCorr G a b *
        (fieldResponseVec lam vartheta x b * star (fieldResponseVec lam vartheta x a))).re =
      ‖pathCrossCorr G a b‖ *
        Real.cos (2 * Real.pi / lam * x * (vartheta b - vartheta a) +
          Complex.arg (pathCrossCorr G a b)) := by
  rw [fieldResponseVec_mul_star]
  have hpolar :
      pathCrossCorr G a b =
        ↑‖pathCrossCorr G a b‖ * Complex.exp (↑(Complex.arg (pathCrossCorr G a b)) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (pathCrossCorr G a b)).symm
  have hprod :
      pathCrossCorr G a b *
          Complex.exp (↑(2 * Real.pi / lam * x * (vartheta b - vartheta a)) * Complex.I) =
        ↑‖pathCrossCorr G a b‖ *
          Complex.exp
            (↑(2 * Real.pi / lam * x * (vartheta b - vartheta a) +
              Complex.arg (pathCrossCorr G a b)) * Complex.I) := by
    calc
      pathCrossCorr G a b *
          Complex.exp (↑(2 * Real.pi / lam * x * (vartheta b - vartheta a)) * Complex.I)
          = ↑‖pathCrossCorr G a b‖ *
              (Complex.exp (↑(Complex.arg (pathCrossCorr G a b)) * Complex.I) *
                Complex.exp
                  (↑(2 * Real.pi / lam * x * (vartheta b - vartheta a)) * Complex.I)) := by
            conv_lhs => rw [hpolar]
            ring
      _ = ↑‖pathCrossCorr G a b‖ *
            Complex.exp
              (↑(2 * Real.pi / lam * x * (vartheta b - vartheta a) +
                Complex.arg (pathCrossCorr G a b)) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Exact closed-form expansion of the squared channel norm $\|\mathbf{h}(x)\|_2^2$ in terms of
the total path energy $X$ and pairwise path cross-correlations $Y_{ab}$. -/
theorem normSq_channelVec_eq_closedForm {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (lam : ℝ)
    (vartheta : Fin L → ℝ) (x : ℝ) :
    ‖channelVec G lam vartheta x‖ ^ 2 = channelGainClosedForm G lam vartheta x := by
  apply Complex.ofReal_injective
  have hnormSq :
      ((‖channelVec G lam vartheta x‖ ^ 2 : ℝ) : ℂ) =
        ∑ n : Fin N, channelVec G lam vartheta x n * star (channelVec G lam vartheta x n) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj (channelVec G lam vartheta x n)).symm
  let F : Fin L → Fin L → ℂ := fun a b =>
    pathCrossCorr G b a *
      (fieldResponseVec lam vartheta x a * star (fieldResponseVec lam vartheta x b))
  have hexpand :
      ∑ n : Fin N, channelVec G lam vartheta x n * star (channelVec G lam vartheta x n) =
        ∑ a : Fin L, ∑ b : Fin L, F a b := by
    have hterm : ∀ n : Fin N,
        channelVec G lam vartheta x n * star (channelVec G lam vartheta x n) =
          ∑ a : Fin L, ∑ b : Fin L,
            (G b n * star (G a n)) *
              (fieldResponseVec lam vartheta x a * star (fieldResponseVec lam vartheta x b)) := by
      intro n
      have hc1 :
          channelVec G lam vartheta x n =
            ∑ a : Fin L, star (G a n) * fieldResponseVec lam vartheta x a := by
        simpa [fieldResponseVec_apply] using channelVec_apply G lam vartheta x n
      have hc2 :
          star (channelVec G lam vartheta x n) =
            ∑ b : Fin L, G b n * star (fieldResponseVec lam vartheta x b) := by
        change starRingEnd ℂ (channelVec G lam vartheta x n) =
          ∑ b : Fin L, G b n * starRingEnd ℂ (fieldResponseVec lam vartheta x b)
        rw [hc1, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul]
        congr 1
        exact Complex.conj_conj (G b n)
      rw [hc2, hc1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]
    rfl
  rw [hnormSq, hexpand, sum_sum_fin_eq_diag_add_offDiag F]
  have hdiag : ∑ a : Fin L, F a a = ↑(totalChannelEnergy G) := by
    rw [totalChannelEnergy_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [F]
    have hself :
        fieldResponseVec lam vartheta x a * star (fieldResponseVec lam vartheta x a) = 1 := by
      have h1 :
          fieldResponseVec lam vartheta x a * star (fieldResponseVec lam vartheta x a) =
            ↑(‖fieldResponseVec lam vartheta x a‖ ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq]
        exact Complex.mul_conj (fieldResponseVec lam vartheta x a)
      rw [h1, norm_fieldResponseVec_apply]
      norm_num
    rw [hself, mul_one, pathCrossCorr_self]
  have hoff :
      ∑ a : Fin L, ∑ b ∈ Finset.Ioi a, (F b a + F a b) =
        ↑(∑ a : Fin L, ∑ b ∈ Finset.Ioi a,
          2 * ‖pathCrossCorr G a b‖ *
            Real.cos (2 * Real.pi / lam * x * (vartheta b - vartheta a) +
              Complex.arg (pathCrossCorr G a b))) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hconj : F a b = star (F b a) := by
      dsimp only [F]
      change pathCrossCorr G b a *
          (fieldResponseVec lam vartheta x a * starRingEnd ℂ (fieldResponseVec lam vartheta x b)) =
        starRingEnd ℂ (pathCrossCorr G a b *
          (fieldResponseVec lam vartheta x b * starRingEnd ℂ (fieldResponseVec lam vartheta x a)))
      rw [map_mul, map_mul, Complex.conj_conj]
      have hsym : pathCrossCorr G b a = starRingEnd ℂ (pathCrossCorr G a b) :=
        pathCrossCorr_symm G a b
      rw [hsym, mul_comm (starRingEnd ℂ (fieldResponseVec lam vartheta x b))]
    rw [hconj]
    change F b a + starRingEnd ℂ (F b a) = _
    rw [Complex.add_conj]
    dsimp only [F]
    rw [pathCrossCorr_mul_phase_re]
    push_cast
    ring
  rw [hdiag, hoff, channelGainClosedForm_def, Complex.ofReal_add]

/-- The closed-form channel gain expansion `channelGainClosedForm G lam vartheta` is continuous
in $x$. -/
lemma continuous_channelGainClosedForm {L N : ℕ} (G : Matrix (Fin L) (Fin N) ℂ) (lam : ℝ)
    (vartheta : Fin L → ℝ) :
    Continuous (channelGainClosedForm G lam vartheta) := by
  have hfun : channelGainClosedForm G lam vartheta = fun x => ‖channelVec G lam vartheta x‖ ^ 2 :=
    funext fun x => (normSq_channelVec_eq_closedForm G lam vartheta x).symm
  rw [hfun]
  exact continuous_normSq_channelVec G lam vartheta

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Explicit non-degenerate two-antenna, two-path downlink configuration (`N = 2`, `L = 2`) with
non-zero complex path gains and distinct virtual angles of arrival. -/
@[reducible] noncomputable def twoPathLinkConfig : DownlinkConfig where
  N := 2
  L := 2
  G := Matrix.of fun i j : Fin 2 =>
    if i = 0 then (if j = 0 then 1 + Complex.I else 2 - Complex.I)
    else (if j = 0 then 1 - 2 * Complex.I else 3 + Complex.I)
  lam := 2
  vartheta := ![-1 / 2, 1 / 2]
  sigmaSq := 1
  E0 := 1
  v := 1
  T := 4
  Pt := 2
  Rth := 1
  A := 2
  x0 := 1

/-- Parameter positivity, distinctness of virtual AoAs, and nonvanishing path cross-correlation for
`twoPathLinkConfig`. -/
lemma twoPathLinkConfig_params_pos :
    0 < twoPathLinkConfig.N ∧
    0 < twoPathLinkConfig.L ∧
    0 < twoPathLinkConfig.lam ∧
    0 < twoPathLinkConfig.sigmaSq ∧
    0 < twoPathLinkConfig.E0 ∧
    0 < twoPathLinkConfig.v ∧
    0 < twoPathLinkConfig.T ∧
    0 < twoPathLinkConfig.Pt ∧
    0 < twoPathLinkConfig.Rth ∧
    0 < twoPathLinkConfig.A ∧
    twoPathLinkConfig.x0 ∈ movingRegion twoPathLinkConfig.A ∧
    twoPathLinkConfig.vartheta 0 ≠ twoPathLinkConfig.vartheta 1 ∧
    pathCrossCorr twoPathLinkConfig.G 0 1 ≠ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hcorr : pathCrossCorr twoPathLinkConfig.G 0 1 = 4 - 2 * Complex.I := by
    rw [pathCrossCorr_def]
    change ∑ n : Fin 2, twoPathLinkConfig.G 0 n * star (twoPathLinkConfig.G 1 n) = _
    rw [Fin.sum_univ_two]
    simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hcorr]
  intro hzero
  have hre := congr_arg Complex.re hzero
  norm_num at hre

/-- Joint feasibility and strict positivity of energy efficiency for `twoPathLinkConfig`. -/
lemma twoPathLinkConfig_isJointFeasible :
    ∃ (w : EuclideanSpace ℂ (Fin twoPathLinkConfig.N)) (x : ℝ),
      twoPathLinkConfig.IsJointFeasible w x ∧ 0 < twoPathLinkConfig.energyEfficiency w x := by
  let w : EuclideanSpace ℂ (Fin twoPathLinkConfig.N) :=
    (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 1]
  have hnorm_sq : ‖w‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin 2, ‖w i‖ ^ 2 = 2
    rw [Fin.sum_univ_two]
    change ‖(1 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 2
    norm_num
  have hinner : ⟪channelVec twoPathLinkConfig.G twoPathLinkConfig.lam
      twoPathLinkConfig.vartheta 0, w⟫_ℂ = 7 - Complex.I := by
    rw [PiLp.inner_apply]
    change ∑ i : Fin 2, ⟪channelVec twoPathLinkConfig.G twoPathLinkConfig.lam
      twoPathLinkConfig.vartheta 0 i, w i⟫_ℂ = 7 - Complex.I
    rw [Fin.sum_univ_two]
    have h0 : channelVec twoPathLinkConfig.G twoPathLinkConfig.lam
        twoPathLinkConfig.vartheta 0 0 = 2 + Complex.I := by
      rw [channelVec_apply]
      change ∑ l : Fin 2, star (twoPathLinkConfig.G l 0) *
        Complex.exp (Complex.I * ↑(2 * Real.pi / 2 * 0 * twoPathLinkConfig.vartheta l)) = _
      rw [Fin.sum_univ_two]
      simp
      ring
    have h1 : channelVec twoPathLinkConfig.G twoPathLinkConfig.lam
        twoPathLinkConfig.vartheta 0 1 = 5 := by
      rw [channelVec_apply]
      change ∑ l : Fin 2, star (twoPathLinkConfig.G l 1) *
        Complex.exp (Complex.I * ↑(2 * Real.pi / 2 * 0 * twoPathLinkConfig.vartheta l)) = _
      rw [Fin.sum_univ_two]
      simp
      ring
    have hw0 : w 0 = 1 := rfl
    have hw1 : w 1 = 1 := rfl
    rw [h0, h1, hw0, hw1]
    simp only [Fin.isValue, RCLike.inner_apply, map_add, Complex.conj_I, one_mul]
    apply Complex.ext <;> norm_num
  have hsnr : twoPathLinkConfig.snr w 0 = 50 := by
    rw [DownlinkConfig.snr_def, hinner]
    change ‖(7 - Complex.I : ℂ)‖ ^ 2 / 1 = 50
    rw [div_one, ← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  have hcomm : twoPathLinkConfig.commDuration 0 = 3 := by
    norm_num [DownlinkConfig.commDuration_def]
  have hlog : 1 ≤ Real.logb 2 (1 + 50) := by
    have h2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    rw [h2]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hthru : twoPathLinkConfig.Rth ≤ twoPathLinkConfig.throughput w 0 := by
    rw [DownlinkConfig.throughput_def, hcomm, hsnr]
    change (1 : ℝ) ≤ 3 * Real.logb 2 (1 + 50)
    linarith
  have hpt : ‖w‖ ^ 2 ≤ twoPathLinkConfig.Pt := by
    change ‖w‖ ^ 2 ≤ 2
    linarith
  have hmem : (0 : ℝ) ∈ movingRegion twoPathLinkConfig.A := by
    norm_num
  have hfeas : twoPathLinkConfig.IsJointFeasible w 0 := ⟨hthru, hpt, hmem⟩
  refine ⟨w, 0, hfeas, ?_⟩
  have henergy : 0 < twoPathLinkConfig.totalEnergy w 0 :=
    twoPathLinkConfig.totalEnergy_pos_of_isJointFeasible (by norm_num) (by norm_num) (by norm_num)
      hfeas
  have hthru_pos : 0 < twoPathLinkConfig.throughput w 0 := by
    rw [DownlinkConfig.throughput_def, hcomm, hsnr]
    linarith
  exact div_pos hthru_pos henergy

/-- Explicit benchmark downlink configuration with 16 BS antennas and 10 channel paths:
$\lambda = 0.01\,\mathrm{m}$, $A = 0.02\,\mathrm{m}$, $N = 16$, $L = 10$,
$P_{\mathrm{t}} = 10\,\mathrm{dBm} = 0.01\,\mathrm{W}$, $P = E_0 v = 0.5\,\mathrm{W}$,
$v = 0.2\,\mathrm{m/s}$, $T = 5\,\mathrm{s}$, $R_{\mathrm{TH}} = 5\,\mathrm{bits/Hz}$,
$\sigma^2 = -70\,\mathrm{dBm} = 10^{-10}\,\mathrm{W}$, and $x^0 = A / 2 = 0.01\,\mathrm{m}$. -/
@[reducible] noncomputable def table1SimConfig : DownlinkConfig where
  N := 16
  L := 10
  G := Matrix.of fun l _ => (((l : ℂ) + 1) + Complex.I) / 500000
  lam := 1 / 100
  vartheta := fun l => ((l : ℝ) - 4) / 10
  sigmaSq := 1 / 10 ^ 10
  E0 := 5 / 2
  v := 1 / 5
  T := 5
  Pt := 1 / 100
  Rth := 5
  A := 1 / 50
  x0 := 1 / 100

/-- Physical parameter positivity and operating regime relations for `table1SimConfig`. -/
lemma table1SimConfig_params_pos :
    0 < table1SimConfig.N ∧
    0 < table1SimConfig.L ∧
    0 < table1SimConfig.lam ∧
    0 < table1SimConfig.sigmaSq ∧
    0 < table1SimConfig.E0 ∧
    0 < table1SimConfig.v ∧
    0 < table1SimConfig.T ∧
    0 < table1SimConfig.Pt ∧
    0 < table1SimConfig.Rth ∧
    0 < table1SimConfig.A ∧
    table1SimConfig.driverPower = 1 / 2 ∧
    table1SimConfig.Pt ≤ table1SimConfig.driverPower ∧
    table1SimConfig.x0 = table1SimConfig.A / 2 ∧
    table1SimConfig.x0 ∈ movingRegion table1SimConfig.A ∧
    (∀ a b : Fin table1SimConfig.L, a ≠ b →
      table1SimConfig.vartheta a ≠ table1SimConfig.vartheta b) ∧
    (∀ (l : Fin table1SimConfig.L) (n : Fin table1SimConfig.N),
      table1SimConfig.G l n ≠ 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [DownlinkConfig.driverPower_def],
    by norm_num [DownlinkConfig.driverPower_def],
    by norm_num, by norm_num, ?_, ?_⟩
  · intro a b hab heq
    apply hab
    have hval : ((a : ℝ) - 4) / 10 = ((b : ℝ) - 4) / 10 := heq
    have hreal : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hreal)
  · intro l n hzero
    have him := congr_arg Complex.im hzero
    change (((((l : ℂ) + 1) + Complex.I) / 500000)).im = (0 : ℂ).im at him
    have him' : (((((l : ℂ) + 1) + Complex.I) / 500000)).im = 1 / 500000 := by
      have hdiv : ((((l : ℂ) + 1) + Complex.I) / 500000) =
          (((l : ℕ) + 1 : ℝ) : ℂ) * (1 / 500000 : ℝ) +
            ((1 / 500000 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hdiv]
      simp
    rw [him'] at him
    norm_num at him

/-- Joint feasibility and strict positivity of energy efficiency for `table1SimConfig`. -/
lemma table1SimConfig_isJointFeasible :
    ∃ (w : EuclideanSpace ℂ (Fin table1SimConfig.N)) (x : ℝ),
      table1SimConfig.IsJointFeasible w x ∧ 0 < table1SimConfig.energyEfficiency w x := by
  let w : EuclideanSpace ℂ (Fin table1SimConfig.N) :=
    (WithLp.equiv 2 (Fin 16 → ℂ)).symm (fun _ => (1 / 40 : ℂ))
  have hnorm_sq : ‖w‖ ^ 2 = 1 / 100 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hent : ∀ n : Fin 16, ‖w n‖ ^ 2 = (1 / 1600 : ℝ) := by
      intro n
      have hwn : w n = (1 / 40 : ℂ) := rfl
      rw [hwn, ← Complex.normSq_eq_norm_sq]
      norm_num [Complex.normSq_apply]
    change ∑ n : Fin 16, ‖w n‖ ^ 2 = 1 / 100
    simp_rw [hent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hchan : ∀ n : Fin 16,
      channelVec table1SimConfig.G table1SimConfig.lam table1SimConfig.vartheta 0 n =
        (11 - 2 * Complex.I) / 100000 := by
    intro n
    rw [channelVec_apply]
    have hexp : ∀ l : Fin 10,
        Complex.exp (Complex.I * ↑(2 * Real.pi / (1 / 100) * 0 *
          table1SimConfig.vartheta l)) = 1 := by
      intro l
      simp
    change ∑ l : Fin 10, star (table1SimConfig.G l n) *
        Complex.exp (Complex.I * ↑(2 * Real.pi / (1 / 100) * 0 *
          table1SimConfig.vartheta l)) = _
    simp_rw [hexp, mul_one]
    have hg : ∀ l : Fin 10,
        star (table1SimConfig.G l n) = (((l : ℂ) + 1) - Complex.I) / 500000 := by
      intro l
      change starRingEnd ℂ ((((l : ℂ) + 1) + Complex.I) / 500000) = _
      rw [map_div₀, map_add, map_add, Complex.conj_I]
      have h1 : starRingEnd ℂ (l : ℂ) = (l : ℂ) := Complex.conj_natCast l
      have h2 : starRingEnd ℂ (1 : ℂ) = 1 := map_one _
      have h3 : starRingEnd ℂ (500000 : ℂ) = 500000 := Complex.conj_ofReal 500000
      rw [h1, h2, h3]
      ring
    simp_rw [hg, ← Finset.sum_div]
    have hsum : (∑ l : Fin 10, (((l : ℂ) + 1) - Complex.I)) = 55 - 10 * Complex.I := by
      simp [Fin.sum_univ_succ]
      ring
    rw [hsum]
    ring
  have hinner : ⟪channelVec table1SimConfig.G table1SimConfig.lam
      table1SimConfig.vartheta 0, w⟫_ℂ = (11 + 2 * Complex.I) / 250000 := by
    rw [PiLp.inner_apply]
    change ∑ n : Fin 16, ⟪channelVec table1SimConfig.G table1SimConfig.lam
      table1SimConfig.vartheta 0 n, w n⟫_ℂ = _
    have hterm : ∀ n : Fin 16,
        ⟪channelVec table1SimConfig.G table1SimConfig.lam table1SimConfig.vartheta 0 n, w n⟫_ℂ =
          (11 + 2 * Complex.I) / 4000000 := by
      intro n
      rw [hchan n]
      have hwn : w n = (1 / 40 : ℂ) := rfl
      rw [hwn, RCLike.inner_apply]
      change (1 / 40 : ℂ) * starRingEnd ℂ ((11 - 2 * Complex.I) / 100000) = _
      rw [map_div₀, map_sub, map_mul, Complex.conj_I]
      have h11 : starRingEnd ℂ (11 : ℂ) = 11 := Complex.conj_ofReal 11
      have h2 : starRingEnd ℂ (2 : ℂ) = 2 := Complex.conj_ofReal 2
      have h100k : starRingEnd ℂ (100000 : ℂ) = 100000 := Complex.conj_ofReal 100000
      rw [h11, h2, h100k]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsnr : table1SimConfig.snr w 0 = 20 := by
    rw [DownlinkConfig.snr_def, hinner]
    change ‖((11 + 2 * Complex.I) / 250000 : ℂ)‖ ^ 2 / (1 / 10 ^ 10) = 20
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  have hcomm : table1SimConfig.commDuration 0 = 99 / 20 := by
    norm_num [DownlinkConfig.commDuration_def]
  have hlog4 : 4 ≤ Real.logb 2 (1 + 20) := by
    have h16 : (4 : ℝ) = Real.logb 2 (2 ^ (4 : ℕ)) := by
      rw [Real.logb_pow]
      norm_num
    rw [h16]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hmul : (99 / 20 : ℝ) * 4 ≤ 99 / 20 * Real.logb 2 (1 + 20) :=
    mul_le_mul_of_nonneg_left hlog4 (by norm_num)
  have hthru : table1SimConfig.Rth ≤ table1SimConfig.throughput w 0 := by
    rw [DownlinkConfig.throughput_def, hcomm, hsnr]
    change (5 : ℝ) ≤ 99 / 20 * Real.logb 2 (1 + 20)
    linarith
  have hpt : ‖w‖ ^ 2 ≤ table1SimConfig.Pt := by
    change ‖w‖ ^ 2 ≤ 1 / 100
    linarith
  have hmem : (0 : ℝ) ∈ movingRegion table1SimConfig.A := by
    norm_num
  have hfeas : table1SimConfig.IsJointFeasible w 0 := ⟨hthru, hpt, hmem⟩
  refine ⟨w, 0, hfeas, ?_⟩
  have henergy : 0 < table1SimConfig.totalEnergy w 0 :=
    table1SimConfig.totalEnergy_pos_of_isJointFeasible (by norm_num) (by norm_num) (by norm_num)
      hfeas
  have hthru_pos : 0 < table1SimConfig.throughput w 0 := by
    rw [DownlinkConfig.throughput_def, hcomm, hsnr]
    linarith
  exact div_pos hthru_pos henergy

end Papers.arxiv_2508_05033
