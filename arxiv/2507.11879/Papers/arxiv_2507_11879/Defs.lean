module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ding, Xiang Wei, Shuai Ma, "Asymptotic
   Critical Radii in Random Geometric Graphs over Higher-dimensional Regions", arXiv:2507.11879,
   https://arxiv.org/abs/2507.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Definitions and Canonical Carriers for Random Geometric Graphs in Higher Dimensions

This module formalizes the geometric, probabilistic, and graph-theoretic definitions from Section 1
and Section 2 of Jie Ding, Xiang Wei, and Shuai Ma, *Asymptotic Critical Radii in Random Geometric
Graphs over Higher-dimensional Regions* (`arXiv:2507.11879v1`):

- `ballVolume d r` and `unitBallVolume d`: the volume
  $V_d(r) = \frac{\pi^{d/2} r^d}{\Gamma(d/2 + 1)}$ of a $d$-dimensional Euclidean ball of radius
  $r$, linked to Lebesgue volume `MeasureTheory.volume` on `EuclideanSpace ℝ (Fin d)`.
- `boundaryArea d Ω`: the $(d-1)$-dimensional Hausdorff surface area
  $\mathrm{Area}(\partial\Omega)$ of the boundary of a region $\Omega \subset \mathbb{R}^d$.
- `IsUnitVolumeCompactRegion d Ω` and `SatisfiesAssumptionI d Ω`: the region hypotheses and
  Assumption I ($\liminf_{r \to 0^+} \inf_{x \in \Omega} \frac{|B(x,r) \cap \Omega|}{|B(x,r)|} > 0$)
  from Section 1.
- `criticalRadiusLogCoeff d k`, `criticalRadiusDenomCoeff d`, `IsScalingSolution d A k c ξ`,
  `scalingParam d A k c`, and `criticalRadiusSeq d k ξ n`: the critical radius sequence $r_n$ and
  scaling equations (2)–(3) and (5)–(6) from Theorem 2 (`thm:old-3`) and Theorem 3 (`thm:Main3D`),
  together with their 2-dimensional counterparts from Theorem 1 (`thm:combined-Main`).
- `uniformRegionMeasure d Ω`, `uniformPointProcessLaw d Ω n`, and
  `minDegreeCriticalRadius` / `vertexConnectivityCriticalRadius`: the uniform $n$-point process
  $\chi_n$ on $\Omega$, the random geometric graph $G(\chi_n, r)$, and the critical transmission
  radii $\rho(\chi_n; \delta \ge k)$ and $\rho(\chi_n; \kappa \ge k)$.
- `psiNodeDegree d Ω k n r x`: the Poisson degree-probability integrand
  $\psi^k_{n,r}(x)$ from Eq. (11).
-/

public section

namespace Papers.arxiv_2507_11879

open MeasureTheory Metric Filter Topology Real SimpleGraph
open scoped ENNReal NNReal Nat Topology

/-- Euclidean space $\mathbb{R}^d$ modeled on `EuclideanSpace ℝ (Fin d)`. -/
abbrev EuclideanSpaceDim (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The volume $V_d(r) = \frac{\pi^{d/2} r^d}{\Gamma(d/2 + 1)}$ of a $d$-dimensional Euclidean ball
of radius $r$ (`RGGHD.tex`, line 232, item (5)). -/
noncomputable def ballVolume (d : ℕ) (r : ℝ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) * r ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

theorem ballVolume_def (d : ℕ) (r : ℝ) :
    ballVolume d r = Real.pi ^ ((d : ℝ) / 2) * r ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rfl

/-- The volume $V_d(1) = \frac{\pi^{d/2}}{\Gamma(d/2 + 1)}$ of the unit $d$-dimensional ball
(`RGGHD.tex`, lines 204, 310). -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  ballVolume d 1

theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d = Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  simp [unitBallVolume, ballVolume]

@[simp]
theorem ballVolume_one (d : ℕ) : ballVolume d 1 = unitBallVolume d := by
  rfl

theorem ballVolume_eq_unitBallVolume_mul_pow (d : ℕ) (r : ℝ) :
    ballVolume d r = unitBallVolume d * r ^ d := by
  rw [ballVolume_def, unitBallVolume_def, div_mul_eq_mul_div]

@[simp]
theorem ballVolume_zero_right {d : ℕ} (hd : d ≠ 0) : ballVolume d 0 = 0 := by
  rw [ballVolume_eq_unitBallVolume_mul_pow, zero_pow hd, mul_zero]

theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume_def]
  have hpos : 0 < (d : ℝ) / 2 + 1 := by positivity
  exact div_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos hpos)

theorem unitBallVolume_ne_zero (d : ℕ) : unitBallVolume d ≠ 0 :=
  (unitBallVolume_pos d).ne'

theorem ballVolume_pos {d : ℕ} {r : ℝ} (hr : 0 < r) : 0 < ballVolume d r := by
  rw [ballVolume_eq_unitBallVolume_mul_pow]
  exact mul_pos (unitBallVolume_pos d) (pow_pos hr d)

theorem ballVolume_nonneg {d : ℕ} {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ballVolume d r := by
  rw [ballVolume_eq_unitBallVolume_mul_pow]
  exact mul_nonneg (unitBallVolume_pos d).le (pow_nonneg hr d)

/-- The formula `ballVolume d r` agrees with the Lebesgue measure
`(volume (Metric.ball x r)).toReal` of an open Euclidean ball in $\mathbb{R}^d$ for $d \ge 1$ and
$r \ge 0$. -/
theorem volume_real_ball_eq_ballVolume {d : ℕ} (hd : 0 < d) (x : EuclideanSpaceDim d) {r : ℝ}
    (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x r) = ballVolume d r := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hpi : (√Real.pi) ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
    ring_nf
  have hpos : 0 ≤ (√Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    have hg : 0 < (d : ℝ) / 2 + 1 := by positivity
    exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Gamma_pos_of_pos hg).le
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal hpos, hpi, ballVolume_def]
  ring

/-- The formula `ballVolume d r` agrees with the Lebesgue measure
`(volume (Metric.closedBall x r)).toReal` of a closed Euclidean ball in $\mathbb{R}^d$ for
$d \ge 1$ and $r \ge 0$. -/
theorem volume_real_closedBall_eq_ballVolume {d : ℕ} (hd : 0 < d) (x : EuclideanSpaceDim d) {r : ℝ}
    (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpaceDim d)).real (Metric.closedBall x r) = ballVolume d r := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [Measure.real, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  have hpi : (√Real.pi) ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
    ring_nf
  have hpos : 0 ≤ (√Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    have hg : 0 < (d : ℝ) / 2 + 1 := by positivity
    exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Gamma_pos_of_pos hg).le
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal hpos, hpi, ballVolume_def]
  ring

/-- Special value $V_1(1) = 2$ (`RGGHD.tex`, line 510). -/
theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  rw [unitBallVolume_def]
  have h1 : ((1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 + 1 := by norm_num
  have h2 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [h1, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [← Real.sqrt_eq_rpow]
  have hpi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  field_simp [hpi]

/-- Special value $V_2(1) = \pi$ (`RGGHD.tex`, lines 510, 516). -/
theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  rw [unitBallVolume_def]
  have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h1, h2, Real.rpow_one, Real.Gamma_two, div_one]

/-- Special value $V_3(1) = \frac{4}{3}\pi$ (`RGGHD.tex`, line 516). -/
theorem unitBallVolume_three : unitBallVolume 3 = 4 / 3 * Real.pi := by
  rw [unitBallVolume_def]
  have h1 : ((3 : ℕ) : ℝ) / 2 + 1 = 3 / 2 + 1 := by norm_num
  have h2 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  have h3 : ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, h3, Real.rpow_add pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hpi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  field_simp [hpi]
  ring

/-- The $(d-1)$-dimensional Euclidean Hausdorff area $\mathrm{Area}(\partial\Omega)$ of the boundary
$\partial\Omega$ of a region $\Omega \subset \mathbb{R}^d$ (`RGGHD.tex`, lines 171, 201, 228). -/
noncomputable def boundaryArea (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) : ℝ :=
  (Measure.euclideanHausdorffMeasure (d - 1)).real (frontier Ω)

theorem boundaryArea_def (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) :
    boundaryArea d Ω = (Measure.euclideanHausdorffMeasure (d - 1)).real (frontier Ω) := by
  rfl

theorem boundaryArea_nonneg (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) :
    0 ≤ boundaryArea d Ω :=
  measureReal_nonneg

/-- A compact region $\Omega \subset \mathbb{R}^d$ of unit Lebesgue volume $|\Omega| = 1$ with
positive finite boundary area $\mathrm{Area}(\partial\Omega) \in (0, \infty)$ (`RGGHD.tex`,
lines 199–201, 226, 247–248). -/
structure IsUnitVolumeCompactRegion (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) : Prop where
  isCompact : IsCompact Ω
  volume_eq_one : (volume : Measure (EuclideanSpaceDim d)).real Ω = 1
  boundaryArea_pos : 0 < boundaryArea d Ω
  boundaryArea_lt_top : Measure.euclideanHausdorffMeasure (d - 1) (frontier Ω) < ∞

/-- The volume $|B(x, r) \cap \Omega|$ of the intersection of the ball $B(x, r)$ with $\Omega$
(`RGGHD.tex`, lines 165, 212, 284). -/
noncomputable def ballRegionVolume (d : ℕ) (Ω : Set (EuclideanSpaceDim d))
    (x : EuclideanSpaceDim d) (r : ℝ) : ℝ :=
  (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x r ∩ Ω)

theorem ballRegionVolume_def (d : ℕ) (Ω : Set (EuclideanSpaceDim d))
    (x : EuclideanSpaceDim d) (r : ℝ) :
    ballRegionVolume d Ω x r =
      (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x r ∩ Ω) := by
  rfl

theorem ballRegionVolume_nonneg (d : ℕ) (Ω : Set (EuclideanSpaceDim d))
    (x : EuclideanSpaceDim d) (r : ℝ) :
    0 ≤ ballRegionVolume d Ω x r :=
  measureReal_nonneg

theorem ballRegionVolume_le_ballVolume {d : ℕ} (hd : 0 < d) (Ω : Set (EuclideanSpaceDim d))
    (x : EuclideanSpaceDim d) {r : ℝ} (hr : 0 ≤ r) :
    ballRegionVolume d Ω x r ≤ ballVolume d r := by
  rw [ballRegionVolume_def, ← volume_real_ball_eq_ballVolume hd x hr]
  exact measureReal_mono Set.inter_subset_left measure_ball_lt_top.ne

/-- **Assumption I** (`RGGHD.tex`, line 165):
$\liminf_{r \to 0^+} \inf_{x \in \Omega} \mathrm{Vol}(B(x, r) \cap \Omega) / \mathrm{Vol}(B(x, r))
> 0$.
Expressed unconditionally without `sInf`/`liminf` junk-value hazards: there exist constants $C > 0$
and $r_0 > 0$ such that for all $0 < r < r_0$ and all $x \in \Omega$,
$\mathrm{Vol}(B(x, r) \cap \Omega) \ge C \, \mathrm{Vol}(B(x, r))$ (`RGGHD.tex`, lines 793–798). -/
def SatisfiesAssumptionI (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) : Prop :=
  ∃ C > 0, ∃ r₀ > 0, ∀ ⦃r : ℝ⦄, 0 < r → r < r₀ → ∀ x ∈ Ω,
    C * ballVolume d r ≤ ballRegionVolume d Ω x r

theorem satisfiesAssumptionI_iff (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) :
    SatisfiesAssumptionI d Ω ↔
      ∃ C > 0, ∃ r₀ > 0, ∀ ⦃r : ℝ⦄, 0 < r → r < r₀ → ∀ x ∈ Ω,
        C * ballVolume d r ≤ ballRegionVolume d Ω x r := Iff.rfl

/-- Under **Assumption I**, for sufficiently small $r > 0$, the intersection volume
$|B(x, r) \cap \Omega|$ is sandwiched between $C |B(x, r)|$ and $|B(x, r)|$ for every $x \in \Omega$
(`RGGHD.tex`, lines 793–798). -/
theorem exists_ballRegionVolume_bounds_of_satisfiesAssumptionI {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpaceDim d)} (hΩ : SatisfiesAssumptionI d Ω) :
    ∃ C > 0, ∃ r₀ > 0, ∀ ⦃r : ℝ⦄, 0 < r → r < r₀ → ∀ x ∈ Ω,
      C * ballVolume d r ≤ ballRegionVolume d Ω x r ∧
        ballRegionVolume d Ω x r ≤ ballVolume d r := by
  rcases hΩ with ⟨C, hC, r₀, hr₀, hbound⟩
  refine ⟨C, hC, r₀, hr₀, fun r hr0 hrr0 x hx ↦ ⟨hbound hr0 hrr0 x hx, ?_⟩⟩
  exact ballRegionVolume_le_ballVolume hd Ω x hr0.le

/-- The Poisson degree-$k$ node probability integrand
$$\psi^k_{n,r}(x) = \frac{(n |B(x,r) \cap \Omega|)^k e^{-n |B(x,r) \cap \Omega|}}{k!}$$
defined in Eq. (11) (`RGGHD.tex`, lines 283–286). -/
noncomputable def psiNodeDegree (d : ℕ) (Ω : Set (EuclideanSpaceDim d))
    (k n : ℕ) (r : ℝ) (x : EuclideanSpaceDim d) : ℝ :=
  ((n : ℝ) * ballRegionVolume d Ω x r) ^ k *
    Real.exp (-((n : ℝ) * ballRegionVolume d Ω x r)) / (k ! : ℝ)

theorem psiNodeDegree_def (d : ℕ) (Ω : Set (EuclideanSpaceDim d))
    (k n : ℕ) (r : ℝ) (x : EuclideanSpaceDim d) :
    psiNodeDegree d Ω k n r x =
      ((n : ℝ) * ballRegionVolume d Ω x r) ^ k *
        Real.exp (-((n : ℝ) * ballRegionVolume d Ω x r)) / (k ! : ℝ) := by
  rfl

theorem psiNodeDegree_nonneg (d : ℕ) (Ω : Set (EuclideanSpaceDim d))
    (k n : ℕ) (r : ℝ) (x : EuclideanSpaceDim d) :
    0 ≤ psiNodeDegree d Ω k n r x := by
  rw [psiNodeDegree_def]
  refine div_nonneg (mul_nonneg (pow_nonneg ?_ _) (Real.exp_pos _).le) (Nat.cast_nonneg _)
  exact mul_nonneg (Nat.cast_nonneg _) (ballRegionVolume_nonneg d Ω x r)

/-- The coefficient $C_k = \frac{d k - d + 1}{d - 1}$ multiplying $\log \log n$ in Eq. (5)
(`RGGHD.tex`, lines 204, 325). -/
noncomputable def criticalRadiusLogCoeff (d k : ℕ) : ℝ :=
  ((d : ℝ) * (k : ℝ) - (d : ℝ) + 1) / ((d : ℝ) - 1)

theorem criticalRadiusLogCoeff_def (d k : ℕ) :
    criticalRadiusLogCoeff d k = ((d : ℝ) * (k : ℝ) - (d : ℝ) + 1) / ((d : ℝ) - 1) := by
  rfl

/-- The denominator constant $c_d = \frac{d}{2(d-1)} V_d(1)$ in Eq. (5)
(`RGGHD.tex`, lines 204, 325). -/
noncomputable def criticalRadiusDenomCoeff (d : ℕ) : ℝ :=
  (d : ℝ) / (2 * ((d : ℝ) - 1)) * unitBallVolume d

theorem criticalRadiusDenomCoeff_def (d : ℕ) :
    criticalRadiusDenomCoeff d = (d : ℝ) / (2 * ((d : ℝ) - 1)) * unitBallVolume d := by
  rfl

theorem criticalRadiusDenomCoeff_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < criticalRadiusDenomCoeff d := by
  rw [criticalRadiusDenomCoeff_def]
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  refine mul_pos (div_pos (by linarith) (by linarith)) (unitBallVolume_pos d)

/-- The asymptotic constant factor
`( (d - 1) / d )^k * c_d^((d - 1) / d) / (exp ((d - 1) / d * ξ) * V_{d-1}(1) * k!)`
appearing in Eq. (6) and Lemma 1 (`RGGHD.tex`, lines 208, 320). -/
noncomputable def asymptoticBoundaryFactor (d k : ℕ) (ξ : ℝ) : ℝ :=
  (((d : ℝ) - 1) / (d : ℝ)) ^ k *
    (criticalRadiusDenomCoeff d) ^ (((d : ℝ) - 1) / (d : ℝ)) /
    (Real.exp (((d : ℝ) - 1) / (d : ℝ) * ξ) * unitBallVolume (d - 1) * (k ! : ℝ))

theorem asymptoticBoundaryFactor_def (d k : ℕ) (ξ : ℝ) :
    asymptoticBoundaryFactor d k ξ =
      (((d : ℝ) - 1) / (d : ℝ)) ^ k *
        (criticalRadiusDenomCoeff d) ^ (((d : ℝ) - 1) / (d : ℝ)) /
        (Real.exp (((d : ℝ) - 1) / (d : ℝ) * ξ) * unitBallVolume (d - 1) * (k ! : ℝ)) := by
  rfl

theorem asymptoticBoundaryFactor_pos {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (ξ : ℝ) :
    0 < asymptoticBoundaryFactor d k ξ := by
  rw [asymptoticBoundaryFactor_def]
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hfrac : 0 < ((d : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) (by linarith)
  refine div_pos (mul_pos (pow_pos hfrac k)
    (rpow_pos_of_pos (criticalRadiusDenomCoeff_pos hd) _)) ?_
  refine mul_pos (mul_pos (Real.exp_pos _) (unitBallVolume_pos (d - 1))) ?_
  exact Nat.cast_pos.mpr (Nat.factorial_pos k)

/-- The scaling relation Eq. (6) (`RGGHD.tex`, line 208) relating the boundary area
$A = \mathrm{Area}(\partial\Omega)$, degree parameter $k$, constant $c$, and parameter $\xi$. -/
def IsScalingSolution (d : ℕ) (area : ℝ) (k : ℕ) (c ξ : ℝ) : Prop :=
  area * asymptoticBoundaryFactor d k ξ = Real.exp (-c)

@[simp]
theorem isScalingSolution_iff (d : ℕ) (area : ℝ) (k : ℕ) (c ξ : ℝ) :
    IsScalingSolution d area k c ξ ↔
      area * asymptoticBoundaryFactor d k ξ = Real.exp (-c) := Iff.rfl

/-- Explicit solution $\xi$ to Eq. (6) (`RGGHD.tex`, line 208). -/
noncomputable def scalingParam (d : ℕ) (area : ℝ) (k : ℕ) (c : ℝ) : ℝ :=
  (d : ℝ) / ((d : ℝ) - 1) *
    (Real.log (area * (((d : ℝ) - 1) / (d : ℝ)) ^ k *
      (criticalRadiusDenomCoeff d) ^ (((d : ℝ) - 1) / (d : ℝ)) /
      (unitBallVolume (d - 1) * (k ! : ℝ))) + c)

/-- For $d \ge 2$ and $\mathrm{Area}(\partial\Omega) > 0$, `scalingParam d area k c` solves
Eq. (6) (`RGGHD.tex`, line 208). -/
theorem isScalingSolution_scalingParam {d : ℕ} (hd : 2 ≤ d) {area : ℝ} (harea : 0 < area)
    (k : ℕ) (c : ℝ) :
    IsScalingSolution d area k c (scalingParam d area k c) := by
  rw [isScalingSolution_iff, asymptoticBoundaryFactor_def, scalingParam]
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hcancel :
      ((d : ℝ) - 1) / (d : ℝ) *
        ((d : ℝ) / ((d : ℝ) - 1) *
          (Real.log (area * (((d : ℝ) - 1) / (d : ℝ)) ^ k *
            (criticalRadiusDenomCoeff d) ^ (((d : ℝ) - 1) / (d : ℝ)) /
            (unitBallVolume (d - 1) * (k ! : ℝ))) + c)) =
        Real.log (area * (((d : ℝ) - 1) / (d : ℝ)) ^ k *
          (criticalRadiusDenomCoeff d) ^ (((d : ℝ) - 1) / (d : ℝ)) /
          (unitBallVolume (d - 1) * (k ! : ℝ))) + c := by
    field_simp [hd0, hdm1]
  rw [hcancel, Real.exp_add]
  have hfrac : 0 < ((d : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) (by linarith)
  have hnum_pos :
      0 < area * (((d : ℝ) - 1) / (d : ℝ)) ^ k *
        (criticalRadiusDenomCoeff d) ^ (((d : ℝ) - 1) / (d : ℝ)) :=
    mul_pos (mul_pos harea (pow_pos hfrac k))
      (rpow_pos_of_pos (criticalRadiusDenomCoeff_pos hd) _)
  have hden_pos : 0 < unitBallVolume (d - 1) * (k ! : ℝ) :=
    mul_pos (unitBallVolume_pos (d - 1)) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hquot_pos :
      0 < area * (((d : ℝ) - 1) / (d : ℝ)) ^ k *
        (criticalRadiusDenomCoeff d) ^ (((d : ℝ) - 1) / (d : ℝ)) /
        (unitBallVolume (d - 1) * (k ! : ℝ)) :=
    div_pos hnum_pos hden_pos
  rw [Real.exp_log hquot_pos, Real.exp_neg]
  have hden_ne : unitBallVolume (d - 1) ≠ 0 := (unitBallVolume_pos (d - 1)).ne'
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow_ne : (((d : ℝ) - 1) / (d : ℝ)) ^ k ≠ 0 := (pow_pos hfrac k).ne'
  have hrpow_ne : (criticalRadiusDenomCoeff d) ^ (((d : ℝ) - 1) / (d : ℝ)) ≠ 0 :=
    (rpow_pos_of_pos (criticalRadiusDenomCoeff_pos hd) _).ne'
  have harea_ne : area ≠ 0 := harea.ne'
  have hexp_ne : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  field_simp [hden_ne, hfac_ne, hpow_ne, hrpow_ne, harea_ne, hexp_ne]

/-- The critical radius sequence $r_n$ from Eq. (5) in Theorem 3 and Lemma 1
(`RGGHD.tex`, lines 204, 317). -/
noncomputable def criticalRadiusSeq (d k : ℕ) (ξ : ℝ) (n : ℕ) : ℝ :=
  ((Real.log (n : ℝ) + criticalRadiusLogCoeff d k * Real.log (Real.log (n : ℝ)) + ξ) /
    (criticalRadiusDenomCoeff d * (n : ℝ))) ^ (1 / (d : ℝ))

theorem criticalRadiusSeq_def (d k : ℕ) (ξ : ℝ) (n : ℕ) :
    criticalRadiusSeq d k ξ n =
      ((Real.log (n : ℝ) + criticalRadiusLogCoeff d k * Real.log (Real.log (n : ℝ)) + ξ) /
        (criticalRadiusDenomCoeff d * (n : ℝ))) ^ (1 / (d : ℝ)) := by
  rfl

/-- The 3-dimensional critical radius sequence
$r_n = \left(\frac{\log n + (3k/2 - 1)\log\log n + \xi}{\pi n}\right)^{1/3}$ from Theorem 2
(`thm:old-3`, `RGGHD.tex`, line 174). -/
noncomputable def criticalRadiusSeq3D (k : ℕ) (ξ : ℝ) (n : ℕ) : ℝ :=
  ((Real.log (n : ℝ) + (3 * (k : ℝ) / 2 - 1) * Real.log (Real.log (n : ℝ)) + ξ) /
    (Real.pi * (n : ℝ))) ^ (1 / (3 : ℝ))

/-- The 3-dimensional scaling equation
$\mathrm{Area}(\partial\Omega) \pi^{-1/3} e^{-2\xi/3} (2/3)^k \frac{1}{k!} = e^{-c}$ from Theorem 2
(`thm:old-3`, `RGGHD.tex`, line 178). -/
def IsScalingSolution3D (area : ℝ) (k : ℕ) (c ξ : ℝ) : Prop :=
  area * (Real.pi ^ (-(1 / 3 : ℝ)) * Real.exp (-(2 * ξ / 3)) *
    (2 / 3 : ℝ) ^ k / (k ! : ℝ)) = Real.exp (-c)

/-- Consistency of Theorem 2 (`thm:old-3`, $d = 3$) with Theorem 3 (`thm:Main3D`, general $d \ge 3$)
when $d = 3$ (`RGGHD.tex`, line 219 and lines 516–520): the denominator constant $c_3$ equals $\pi$,
the log-log coefficient $C_k$ equals $\frac{3k}{2} - 1$, and thus `criticalRadiusSeq 3` equals
`criticalRadiusSeq3D`. -/
theorem criticalRadiusDenomCoeff_three : criticalRadiusDenomCoeff 3 = Real.pi := by
  rw [criticalRadiusDenomCoeff_def, unitBallVolume_three]
  norm_num
  ring

theorem criticalRadiusLogCoeff_three (k : ℕ) :
    criticalRadiusLogCoeff 3 k = 3 * (k : ℝ) / 2 - 1 := by
  rw [criticalRadiusLogCoeff_def]
  push_cast
  ring

theorem criticalRadiusSeq_three_eq (k : ℕ) (ξ : ℝ) (n : ℕ) :
    criticalRadiusSeq 3 k ξ n = criticalRadiusSeq3D k ξ n := by
  rw [criticalRadiusSeq_def, criticalRadiusSeq3D, criticalRadiusDenomCoeff_three,
    criticalRadiusLogCoeff_three]
  norm_num

/-- Consistency of the 3-dimensional scaling factor in Theorem 2 (`thm:old-3`) with the
$d$-dimensional scaling factor in Theorem 3 (`thm:Main3D`) when $d = 3$ (`RGGHD.tex`, lines 178,
208, 219, 516–520). -/
theorem asymptoticBoundaryFactor_three (k : ℕ) (ξ : ℝ) :
    asymptoticBoundaryFactor 3 k ξ =
      Real.pi ^ (-(1 / 3 : ℝ)) * Real.exp (-(2 * ξ / 3)) * (2 / 3 : ℝ) ^ k / (k ! : ℝ) := by
  rw [asymptoticBoundaryFactor_def, criticalRadiusDenomCoeff_three]
  have hsub : (3 - 1 : ℕ) = 2 := rfl
  rw [hsub, unitBallVolume_two]
  have hfrac : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = 2 / 3 := by norm_num
  rw [hfrac]
  have hpi : Real.pi ^ (2 / 3 : ℝ) / Real.pi = Real.pi ^ (-(1 / 3 : ℝ)) := by
    have h1 : Real.pi ^ (2 / 3 : ℝ) / Real.pi = Real.pi ^ (2 / 3 : ℝ) / Real.pi ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [h1, ← Real.rpow_sub pi_pos]
    norm_num
  have hexp : (Real.exp (2 / 3 * ξ))⁻¹ = Real.exp (-(2 * ξ / 3)) := by
    rw [← Real.exp_neg]
    ring_nf
  calc
    (2 / 3 : ℝ) ^ k * Real.pi ^ (2 / 3 : ℝ) /
        (Real.exp (2 / 3 * ξ) * Real.pi * (k ! : ℝ))
      = (Real.pi ^ (2 / 3 : ℝ) / Real.pi) * (Real.exp (2 / 3 * ξ))⁻¹ *
          (2 / 3 : ℝ) ^ k / (k ! : ℝ) := by ring
    _ = Real.pi ^ (-(1 / 3 : ℝ)) * Real.exp (-(2 * ξ / 3)) *
          (2 / 3 : ℝ) ^ k / (k ! : ℝ) := by rw [hpi, hexp]

theorem isScalingSolution_three_iff (area : ℝ) (k : ℕ) (c ξ : ℝ) :
    IsScalingSolution 3 area k c ξ ↔ IsScalingSolution3D area k c ξ := by
  rw [isScalingSolution_iff, IsScalingSolution3D, asymptoticBoundaryFactor_three]

/-- The 2-dimensional scaling parameter $\xi$ from Theorem 1 (`thm:combined-Main`,
`RGGHD.tex`, lines 137–141) for a unit-area planar region of perimeter $l$. -/
noncomputable def scalingParam2D (l : ℝ) (k : ℕ) (c : ℝ) : ℝ :=
  if k = 1 then
    -2 * Real.log (√(Real.exp (-c) + Real.pi * l ^ 2 / 64) - l * √Real.pi / 8)
  else
    2 * Real.log (l * √Real.pi / (2 ^ (k + 1) * (k ! : ℝ))) + 2 * c

/-- The 2-dimensional critical radius sequence $r_n$ from Theorem 1 (`thm:combined-Main`,
`RGGHD.tex`, lines 133–146). -/
noncomputable def criticalRadiusSeq2D (l : ℝ) (k : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if k = 0 then
    √((Real.log (n : ℝ) + c) / (Real.pi * (n : ℝ)))
  else
    √((Real.log (n : ℝ) + (2 * (k : ℝ) - 1) * Real.log (Real.log (n : ℝ)) +
      scalingParam2D l k c) / (Real.pi * (n : ℝ)))

/-- The uniform probability measure on a unit-volume region $\Omega \subset \mathbb{R}^d$, defined
as Lebesgue volume restricted to $\Omega$. -/
noncomputable def uniformRegionMeasure (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) :
    Measure (EuclideanSpaceDim d) :=
  (volume : Measure (EuclideanSpaceDim d)).restrict Ω

theorem uniformRegionMeasure_def (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) :
    uniformRegionMeasure d Ω = (volume : Measure (EuclideanSpaceDim d)).restrict Ω := by
  rfl

/-- The law of the uniform $n$-point process $\chi_n$ on $\Omega \subset \mathbb{R}^d$
(`RGGHD.tex`, lines 107–111), represented via the canonical product measure
`ProbabilityTheory.uniformSampleMeasure (Fin n) (uniformRegionMeasure d Ω)`. -/
noncomputable def uniformPointProcessLaw (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) (n : ℕ) :
    Measure (Fin n → EuclideanSpaceDim d) :=
  ProbabilityTheory.uniformSampleMeasure (Fin n) (uniformRegionMeasure d Ω)

theorem uniformPointProcessLaw_def (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) (n : ℕ) :
    uniformPointProcessLaw d Ω n =
      ProbabilityTheory.uniformSampleMeasure (Fin n) (uniformRegionMeasure d Ω) := by
  rfl

/-- The critical transmission radius $\rho(\chi_n; \delta \ge k)$ for minimum vertex degree at least
$k$ (`RGGHD.tex`, lines 125–126): the infimum of $r \ge 0$ such that the random geometric graph
$G(\chi_n, r)$ has minimum degree $\delta(G(\chi_n, r)) \ge k$. -/
noncomputable def minDegreeCriticalRadius {V X : Type*} [Fintype V]
    [PseudoMetricSpace X] (Ψ : V → X) (k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ k ≤ (SimpleGraph.geometricGraph Ψ r).minDegree}

theorem minDegreeCriticalRadius_def {V X : Type*} [Fintype V]
    [PseudoMetricSpace X] (Ψ : V → X) (k : ℕ) :
    minDegreeCriticalRadius Ψ k =
      sInf {r : ℝ | 0 ≤ r ∧ k ≤ (SimpleGraph.geometricGraph Ψ r).minDegree} := by
  rfl

/-- The critical transmission radius $\rho(\chi_n; \kappa \ge k)$ for $k$-connectivity
(`RGGHD.tex`, lines 124–125): the infimum of $r \ge 0$ such that the random geometric graph
$G(\chi_n, r)$ is $k$-vertex-connected (`SimpleGraph.IsVertexConnected`). -/
noncomputable def vertexConnectivityCriticalRadius {V X : Type*}
    [PseudoMetricSpace X] (Ψ : V → X) (k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ (SimpleGraph.geometricGraph Ψ r).IsVertexConnected k}

theorem vertexConnectivityCriticalRadius_def {V X : Type*}
    [PseudoMetricSpace X] (Ψ : V → X) (k : ℕ) :
    vertexConnectivityCriticalRadius Ψ k =
      sInf {r : ℝ | 0 ≤ r ∧ (SimpleGraph.geometricGraph Ψ r).IsVertexConnected k} := by
  rfl

end Papers.arxiv_2507_11879
