module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Kaijun
   Cao, Chao Xu, Harald Haas, Lajos Hanzo, "Holographic Metasurface-Based Beamforming for
   Multi-Altitude LEO Satellite Networks", arXiv:2501.04164 (v1),
   https://arxiv.org/abs/2501.04164v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# System Model for Holographic Metasurface-Based Multi-Altitude LEO Satellite Networks

This module formalizes the geometric constellation shell, visible spherical-cap domain,
Lorentzian-constrained holographic metasurface phase model, waveguide response, Shadowed-Rician
channel model, and Z-parameter mutual coupling model of Section II of
`arXiv:2501.04164v1`.

## Main declarations
- `Papers.arxiv_2501_04164.NetworkGeometry`: Earth radius $R_{\mathrm{e}}$ and altitude bounds
  $0 < H_1 \le H_2$, together with the 3D shell $\Omega$, visible shell $\Omega'$, spherical caps
  $\Omega_1', \Omega_2'$, visible volume $V'$, total shell volume $V$, and horizon distances
  $\tilde{H}_1, \tilde{H}_2$.
- `Papers.arxiv_2501_04164.lorentzianWeight`: Lorentzian-constrained metasurface element weight
  $\beta_n^{(m)}(\phi) = (\mathrm{i} + \mathrm{e}^{\mathrm{i}\phi}) / 2$.
- `Papers.arxiv_2501_04164.waveguideResponse`: Waveguide propagation phase response
  $q_n^{(m)} = \mathrm{e}^{-\mathrm{i}(2\pi/\lambda)\xi_n^{(m)}}$.
- `Papers.arxiv_2501_04164.linkAttenuation`: Large-scale satellite path attenuation $\varrho_l$.
- `Papers.arxiv_2501_04164.shadowedRicianPowerCdf`: Shadowed-Rician channel power-gain CDF.
- `Papers.arxiv_2501_04164.mutualImpedanceMatrix`,
  `Papers.arxiv_2501_04164.mutualCouplingMatrix`: Z-parameter mutual impedance and coupling
  matrices $\mathbf{Z}$ and $\mathbf{C}$.

## Source correspondence
- `TAMS.tex` Section II, equations through and.

## Formalization Notes
- Equations– contain a factor
  $(2R_{\mathrm{e}} + H_i)$ in place of $H_i$ in the spherical-cap volume formulas and write
  $V_1' - V_2'$ before expanding $V_2' - V_1'$. We formalize the exact spherical-cap volume
  $V_i' = \frac{\pi}{3} H_i^2(3R_{\mathrm{e}} + 2H_i)$ and $V' = V_2' - V_1'$ used
  consistently in and, and prove
  `source_capVolume_typo_ne` exhibiting the discrepancy.
- Equation prints the probability expression $P'$ in place of the
  total spherical shell volume $V = \frac{4\pi}{3}((R_{\mathrm{e}}+H_2)^3 - (R_{\mathrm{e}}+H_1)^3)$
  used in and.
-/

public section

namespace Papers.arxiv_2501_04164

open scoped Real

/-- Geometric parameters of a multi-altitude LEO satellite constellation around a spherical
Earth of radius $R_{\mathrm{e}} > 0$ with orbital altitudes between $H_1$ and $H_2$. -/
@[ext]
structure NetworkGeometry where
  /-- Earth radius $R_{\mathrm{e}}$. -/
  earthRadius : ℝ
  /-- Minimum LEO satellite altitude $H_1$. -/
  minAltitude : ℝ
  /-- Maximum LEO satellite altitude $H_2$. -/
  maxAltitude : ℝ
  /-- Positivity of the Earth radius. -/
  earthRadius_pos : 0 < earthRadius
  /-- Positivity of the minimum orbital altitude. -/
  minAltitude_pos : 0 < minAltitude
  /-- Ordering between minimum and maximum altitudes. -/
  altitude_le : minAltitude ≤ maxAltitude

namespace NetworkGeometry

variable (g : NetworkGeometry)

/-- Inner orbital sphere radius $R_{\mathrm{e}} + H_1$. -/
def innerRadius : ℝ := g.earthRadius + g.minAltitude

/-- Outer orbital sphere radius $R_{\mathrm{e}} + H_2$. -/
def outerRadius : ℝ := g.earthRadius + g.maxAltitude

/-- Slant distance $\tilde{H}_1 = \sqrt{H_1(2R_{\mathrm{e}} + H_1)}$ from the terrestrial user
to the intersection of the inner sphere with the horizon plane $z = R_{\mathrm{e}}$. -/
noncomputable def innerHorizonDist : ℝ :=
  Real.sqrt (g.minAltitude * (2 * g.earthRadius + g.minAltitude))

/-- Slant distance $\tilde{H}_2 = \sqrt{H_2(2R_{\mathrm{e}} + H_2)}$ from the terrestrial user
to the intersection of the outer sphere with the horizon plane $z = R_{\mathrm{e}}$. -/
noncomputable def outerHorizonDist : ℝ :=
  Real.sqrt (g.maxAltitude * (2 * g.earthRadius + g.maxAltitude))

/-- Terrestrial user location $(0, 0, R_{\mathrm{e}}) \in \mathbb{R}^3$. -/
noncomputable def userPos : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, g.earthRadius]

/-- Multi-altitude orbital shell
$\Omega = \{p \in \mathbb{R}^3 \mid R_{\mathrm{e}} + H_1 \le \|p\| \le R_{\mathrm{e}} + H_2\}$. -/
def shellSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | g.innerRadius ≤ ‖p‖ ∧ ‖p‖ ≤ g.outerRadius}

/-- Visible orbital shell $\Omega' = \{p \in \Omega \mid p_2 \ge R_{\mathrm{e}}\}$ above the
horizon plane of the terrestrial user at $(0, 0, R_{\mathrm{e}})$. -/
def visibleShellSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ g.shellSet | g.earthRadius ≤ p 2}

/-- Spherical cap $\Omega'(H) = \{p \in \mathbb{R}^3 \mid \|p\|^2 \le (R_{\mathrm{e}}+H)^2 \wedge
p_2 \ge R_{\mathrm{e}}\}$ above the horizon plane. -/
def sphericalCapSet (H : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ‖p‖ ^ 2 ≤ (g.earthRadius + H) ^ 2 ∧ g.earthRadius ≤ p 2}

/-- Exact volume $V'(H) = \frac{\pi}{3} H^2 (3 R_{\mathrm{e}} + 2 H)$ of the spherical cap
$\Omega'(H)$ of radius $R_{\mathrm{e}} + H$ cut by the plane $z = R_{\mathrm{e}}$
(corrected form of `System_Model_8_1`–`8_2`). -/
noncomputable def sphericalCapVolume (H : ℝ) : ℝ :=
  (Real.pi / 3) * H ^ 2 * (3 * g.earthRadius + 2 * H)

/-- Volume $V' = V_2' - V_1'$ of the visible orbital shell $\Omega'$
(corrected form of `System_Model_8_3`). -/
noncomputable def visibleShellVolume : ℝ :=
  g.sphericalCapVolume g.maxAltitude - g.sphericalCapVolume g.minAltitude

/-- Total 3D volume $V = \frac{4\pi}{3}((R_{\mathrm{e}}+H_2)^3 - (R_{\mathrm{e}}+H_1)^3)$
of the multi-altitude orbital shell $\Omega$ (corrected form of `Eq_Corollary_2`). -/
noncomputable def totalShellVolume : ℝ :=
  (4 * Real.pi / 3) * (g.outerRadius ^ 3 - g.innerRadius ^ 3)

/-- Verbatim expression printed in `System_Model_8_1`–`8_2` with factor $(2R_{\mathrm{e}}+H)$
instead of $H$, retained to document the source discrepancy. -/
noncomputable def paperSourceCapVolumeTypo (H : ℝ) : ℝ :=
  (Real.pi / 3) * H * (2 * g.earthRadius + H) * (3 * g.earthRadius + 2 * H)

lemma innerRadius_def : g.innerRadius = g.earthRadius + g.minAltitude := by rfl

lemma outerRadius_def : g.outerRadius = g.earthRadius + g.maxAltitude := by rfl

lemma innerHorizonDist_def :
    g.innerHorizonDist = Real.sqrt (g.minAltitude * (2 * g.earthRadius + g.minAltitude)) := by
  rfl

lemma outerHorizonDist_def :
    g.outerHorizonDist = Real.sqrt (g.maxAltitude * (2 * g.earthRadius + g.maxAltitude)) := by
  rfl

lemma sphericalCapVolume_def (H : ℝ) :
    g.sphericalCapVolume H = (Real.pi / 3) * H ^ 2 * (3 * g.earthRadius + 2 * H) := by rfl

lemma visibleShellVolume_def :
    g.visibleShellVolume =
      g.sphericalCapVolume g.maxAltitude - g.sphericalCapVolume g.minAltitude := by rfl

lemma totalShellVolume_def :
    g.totalShellVolume = (4 * Real.pi / 3) * (g.outerRadius ^ 3 - g.innerRadius ^ 3) := by rfl

lemma innerRadius_pos : 0 < g.innerRadius := by
  rw [innerRadius_def]
  linarith [g.earthRadius_pos, g.minAltitude_pos]

lemma maxAltitude_pos : 0 < g.maxAltitude :=
  lt_of_lt_of_le g.minAltitude_pos g.altitude_le

lemma outerRadius_pos : 0 < g.outerRadius := by
  rw [outerRadius_def]
  linarith [g.earthRadius_pos, g.maxAltitude_pos]

lemma innerRadius_le_outerRadius : g.innerRadius ≤ g.outerRadius := by
  rw [innerRadius_def, outerRadius_def]
  linarith [g.altitude_le]

@[simp]
lemma innerHorizonDist_sq :
    g.innerHorizonDist ^ 2 = g.minAltitude * (2 * g.earthRadius + g.minAltitude) := by
  rw [innerHorizonDist_def]
  refine Real.sq_sqrt ?_
  have h1 := g.earthRadius_pos
  have h2 := g.minAltitude_pos
  positivity

@[simp]
lemma outerHorizonDist_sq :
    g.outerHorizonDist ^ 2 = g.maxAltitude * (2 * g.earthRadius + g.maxAltitude) := by
  rw [outerHorizonDist_def]
  refine Real.sq_sqrt ?_
  have h1 := g.earthRadius_pos
  have h2 := g.maxAltitude_pos
  positivity

lemma innerHorizonDist_nonneg : 0 ≤ g.innerHorizonDist := by
  rw [innerHorizonDist_def]
  exact Real.sqrt_nonneg _

lemma outerHorizonDist_nonneg : 0 ≤ g.outerHorizonDist := by
  rw [outerHorizonDist_def]
  exact Real.sqrt_nonneg _

lemma minAltitude_lt_innerHorizonDist : g.minAltitude < g.innerHorizonDist := by
  have hsq : g.minAltitude ^ 2 < g.innerHorizonDist ^ 2 := by
    rw [innerHorizonDist_sq]
    nlinarith [g.earthRadius_pos, g.minAltitude_pos]
  nlinarith [g.minAltitude_pos, g.innerHorizonDist_nonneg]

lemma maxAltitude_lt_outerHorizonDist : g.maxAltitude < g.outerHorizonDist := by
  have hsq : g.maxAltitude ^ 2 < g.outerHorizonDist ^ 2 := by
    rw [outerHorizonDist_sq]
    nlinarith [g.earthRadius_pos, g.maxAltitude_pos]
  nlinarith [g.maxAltitude_pos, g.outerHorizonDist_nonneg]

lemma innerHorizonDist_pos : 0 < g.innerHorizonDist :=
  lt_trans g.minAltitude_pos g.minAltitude_lt_innerHorizonDist

lemma outerHorizonDist_pos : 0 < g.outerHorizonDist :=
  lt_trans g.maxAltitude_pos g.maxAltitude_lt_outerHorizonDist

lemma innerHorizonDist_le_outerHorizonDist : g.innerHorizonDist ≤ g.outerHorizonDist := by
  rw [innerHorizonDist_def, outerHorizonDist_def]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [g.earthRadius_pos, g.minAltitude_pos, g.altitude_le]

lemma innerHorizonDist_lt_outerHorizonDist (hlt : g.minAltitude < g.maxAltitude) :
    g.innerHorizonDist < g.outerHorizonDist := by
  rw [innerHorizonDist_def, outerHorizonDist_def]
  refine Real.sqrt_lt_sqrt ?_ ?_
  · have h1 := g.earthRadius_pos
    have h2 := g.minAltitude_pos
    positivity
  · nlinarith [g.earthRadius_pos, g.minAltitude_pos]

/-- Expanded polynomial form of the visible shell volume $V'$ matching the numerator of
`System_Model_13_1` and `System_Model_14`. -/
lemma visibleShellVolume_eq :
    g.visibleShellVolume =
      (Real.pi / 3) * (g.maxAltitude ^ 2 * (3 * g.earthRadius + 2 * g.maxAltitude) -
        g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) := by
  rw [visibleShellVolume_def, sphericalCapVolume_def, sphericalCapVolume_def]
  ring

lemma visibleShellVolume_pos (hlt : g.minAltitude < g.maxAltitude) :
    0 < g.visibleShellVolume := by
  rw [visibleShellVolume_eq]
  have hpi : 0 < Real.pi / 3 := by positivity
  have hR := g.earthRadius_pos
  have h1 := g.minAltitude_pos
  have h2 := g.maxAltitude_pos
  have hdiff :
      g.maxAltitude ^ 2 * (3 * g.earthRadius + 2 * g.maxAltitude) -
        g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude) =
      (g.maxAltitude - g.minAltitude) *
        (3 * g.earthRadius * (g.maxAltitude + g.minAltitude) +
          2 * (g.maxAltitude ^ 2 + g.maxAltitude * g.minAltitude + g.minAltitude ^ 2)) := by
    ring
  rw [hdiff]
  exact mul_pos hpi (mul_pos (sub_pos.mpr hlt) (by positivity))

lemma totalShellVolume_pos (hlt : g.minAltitude < g.maxAltitude) :
    0 < g.totalShellVolume := by
  rw [totalShellVolume_def, innerRadius_def, outerRadius_def]
  have hpi : 0 < 4 * Real.pi / 3 := by positivity
  have hR := g.earthRadius_pos
  have h1 := g.minAltitude_pos
  have h2 := g.maxAltitude_pos
  have hdiff :
      (g.earthRadius + g.maxAltitude) ^ 3 - (g.earthRadius + g.minAltitude) ^ 3 =
      (g.maxAltitude - g.minAltitude) *
        ((g.earthRadius + g.maxAltitude) ^ 2 +
          (g.earthRadius + g.maxAltitude) * (g.earthRadius + g.minAltitude) +
          (g.earthRadius + g.minAltitude) ^ 2) := by
    ring
  rw [hdiff]
  exact mul_pos hpi (mul_pos (sub_pos.mpr hlt) (by positivity))

/-- Since the visible shell $\Omega'$ lies inside the northern hemisphere
$z \ge R_{\mathrm{e}} > 0$, its volume is at most half the total shell volume $V$. -/
lemma visibleShellVolume_le_half_totalShellVolume :
    g.visibleShellVolume ≤ g.totalShellVolume / 2 := by
  rw [visibleShellVolume_eq, totalShellVolume_def, innerRadius_def, outerRadius_def]
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  have hR := g.earthRadius_pos
  have h1 := g.minAltitude_pos
  have h2 := g.maxAltitude_pos
  have hle := g.altitude_le
  have hsub :
      (4 * Real.pi / 3) * ((g.earthRadius + g.maxAltitude) ^ 3 -
          (g.earthRadius + g.minAltitude) ^ 3) / 2 -
        (Real.pi / 3) * (g.maxAltitude ^ 2 * (3 * g.earthRadius + 2 * g.maxAltitude) -
          g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude)) =
      Real.pi * g.earthRadius * (g.maxAltitude - g.minAltitude) *
        (2 * g.earthRadius + g.maxAltitude + g.minAltitude) := by
    ring
  have hnonneg :
      0 ≤ Real.pi * g.earthRadius * (g.maxAltitude - g.minAltitude) *
        (2 * g.earthRadius + g.maxAltitude + g.minAltitude) := by
    have : 0 ≤ g.maxAltitude - g.minAltitude := sub_nonneg.mpr hle
    positivity
  linarith

private lemma userPos_apply_two : g.userPos 2 = g.earthRadius := by
  rfl

private lemma norm_sq_userPos : ‖g.userPos‖ ^ 2 = g.earthRadius ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, userPos]

private lemma inner_userPos (p : EuclideanSpace ℝ (Fin 3)) :
    p 0 * g.userPos 0 + p 1 * g.userPos 1 + p 2 * g.userPos 2 = g.earthRadius * p 2 := by
  simp [userPos, mul_comm]

/-- Every point in the visible orbital shell $\Omega'$ has Euclidean distance to the terrestrial
user $(0, 0, R_{\mathrm{e}})$ within $[H_1, \tilde{H}_2]$. -/
lemma mem_visibleShellSet_dist_bounds {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ g.visibleShellSet) :
    g.minAltitude ≤ dist p g.userPos ∧ dist p g.userPos ≤ g.outerHorizonDist := by
  rcases hp with ⟨⟨hnorm_lo, hnorm_hi⟩, hz⟩
  have hdist_sq :
      dist p g.userPos ^ 2 = ‖p‖ ^ 2 - 2 * g.earthRadius * p 2 + g.earthRadius ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h0 : g.userPos 0 = 0 := by simp [userPos]
    have h1 : g.userPos 1 = 0 := by simp [userPos]
    have h2 : g.userPos 2 = g.earthRadius := by simp [userPos]
    rw [h0, h1, h2]
    ring
  refine ⟨?_, ?_⟩
  · have hlo' : g.earthRadius + g.minAltitude ≤ ‖p‖ := by
      rw [innerRadius_def] at hnorm_lo
      exact hnorm_lo
    have hp2_le : p 2 ≤ ‖p‖ := by
      have habs : |p 2| ≤ ‖p‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) p (2 : Fin 3)
      exact (le_abs_self (p 2)).trans habs
    have hdist2 : g.minAltitude ^ 2 ≤ dist p g.userPos ^ 2 := by
      rw [hdist_sq]
      nlinarith [g.earthRadius_pos, g.minAltitude_pos]
    nlinarith [g.minAltitude_pos, dist_nonneg (x := p) (y := g.userPos)]
  · have hhi' : ‖p‖ ≤ g.earthRadius + g.maxAltitude := by
      rw [outerRadius_def] at hnorm_hi
      exact hnorm_hi
    have hsq2 : ‖p‖ ^ 2 ≤ (g.earthRadius + g.maxAltitude) ^ 2 := by nlinarith [norm_nonneg p]
    have hdist2 : dist p g.userPos ^ 2 ≤ g.outerHorizonDist ^ 2 := by
      rw [hdist_sq, outerHorizonDist_sq]
      nlinarith [g.earthRadius_pos]
    nlinarith [g.outerHorizonDist_nonneg, dist_nonneg (x := p) (y := g.userPos)]

/-- Disproof showing that the expression printed in `System_Model_8_1`–`8_2` differs from the
actual spherical-cap volume whenever $R_{\mathrm{e}} > 0$ and $H_1 > 0$. -/
theorem source_capVolume_typo_ne :
    g.paperSourceCapVolumeTypo g.minAltitude ≠ g.sphericalCapVolume g.minAltitude := by
  have hpi : Real.pi / 3 ≠ 0 := by positivity
  have hH : g.minAltitude ≠ 0 := ne_of_gt g.minAltitude_pos
  have hR : 2 * g.earthRadius ≠ 0 := by linarith [g.earthRadius_pos]
  have h3 : 3 * g.earthRadius + 2 * g.minAltitude ≠ 0 := by
    linarith [g.earthRadius_pos, g.minAltitude_pos]
  intro heq
  have hdiff :
      g.paperSourceCapVolumeTypo g.minAltitude - g.sphericalCapVolume g.minAltitude =
        (Real.pi / 3) * g.minAltitude * (2 * g.earthRadius) *
          (3 * g.earthRadius + 2 * g.minAltitude) := by
    change (Real.pi / 3) * g.minAltitude * (2 * g.earthRadius + g.minAltitude) *
        (3 * g.earthRadius + 2 * g.minAltitude) -
      (Real.pi / 3) * g.minAltitude ^ 2 * (3 * g.earthRadius + 2 * g.minAltitude) = _
    ring
  rw [heq, sub_self] at hdiff
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hpi hH) hR) h3 hdiff.symm

end NetworkGeometry

/-! ### Holographic Metasurface & Channel Model (`System_Model_1`–`8`) -/

/-- Lorentzian-constrained reconfigurable metasurface element weight
$\beta_n^{(m)}(\phi) = \frac{\mathrm{i} + \mathrm{e}^{\mathrm{i}\phi}}{2}$ (`System_Model_1`). -/
noncomputable def lorentzianWeight (φ : ℝ) : ℂ :=
  (Complex.I + Complex.exp (Complex.I * (φ : ℂ))) / 2

lemma lorentzianWeight_def (φ : ℝ) :
    lorentzianWeight φ = (Complex.I + Complex.exp (Complex.I * (φ : ℂ))) / 2 := by rfl

/-- The Lorentzian weight lies on the circle in $\mathbb{C}$ centered at $\mathrm{i}/2$ of
radius $1/2$. -/
lemma norm_lorentzianWeight_sub_half_I (φ : ℝ) :
    ‖lorentzianWeight φ - Complex.I / 2‖ = 1 / 2 := by
  have hsub : lorentzianWeight φ - Complex.I / 2 =
      Complex.exp ((φ : ℂ) * Complex.I) / 2 := by
    rw [lorentzianWeight_def]
    ring_nf
  rw [hsub, norm_div, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- Every Lorentzian-constrained metasurface weight has modulus at most $1$. -/
lemma norm_lorentzianWeight_le_one (φ : ℝ) : ‖lorentzianWeight φ‖ ≤ 1 := by
  calc
    ‖lorentzianWeight φ‖ = ‖(lorentzianWeight φ - Complex.I / 2) + Complex.I / 2‖ := by
      ring_nf
    _ ≤ ‖lorentzianWeight φ - Complex.I / 2‖ + ‖Complex.I / 2‖ := norm_add_le _ _
    _ = 1 / 2 + 1 / 2 := by
      rw [norm_lorentzianWeight_sub_half_I, norm_div, Complex.norm_I]
      norm_num
    _ = 1 := by norm_num

/-- $2\pi$-periodicity of the Lorentzian metasurface weight. -/
lemma lorentzianWeight_periodic (φ : ℝ) :
    lorentzianWeight (φ + 2 * Real.pi) = lorentzianWeight φ := by
  rw [lorentzianWeight_def, lorentzianWeight_def]
  push_cast
  have hexp : Complex.exp (Complex.I * ((φ : ℂ) + 2 * (Real.pi : ℂ))) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
    have hmul : Complex.I * ((φ : ℂ) + 2 * (Real.pi : ℂ)) =
        Complex.I * (φ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by ring
    rw [hmul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Waveguide propagation phase response
$q_n^{(m)} = \mathrm{e}^{-\mathrm{i} \frac{2\pi}{\lambda} \xi_n^{(m)}}$ (`System_Model_2`). -/
noncomputable def waveguideResponse (wavelength pathLength : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((2 * Real.pi / wavelength * pathLength : ℝ) : ℂ))

lemma waveguideResponse_def (wavelength pathLength : ℝ) :
    waveguideResponse wavelength pathLength =
      Complex.exp (-Complex.I * ((2 * Real.pi / wavelength * pathLength : ℝ) : ℂ)) := by rfl

@[simp]
lemma norm_waveguideResponse (wavelength pathLength : ℝ) :
    ‖waveguideResponse wavelength pathLength‖ = 1 := by
  rw [waveguideResponse_def]
  have harg : -Complex.I * ((2 * Real.pi / wavelength * pathLength : ℝ) : ℂ) =
      ((-(2 * Real.pi / wavelength * pathLength) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Large-scale link attenuation
$\varrho_l = \varsigma \zeta (\frac{\lambda}{4\pi})^2 D_l^{-\alpha}$ (`System_Model_4`). -/
noncomputable def linkAttenuation
    (rainAtten antennaGain wavelength pathLossExp dist : ℝ) : ℝ :=
  rainAtten * antennaGain * (wavelength / (4 * Real.pi)) ^ 2 * dist ^ (-pathLossExp)

lemma linkAttenuation_def
    (rainAtten antennaGain wavelength pathLossExp dist : ℝ) :
    linkAttenuation rainAtten antennaGain wavelength pathLossExp dist =
      rainAtten * antennaGain * (wavelength / (4 * Real.pi)) ^ 2 *
        dist ^ (-pathLossExp) := by rfl

lemma linkAttenuation_pos {rainAtten antennaGain wavelength pathLossExp dist : ℝ}
    (h1 : 0 < rainAtten) (h2 : 0 < antennaGain) (h3 : 0 < wavelength) (h4 : 0 < dist) :
    0 < linkAttenuation rainAtten antennaGain wavelength pathLossExp dist := by
  rw [linkAttenuation_def]
  have hpi : 0 < wavelength / (4 * Real.pi) := by positivity
  have hpow : 0 < dist ^ (-pathLossExp) := Real.rpow_pos_of_pos h4 _
  positivity

/-- Individual term in the Shadowed-Rician channel power-gain CDF series (`System_Model_5`). -/
noncomputable def shadowedRicianCdfTerm (omega b0 upsilon x : ℝ) (i : ℕ) : ℝ :=
  ((ascPochhammer ℝ i).eval upsilon / ((i.factorial : ℝ) * Real.Gamma ((i : ℝ) + 1))) *
    (omega / (2 * b0 * upsilon + omega)) ^ i *
    TauCeti.lowerIncompleteGamma ((i : ℝ) + 1) (x / (2 * b0))

/-- Shadowed-Rician $\mathcal{SR}(\omega, b_0, \upsilon)$ channel power-gain CDF
$F_{|g|^2}(x)$ (`System_Model_5`). -/
noncomputable def shadowedRicianPowerCdf (omega b0 upsilon x : ℝ) : ℝ :=
  (2 * b0 / (2 * b0 * upsilon + omega)) ^ upsilon *
    ∑' i : ℕ, shadowedRicianCdfTerm omega b0 upsilon x i

lemma shadowedRicianPowerCdf_def (omega b0 upsilon x : ℝ) :
    shadowedRicianPowerCdf omega b0 upsilon x =
      (2 * b0 / (2 * b0 * upsilon + omega)) ^ upsilon *
        ∑' i : ℕ, shadowedRicianCdfTerm omega b0 upsilon x i := by rfl

lemma shadowedRicianCdfTerm_nonneg {omega b0 upsilon x : ℝ}
    (homega : 0 ≤ omega) (hb0 : 0 < b0) (hups : 0 < upsilon) (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ shadowedRicianCdfTerm omega b0 upsilon x i := by
  unfold shadowedRicianCdfTerm
  have hpoch : 0 ≤ (ascPochhammer ℝ i).eval upsilon :=
    le_of_lt (ascPochhammer_pos i upsilon hups)
  have hgam : 0 < Real.Gamma ((i : ℝ) + 1) := by
    refine Real.Gamma_pos_of_pos ?_
    positivity
  have hfac : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  have hratio : 0 ≤ omega / (2 * b0 * upsilon + omega) := by positivity
  have hX : 0 ≤ x / (2 * b0) := div_nonneg hx (by positivity)
  have hpg : 0 ≤ TauCeti.lowerIncompleteGamma ((i : ℝ) + 1) (x / (2 * b0)) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hX, intervalIntegral.integral_of_le hX]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht.1
    positivity
  positivity

/-- Every partial sum and total value of the Shadowed-Rician power-gain CDF is non-negative
for physically valid parameters $\omega \ge 0$, $b_0 > 0$, $\upsilon > 0$, and $x \ge 0$. -/
lemma shadowedRicianPowerCdf_nonneg {omega b0 upsilon x : ℝ}
    (homega : 0 ≤ omega) (hb0 : 0 < b0) (hups : 0 < upsilon) (hx : 0 ≤ x) :
    0 ≤ shadowedRicianPowerCdf omega b0 upsilon x := by
  rw [shadowedRicianPowerCdf_def]
  have hpref : 0 ≤ (2 * b0 / (2 * b0 * upsilon + omega)) ^ upsilon := by
    refine Real.rpow_nonneg ?_ _
    positivity
  exact mul_nonneg hpref (tsum_nonneg (shadowedRicianCdfTerm_nonneg homega hb0 hups hx))

/-- Mutual impedance matrix entry $\mathbf{Z}_{i_1, i_2}$ between metasurface elements
(`System_Model_7`–`8`). -/
noncomputable def mutualImpedanceEntry {K : ℕ}
    (zA wavelength dipoleLen : ℝ) (elemDist : Fin K → Fin K → ℝ) (i₁ i₂ : Fin K) : ℂ :=
  if i₁ = i₂ then
    (zA : ℂ)
  else
    let d := elemDist i₁ i₂
    let dTilde := Real.sqrt (d ^ 2 + dipoleLen ^ 2)
    let k := 2 * Real.pi / wavelength
    ((60 * Real.cosineIntegral (k * d) - 60 * Real.sineIntegral (k * d) -
      30 * Real.cosineIntegral (k * (dTilde + dipoleLen)) +
      30 * Real.sineIntegral (k * (dTilde + dipoleLen)) -
      30 * Real.cosineIntegral (k * (dTilde - dipoleLen)) +
      30 * Real.sineIntegral (k * (dTilde - dipoleLen)) : ℝ) : ℂ)

/-- Mutual impedance matrix $\mathbf{Z} \in \mathbb{C}^{K \times K}$ (`System_Model_7`–`8`). -/
noncomputable def mutualImpedanceMatrix {K : ℕ}
    (zA wavelength dipoleLen : ℝ) (elemDist : Fin K → Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of (mutualImpedanceEntry zA wavelength dipoleLen elemDist)

/-- Z-parameter mutual coupling matrix
$\mathbf{C} = (Z_A + Z_L)(\mathbf{Z} + Z_L \mathbf{I})^{-1}$ (`System_Model_6`). -/
noncomputable def mutualCouplingMatrix {K : ℕ}
    (zA zL : ℝ) (Z : Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  ((zA + zL : ℝ) : ℂ) • (Z + ((zL : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)))⁻¹

lemma mutualCouplingMatrix_def {K : ℕ}
    (zA zL : ℝ) (Z : Matrix (Fin K) (Fin K) ℂ) :
    mutualCouplingMatrix zA zL Z =
      ((zA + zL : ℝ) : ℂ) • (Z + ((zL : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)))⁻¹ := by rfl

end Papers.arxiv_2501_04164
