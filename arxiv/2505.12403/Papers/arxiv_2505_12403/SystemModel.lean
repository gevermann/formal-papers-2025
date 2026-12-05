module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilis K. Papanikolaou, Gui Zhou, Brikena
   Kaziu, Ata Khalili, Panagiotis D. Diamantoulakis, George K. Karagiannidis, Robert Schober,
   "Resolving the Double Near-Far Problem via Wireless Powered Pinching-Antenna Networks",
   arXiv:2505.12403 (v1), https://arxiv.org/abs/2505.12403v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wireless Powered Pinching-Antenna Network (WPPAN) System Model

Formalization of Sections II and III of `arXiv:2505.12403v1`:

1. **Three-dimensional Euclidean deployment geometry**:
   - `point3D`, `devicePos`, `InDeploymentArea`, `pinchingAntennaPos`, `InWaveguideSegment`, and
     `feedPointPos` in `EuclideanSpace ℝ (Fin 3)`.
   - Exact 3D Euclidean distance identities and the strict lower bound
     `d ≤ ‖devicePos x y - pinchingAntennaPos d xP‖` ensuring positive antenna-to-device distance
     whenever the waveguide height `d > 0`.
2. **Free-space LoS and dielectric waveguide propagation channels**:
   - Free-space constant `freeSpaceConst` ($\eta = c / (4\pi f_c)$) and guided wavelength
     `guidedWavelength` ($\lambda_g = \lambda / n_{\mathrm{eff}}$).
   - Free-space LoS channel vector `deviceLoSChannel` (`\label{eq:channel_device}`, Eq. (1)),
     in-waveguide attenuation and phase-shift vector `waveguideChannel`
     (`\label{eq:channel_waveguide}`, Eq. (2)), and composite Hadamard channel `totalChannel`
     ($\mathbf{h}_m = \mathbf{h}_{m,1} \odot \mathbf{h}_2$) with magnitude and attenuation laws.
3. **Harvest-then-transmit frame split and non-linear energy harvesting**:
   - Frame split predicate `IsValidFrameSplit` ($0 \le \tau_0 \le T$).
   - Non-linear logistic energy harvesting parameters `EHParams` (`IsValidEHParams`) and transfer
     function `harvestedPower` (`\label{eq: harvestingmodel}`, Eq. (3)), together with denominator
     positivity, zero-at-zero, strict positivity on `(0, ∞)`, saturation bound `< pMax`, strict
     monotonicity on `[0, ∞)`, and asymptotic limit `pMax` as input power tends to `∞`.
4. **Pinching-antenna activation, effective channel gain, harvested energy, and data rate**:
   - Binary activation vectors `IsBinaryActivation`, `IsActiveBinaryVector`, `subsetActivation`,
     `oneHotActivation`, and `IsOneHotActivation`, with characterization theorems linking active
     binary vectors to non-empty subsets of `Fin N` and one-hot vectors to single antennas.
   - Effective channel gain `effectiveChannelGain` (`\label{eq:channel_downlink}`, Eq. (4)),
     downlink/uplink channel reciprocity, received RF power `receivedRFPower` (Eq. (5)), slot
     harvested power `slotHarvestedPower`, total harvested energy `totalHarvestedEnergy`
     (`\label{eq:harvestedenergy}`, Eq. (6)), uplink transmit power `uplinkTransmitPower`,
     uplink SNR `uplinkSNR`, and user achievable data rate `userDataRate` (Eq. (7)).

## Main declarations

- `Papers.arxiv_2505_12403.point3D`
- `Papers.arxiv_2505_12403.devicePos`
- `Papers.arxiv_2505_12403.InDeploymentArea`
- `Papers.arxiv_2505_12403.pinchingAntennaPos`
- `Papers.arxiv_2505_12403.InWaveguideSegment`
- `Papers.arxiv_2505_12403.feedPointPos`
- `Papers.arxiv_2505_12403.norm_devicePos_sub_pinchingAntennaPos_pos`
- `Papers.arxiv_2505_12403.freeSpaceConst`
- `Papers.arxiv_2505_12403.guidedWavelength`
- `Papers.arxiv_2505_12403.deviceLoSChannelEntry`
- `Papers.arxiv_2505_12403.deviceLoSChannel`
- `Papers.arxiv_2505_12403.waveguideChannelEntry`
- `Papers.arxiv_2505_12403.waveguideChannel`
- `Papers.arxiv_2505_12403.hadamardProd`
- `Papers.arxiv_2505_12403.totalChannel`
- `Papers.arxiv_2505_12403.IsValidFrameSplit`
- `Papers.arxiv_2505_12403.EHParams`
- `Papers.arxiv_2505_12403.IsValidEHParams`
- `Papers.arxiv_2505_12403.harvestedPower`
- `Papers.arxiv_2505_12403.harvestedPower_strictMonoOn`
- `Papers.arxiv_2505_12403.tendsto_harvestedPower_atTop`
- `Papers.arxiv_2505_12403.IsBinaryActivation`
- `Papers.arxiv_2505_12403.IsActiveBinaryVector`
- `Papers.arxiv_2505_12403.subsetActivation`
- `Papers.arxiv_2505_12403.oneHotActivation`
- `Papers.arxiv_2505_12403.IsOneHotActivation`
- `Papers.arxiv_2505_12403.effectiveChannelGain`
- `Papers.arxiv_2505_12403.receivedRFPower`
- `Papers.arxiv_2505_12403.receivedRFPower_eq_inner_sq_div`
- `Papers.arxiv_2505_12403.slotHarvestedPower`
- `Papers.arxiv_2505_12403.totalHarvestedEnergy`
- `Papers.arxiv_2505_12403.uplinkTransmitPower`
- `Papers.arxiv_2505_12403.uplinkSNR`
- `Papers.arxiv_2505_12403.userDataRate`

## Source correspondence

- `arxiv.tex`, Section II-A (`\label{eq:channel_device}`, lines 108–133): `point3D`,
  `devicePos`, `InDeploymentArea`,
  `pinchingAntennaPos`, `feedPointPos`, `freeSpaceConst`, `guidedWavelength`, `deviceLoSChannel`,
  `waveguideChannel`, `hadamardProd`, `totalChannel`.
- `arxiv.tex`, Section II-B (lines 134–136): `IsValidFrameSplit`.
- `arxiv.tex`, Section II-C (`\label{eq: harvestingmodel}`,
  lines 137–145): `EHParams`, `IsValidEHParams`, `harvestedPower`, and analytical properties.
- `arxiv.tex`, Section III-A (`\label{eq:channel_downlink}`,
  lines 148–157): `IsBinaryActivation`, `IsActiveBinaryVector`, `subsetActivation`,
  `oneHotActivation`, `IsOneHotActivation`, `effectiveChannelGain`,
  `effectiveChannelGain_reciprocity`.
- `arxiv.tex`, Section III-B (`\label{eq:harvestedenergy}`,
  lines 158–170): `receivedRFPower`, `receivedRFPower_eq_inner_sq_div`, `slotHarvestedPower`,
  `totalHarvestedEnergy`.
- `arxiv.tex`, Section III-C (lines 172–179):
  `uplinkTransmitPower`, `uplinkSNR`, `userDataRate`.

## Formalization Notes

None in Sections II–III (see `Papers.arxiv_2505_12403.Concavity` and
`README.md#formalization-notes` for the
typographical exponent in Appendix A, Eq. (14)–(15)).
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2505_12403

/-! ### 1. Three-Dimensional Euclidean Deployment Geometry -/

section Geometry

/-- A point `(x, y, z)` in three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def point3D (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Unfolding identity for `point3D`. -/
lemma point3D_def (x y z : ℝ) :
    point3D x y z = WithLp.toLp 2 ![x, y, z] := rfl

@[simp, grind =]
lemma point3D_apply_zero (x y z : ℝ) : (point3D x y z).ofLp 0 = x := rfl

@[simp, grind =]
lemma point3D_apply_one (x y z : ℝ) : (point3D x y z).ofLp 1 = y := rfl

@[simp, grind =]
lemma point3D_apply_two (x y z : ℝ) : (point3D x y z).ofLp 2 = z := rfl

/-- Squared Euclidean distance between two 3D points `point3D x₁ y₁ z₁` and `point3D x₂ y₂ z₂`. -/
theorem norm_point3D_sub_sq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ‖point3D x₁ y₁ z₁ - point3D x₂ y₂ z₂‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, WithLp.ofLp_sub, Pi.sub_apply, point3D_apply_zero,
    point3D_apply_one, point3D_apply_two, Real.norm_eq_abs, sq_abs]

/-- Euclidean distance between two 3D points `point3D x₁ y₁ z₁` and `point3D x₂ y₂ z₂`. -/
theorem norm_point3D_sub_eq_sqrt (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ‖point3D x₁ y₁ z₁ - point3D x₂ y₂ z₂‖ =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_point3D_sub_sq]

/-- Position $\boldsymbol{\psi}_m = (x_m, y_m, 0)$ of a device lying in the horizontal $x$-$y$
plane. -/
noncomputable def devicePos (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point3D x y 0

/-- Unfolding identity for `devicePos`. -/
lemma devicePos_def (x y : ℝ) : devicePos x y = point3D x y 0 := rfl

/-- Rectangular device deployment region $[-D_x/2, D_x/2] \times [-D_y/2, D_y/2]$ in the
$x$-$y$ plane. -/
def InDeploymentArea (Dx Dy x y : ℝ) : Prop :=
  -Dx / 2 ≤ x ∧ x ≤ Dx / 2 ∧ -Dy / 2 ≤ y ∧ y ≤ Dy / 2

/-- Unfolding identity for `InDeploymentArea`. -/
lemma inDeploymentArea_def (Dx Dy x y : ℝ) :
    InDeploymentArea Dx Dy x y =
      (-Dx / 2 ≤ x ∧ x ≤ Dx / 2 ∧ -Dy / 2 ≤ y ∧ y ≤ Dy / 2) := rfl

@[simp, grind =]
lemma inDeploymentArea_iff (Dx Dy x y : ℝ) :
    InDeploymentArea Dx Dy x y ↔
      -Dx / 2 ≤ x ∧ x ≤ Dx / 2 ∧ -Dy / 2 ≤ y ∧ y ≤ Dy / 2 := Iff.rfl

/-- Position $\boldsymbol{\psi}_P^n = (x_P^n, 0, d)$ of a pinching antenna on the dielectric
waveguide installed at height $d$ along $y = 0$. -/
noncomputable def pinchingAntennaPos (d xP : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point3D xP 0 d

/-- Unfolding identity for `pinchingAntennaPos`. -/
lemma pinchingAntennaPos_def (d xP : ℝ) :
    pinchingAntennaPos d xP = point3D xP 0 d := rfl

/-- Predicate stating that a pinching antenna's $x$-coordinate $x_P$ lies on the waveguide segment
$[-D_x/2, D_x/2]$. -/
def InWaveguideSegment (Dx xP : ℝ) : Prop :=
  -Dx / 2 ≤ xP ∧ xP ≤ Dx / 2

/-- Unfolding identity for `InWaveguideSegment`. -/
lemma inWaveguideSegment_def (Dx xP : ℝ) :
    InWaveguideSegment Dx xP = (-Dx / 2 ≤ xP ∧ xP ≤ Dx / 2) := rfl

@[simp, grind =]
lemma inWaveguideSegment_iff (Dx xP : ℝ) :
    InWaveguideSegment Dx xP ↔ -Dx / 2 ≤ xP ∧ xP ≤ Dx / 2 := Iff.rfl

/-- Position $\boldsymbol{\psi}_P^0 = (-D_x/2, 0, d)$ of the waveguide feed point connected to the
base station at $x_{\mathrm{start}} = -D_x/2$. -/
noncomputable def feedPointPos (Dx d : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point3D (-Dx / 2) 0 d

/-- Unfolding identity for `feedPointPos`. -/
lemma feedPointPos_def (Dx d : ℝ) :
    feedPointPos Dx d = point3D (-Dx / 2) 0 d := rfl

/-- Squared Euclidean distance between a device at $(x, y, 0)$ and a pinching antenna at
$(x_P, 0, d)$. -/
@[simp, grind =]
theorem norm_devicePos_sub_pinchingAntennaPos_sq (x y d xP : ℝ) :
    ‖devicePos x y - pinchingAntennaPos d xP‖ ^ 2 =
      (x - xP) ^ 2 + y ^ 2 + d ^ 2 := by
  rw [devicePos_def, pinchingAntennaPos_def, norm_point3D_sub_sq]
  ring

/-- Euclidean distance between a device at $(x, y, 0)$ and a pinching antenna at $(x_P, 0, d)$. -/
theorem norm_devicePos_sub_pinchingAntennaPos_eq_sqrt (x y d xP : ℝ) :
    ‖devicePos x y - pinchingAntennaPos d xP‖ =
      Real.sqrt ((x - xP) ^ 2 + y ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_devicePos_sub_pinchingAntennaPos_sq]

/-- The 3D distance between any device in the $x$-$y$ plane and any pinching antenna at waveguide
height $d \ge 0$ is at least $d$. -/
theorem le_norm_devicePos_sub_pinchingAntennaPos {d : ℝ} (hd : 0 ≤ d) (x y xP : ℝ) :
    d ≤ ‖devicePos x y - pinchingAntennaPos d xP‖ := by
  calc
    d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd).symm
    _ ≤ Real.sqrt ((x - xP) ^ 2 + y ^ 2 + d ^ 2) := by
      apply Real.sqrt_le_sqrt
      have h1 : 0 ≤ (x - xP) ^ 2 := sq_nonneg (x - xP)
      have h2 : 0 ≤ y ^ 2 := sq_nonneg y
      linarith
    _ = ‖devicePos x y - pinchingAntennaPos d xP‖ :=
      (norm_devicePos_sub_pinchingAntennaPos_eq_sqrt x y d xP).symm

/-- Whenever the waveguide height $d > 0$, the distance
$\|\boldsymbol{\psi}_m - \boldsymbol{\psi}_P^n\|$ between any device and any pinching antenna is
strictly positive. -/
theorem norm_devicePos_sub_pinchingAntennaPos_pos {d : ℝ} (hd : 0 < d) (x y xP : ℝ) :
    0 < ‖devicePos x y - pinchingAntennaPos d xP‖ :=
  lt_of_lt_of_le hd (le_norm_devicePos_sub_pinchingAntennaPos hd.le x y xP)

/-- Euclidean distance along the waveguide from the feed point $(-D_x/2, 0, d)$ to a pinching
antenna at $(x_P, 0, d)$. -/
@[simp, grind =]
theorem norm_feedPointPos_sub_pinchingAntennaPos (Dx d xP : ℝ) :
    ‖feedPointPos Dx d - pinchingAntennaPos d xP‖ = |xP + Dx / 2| := by
  rw [feedPointPos_def, pinchingAntennaPos_def, norm_point3D_sub_eq_sqrt]
  have h : (-Dx / 2 - xP) ^ 2 + (0 - 0) ^ 2 + (d - d) ^ 2 = (xP + Dx / 2) ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- For a pinching antenna on the waveguide segment $[-D_x/2, D_x/2]$, the propagation distance from
the feed point $(-D_x/2, 0, d)$ equals $x_P + D_x/2$. -/
theorem norm_feedPointPos_sub_pinchingAntennaPos_of_mem {Dx xP : ℝ}
    (hxP : InWaveguideSegment Dx xP) (d : ℝ) :
    ‖feedPointPos Dx d - pinchingAntennaPos d xP‖ = xP + Dx / 2 := by
  rw [norm_feedPointPos_sub_pinchingAntennaPos, abs_of_nonneg (by linarith [hxP.1])]

end Geometry

/-! ### 2. Free-Space LoS and Waveguide Propagation Channels -/

section Channels

/-- The free-space path-loss constant $\eta = \frac{c}{4\pi f_c}$, where $c$ is the speed of light
and $f_c$ is the carrier frequency. -/
noncomputable def freeSpaceConst (c fc : ℝ) : ℝ :=
  c / (4 * Real.pi * fc)

/-- Unfolding identity for `freeSpaceConst`. -/
lemma freeSpaceConst_def (c fc : ℝ) :
    freeSpaceConst c fc = c / (4 * Real.pi * fc) := rfl

/-- Positivity of the free-space constant $\eta = c / (4\pi f_c)$ for $c > 0$ and $f_c > 0$. -/
theorem freeSpaceConst_pos {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) :
    0 < freeSpaceConst c fc := by
  rw [freeSpaceConst_def]
  positivity

/-- The guided wavelength $\lambda_g = \lambda / n_{\mathrm{eff}}$ in the dielectric waveguide with
effective refractive index $n_{\mathrm{eff}}$. -/
noncomputable def guidedWavelength (lam neff : ℝ) : ℝ :=
  lam / neff

/-- Unfolding identity for `guidedWavelength`. -/
lemma guidedWavelength_def (lam neff : ℝ) :
    guidedWavelength lam neff = lam / neff := rfl

/-- Positivity of the guided wavelength $\lambda_g = \lambda / n_{\mathrm{eff}}$ for $\lambda > 0$
and $n_{\mathrm{eff}} > 0$. -/
theorem guidedWavelength_pos {lam neff : ℝ} (hlam : 0 < lam) (hneff : 0 < neff) :
    0 < guidedWavelength lam neff :=
  div_pos hlam hneff

/-- Single entry of the free-space LoS channel vector `\label{eq:channel_device}` (Eq. (1)):
$\frac{\eta e^{-j \frac{2\pi}{\lambda} \|\boldsymbol{\psi}_m - \boldsymbol{\psi}_P^n\|}}
{\|\boldsymbol{\psi}_m - \boldsymbol{\psi}_P^n\|}$. -/
noncomputable def deviceLoSChannelEntry (eta lam : ℝ)
    (psiM psiPn : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((eta : ℂ) * Complex.exp (-Complex.I * ((2 * Real.pi / lam) * ‖psiM - psiPn‖ : ℝ))) /
    (‖psiM - psiPn‖ : ℂ)

/-- Unfolding identity for `deviceLoSChannelEntry`. -/
lemma deviceLoSChannelEntry_def (eta lam : ℝ)
    (psiM psiPn : EuclideanSpace ℝ (Fin 3)) :
    deviceLoSChannelEntry eta lam psiM psiPn =
      ((eta : ℂ) * Complex.exp (-Complex.I * ((2 * Real.pi / lam) * ‖psiM - psiPn‖ : ℝ))) /
        (‖psiM - psiPn‖ : ℂ) := rfl

/-- Free-space LoS channel vector $\mathbf{h}_{m,1} \in \mathbb{C}^N$ between device $m$ at
`psiM` and the $N$ pinching antennas at `psiP` (`\label{eq:channel_device}`, Eq. (1)). -/
noncomputable def deviceLoSChannel {N : ℕ} (eta lam : ℝ)
    (psiM : EuclideanSpace ℝ (Fin 3)) (psiP : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Fin N → ℂ :=
  fun n ↦ deviceLoSChannelEntry eta lam psiM (psiP n)

/-- Unfolding identity for `deviceLoSChannel`. -/
lemma deviceLoSChannel_def {N : ℕ} (eta lam : ℝ)
    (psiM : EuclideanSpace ℝ (Fin 3)) (psiP : Fin N → EuclideanSpace ℝ (Fin 3)) :
    deviceLoSChannel eta lam psiM psiP =
      fun n ↦ deviceLoSChannelEntry eta lam psiM (psiP n) := rfl

@[simp, grind =]
lemma deviceLoSChannel_apply {N : ℕ} (eta lam : ℝ)
    (psiM : EuclideanSpace ℝ (Fin 3)) (psiP : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    deviceLoSChannel eta lam psiM psiP n =
      deviceLoSChannelEntry eta lam psiM (psiP n) := rfl

private lemma norm_exp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Magnitude of a free-space LoS channel entry:
$\|h_{m,1,n}\| = \frac{|\eta|}{\|\boldsymbol{\psi}_m - \boldsymbol{\psi}_P^n\|}$. -/
@[simp, grind =]
theorem norm_deviceLoSChannelEntry (eta lam : ℝ)
    (psiM psiPn : EuclideanSpace ℝ (Fin 3)) :
    ‖deviceLoSChannelEntry eta lam psiM psiPn‖ = |eta| / ‖psiM - psiPn‖ := by
  rw [deviceLoSChannelEntry_def, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_exp_neg_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

/-- For $\eta \ge 0$,
$\|h_{m,1,n}\| = \frac{\eta}{\|\boldsymbol{\psi}_m - \boldsymbol{\psi}_P^n\|}$. -/
theorem norm_deviceLoSChannelEntry_of_nonneg {eta : ℝ} (heta : 0 ≤ eta) (lam : ℝ)
    (psiM psiPn : EuclideanSpace ℝ (Fin 3)) :
    ‖deviceLoSChannelEntry eta lam psiM psiPn‖ = eta / ‖psiM - psiPn‖ := by
  rw [norm_deviceLoSChannelEntry, abs_of_nonneg heta]

/-- Single entry $10^{-\frac{\kappa \|\boldsymbol{\psi}_P^0 - \boldsymbol{\psi}_P^n\|}{20}}
e^{-j \frac{2\pi}{\lambda_g} \|\boldsymbol{\psi}_P^0 - \boldsymbol{\psi}_P^n\|}$ of the in-waveguide
channel vector `\label{eq:channel_waveguide}` (Eq. (2)). -/
noncomputable def waveguideChannelEntry (kappa lamG : ℝ)
    (psiP0 psiPn : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (((10 : ℝ) ^ (-(kappa * ‖psiP0 - psiPn‖ / 20)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi / lamG) * ‖psiP0 - psiPn‖ : ℝ))

/-- Unfolding identity for `waveguideChannelEntry`. -/
lemma waveguideChannelEntry_def (kappa lamG : ℝ)
    (psiP0 psiPn : EuclideanSpace ℝ (Fin 3)) :
    waveguideChannelEntry kappa lamG psiP0 psiPn =
      (((10 : ℝ) ^ (-(kappa * ‖psiP0 - psiPn‖ / 20)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi / lamG) * ‖psiP0 - psiPn‖ : ℝ)) := rfl

/-- In-waveguide propagation vector $\mathbf{h}_2 \in \mathbb{C}^N$ from the feed point `psiP0` to
the $N$ pinching antennas `psiP` (`\label{eq:channel_waveguide}`, Eq. (2)). -/
noncomputable def waveguideChannel {N : ℕ} (kappa lamG : ℝ)
    (psiP0 : EuclideanSpace ℝ (Fin 3)) (psiP : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Fin N → ℂ :=
  fun n ↦ waveguideChannelEntry kappa lamG psiP0 (psiP n)

/-- Unfolding identity for `waveguideChannel`. -/
lemma waveguideChannel_def {N : ℕ} (kappa lamG : ℝ)
    (psiP0 : EuclideanSpace ℝ (Fin 3)) (psiP : Fin N → EuclideanSpace ℝ (Fin 3)) :
    waveguideChannel kappa lamG psiP0 psiP =
      fun n ↦ waveguideChannelEntry kappa lamG psiP0 (psiP n) := rfl

@[simp, grind =]
lemma waveguideChannel_apply {N : ℕ} (kappa lamG : ℝ)
    (psiP0 : EuclideanSpace ℝ (Fin 3)) (psiP : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    waveguideChannel kappa lamG psiP0 psiP n =
      waveguideChannelEntry kappa lamG psiP0 (psiP n) := rfl

/-- Magnitude of an in-waveguide channel entry:
$\|h_{2,n}\| = 10^{-\frac{\kappa \|\boldsymbol{\psi}_P^0 - \boldsymbol{\psi}_P^n\|}{20}}$. -/
@[simp, grind =]
theorem norm_waveguideChannelEntry (kappa lamG : ℝ)
    (psiP0 psiPn : EuclideanSpace ℝ (Fin 3)) :
    ‖waveguideChannelEntry kappa lamG psiP0 psiPn‖ =
      (10 : ℝ) ^ (-(kappa * ‖psiP0 - psiPn‖ / 20)) := by
  rw [waveguideChannelEntry_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _), norm_exp_neg_I_mul_ofReal, mul_one]

/-- In a lossless waveguide ($\kappa = 0$), every waveguide channel entry has unit magnitude
$\|h_{2,n}\| = 1$. -/
theorem norm_waveguideChannelEntry_zero_kappa (lamG : ℝ)
    (psiP0 psiPn : EuclideanSpace ℝ (Fin 3)) :
    ‖waveguideChannelEntry 0 lamG psiP0 psiPn‖ = 1 := by
  rw [norm_waveguideChannelEntry]
  simp

/-- For nonnegative attenuation $\kappa \ge 0$, waveguide attenuation reduces signal amplitude:
$0 < \|h_{2,n}\| \le 1$. -/
theorem norm_waveguideChannelEntry_le_one {kappa : ℝ} (hkappa : 0 ≤ kappa) (lamG : ℝ)
    (psiP0 psiPn : EuclideanSpace ℝ (Fin 3)) :
    ‖waveguideChannelEntry kappa lamG psiP0 psiPn‖ ≤ 1 := by
  rw [norm_waveguideChannelEntry]
  have hneg : -(kappa * ‖psiP0 - psiPn‖ / 20) ≤ 0 := by
    have : 0 ≤ kappa * ‖psiP0 - psiPn‖ / 20 := by positivity
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hneg

/-- Waveguide channel amplitude is monotonically non-increasing in the waveguide attenuation factor
$\kappa$. -/
theorem norm_waveguideChannelEntry_antitone_kappa {kappa₁ kappa₂ : ℝ} (hk : kappa₁ ≤ kappa₂)
    (lamG : ℝ) (psiP0 psiPn : EuclideanSpace ℝ (Fin 3)) :
    ‖waveguideChannelEntry kappa₂ lamG psiP0 psiPn‖ ≤
      ‖waveguideChannelEntry kappa₁ lamG psiP0 psiPn‖ := by
  rw [norm_waveguideChannelEntry, norm_waveguideChannelEntry]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hdist : 0 ≤ ‖psiP0 - psiPn‖ := norm_nonneg _
  have hmul : kappa₁ * ‖psiP0 - psiPn‖ ≤ kappa₂ * ‖psiP0 - psiPn‖ :=
    mul_le_mul_of_nonneg_right hk hdist
  linarith

/-- Hadamard (elementwise) product $\mathbf{u} \odot \mathbf{v}$ of two complex vectors in
$\mathbb{C}^N$. -/
def hadamardProd {N : ℕ} (u v : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ u n * v n

/-- Unfolding identity for `hadamardProd`. -/
lemma hadamardProd_def {N : ℕ} (u v : Fin N → ℂ) :
    hadamardProd u v = fun n ↦ u n * v n := rfl

@[simp, grind =]
lemma hadamardProd_apply {N : ℕ} (u v : Fin N → ℂ) (n : Fin N) :
    hadamardProd u v n = u n * v n := rfl

/-- Total composite channel vector
$\mathbf{h}_m = \mathbf{h}_{m,1} \odot \mathbf{h}_2 \in \mathbb{C}^N$ between device $m$ and the
$N$ pinching antennas (`arxiv.tex:132`). -/
noncomputable def totalChannel {N : ℕ} (eta lam kappa lamG : ℝ)
    (psiM psiP0 : EuclideanSpace ℝ (Fin 3)) (psiP : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Fin N → ℂ :=
  hadamardProd (deviceLoSChannel eta lam psiM psiP) (waveguideChannel kappa lamG psiP0 psiP)

/-- Unfolding identity for `totalChannel`. -/
lemma totalChannel_def {N : ℕ} (eta lam kappa lamG : ℝ)
    (psiM psiP0 : EuclideanSpace ℝ (Fin 3)) (psiP : Fin N → EuclideanSpace ℝ (Fin 3)) :
    totalChannel eta lam kappa lamG psiM psiP0 psiP =
      hadamardProd (deviceLoSChannel eta lam psiM psiP)
        (waveguideChannel kappa lamG psiP0 psiP) := rfl

@[simp, grind =]
lemma totalChannel_apply {N : ℕ} (eta lam kappa lamG : ℝ)
    (psiM psiP0 : EuclideanSpace ℝ (Fin 3)) (psiP : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    totalChannel eta lam kappa lamG psiM psiP0 psiP n =
      deviceLoSChannelEntry eta lam psiM (psiP n) *
        waveguideChannelEntry kappa lamG psiP0 (psiP n) := rfl

/-- Closed-form magnitude of the $n$-th composite channel coefficient $h_{m,n}$:
$\|h_{m,n}\| =
\frac{|\eta| \cdot 10^{-\kappa \|\boldsymbol{\psi}_P^0 - \boldsymbol{\psi}_P^n\| / 20}}
{\|\boldsymbol{\psi}_m - \boldsymbol{\psi}_P^n\|}$. -/
theorem norm_totalChannel_apply {N : ℕ} (eta lam kappa lamG : ℝ)
    (psiM psiP0 : EuclideanSpace ℝ (Fin 3)) (psiP : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    ‖totalChannel eta lam kappa lamG psiM psiP0 psiP n‖ =
      (|eta| / ‖psiM - psiP n‖) * (10 : ℝ) ^ (-(kappa * ‖psiP0 - psiP n‖ / 20)) := by
  rw [totalChannel_apply, norm_mul, norm_deviceLoSChannelEntry, norm_waveguideChannelEntry]

end Channels

/-! ### 3. Network Protocol and Non-Linear Energy Harvesting Model -/

section EnergyHarvesting

/-- Validity of the harvest-then-transmit frame duration split $0 \le \tau_0 \le T$
(`arxiv.tex:135`). -/
def IsValidFrameSplit (T tau0 : ℝ) : Prop :=
  0 ≤ tau0 ∧ tau0 ≤ T

/-- Unfolding identity for `IsValidFrameSplit`. -/
lemma isValidFrameSplit_def (T tau0 : ℝ) :
    IsValidFrameSplit T tau0 = (0 ≤ tau0 ∧ tau0 ≤ T) := rfl

@[simp, grind =]
lemma isValidFrameSplit_iff (T tau0 : ℝ) :
    IsValidFrameSplit T tau0 ↔ 0 ≤ tau0 ∧ tau0 ≤ T := Iff.rfl

/-- Physical hardware parameters $(P_{\mathrm{EH,max}}, a_{\mathrm{EH}}, b_{\mathrm{EH}})$ of the
non-linear RF energy harvesting circuit (`\label{eq: harvestingmodel}`, Eq. (3)). -/
@[ext]
structure EHParams where
  /-- Maximum harvestable power $P_{\mathrm{EH,max}}$ at saturation. -/
  pMax : ℝ
  /-- Non-linear circuit sensitivity parameter $a_{\mathrm{EH}}$. -/
  a : ℝ
  /-- Non-linear circuit turn-on threshold parameter $b_{\mathrm{EH}}$. -/
  b : ℝ

/-- Positivity condition $P_{\mathrm{EH,max}} > 0$, $a_{\mathrm{EH}} > 0$, $b_{\mathrm{EH}} > 0$
for physical energy harvesting hardware parameters. -/
def IsValidEHParams (p : EHParams) : Prop :=
  0 < p.pMax ∧ 0 < p.a ∧ 0 < p.b

/-- Unfolding identity for `IsValidEHParams`. -/
lemma isValidEHParams_def (p : EHParams) :
    IsValidEHParams p = (0 < p.pMax ∧ 0 < p.a ∧ 0 < p.b) := rfl

@[simp, grind =]
lemma isValidEHParams_iff (p : EHParams) :
    IsValidEHParams p ↔ 0 < p.pMax ∧ 0 < p.a ∧ 0 < p.b := Iff.rfl

/-- Non-linear energy harvesting transfer function (`\label{eq: harvestingmodel}`, Eq. (3)):
$$\Phi_{\mathrm{EH}}(P) = P_{\mathrm{EH,max}} \frac{1 - e^{-a_{\mathrm{EH}} P}}
{1 + e^{-a_{\mathrm{EH}}(P - b_{\mathrm{EH}})}}.$$ -/
noncomputable def harvestedPower (p : EHParams) (P : ℝ) : ℝ :=
  p.pMax * ((1 - Real.exp (-p.a * P)) / (1 + Real.exp (-p.a * (P - p.b))))

/-- Unfolding identity for `harvestedPower`. -/
lemma harvestedPower_def (p : EHParams) (P : ℝ) :
    harvestedPower p P =
      p.pMax * ((1 - Real.exp (-p.a * P)) / (1 + Real.exp (-p.a * (P - p.b)))) := rfl

/-- The denominator $1 + e^{-a_{\mathrm{EH}}(P - b_{\mathrm{EH}})}$ in Eq. (3) is strictly greater
than $1$ for all $P \in \mathbb{R}$. -/
theorem one_lt_harvestedPower_denom (p : EHParams) (P : ℝ) :
    1 < 1 + Real.exp (-p.a * (P - p.b)) := by
  linarith [Real.exp_pos (-p.a * (P - p.b))]

/-- The denominator $1 + e^{-a_{\mathrm{EH}}(P - b_{\mathrm{EH}})}$ in Eq. (3) is strictly positive
for all $P \in \mathbb{R}$. -/
theorem harvestedPower_denom_pos (p : EHParams) (P : ℝ) :
    0 < 1 + Real.exp (-p.a * (P - p.b)) :=
  lt_trans zero_lt_one (one_lt_harvestedPower_denom p P)

/-- At zero received RF power ($P = 0$), the harvested power vanishes:
$\Phi_{\mathrm{EH}}(0) = 0$. -/
@[simp, grind =]
theorem harvestedPower_zero (p : EHParams) :
    harvestedPower p 0 = 0 := by
  rw [harvestedPower_def]
  simp

/-- For $P_{\mathrm{EH,max}} \ge 0$, $a_{\mathrm{EH}} \ge 0$, and $P \ge 0$, the harvested power is
nonnegative: $\Phi_{\mathrm{EH}}(P) \ge 0$. -/
theorem harvestedPower_nonneg {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ harvestedPower p P := by
  rw [harvestedPower_def]
  have hexp : Real.exp (-p.a * P) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ p.a * P := mul_nonneg ha hP
    linarith
  have hnum : 0 ≤ 1 - Real.exp (-p.a * P) := sub_nonneg.mpr hexp
  have hden : 0 < 1 + Real.exp (-p.a * (P - p.b)) := harvestedPower_denom_pos p P
  exact mul_nonneg hpMax (div_nonneg hnum hden.le)

/-- For valid hardware parameters and strictly positive input RF power $P > 0$, the harvested power
is strictly positive: $\Phi_{\mathrm{EH}}(P) > 0$. -/
theorem harvestedPower_pos {p : EHParams} (hp : IsValidEHParams p) {P : ℝ} (hP : 0 < P) :
    0 < harvestedPower p P := by
  rw [harvestedPower_def]
  have hexp : Real.exp (-p.a * P) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < p.a * P := mul_pos hp.2.1 hP
    linarith
  have hnum : 0 < 1 - Real.exp (-p.a * P) := sub_pos.mpr hexp
  have hden : 0 < 1 + Real.exp (-p.a * (P - p.b)) := harvestedPower_denom_pos p P
  exact mul_pos hp.1 (div_pos hnum hden)

/-- Saturation upper bound: for valid hardware parameters and $P \ge 0$,
$\Phi_{\mathrm{EH}}(P) < P_{\mathrm{EH,max}}$. -/
theorem harvestedPower_lt_pMax {p : EHParams} (hp : IsValidEHParams p) :
    ∀ P : ℝ, harvestedPower p P < p.pMax := by
  intro P
  rw [harvestedPower_def]
  have hnum : 1 - Real.exp (-p.a * P) < 1 := by linarith [Real.exp_pos (-p.a * P)]
  have hden : 1 < 1 + Real.exp (-p.a * (P - p.b)) := one_lt_harvestedPower_denom p P
  have hden_pos : 0 < 1 + Real.exp (-p.a * (P - p.b)) := harvestedPower_denom_pos p P
  have hdiv : (1 - Real.exp (-p.a * P)) / (1 + Real.exp (-p.a * (P - p.b))) < 1 := by
    rw [div_lt_iff₀ hden_pos]
    linarith
  calc
    p.pMax * ((1 - Real.exp (-p.a * P)) / (1 + Real.exp (-p.a * (P - p.b))))
      < p.pMax * 1 := mul_lt_mul_of_pos_left hdiv hp.1
    _ = p.pMax := mul_one p.pMax

/-- Strict monotonicity of the non-linear energy harvesting transfer function $\Phi_{\mathrm{EH}}$
on $[0, \infty)$ for valid hardware parameters. -/
theorem harvestedPower_strictMonoOn {p : EHParams} (hp : IsValidEHParams p) :
    StrictMonoOn (harvestedPower p) (Set.Ici 0) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  simp only [Set.mem_Ici] at hP₁ hP₂
  rw [harvestedPower_def, harvestedPower_def]
  apply mul_lt_mul_of_pos_left _ hp.1
  have hexp1 : Real.exp (-p.a * P₂) < Real.exp (-p.a * P₁) := by
    apply Real.exp_lt_exp.mpr
    have : p.a * P₁ < p.a * P₂ := mul_lt_mul_of_pos_left hlt hp.2.1
    linarith
  have hnum_lt : 1 - Real.exp (-p.a * P₁) < 1 - Real.exp (-p.a * P₂) := by linarith
  have hnum2_pos : 0 < 1 - Real.exp (-p.a * P₂) := by
    have : Real.exp (-p.a * P₂) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < p.a * P₂ := mul_pos hp.2.1 (lt_of_le_of_lt hP₁ hlt)
      linarith
    linarith
  have hden_lt : 1 + Real.exp (-p.a * (P₂ - p.b)) < 1 + Real.exp (-p.a * (P₁ - p.b)) := by
    have : Real.exp (-p.a * (P₂ - p.b)) < Real.exp (-p.a * (P₁ - p.b)) := by
      apply Real.exp_lt_exp.mpr
      have : p.a * (P₁ - p.b) < p.a * (P₂ - p.b) :=
        mul_lt_mul_of_pos_left (sub_lt_sub_right hlt p.b) hp.2.1
      linarith
    linarith
  have hden1_pos : 0 < 1 + Real.exp (-p.a * (P₁ - p.b)) := harvestedPower_denom_pos p P₁
  have hden2_pos : 0 < 1 + Real.exp (-p.a * (P₂ - p.b)) := harvestedPower_denom_pos p P₂
  calc
    (1 - Real.exp (-p.a * P₁)) / (1 + Real.exp (-p.a * (P₁ - p.b)))
      < (1 - Real.exp (-p.a * P₂)) / (1 + Real.exp (-p.a * (P₁ - p.b))) :=
        div_lt_div_of_pos_right hnum_lt hden1_pos
    _ < (1 - Real.exp (-p.a * P₂)) / (1 + Real.exp (-p.a * (P₂ - p.b))) :=
        div_lt_div_of_pos_left hnum2_pos hden2_pos hden_lt

/-- Monotonicity of $\Phi_{\mathrm{EH}}$ on $[0, \infty)$ for valid hardware parameters. -/
theorem harvestedPower_monoOn {p : EHParams} (hp : IsValidEHParams p) :
    MonotoneOn (harvestedPower p) (Set.Ici 0) :=
  (harvestedPower_strictMonoOn hp).monotoneOn

/-- Asymptotic saturation of the non-linear energy harvesting model: as $P \to \infty$,
$\Phi_{\mathrm{EH}}(P) \to P_{\mathrm{EH,max}}$. -/
theorem tendsto_harvestedPower_atTop {p : EHParams} (ha : 0 < p.a) :
    Tendsto (harvestedPower p) atTop (𝓝 p.pMax) := by
  have h1 : Tendsto (fun P : ℝ ↦ -p.a * P) atTop atBot := by
    have hmul : Tendsto (fun P : ℝ ↦ p.a * P) atTop atTop :=
      Tendsto.const_mul_atTop ha tendsto_id
    exact (tendsto_neg_atTop_atBot.comp hmul).congr (fun P ↦ by dsimp; ring)
  have h2 : Tendsto (fun P : ℝ ↦ -p.a * (P - p.b)) atTop atBot := by
    have hsub : Tendsto (fun P : ℝ ↦ P - p.b) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-p.b) tendsto_id
    have hmul : Tendsto (fun P : ℝ ↦ p.a * (P - p.b)) atTop atTop :=
      Tendsto.const_mul_atTop ha hsub
    exact (tendsto_neg_atTop_atBot.comp hmul).congr (fun P ↦ by dsimp; ring)
  have hexp1 : Tendsto (fun P : ℝ ↦ Real.exp (-p.a * P)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  have hexp2 : Tendsto (fun P : ℝ ↦ Real.exp (-p.a * (P - p.b))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2
  have hnum : Tendsto (fun P : ℝ ↦ 1 - Real.exp (-p.a * P)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp1
  have hden : Tendsto (fun P : ℝ ↦ 1 + Real.exp (-p.a * (P - p.b))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp2
  have hdiv :
      Tendsto (fun P : ℝ ↦ (1 - Real.exp (-p.a * P)) / (1 + Real.exp (-p.a * (P - p.b))))
        atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    hnum.div hden (by norm_num)
  have htot :
      Tendsto (fun P : ℝ ↦
        p.pMax * ((1 - Real.exp (-p.a * P)) / (1 + Real.exp (-p.a * (P - p.b)))))
        atTop (𝓝 (p.pMax * ((1 - 0) / (1 + 0)))) :=
    tendsto_const_nhds.mul hdiv
  have hlim : p.pMax * ((1 - 0) / (1 + 0)) = p.pMax := by ring
  rw [hlim] at htot
  exact htot

end EnergyHarvesting

/-! ### 4. Pinching-Antenna Activation, Effective Channel Gain, and Achievable Data Rate -/

section ActivationAndRates

/-- A binary pinching-antenna activation vector $\mathbf{b} \in \{0, 1\}^N$. -/
def IsBinaryActivation {N : ℕ} (b : Fin N → ℝ) : Prop :=
  ∀ n : Fin N, b n = 0 ∨ b n = 1

/-- Unfolding identity for `IsBinaryActivation`. -/
lemma isBinaryActivation_def {N : ℕ} (b : Fin N → ℝ) :
    IsBinaryActivation b = (∀ n : Fin N, b n = 0 ∨ b n = 1) := rfl

@[simp, grind =]
lemma isBinaryActivation_iff {N : ℕ} (b : Fin N → ℝ) :
    IsBinaryActivation b ↔ ∀ n : Fin N, b n = 0 ∨ b n = 1 := Iff.rfl

/-- Every coordinate of a binary activation vector is nonnegative. -/
theorem IsBinaryActivation.nonneg {N : ℕ} {b : Fin N → ℝ} (hb : IsBinaryActivation b)
    (n : Fin N) : 0 ≤ b n := by
  rcases hb n with h0 | h1 <;> linarith

/-- Every coordinate of a binary activation vector satisfies $b_n \le 1$. -/
theorem IsBinaryActivation.le_one {N : ℕ} {b : Fin N → ℝ} (hb : IsBinaryActivation b)
    (n : Fin N) : b n ≤ 1 := by
  rcases hb n with h0 | h1 <;> linarith

/-- A valid active pinching-antenna activation vector $\mathbf{b} \in \{0, 1\}^N$ with at least one
active antenna ($\sum_{n=1}^N b_n > 0$, `arxiv.tex:155-156`). -/
def IsActiveBinaryVector {N : ℕ} (b : Fin N → ℝ) : Prop :=
  IsBinaryActivation b ∧ 0 < ∑ n : Fin N, b n

/-- Unfolding identity for `IsActiveBinaryVector`. -/
lemma isActiveBinaryVector_def {N : ℕ} (b : Fin N → ℝ) :
    IsActiveBinaryVector b = (IsBinaryActivation b ∧ 0 < ∑ n : Fin N, b n) := rfl

@[simp, grind =]
lemma isActiveBinaryVector_iff {N : ℕ} (b : Fin N → ℝ) :
    IsActiveBinaryVector b ↔ IsBinaryActivation b ∧ 0 < ∑ n : Fin N, b n := Iff.rfl

/-- Binary activation vector $\mathbf{b}_{\mathcal{K}}$ associated with a subset
$\mathcal{K} \subseteq \mathcal{N}$ of active pinching antennas (`arxiv.tex:149`). -/
def subsetActivation {N : ℕ} (S : Finset (Fin N)) : Fin N → ℝ :=
  fun n ↦ if n ∈ S then 1 else 0

/-- Unfolding identity for `subsetActivation`. -/
lemma subsetActivation_def {N : ℕ} (S : Finset (Fin N)) :
    subsetActivation S = fun n ↦ if n ∈ S then 1 else 0 := rfl

@[simp, grind =]
lemma subsetActivation_apply {N : ℕ} (S : Finset (Fin N)) (n : Fin N) :
    subsetActivation S n = if n ∈ S then 1 else 0 := rfl

/-- The indicator vector `subsetActivation S` of any subset `S` is a binary activation vector. -/
theorem isBinaryActivation_subsetActivation {N : ℕ} (S : Finset (Fin N)) :
    IsBinaryActivation (subsetActivation S) := by
  intro n
  simp only [subsetActivation_apply]
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- The sum of coordinates of `subsetActivation S` equals the cardinality `S.card`. -/
theorem sum_subsetActivation {N : ℕ} (S : Finset (Fin N)) :
    ∑ n : Fin N, subsetActivation S n = (S.card : ℝ) := by
  simp [subsetActivation_apply]

/-- `subsetActivation S` is an active binary vector if and only if `S` is non-empty. -/
theorem isActiveBinaryVector_subsetActivation_iff {N : ℕ} (S : Finset (Fin N)) :
    IsActiveBinaryVector (subsetActivation S) ↔ S.Nonempty := by
  rw [isActiveBinaryVector_iff, sum_subsetActivation, Nat.cast_pos, Finset.card_pos]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isBinaryActivation_subsetActivation S, h⟩⟩

/-- Support subset $\{n \in \mathcal{N} \mid b_n = 1\}$ of a binary activation vector. -/
noncomputable def activeAntennaFinset {N : ℕ} (b : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun n ↦ b n = 1)

/-- Every binary activation vector equals `subsetActivation (activeAntennaFinset b)`. -/
theorem IsBinaryActivation.eq_subsetActivation {N : ℕ} {b : Fin N → ℝ}
    (hb : IsBinaryActivation b) :
    b = subsetActivation (activeAntennaFinset b) := by
  ext n
  simp only [subsetActivation_apply, activeAntennaFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rcases hb n with h0 | h1
  · rw [ite_eq_right (by linarith), h0]
  · rw [ite_eq_left h1, h1]

/-- A vector $b : \mathrm{Fin}\,N \to \mathbb{R}$ is an active binary vector if and only if it is
the indicator `subsetActivation S` of a non-empty subset $S \subseteq \mathrm{Fin}\,N$. -/
theorem isActiveBinaryVector_iff_exists_nonempty_finset {N : ℕ} (b : Fin N → ℝ) :
    IsActiveBinaryVector b ↔
      ∃ S : Finset (Fin N), S.Nonempty ∧ b = subsetActivation S := by
  constructor
  · rintro ⟨hb, hsum⟩
    refine ⟨activeAntennaFinset b, ?_, hb.eq_subsetActivation⟩
    have hEq := hb.eq_subsetActivation
    rw [hEq, sum_subsetActivation, Nat.cast_pos, Finset.card_pos] at hsum
    exact hsum
  · rintro ⟨S, hS, rfl⟩
    exact (isActiveBinaryVector_subsetActivation_iff S).mpr hS

/-- One-hot activation vector activating only pinching antenna `n₀` (`arxiv.tex:232`). -/
def oneHotActivation {N : ℕ} (n₀ : Fin N) : Fin N → ℝ :=
  subsetActivation {n₀}

/-- Unfolding identity for `oneHotActivation`. -/
lemma oneHotActivation_def {N : ℕ} (n₀ : Fin N) :
    oneHotActivation n₀ = subsetActivation {n₀} := rfl

@[simp, grind =]
lemma oneHotActivation_apply {N : ℕ} (n₀ n : Fin N) :
    oneHotActivation n₀ n = if n = n₀ then 1 else 0 := by
  simp [oneHotActivation_def]

/-- The sum of coordinates of `oneHotActivation n₀` is `1`. -/
theorem sum_oneHotActivation {N : ℕ} (n₀ : Fin N) :
    ∑ n : Fin N, oneHotActivation n₀ n = 1 := by
  rw [oneHotActivation_def, sum_subsetActivation, Finset.card_singleton, Nat.cast_one]

/-- Every one-hot vector `oneHotActivation n₀` is an active binary vector. -/
theorem isActiveBinaryVector_oneHotActivation {N : ℕ} (n₀ : Fin N) :
    IsActiveBinaryVector (oneHotActivation n₀) := by
  rw [oneHotActivation_def, isActiveBinaryVector_subsetActivation_iff]
  exact Finset.singleton_nonempty n₀

/-- Predicate stating that a binary activation vector satisfies the one-hot constraint
$\mathbf{1}^\mathrm{T}\mathbf{b} = 1$ (`arxiv.tex:232`). -/
def IsOneHotActivation {N : ℕ} (b : Fin N → ℝ) : Prop :=
  IsBinaryActivation b ∧ ∑ n : Fin N, b n = 1

/-- Unfolding identity for `IsOneHotActivation`. -/
lemma isOneHotActivation_def {N : ℕ} (b : Fin N → ℝ) :
    IsOneHotActivation b = (IsBinaryActivation b ∧ ∑ n : Fin N, b n = 1) := rfl

@[simp, grind =]
lemma isOneHotActivation_iff {N : ℕ} (b : Fin N → ℝ) :
    IsOneHotActivation b ↔ IsBinaryActivation b ∧ ∑ n : Fin N, b n = 1 := Iff.rfl

/-- `oneHotActivation n₀` satisfies `IsOneHotActivation`. -/
theorem isOneHotActivation_oneHotActivation {N : ℕ} (n₀ : Fin N) :
    IsOneHotActivation (oneHotActivation n₀) :=
  ⟨isBinaryActivation_subsetActivation {n₀}, sum_oneHotActivation n₀⟩

/-- Every one-hot activation vector is an active binary vector. -/
theorem IsOneHotActivation.isActiveBinaryVector {N : ℕ} {b : Fin N → ℝ}
    (hb : IsOneHotActivation b) :
    IsActiveBinaryVector b := by
  refine ⟨hb.1, ?_⟩
  rw [hb.2]
  exact zero_lt_one

/-- A vector $b : \mathrm{Fin}\,N \to \mathbb{R}$ satisfies `IsOneHotActivation b` if and only if
$b = \mathrm{oneHotActivation}\,n_0$ for some antenna index $n_0 \in \mathrm{Fin}\,N$. -/
theorem isOneHotActivation_iff_exists_oneHotActivation {N : ℕ} (b : Fin N → ℝ) :
    IsOneHotActivation b ↔ ∃ n₀ : Fin N, b = oneHotActivation n₀ := by
  constructor
  · rintro ⟨hb, hsum⟩
    have hEq := hb.eq_subsetActivation
    rw [hEq, sum_subsetActivation] at hsum
    have hcard : (activeAntennaFinset b).card = 1 := by exact_mod_cast hsum
    rcases Finset.card_eq_one.mp hcard with ⟨n₀, hn₀⟩
    refine ⟨n₀, ?_⟩
    rw [hEq, hn₀, oneHotActivation_def]
  · rintro ⟨n₀, rfl⟩
    exact isOneHotActivation_oneHotActivation n₀

/-- Effective channel gain $g_{m,\zeta}^\ell$ for user $m$ under antenna activation vector
$\mathbf{b}$ (`\label{eq:channel_downlink}`, Eq. (4)):
$$g_{m,\zeta}^\ell = \frac{\sum_{n=1}^N b_{\zeta,n}^\ell h_{m,1,n} h_{2,n}}
{\sqrt{\sum_{n=1}^N b_{\zeta,n}^\ell}}.$$ -/
noncomputable def effectiveChannelGain {N : ℕ} (h1 h2 : Fin N → ℂ) (b : Fin N → ℝ) : ℂ :=
  (∑ n : Fin N, (b n : ℂ) * h1 n * h2 n) / (Real.sqrt (∑ n : Fin N, b n) : ℂ)

/-- Unfolding identity for `effectiveChannelGain`. -/
lemma effectiveChannelGain_def {N : ℕ} (h1 h2 : Fin N → ℂ) (b : Fin N → ℝ) :
    effectiveChannelGain h1 h2 b =
      (∑ n : Fin N, (b n : ℂ) * h1 n * h2 n) / (Real.sqrt (∑ n : Fin N, b n) : ℂ) := rfl

/-- Channel reciprocity (`arxiv.tex:152`): if the same subset of pinching antennas is activated in
downlink slot $q$ and uplink slot $m$ ($\mathbf{b}_q^d = \mathbf{b}_m^u$), the downlink and uplink
effective channel gains are identical. -/
theorem effectiveChannelGain_reciprocity {N : ℕ} (h1 h2 : Fin N → ℂ)
    {bD bU : Fin N → ℝ} (hb : bD = bU) :
    effectiveChannelGain h1 h2 bD = effectiveChannelGain h1 h2 bU := by
  rw [hb]

/-- Squared magnitude of the effective channel gain when $\sum_{n=1}^N b_n > 0$:
$$\|g(\mathbf{b})\|^2 = \frac{\left\|\sum_{n=1}^N h_{m,n} b_n\right\|^2}{\sum_{n=1}^N b_n}.$$ -/
theorem norm_sq_effectiveChannelGain {N : ℕ} (h1 h2 : Fin N → ℂ) {b : Fin N → ℝ}
    (hb : 0 < ∑ n : Fin N, b n) :
    ‖effectiveChannelGain h1 h2 b‖ ^ 2 =
      ‖∑ n : Fin N, hadamardProd h1 h2 n * (b n : ℂ)‖ ^ 2 / (∑ n : Fin N, b n) := by
  rw [effectiveChannelGain_def, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hb.le]
  congr 3
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  simp [hadamardProd_apply, mul_comm, mul_left_comm]

/-- Under a one-hot activation vector `oneHotActivation n₀`, the effective channel gain equals the
single composite channel coefficient $h_{1,n_0} h_{2,n_0}$. -/
@[simp, grind =]
theorem effectiveChannelGain_oneHotActivation {N : ℕ} (h1 h2 : Fin N → ℂ) (n₀ : Fin N) :
    effectiveChannelGain h1 h2 (oneHotActivation n₀) = h1 n₀ * h2 n₀ := by
  rw [effectiveChannelGain_def, sum_oneHotActivation, Real.sqrt_one, Complex.ofReal_one, div_one]
  refine (Finset.sum_eq_single_of_mem n₀ (Finset.mem_univ n₀) ?_).trans ?_
  · intro n _ hn
    simp [oneHotActivation_apply, hn]
  · simp [oneHotActivation_apply]

/-- Total received RF power at user $m$ during a downlink timeslot with activation vector `b`
(Eq. (5)): $P_{\mathrm{EH},m,q} = \|g_{m,q}^d\|^2 P_0$. -/
noncomputable def receivedRFPower {N : ℕ} (P0 : ℝ) (h1 h2 : Fin N → ℂ) (b : Fin N → ℝ) : ℝ :=
  ‖effectiveChannelGain h1 h2 b‖ ^ 2 * P0

/-- Unfolding identity for `receivedRFPower`. -/
lemma receivedRFPower_def {N : ℕ} (P0 : ℝ) (h1 h2 : Fin N → ℂ) (b : Fin N → ℝ) :
    receivedRFPower P0 h1 h2 b = ‖effectiveChannelGain h1 h2 b‖ ^ 2 * P0 := rfl

/-- Nonnegativity of the received RF power $P_{\mathrm{EH},m,q}$ for $P_0 \ge 0$. -/
theorem receivedRFPower_nonneg {N : ℕ} {P0 : ℝ} (hP0 : 0 ≤ P0)
    (h1 h2 : Fin N → ℂ) (b : Fin N → ℝ) :
    0 ≤ receivedRFPower P0 h1 h2 b :=
  mul_nonneg (sq_nonneg _) hP0

/-- Algebraic identity in Eq. (5) (`arxiv.tex:160-162`):
$$P_{\mathrm{EH},m,q} = \|g_{m,q}^d\|^2 P_0 =
\frac{\|\mathbf{h}_m^\mathrm{T} \mathbf{b}_q^d\|^2}{\mathbf{1}^\mathrm{T} \mathbf{b}_q^d} P_0.$$ -/
theorem receivedRFPower_eq_inner_sq_div {N : ℕ} (P0 : ℝ) (h1 h2 : Fin N → ℂ)
    {b : Fin N → ℝ} (hb : 0 < ∑ n : Fin N, b n) :
    receivedRFPower P0 h1 h2 b =
      (‖∑ n : Fin N, hadamardProd h1 h2 n * (b n : ℂ)‖ ^ 2 / (∑ n : Fin N, b n)) * P0 := by
  rw [receivedRFPower_def, norm_sq_effectiveChannelGain h1 h2 hb]

/-- Harvested power $\Phi_{\mathrm{EH},m,q}(\mathbf{b}_q^d)$ of user $m$ during downlink slot $q$
with activation vector `b` (`arxiv.tex:167-169`). -/
noncomputable def slotHarvestedPower {N : ℕ} (p : EHParams) (P0 : ℝ)
    (h1 h2 : Fin N → ℂ) (b : Fin N → ℝ) : ℝ :=
  harvestedPower p (receivedRFPower P0 h1 h2 b)

/-- Unfolding identity for `slotHarvestedPower`. -/
lemma slotHarvestedPower_def {N : ℕ} (p : EHParams) (P0 : ℝ)
    (h1 h2 : Fin N → ℂ) (b : Fin N → ℝ) :
    slotHarvestedPower p P0 h1 h2 b =
      harvestedPower p (receivedRFPower P0 h1 h2 b) := rfl

/-- Nonnegativity of `slotHarvestedPower` for valid hardware parameters and $P_0 \ge 0$. -/
theorem slotHarvestedPower_nonneg {N : ℕ} {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 : ℝ} (hP0 : 0 ≤ P0) (h1 h2 : Fin N → ℂ) (b : Fin N → ℝ) :
    0 ≤ slotHarvestedPower p P0 h1 h2 b :=
  harvestedPower_nonneg hpMax ha (receivedRFPower_nonneg hP0 h1 h2 b)

/-- Total energy $E_m = \sum_{q=1}^{|\mathcal{Q}|} \tau_q^d \Phi_{\mathrm{EH},m,q}(\mathbf{b}_q^d)$
harvested by user $m$ across all downlink timeslots (`\label{eq:harvestedenergy}`, Eq. (6)). -/
noncomputable def totalHarvestedEnergy {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (tauD : Q → ℝ) : ℝ :=
  ∑ q : Q, tauD q * slotHarvestedPower p P0 h1 h2 (bD q)

/-- Unfolding identity for `totalHarvestedEnergy`. -/
lemma totalHarvestedEnergy_def {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (tauD : Q → ℝ) :
    totalHarvestedEnergy p P0 h1 h2 bD tauD =
      ∑ q : Q, tauD q * slotHarvestedPower p P0 h1 h2 (bD q) := rfl

/-- Nonnegativity of total harvested energy $E_m$ when all downlink slot durations
$\tau_q^d \ge 0$. -/
theorem totalHarvestedEnergy_nonneg {N : ℕ} {Q : Type*} [Fintype Q]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a) {P0 : ℝ} (hP0 : 0 ≤ P0)
    (h1 h2 : Fin N → ℂ) (bD : Q → Fin N → ℝ) {tauD : Q → ℝ}
    (htauD : ∀ q : Q, 0 ≤ tauD q) :
    0 ≤ totalHarvestedEnergy p P0 h1 h2 bD tauD := by
  rw [totalHarvestedEnergy_def]
  refine Finset.sum_nonneg (fun q _ ↦ ?_)
  exact mul_nonneg (htauD q) (slotHarvestedPower_nonneg hpMax ha hP0 h1 h2 (bD q))

/-- Uplink transmit power $P_m = E_m / \tau_m^u$ consumed by user $m$ during uplink slot $\tau_m^u$
(`arxiv.tex:173`). -/
noncomputable def uplinkTransmitPower (Em tauU : ℝ) : ℝ :=
  Em / tauU

/-- Unfolding identity for `uplinkTransmitPower`. -/
lemma uplinkTransmitPower_def (Em tauU : ℝ) :
    uplinkTransmitPower Em tauU = Em / tauU := rfl

/-- Inverse AWGN noise variance $\rho = 1 / \sigma^2$ (`arxiv.tex:178`). -/
noncomputable def invNoiseVariance (sigmaSq : ℝ) : ℝ :=
  1 / sigmaSq

/-- Unfolding identity for `invNoiseVariance`. -/
lemma invNoiseVariance_def (sigmaSq : ℝ) :
    invNoiseVariance sigmaSq = 1 / sigmaSq := rfl

/-- Uplink SNR $\gamma_m = \frac{\rho \|g_m^u(\mathbf{b}_m^u)\|^2}{\tau_m^u}
\sum_{q=1}^{|\mathcal{Q}|} \tau_q^d \Phi_{\mathrm{EH},m,q}(\mathbf{b}_q^d)$ of user $m$
(`arxiv.tex:210`). -/
noncomputable def uplinkSNR {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (tauD : Q → ℝ) (tauU : ℝ) : ℝ :=
  ((rho * ‖effectiveChannelGain h1 h2 bU‖ ^ 2) / tauU) *
    totalHarvestedEnergy p P0 h1 h2 bD tauD

/-- Unfolding identity for `uplinkSNR`. -/
lemma uplinkSNR_def {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (tauD : Q → ℝ) (tauU : ℝ) :
    uplinkSNR p P0 rho h1 h2 bD bU tauD tauU =
      ((rho * ‖effectiveChannelGain h1 h2 bU‖ ^ 2) / tauU) *
        totalHarvestedEnergy p P0 h1 h2 bD tauD := rfl

/-- Achievable uplink data rate $R_m$ of user $m$ in uplink timeslot $\tau_m^u$ (Eq. (7)):
$$R_m = \tau_m^u \log_2\left(1 + \frac{\rho \|g_m^u(\mathbf{b}_m^u)\|^2}{\tau_m^u}
\sum_{q=1}^{|\mathcal{Q}|} \tau_q^d \Phi_{\mathrm{EH},m,q}(\mathbf{b}_q^d)\right).$$ -/
noncomputable def userDataRate {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (tauD : Q → ℝ) (tauU : ℝ) : ℝ :=
  tauU * Real.logb 2 (1 + ((rho * ‖effectiveChannelGain h1 h2 bU‖ ^ 2) / tauU) *
    totalHarvestedEnergy p P0 h1 h2 bD tauD)

/-- Unfolding identity for `userDataRate`. -/
lemma userDataRate_def {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (tauD : Q → ℝ) (tauU : ℝ) :
    userDataRate p P0 rho h1 h2 bD bU tauD tauU =
      tauU * Real.logb 2 (1 + ((rho * ‖effectiveChannelGain h1 h2 bU‖ ^ 2) / tauU) *
        totalHarvestedEnergy p P0 h1 h2 bD tauD) := rfl

/-- Expression of `userDataRate` in terms of `uplinkSNR`:
$R_m = \tau_m^u \log_2(1 + \gamma_m)$. -/
theorem userDataRate_eq_mul_logb_uplinkSNR {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (tauD : Q → ℝ) (tauU : ℝ) :
    userDataRate p P0 rho h1 h2 bD bU tauD tauU =
      tauU * Real.logb 2 (1 + uplinkSNR p P0 rho h1 h2 bD bU tauD tauU) := rfl

/-- When the uplink timeslot duration $\tau_m^u = 0$, the achievable data rate $R_m$ vanishes. -/
@[simp, grind =]
theorem userDataRate_zero_tauU {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) (tauD : Q → ℝ) :
    userDataRate p P0 rho h1 h2 bD bU tauD 0 = 0 := by
  simp [userDataRate_def]

/-- Nonnegativity of the achievable data rate $R_m$ for nonnegative parameters and slot
durations. -/
theorem userDataRate_nonneg {N : ℕ} {Q : Type*} [Fintype Q]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a) {P0 rho : ℝ}
    (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin N → ℝ) {tauD : Q → ℝ}
    (htauD : ∀ q : Q, 0 ≤ tauD q) {tauU : ℝ} (htauU : 0 ≤ tauU) :
    0 ≤ userDataRate p P0 rho h1 h2 bD bU tauD tauU := by
  rw [userDataRate_def]
  have hE : 0 ≤ totalHarvestedEnergy p P0 h1 h2 bD tauD :=
    totalHarvestedEnergy_nonneg hpMax ha hP0 h1 h2 bD htauD
  have hterm :
      0 ≤ ((rho * ‖effectiveChannelGain h1 h2 bU‖ ^ 2) / tauU) *
        totalHarvestedEnergy p P0 h1 h2 bD tauD := by
    positivity
  have hlog : 0 ≤ Real.logb 2 (1 + ((rho * ‖effectiveChannelGain h1 h2 bU‖ ^ 2) / tauU) *
      totalHarvestedEnergy p P0 h1 h2 bD tauD) := by
    exact Real.logb_nonneg (by norm_num) (by linarith)
  exact mul_nonneg htauU hlog

end ActivationAndRates

end Papers.arxiv_2505_12403
