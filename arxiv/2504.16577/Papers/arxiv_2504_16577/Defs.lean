module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Zhang, Hao Xu, Chongjun Ouyang,
   Qiuyun Zou, Hongwen Yang, "Uplink Sum Rate Maximization for Pinching Antenna-Assisted
   Multiuser MISO", arXiv:2504.16577 (v1), https://arxiv.org/abs/2504.16577v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Pinching-Antenna Assisted Uplink Multiuser MISO

This module defines the physical, geometric, channel, covariance, sum-rate, and feasibility
objects of Section II and the Section IV benchmark configuration of Jiarui Zhang, Hao Xu,
Chongjun Ouyang, Qiuyun Zou, and Hongwen Yang, *"Uplink Sum-Rate Maximization for Pinching
Antenna-Assisted Multiuser MISO Communications"*, arXiv:2504.16577v1, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_16577.UplinkPass`, `Papers.arxiv_2504_16577.AdmissiblePass`,
  `Papers.arxiv_2504_16577.simulationPass`, and
  `Papers.arxiv_2504_16577.admissiblePass_simulationPass`:
  physical and geometric specification of an $N$-waveguide, $M$-user uplink pinching-antenna
  network, its standing positivity and service-region hypotheses, and the Section IV benchmark.
* `Papers.arxiv_2504_16577.waveguideY`, `Papers.arxiv_2504_16577.paPosition`,
  `Papers.arxiv_2504_16577.userPosition`, `Papers.arxiv_2504_16577.apPosition`,
  `Papers.arxiv_2504_16577.conventionalX`, `Papers.arxiv_2504_16577.conventionalPosition`,
  and `Papers.arxiv_2504_16577.userPaDist`:
  three-dimensional coordinates in `EuclideanSpace ℝ (Fin 3)` and Euclidean distances
  $\|\mathbf{u}_m - \bm{\psi}_n^p\|$.
* `Papers.arxiv_2504_16577.wavelength`, `Papers.arxiv_2504_16577.pathLossCoeff`,
  `Papers.arxiv_2504_16577.guidedWavelength`, `Papers.arxiv_2504_16577.spatialChannel`,
  `Papers.arxiv_2504_16577.waveguidePhase`, `Papers.arxiv_2504_16577.phaseShiftVec`,
  `Papers.arxiv_2504_16577.unitChannel`, `Papers.arxiv_2504_16577.effectiveChannel`, and
  `Papers.arxiv_2504_16577.receivedSignal`:
  electromagnetic constants, spatial channel $\mathbf{h}_m$, waveguide phase shifts $\bm{\phi}$,
  normalized channel $C_{m,n}$, effective channel $\mathbf{g}_m = \bm{\phi} \circ \mathbf{h}_m$,
  and uplink received signal $\mathbf{y}$.
* `Papers.arxiv_2504_16577.rankOneChannel`, `Papers.arxiv_2504_16577.interferenceMatrix`,
  `Papers.arxiv_2504_16577.sicInterferenceMatrix`, `Papers.arxiv_2504_16577.sicTotalMatrix`,
  `Papers.arxiv_2504_16577.nsicInterferenceMatrix`,
  `Papers.arxiv_2504_16577.fullCovarianceMatrix`, `Papers.arxiv_2504_16577.quadInvTerm`,
  `Papers.arxiv_2504_16577.sicSinr`, `Papers.arxiv_2504_16577.nsicSinr`,
  `Papers.arxiv_2504_16577.sumRateSic`, `Papers.arxiv_2504_16577.sumRateNsic`,
  `Papers.arxiv_2504_16577.sicInterferenceMatrixPerm`, `Papers.arxiv_2504_16577.sicSinrPerm`,
  and `Papers.arxiv_2504_16577.sumRateSicPerm`:
  covariance matrices, post-combining SINRs, achievable sum-rates $\mathcal{R}_{\mathrm{sic}}$
  and $\mathcal{R}_{\mathrm{nsic}}$, and permuted-order MMSE-SIC sum-rates.
* `Papers.arxiv_2504_16577.IsFeasiblePower`, `Papers.arxiv_2504_16577.IsFeasiblePosition`,
  and `Papers.arxiv_2504_16577.IsFeasibleAllocation`:
  feasibility constraints for optimization problems $\mathcal{P}_{\mathrm{sic}}$ and
  $\mathcal{P}_{\mathrm{nsic}}$.

## Source correspondence

* Section II-A, Eqs. (1)–(4): `UplinkPass`, `AdmissiblePass`, `waveguideY`, `paPosition`,
  `userPosition`, `apPosition`, `spatialChannel`, `waveguidePhase`, `phaseShiftVec`,
  `unitChannel`, `effectiveChannel`, `receivedSignal`, `sumRateSic`, `sumRateNsic`,
  `sumRateSicPerm`.
* Section II-B, Eqs. (5a)–(5c): `IsFeasiblePower`, `IsFeasiblePosition`, `IsFeasibleAllocation`.
* Section IV benchmark configuration: `simulationPass`, `admissiblePass_simulationPass`,
  `conventionalX`, `conventionalPosition`.

## Notation normalizations

* In Eqs. (3) and (4), the noise covariance term is written $\sigma^2 \mathbf{I}_L$ whereas the
  number of waveguides/pinching antennas is $N$ (with $\sigma^2 \mathbf{I}_N$ used throughout
  Section II and Section III); `interferenceMatrix` uses `1 : Matrix (Fin N) (Fin N) ℂ`.
* In Eq. (5c), the waveguide interval is abbreviated $[-D, D]$ for $[-D_x, D_x]$ introduced in
  Section II-A; `IsFeasiblePosition` uses `Set.Icc (-P.Dx) P.Dx`.
-/

public section

namespace Papers.arxiv_2504_16577

open Matrix Complex
open scoped BigOperators Matrix

variable {N M : ℕ}

/-! ### Section 1: Pinching-Antenna Network Geometry and Standing Hypotheses -/

/-- Physical, geometric, and user-location specification of a pinching-antenna-assisted uplink
MISO communication network with `N` dielectric waveguides and `M` single-antenna users. -/
@[ext]
structure UplinkPass (N M : ℕ) where
  /-- Speed of light $c$ in free space. -/
  c : ℝ
  /-- Carrier center frequency $f_c$. -/
  fc : ℝ
  /-- Effective refractive index $n_{\mathrm{eff}}$ of the dielectric waveguide. -/
  neff : ℝ
  /-- Half-length $D_x$ of the service region along the $x$-axis. -/
  Dx : ℝ
  /-- Half-width $D_y$ of the service region along the $y$-axis. -/
  Dy : ℝ
  /-- Altitude $d$ of the dielectric waveguides above the $xy$-plane. -/
  d : ℝ
  /-- $x$-coordinate $x_0 < 0$ of the access point feed $\bm{\psi}_0 = [x_0, 0, d]^{\mathsf{T}}$. -/
  x0 : ℝ
  /-- Additive white Gaussian noise standard deviation $\sigma$ (noise power $\sigma^2$). -/
  sigma : ℝ
  /-- Maximum user transmit power $P_{\max}$. -/
  Pmax : ℝ
  /-- $x$-coordinates $x_m$ of the $M$ users in the $xy$-plane. -/
  userX : Fin M → ℝ
  /-- $y$-coordinates $y_m$ of the $M$ users in the $xy$-plane. -/
  userY : Fin M → ℝ

/-- Standing physical positivity and rectangular service-region hypotheses on `UplinkPass N M`
from Section II-A and Section II-B. -/
structure AdmissiblePass (P : UplinkPass N M) : Prop where
  /-- Positive number of waveguides $N > 0$. -/
  hN : 0 < N
  /-- Positive number of users $M > 0$. -/
  hM : 0 < M
  /-- Positive speed of light $c > 0$. -/
  hc : 0 < P.c
  /-- Positive carrier frequency $f_c > 0$. -/
  hfc : 0 < P.fc
  /-- Positive effective refractive index $n_{\mathrm{eff}} > 0$. -/
  hneff : 0 < P.neff
  /-- Positive half-length $D_x > 0$. -/
  hDx : 0 < P.Dx
  /-- Positive half-width $D_y > 0$. -/
  hDy : 0 < P.Dy
  /-- Positive waveguide altitude $d > 0$. -/
  hd : 0 < P.d
  /-- Negative access-point feed $x$-coordinate $x_0 < 0$. -/
  hx0 : P.x0 < 0
  /-- Positive AWGN standard deviation $\sigma > 0$. -/
  hsigma : 0 < P.sigma
  /-- Positive maximum user transmit power $P_{\max} > 0$. -/
  hPmax : 0 < P.Pmax
  /-- User $x$-coordinates lie in $[-D_x, D_x]$. -/
  huserX : ∀ m, P.userX m ∈ Set.Icc (-P.Dx) P.Dx
  /-- User $y$-coordinates lie in $[-D_y, D_y]$. -/
  huserY : ∀ m, P.userY m ∈ Set.Icc (-P.Dy) P.Dy

namespace AdmissiblePass

variable {P : UplinkPass N M}

/-- The waveguide count `N` is nonzero under `AdmissiblePass`. -/
theorem N_ne_zero (hP : AdmissiblePass P) : N ≠ 0 := hP.hN.ne'

/-- `NeZero N` derived from `AdmissiblePass`. -/
theorem neZero_N (hP : AdmissiblePass P) : NeZero N := ⟨hP.N_ne_zero⟩

/-- The user count `M` is nonzero under `AdmissiblePass`. -/
theorem M_ne_zero (hP : AdmissiblePass P) : M ≠ 0 := hP.hM.ne'

/-- `NeZero M` derived from `AdmissiblePass`. -/
theorem neZero_M (hP : AdmissiblePass P) : NeZero M := ⟨hP.M_ne_zero⟩

/-- The half-length $D_x$ is nonnegative under `AdmissiblePass`. -/
theorem Dx_nonneg (hP : AdmissiblePass P) : 0 ≤ P.Dx := hP.hDx.le

/-- The half-width $D_y$ is nonnegative under `AdmissiblePass`. -/
theorem Dy_nonneg (hP : AdmissiblePass P) : 0 ≤ P.Dy := hP.hDy.le

/-- The waveguide altitude $d$ is nonnegative under `AdmissiblePass`. -/
theorem d_nonneg (hP : AdmissiblePass P) : 0 ≤ P.d := hP.hd.le

/-- The maximum transmit power $P_{\max}$ is nonnegative under `AdmissiblePass`. -/
theorem Pmax_nonneg (hP : AdmissiblePass P) : 0 ≤ P.Pmax := hP.hPmax.le

/-- The noise standard deviation $\sigma$ is nonzero under `AdmissiblePass`. -/
theorem sigma_ne_zero (hP : AdmissiblePass P) : P.sigma ≠ 0 := hP.hsigma.ne'

/-- The noise variance $\sigma^2$ is strictly positive under `AdmissiblePass`. -/
theorem sigma_sq_pos (hP : AdmissiblePass P) : 0 < P.sigma ^ 2 := sq_pos_of_pos hP.hsigma

end AdmissiblePass

/-- Concrete benchmark configuration from Section IV ($N = 4$, $M = 4$, $f_c = 28\text{ GHz}$,
$D_x = 15\text{ m}$, $D_y = 20\text{ m}$, $n_{\mathrm{eff}} = 1.4$, $d = 5\text{ m}$,
$x_0 = -15\text{ m}$, $\sigma^2 = -90\text{ dBm}$, $P_{\max} = 10\text{ dBm}$). -/
noncomputable def simulationPass : UplinkPass 4 4 where
  c := 3e8
  fc := 28e9
  neff := 7 / 5
  Dx := 15
  Dy := 20
  d := 5
  x0 := -15
  sigma := 1e-6
  Pmax := 1e-2
  userX := ![-10, -3, 4, 12]
  userY := ![-15, -5, 6, 14]

@[simp, grind =] theorem simulationPass_c : simulationPass.c = 3e8 := by rfl
@[simp, grind =] theorem simulationPass_fc : simulationPass.fc = 28e9 := by rfl
@[simp, grind =] theorem simulationPass_neff : simulationPass.neff = 7 / 5 := by rfl
@[simp, grind =] theorem simulationPass_Dx : simulationPass.Dx = 15 := by rfl
@[simp, grind =] theorem simulationPass_Dy : simulationPass.Dy = 20 := by rfl
@[simp, grind =] theorem simulationPass_d : simulationPass.d = 5 := by rfl
@[simp, grind =] theorem simulationPass_x0 : simulationPass.x0 = -15 := by rfl
@[simp, grind =] theorem simulationPass_sigma : simulationPass.sigma = 1e-6 := by rfl
@[simp, grind =] theorem simulationPass_Pmax : simulationPass.Pmax = 1e-2 := by rfl
@[simp, grind =] theorem simulationPass_userX :
    simulationPass.userX = ![-10, -3, 4, 12] := by rfl
@[simp, grind =] theorem simulationPass_userY :
    simulationPass.userY = ![-15, -5, 6, 14] := by rfl

/-- The Section IV benchmark configuration satisfies all standing admissibility assumptions. -/
theorem admissiblePass_simulationPass : AdmissiblePass simulationPass where
  hN := by decide
  hM := by decide
  hc := by simp; norm_num
  hfc := by simp; norm_num
  hneff := by simp
  hDx := by simp
  hDy := by simp
  hd := by simp
  hx0 := by simp
  hsigma := by simp; norm_num
  hPmax := by simp; norm_num
  huserX m := by fin_cases m <;> simp <;> norm_num
  huserY m := by fin_cases m <;> simp <;> norm_num

/-- The $y$-coordinate $y_n^p = -D_y + \frac{(n+1) D_y}{N}$ of the $n$-th dielectric waveguide. -/
noncomputable def waveguideY (P : UplinkPass N M) (n : Fin N) : ℝ :=
  -P.Dy + ((n.val + 1 : ℝ) * P.Dy) / (N : ℝ)

theorem waveguideY_def (P : UplinkPass N M) (n : Fin N) :
    waveguideY P n = -P.Dy + ((n.val + 1 : ℝ) * P.Dy) / (N : ℝ) := by rfl

/-- Three-dimensional position $\bm{\psi}_n^p = [x_n^p, y_n^p, d]^{\mathsf{T}}$ of the $n$-th PA. -/
noncomputable def paPosition (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![xPa n, waveguideY P n, P.d]

theorem paPosition_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) :
    paPosition P xPa n = WithLp.toLp 2 ![xPa n, waveguideY P n, P.d] := by rfl

@[simp, grind =]
theorem paPosition_apply_zero (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) :
    paPosition P xPa n 0 = xPa n := by rfl

@[simp, grind =]
theorem paPosition_apply_one (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) :
    paPosition P xPa n 1 = waveguideY P n := by rfl

@[simp, grind =]
theorem paPosition_apply_two (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) :
    paPosition P xPa n 2 = P.d := by rfl

/-- Three-dimensional position $\mathbf{u}_m = [x_m, y_m, 0]^{\mathsf{T}}$ of the $m$-th user. -/
noncomputable def userPosition (P : UplinkPass N M) (m : Fin M) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![P.userX m, P.userY m, 0]

theorem userPosition_def (P : UplinkPass N M) (m : Fin M) :
    userPosition P m = WithLp.toLp 2 ![P.userX m, P.userY m, 0] := by rfl

@[simp, grind =]
theorem userPosition_apply_zero (P : UplinkPass N M) (m : Fin M) :
    userPosition P m 0 = P.userX m := by rfl

@[simp, grind =]
theorem userPosition_apply_one (P : UplinkPass N M) (m : Fin M) :
    userPosition P m 1 = P.userY m := by rfl

@[simp, grind =]
theorem userPosition_apply_two (P : UplinkPass N M) (m : Fin M) :
    userPosition P m 2 = 0 := by rfl

/-- Three-dimensional position $\bm{\psi}_0 = [x_0, 0, d]^{\mathsf{T}}$ of the access point. -/
noncomputable def apPosition (P : UplinkPass N M) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![P.x0, 0, P.d]

theorem apPosition_def (P : UplinkPass N M) :
    apPosition P = WithLp.toLp 2 ![P.x0, 0, P.d] := by rfl

@[simp, grind =]
theorem apPosition_apply_zero (P : UplinkPass N M) : apPosition P 0 = P.x0 := by rfl

@[simp, grind =]
theorem apPosition_apply_one (P : UplinkPass N M) : apPosition P 1 = 0 := by rfl

@[simp, grind =]
theorem apPosition_apply_two (P : UplinkPass N M) : apPosition P 2 = P.d := by rfl

/-- Fixed $x$-coordinate profile $x_n^p = 0$ of the conventional uniform linear array baseline. -/
def conventionalX (N : ℕ) : Fin N → ℝ := fun _ ↦ 0

@[simp, grind =]
theorem conventionalX_apply (N : ℕ) (n : Fin N) : conventionalX N n = 0 := by rfl

/-- Position $\tilde{\bm{\psi}}_n = [0, y_n^p, d]^{\mathsf{T}}$ of the $n$-th baseline antenna. -/
noncomputable def conventionalPosition (P : UplinkPass N M) (n : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  paPosition P (conventionalX N) n

theorem conventionalPosition_def (P : UplinkPass N M) (n : Fin N) :
    conventionalPosition P n = paPosition P (conventionalX N) n := by rfl

@[simp, grind =]
theorem conventionalPosition_apply_zero (P : UplinkPass N M) (n : Fin N) :
    conventionalPosition P n 0 = 0 := by rfl

@[simp, grind =]
theorem conventionalPosition_apply_one (P : UplinkPass N M) (n : Fin N) :
    conventionalPosition P n 1 = waveguideY P n := by rfl

@[simp, grind =]
theorem conventionalPosition_apply_two (P : UplinkPass N M) (n : Fin N) :
    conventionalPosition P n 2 = P.d := by rfl

/-- Euclidean distance $\|\mathbf{u}_m - \bm{\psi}_n^p\|$ between user $m$ and PA $n$. -/
noncomputable def userPaDist (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  ‖userPosition P m - paPosition P xPa n‖

theorem userPaDist_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    userPaDist P xPa m n = ‖userPosition P m - paPosition P xPa n‖ := by rfl

/-! ### Section 2: Electromagnetic Constants, Channels & Received Signal -/

/-- Free-space carrier wavelength $\lambda = \frac{c}{f_c}$. -/
noncomputable def wavelength (P : UplinkPass N M) : ℝ := P.c / P.fc

theorem wavelength_def (P : UplinkPass N M) : wavelength P = P.c / P.fc := by rfl

/-- Free-space path-loss power coefficient $\eta = \frac{c^2}{16\pi^2 f_c^2}$. -/
noncomputable def pathLossCoeff (P : UplinkPass N M) : ℝ :=
  P.c ^ 2 / (16 * Real.pi ^ 2 * P.fc ^ 2)

theorem pathLossCoeff_def (P : UplinkPass N M) :
    pathLossCoeff P = P.c ^ 2 / (16 * Real.pi ^ 2 * P.fc ^ 2) := by rfl

/-- Guided wavelength $\lambda_g = \frac{\lambda}{n_{\mathrm{eff}}}$ inside the waveguide. -/
noncomputable def guidedWavelength (P : UplinkPass N M) : ℝ := wavelength P / P.neff

theorem guidedWavelength_def (P : UplinkPass N M) :
    guidedWavelength P = wavelength P / P.neff := by rfl

/-- Free-space spatial channel vector $\mathbf{h}_m \in \mathbb{C}^N$ for user $m$ (Eq. 1). -/
noncomputable def spatialChannel (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) :
    Fin N → ℂ :=
  fun n ↦
    ((Real.sqrt (pathLossCoeff P) : ℂ) *
      Complex.exp (-Complex.I * ((2 * Real.pi / wavelength P * userPaDist P xPa m n : ℝ) : ℂ))) /
    (userPaDist P xPa m n : ℂ)

@[simp, grind =]
theorem spatialChannel_apply (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    spatialChannel P xPa m n =
      ((Real.sqrt (pathLossCoeff P) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi / wavelength P * userPaDist P xPa m n : ℝ) : ℂ))) /
      (userPaDist P xPa m n : ℂ) := by rfl

/-- In-waveguide propagation phase shift $\phi_n = \frac{2\pi}{\lambda_g} (x_n^p - x_0)$. -/
noncomputable def waveguidePhase (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) : ℝ :=
  (2 * Real.pi / guidedWavelength P) * (xPa n - P.x0)

theorem waveguidePhase_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) :
    waveguidePhase P xPa n = (2 * Real.pi / guidedWavelength P) * (xPa n - P.x0) := by rfl

/-- Waveguide phase shift vector $\bm{\phi} = [e^{-j\phi_1}, \dots, e^{-j\phi_N}]^{\mathsf{T}}$. -/
noncomputable def phaseShiftVec (P : UplinkPass N M) (xPa : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (-Complex.I * (waveguidePhase P xPa n : ℂ))

@[simp, grind =]
theorem phaseShiftVec_apply (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) :
    phaseShiftVec P xPa n = Complex.exp (-Complex.I * (waveguidePhase P xPa n : ℂ)) := by rfl

/-- Normalized unit-path-loss channel coefficient $C_{m,n}$ used in Section III-A.2. -/
noncomputable def unitChannel (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    ℂ :=
  (phaseShiftVec P xPa n *
    Complex.exp (-Complex.I * ((2 * Real.pi / wavelength P * userPaDist P xPa m n : ℝ) : ℂ))) /
  (userPaDist P xPa m n : ℂ)

theorem unitChannel_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    unitChannel P xPa m n =
      (phaseShiftVec P xPa n *
        Complex.exp (-Complex.I * ((2 * Real.pi / wavelength P * userPaDist P xPa m n : ℝ) : ℂ))) /
      (userPaDist P xPa m n : ℂ) := by rfl

/-- Effective channel vector $\mathbf{g}_m = \bm{\phi} \circ \mathbf{h}_m \in \mathbb{C}^N$. -/
noncomputable def effectiveChannel (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) :
    Fin N → ℂ :=
  fun n ↦ phaseShiftVec P xPa n * spatialChannel P xPa m n

@[simp, grind =]
theorem effectiveChannel_apply (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    effectiveChannel P xPa m n = phaseShiftVec P xPa n * spatialChannel P xPa m n := by rfl

/-- Uplink received signal vector
$\mathbf{y} = \sum_{m=1}^M \sqrt{p_m} \mathbf{g}_m s_m + \mathbf{n} \in \mathbb{C}^N$ (Eq. 2). -/
noncomputable def receivedSignal (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (s : Fin M → ℂ) (noise : Fin N → ℂ) : Fin N → ℂ :=
  (∑ m : Fin M, (Real.sqrt (p m) : ℂ) • (s m • effectiveChannel P xPa m)) + noise

@[simp, grind =]
theorem receivedSignal_apply (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (s : Fin M → ℂ) (noise : Fin N → ℂ) (n : Fin N) :
    receivedSignal P xPa p s noise n =
      (∑ m : Fin M, (Real.sqrt (p m) : ℂ) * s m * effectiveChannel P xPa m n) + noise n := by
  simp only [receivedSignal, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ### Section 3: Covariance Matrices, SINRs, Sum-Rates & Feasibility -/

/-- Rank-one channel outer product $\mathbf{g}\mathbf{g}^{\mathsf{H}}$. -/
def rankOneChannel (g : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec g (star g)

theorem rankOneChannel_def (g : Fin N → ℂ) :
    rankOneChannel g = Matrix.vecMulVec g (star g) := by rfl

@[simp, grind =]
theorem rankOneChannel_apply (g : Fin N → ℂ) (i j : Fin N) :
    rankOneChannel g i j = g i * star (g j) := by rfl

/-- Interference-plus-noise covariance matrix
$\mathbf{J}_S = \sum_{i \in S} p_i \mathbf{g}_i \mathbf{g}_i^{\mathsf{H}} + \sigma^2 \mathbf{I}_N$
for a user subset $S \subseteq \mathcal{M}$. -/
noncomputable def interferenceMatrix (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ i ∈ S, (p i : ℂ) • rankOneChannel (effectiveChannel P xPa i)) +
    ((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

theorem interferenceMatrix_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) :
    interferenceMatrix P xPa p S =
      (∑ i ∈ S, (p i : ℂ) • rankOneChannel (effectiveChannel P xPa i)) +
        ((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by rfl

/-- MMSE-SIC interference-plus-noise covariance matrix $\mathbf{J}_m^{\mathrm{sic}}$
for users $i > m$. -/
noncomputable def sicInterferenceMatrix (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) : Matrix (Fin N) (Fin N) ℂ :=
  interferenceMatrix P xPa p (Finset.univ.filter (fun i ↦ m < i))

theorem sicInterferenceMatrix_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) :
    sicInterferenceMatrix P xPa p m =
      interferenceMatrix P xPa p (Finset.univ.filter (fun i ↦ m < i)) := by rfl

/-- MMSE-SIC total covariance matrix $\mathbf{T}_m^{\mathrm{sic}}$ from user $m$ onward. -/
noncomputable def sicTotalMatrix (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) : Matrix (Fin N) (Fin N) ℂ :=
  interferenceMatrix P xPa p (Finset.univ.filter (fun i ↦ m ≤ i))

theorem sicTotalMatrix_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) :
    sicTotalMatrix P xPa p m =
      interferenceMatrix P xPa p (Finset.univ.filter (fun i ↦ m ≤ i)) := by rfl

/-- MMSE-nSIC interference-plus-noise covariance matrix $\mathbf{J}_m^{\mathrm{nsic}}$
for users $i \neq m$. -/
noncomputable def nsicInterferenceMatrix (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) : Matrix (Fin N) (Fin N) ℂ :=
  interferenceMatrix P xPa p (Finset.univ.erase m)

theorem nsicInterferenceMatrix_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) :
    nsicInterferenceMatrix P xPa p m =
      interferenceMatrix P xPa p (Finset.univ.erase m) := by rfl

/-- Full multiuser received signal covariance matrix $\mathbf{T}_{\mathrm{full}}$. -/
noncomputable def fullCovarianceMatrix (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  interferenceMatrix P xPa p Finset.univ

theorem fullCovarianceMatrix_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) :
    fullCovarianceMatrix P xPa p = interferenceMatrix P xPa p Finset.univ := by rfl

/-- Real quadratic inverse form $\Re(\mathbf{g}^{\mathsf{H}} \mathbf{A}^{-1} \mathbf{g})$. -/
noncomputable def quadInvTerm (A : Matrix (Fin N) (Fin N) ℂ) (g : Fin N → ℂ) : ℝ :=
  (star g ⬝ᵥ A⁻¹ *ᵥ g).re

theorem quadInvTerm_def (A : Matrix (Fin N) (Fin N) ℂ) (g : Fin N → ℂ) :
    quadInvTerm A g = (star g ⬝ᵥ A⁻¹ *ᵥ g).re := by rfl

/-- Post-combining SINR for user $m$ under MMSE-SIC decoding (Eq. 3). -/
noncomputable def sicSinr (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) : ℝ :=
  p m * quadInvTerm (sicInterferenceMatrix P xPa p m) (effectiveChannel P xPa m)

theorem sicSinr_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) :
    sicSinr P xPa p m =
      p m * quadInvTerm (sicInterferenceMatrix P xPa p m) (effectiveChannel P xPa m) := by rfl

/-- Post-combining SINR for user $m$ under MMSE-nSIC decoding (Eq. 4). -/
noncomputable def nsicSinr (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) : ℝ :=
  p m * quadInvTerm (nsicInterferenceMatrix P xPa p m) (effectiveChannel P xPa m)

theorem nsicSinr_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) :
    nsicSinr P xPa p m =
      p m * quadInvTerm (nsicInterferenceMatrix P xPa p m) (effectiveChannel P xPa m) := by rfl

/-- Uplink achievable sum-rate $\mathcal{R}_{\mathrm{sic}}$ under MMSE-SIC combining (Eq. 3). -/
noncomputable def sumRateSic (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, Real.log (1 + sicSinr P xPa p m)

theorem sumRateSic_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) :
    sumRateSic P xPa p = ∑ m : Fin M, Real.log (1 + sicSinr P xPa p m) := by rfl

/-- Uplink achievable sum-rate $\mathcal{R}_{\mathrm{nsic}}$ under MMSE-nSIC combining (Eq. 4). -/
noncomputable def sumRateNsic (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, Real.log (1 + nsicSinr P xPa p m)

theorem sumRateNsic_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) :
    sumRateNsic P xPa p = ∑ m : Fin M, Real.log (1 + nsicSinr P xPa p m) := by rfl

/-- Permuted MMSE-SIC interference matrix under decoding-order permutation $\pi \in S_M$. -/
noncomputable def sicInterferenceMatrixPerm (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (π : Equiv.Perm (Fin M)) (m : Fin M) : Matrix (Fin N) (Fin N) ℂ :=
  interferenceMatrix P xPa p (Finset.univ.filter (fun i ↦ π m < π i))

theorem sicInterferenceMatrixPerm_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (π : Equiv.Perm (Fin M)) (m : Fin M) :
    sicInterferenceMatrixPerm P xPa p π m =
      interferenceMatrix P xPa p (Finset.univ.filter (fun i ↦ π m < π i)) := by rfl

/-- Permuted MMSE-SIC SINR for user $m$ under decoding-order permutation $\pi \in S_M$. -/
noncomputable def sicSinrPerm (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (π : Equiv.Perm (Fin M)) (m : Fin M) : ℝ :=
  p m * quadInvTerm (sicInterferenceMatrixPerm P xPa p π m) (effectiveChannel P xPa m)

theorem sicSinrPerm_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (π : Equiv.Perm (Fin M)) (m : Fin M) :
    sicSinrPerm P xPa p π m =
      p m * quadInvTerm (sicInterferenceMatrixPerm P xPa p π m) (effectiveChannel P xPa m) := by rfl

/-- Permuted MMSE-SIC sum-rate $\mathcal{R}_{\mathrm{sic}}(\pi)$ for $\pi \in S_M$. -/
noncomputable def sumRateSicPerm (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (π : Equiv.Perm (Fin M)) : ℝ :=
  ∑ m : Fin M, Real.log (1 + sicSinrPerm P xPa p π m)

theorem sumRateSicPerm_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (π : Equiv.Perm (Fin M)) :
    sumRateSicPerm P xPa p π = ∑ m : Fin M, Real.log (1 + sicSinrPerm P xPa p π m) := by rfl

@[simp, grind =]
theorem sicInterferenceMatrixPerm_refl (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) :
    sicInterferenceMatrixPerm P xPa p (Equiv.refl (Fin M)) m = sicInterferenceMatrix P xPa p m := by
  rfl

@[simp, grind =]
theorem sicSinrPerm_refl (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) :
    sicSinrPerm P xPa p (Equiv.refl (Fin M)) m = sicSinr P xPa p m := by rfl

@[simp, grind =]
theorem sumRateSicPerm_refl (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) :
    sumRateSicPerm P xPa p (Equiv.refl (Fin M)) = sumRateSic P xPa p := by rfl

/-- Transmit power feasibility constraint $0 \le p_m \le P_{\max}$ for all $m \in \mathcal{M}$
(Eq. 5b). -/
def IsFeasiblePower (P : UplinkPass N M) (p : Fin M → ℝ) : Prop :=
  ∀ m : Fin M, p m ∈ Set.Icc 0 P.Pmax

theorem isFeasiblePower_def (P : UplinkPass N M) (p : Fin M → ℝ) :
    IsFeasiblePower P p ↔ ∀ m : Fin M, p m ∈ Set.Icc 0 P.Pmax := by rfl

@[simp, grind =]
theorem isFeasiblePower_iff (P : UplinkPass N M) (p : Fin M → ℝ) :
    IsFeasiblePower P p ↔ ∀ m : Fin M, 0 ≤ p m ∧ p m ≤ P.Pmax := by rfl

/-- Every feasible user power allocation is componentwise nonnegative. -/
theorem IsFeasiblePower.nonneg {P : UplinkPass N M} {p : Fin M → ℝ}
    (hp : IsFeasiblePower P p) (m : Fin M) : 0 ≤ p m := by
  exact (hp m).1

/-- Every feasible user power allocation is componentwise bounded above by $P_{\max}$. -/
theorem IsFeasiblePower.le_Pmax {P : UplinkPass N M} {p : Fin M → ℝ}
    (hp : IsFeasiblePower P p) (m : Fin M) : p m ≤ P.Pmax := by
  exact (hp m).2

/-- Pinching-antenna position feasibility constraint $x_n^p \in [-D_x, D_x]$ for all
$n \in \mathcal{N}$ (Eq. 5c). -/
def IsFeasiblePosition (P : UplinkPass N M) (xPa : Fin N → ℝ) : Prop :=
  ∀ n : Fin N, xPa n ∈ Set.Icc (-P.Dx) P.Dx

theorem isFeasiblePosition_def (P : UplinkPass N M) (xPa : Fin N → ℝ) :
    IsFeasiblePosition P xPa ↔ ∀ n : Fin N, xPa n ∈ Set.Icc (-P.Dx) P.Dx := by rfl

@[simp, grind =]
theorem isFeasiblePosition_iff (P : UplinkPass N M) (xPa : Fin N → ℝ) :
    IsFeasiblePosition P xPa ↔ ∀ n : Fin N, -P.Dx ≤ xPa n ∧ xPa n ≤ P.Dx := by rfl

/-- Joint feasibility constraint for `(xPa, p)` in $\mathcal{P}_{\mathrm{sic}}$ and
$\mathcal{P}_{\mathrm{nsic}}$ (Eqs. 5b–5c). -/
def IsFeasibleAllocation (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) : Prop :=
  IsFeasiblePosition P xPa ∧ IsFeasiblePower P p

theorem isFeasibleAllocation_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) :
    IsFeasibleAllocation P xPa p ↔ IsFeasiblePosition P xPa ∧ IsFeasiblePower P p := by rfl

@[simp, grind =]
theorem isFeasibleAllocation_iff (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) :
    IsFeasibleAllocation P xPa p ↔ IsFeasiblePosition P xPa ∧ IsFeasiblePower P p := by rfl

end Papers.arxiv_2504_16577
