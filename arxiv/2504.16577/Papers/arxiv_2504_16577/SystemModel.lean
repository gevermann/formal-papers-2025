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

public import Papers.arxiv_2504_16577.Defs
public import Mathlib.Analysis.Matrix.PosDef
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Topology.Instances.Matrix

/-!
# System Model Analysis for Pinching-Antenna Assisted Uplink Multiuser MISO

This module develops the geometric, electromagnetic, matrix-analytic, topological, and
optimization-structural properties of the uplink pinching-antenna system (PASS) defined in
`Papers.arxiv_2504_16577.Defs`, following Jiarui Zhang, Hao Xu, Chongjun Ouyang, Qiuyun Zou,
and Hongwen Yang, *"Uplink Sum-Rate Maximization for Pinching Antenna-Assisted Multiuser MISO
Communications"*, arXiv:2504.16577v1, under standard Lean axioms.

## Main declarations

* Geometry & electromagnetic constants: `waveguideY_mem_Icc`, `waveguideY_strictMono`,
  `simulationPass_userPosition_injective`, `userPaDist_sq_eq`, `userPaDist_pos`,
  `wavelength_pos`, `pathLossCoeff_eq_wavelength_div_four_pi_sq`, `sqrt_pathLossCoeff_eq`,
  and `guidedWavelength_pos`.
* Channel norms & nonvanishing: `effectiveChannel_eq_sqrt_pathLossCoeff_mul_unitChannel`,
  `norm_phaseShiftVec`, `norm_unitChannel`, `norm_spatialChannel`, `norm_effectiveChannel`,
  `effectiveChannel_apply_ne_zero`, and `effectiveChannel_ne_zero`.
* Covariance positive definiteness & quadratic forms: `rankOneChannel_posSemidef`,
  `interferenceMatrix_posDef`, `sicInterferenceMatrix_posDef`, `nsicInterferenceMatrix_posDef`,
  `fullCovarianceMatrix_posDef`, `quadInvTerm_nonneg`, `quadInvTerm_pos`, `sicSinr_pos`,
  and `nsicSinr_pos`.
* Matrix determinant lemma & decoding-order invariance: `det_add_rankOneChannel_re`,
  `exp_sumRateSicPerm_eq_det`, `exp_sumRateSic_eq_det`, `sumRateSic_eq_log_det`, and
  `sumRateSicPerm_eq_sumRateSic`.
* Compactness, continuity & global maximizer existence: `isCompact_feasibleAllocation`,
  `nonempty_feasibleAllocation`, `continuous_sumRateSic`, `continuous_sumRateNsic`,
  `exists_isMaxOn_sumRateSic`, and `exists_isMaxOn_sumRateNsic`.
* Full-power saturation of MMSE-SIC maximizers: `sumRateSic_lt_of_power_lt`,
  `sumRateSic_le_const_Pmax`, `isMaxOn_sumRateSic_power_eq_Pmax`,
  `isMaxOn_sumRateSic_power_pos`, and `isMaxOn_sumRateSic_sicSinr_pos`.
* Conventional ULA phase-invariance: `spatialInterferenceMatrix`, `spatialSumRateSic`,
  `spatialSumRateNsic`, `rankOneChannel_effectiveChannel_conventionalX`,
  `quadInvTerm_effectiveChannel_conventionalX`, `sumRateSic_conventionalX_eq_spatial`, and
  `sumRateNsic_conventionalX_eq_spatial`.
* Post-SIC residual signal & MMSE linear combiner optimality: `sicResidualSignal`,
  `sicResidualSignal_eq`, `combinerSinr`, `mmseCombiner`, `combinerSinr_le_quadInvTerm`,
  `combinerSinr_mmseCombiner_eq`, `sicCombinerSinr_le_sicSinr`, `sicCombinerSinr_mmseCombiner_eq`,
  `nsicCombinerSinr_le_nsicSinr`, and `nsicCombinerSinr_mmseCombiner_eq`.

## Source correspondence

* Section II-A, Eqs. (1)–(4): geometry, channel norms, covariance positive definiteness,
  log-determinant identity, and decoding-order invariance of MMSE-SIC.
* Section II-B, Eqs. (5a)–(5c): feasibility compactness, continuity of $\mathcal{R}_{\mathrm{sic}}$
  and $\mathcal{R}_{\mathrm{nsic}}$, existence of global maximizers, and full-power saturation
  of MMSE-SIC maximizers.
* Section IV: phase-invariance of the conventional centered ULA baseline ($x_n^p = 0$).
-/

public section

namespace Papers.arxiv_2504_16577

open Matrix Complex
open scoped BigOperators ComplexOrder Matrix

variable {N M : ℕ}

/-! ### Section 1: Geometry, Distances & Electromagnetic Constants -/

/-- Every waveguide $y$-coordinate satisfies $-D_y \le y_n^p$ when $0 \le D_y$. -/
theorem neg_Dy_le_waveguideY (P : UplinkPass N M) (n : Fin N) (hDy : 0 ≤ P.Dy) :
    -P.Dy ≤ waveguideY P n := by
  rw [waveguideY_def, le_add_iff_nonneg_right]
  positivity

/-- Every waveguide $y$-coordinate satisfies $-D_y < y_n^p$ when $0 < D_y$. -/
theorem neg_Dy_lt_waveguideY (P : UplinkPass N M) (n : Fin N) (hDy : 0 < P.Dy) :
    -P.Dy < waveguideY P n := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos n).ne')
  rw [waveguideY_def, lt_add_iff_pos_right]
  positivity

/-- Every waveguide $y$-coordinate satisfies $y_n^p \le 0$ when $0 \le D_y$. -/
theorem waveguideY_le_zero (P : UplinkPass N M) (n : Fin N) (hDy : 0 ≤ P.Dy) :
    waveguideY P n ≤ 0 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos n).ne')
  have hn : (n.val + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.isLt
  have hdiv : ((n.val + 1 : ℝ) * P.Dy) / (N : ℝ) ≤ P.Dy :=
    (div_le_iff₀ hN).mpr (by nlinarith)
  rw [waveguideY_def]
  linarith

/-- Every waveguide $y$-coordinate lies in $[-D_y, 0]$ when $0 \le D_y$. -/
theorem waveguideY_mem_Icc (P : UplinkPass N M) (n : Fin N) (hDy : 0 ≤ P.Dy) :
    waveguideY P n ∈ Set.Icc (-P.Dy) 0 :=
  ⟨neg_Dy_le_waveguideY P n hDy, waveguideY_le_zero P n hDy⟩

/-- Waveguide $y$-coordinates are strictly increasing in the waveguide index when $0 < D_y$. -/
theorem waveguideY_strictMono (P : UplinkPass N M) (hDy : 0 < P.Dy) :
    StrictMono (waveguideY P) := by
  intro i j hij
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  have hmul : ((i.val + 1 : ℝ) * P.Dy) / (N : ℝ) < ((j.val + 1 : ℝ) * P.Dy) / (N : ℝ) :=
    div_lt_div_of_pos_right (by nlinarith) hN
  rw [waveguideY_def, waveguideY_def]
  linarith

/-- The four user locations in `simulationPass` are pairwise distinct in $\mathbb{R}^3$. -/
theorem simulationPass_userPosition_injective :
    Function.Injective (userPosition simulationPass) := by
  intro i j hij
  have h0 := congrArg (fun v ↦ v 0) hij
  simp only [userPosition_apply_zero, simulationPass_userX] at h0
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h0

/-- The user-to-pinching-antenna distance is always nonnegative. -/
theorem userPaDist_nonneg (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    0 ≤ userPaDist P xPa m n := by
  rw [userPaDist_def]
  exact norm_nonneg _

/-- Squared Euclidean distance formula
$\|\mathbf{u}_m - \bm{\psi}_n^p\|^2 = (x_m - x_n^p)^2 + (y_m - y_n^p)^2 + d^2$. -/
theorem userPaDist_sq_eq (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    (userPaDist P xPa m n) ^ 2 =
      (P.userX m - xPa n) ^ 2 + (P.userY m - waveguideY P n) ^ 2 + P.d ^ 2 := by
  rw [userPaDist_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, userPosition_apply_zero, paPosition_apply_zero,
    userPosition_apply_one, paPosition_apply_one, userPosition_apply_two,
    paPosition_apply_two, Real.norm_eq_abs, sq_abs]
  ring

/-- Explicit square-root formula for $\|\mathbf{u}_m - \bm{\psi}_n^p\|$. -/
theorem userPaDist_eq_sqrt (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    userPaDist P xPa m n =
      Real.sqrt ((P.userX m - xPa n) ^ 2 + (P.userY m - waveguideY P n) ^ 2 + P.d ^ 2) := by
  rw [← userPaDist_sq_eq, Real.sqrt_sq (userPaDist_nonneg P xPa m n)]

/-- The user-to-pinching-antenna distance is bounded below by the waveguide altitude $d \ge 0$. -/
theorem le_userPaDist_of_nonneg (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N)
    (hd : 0 ≤ P.d) : P.d ≤ userPaDist P xPa m n := by
  rw [← Real.sqrt_sq hd, userPaDist_eq_sqrt]
  exact Real.sqrt_le_sqrt
    (by linarith [sq_nonneg (P.userX m - xPa n), sq_nonneg (P.userY m - waveguideY P n)])

/-- Whenever $d > 0$, the user-to-pinching-antenna distance is strictly positive. -/
theorem userPaDist_pos (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N)
    (hd : 0 < P.d) : 0 < userPaDist P xPa m n :=
  lt_of_lt_of_le hd (le_userPaDist_of_nonneg P xPa m n hd.le)

/-- Whenever $d > 0$, the user-to-pinching-antenna distance is nonzero. -/
theorem userPaDist_ne_zero (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N)
    (hd : 0 < P.d) : userPaDist P xPa m n ≠ 0 :=
  (userPaDist_pos P xPa m n hd).ne'

/-- The free-space wavelength $\lambda$ is strictly positive when $c > 0$ and $f_c > 0$. -/
theorem wavelength_pos {P : UplinkPass N M} (hc : 0 < P.c) (hfc : 0 < P.fc) :
    0 < wavelength P := by
  rw [wavelength_def]
  exact div_pos hc hfc

/-- The free-space wavelength $\lambda$ is nonzero when $c > 0$ and $f_c > 0$. -/
theorem wavelength_ne_zero {P : UplinkPass N M} (hc : 0 < P.c) (hfc : 0 < P.fc) :
    wavelength P ≠ 0 :=
  (wavelength_pos hc hfc).ne'

/-- Identity $\eta = \left(\frac{\lambda}{4\pi}\right)^2$. -/
theorem pathLossCoeff_eq_wavelength_div_four_pi_sq (P : UplinkPass N M) :
    pathLossCoeff P = (wavelength P / (4 * Real.pi)) ^ 2 := by
  rw [pathLossCoeff_def, wavelength_def]
  ring

/-- The path-loss coefficient $\eta$ is always nonnegative. -/
theorem pathLossCoeff_nonneg (P : UplinkPass N M) : 0 ≤ pathLossCoeff P := by
  rw [pathLossCoeff_eq_wavelength_div_four_pi_sq]
  exact sq_nonneg _

/-- The path-loss coefficient $\eta$ is strictly positive when $c > 0$ and $f_c > 0$. -/
theorem pathLossCoeff_pos {P : UplinkPass N M} (hc : 0 < P.c) (hfc : 0 < P.fc) :
    0 < pathLossCoeff P := by
  rw [pathLossCoeff_def]
  have := Real.pi_pos
  positivity

/-- Amplitude path-loss factor $\eta^{1/2} = \frac{\lambda}{4\pi}$ when $c > 0$ and $f_c > 0$. -/
theorem sqrt_pathLossCoeff_eq {P : UplinkPass N M} (hc : 0 < P.c) (hfc : 0 < P.fc) :
    Real.sqrt (pathLossCoeff P) = wavelength P / (4 * Real.pi) := by
  have hpos : 0 ≤ wavelength P / (4 * Real.pi) := by
    have := wavelength_pos hc hfc
    have := Real.pi_pos
    positivity
  rw [pathLossCoeff_eq_wavelength_div_four_pi_sq, Real.sqrt_sq hpos]

/-- The amplitude path-loss factor $\eta^{1/2}$ is strictly positive when $c > 0$ and $f_c > 0$. -/
theorem sqrt_pathLossCoeff_pos {P : UplinkPass N M} (hc : 0 < P.c) (hfc : 0 < P.fc) :
    0 < Real.sqrt (pathLossCoeff P) :=
  Real.sqrt_pos.mpr (pathLossCoeff_pos hc hfc)

/-- Explicit formula $\lambda_g = \frac{c}{f_c n_{\mathrm{eff}}}$. -/
theorem guidedWavelength_eq (P : UplinkPass N M) :
    guidedWavelength P = P.c / (P.fc * P.neff) := by
  rw [guidedWavelength_def, wavelength_def, div_div]

/-- The guided wavelength $\lambda_g$ is strictly positive when $c, f_c, n_{\mathrm{eff}} > 0$. -/
theorem guidedWavelength_pos {P : UplinkPass N M}
    (hc : 0 < P.c) (hfc : 0 < P.fc) (hneff : 0 < P.neff) :
    0 < guidedWavelength P := by
  rw [guidedWavelength_def]
  exact div_pos (wavelength_pos hc hfc) hneff

/-- The guided wavelength $\lambda_g$ is nonzero when $c, f_c, n_{\mathrm{eff}} > 0$. -/
theorem guidedWavelength_ne_zero {P : UplinkPass N M}
    (hc : 0 < P.c) (hfc : 0 < P.fc) (hneff : 0 < P.neff) :
    guidedWavelength P ≠ 0 :=
  (guidedWavelength_pos hc hfc hneff).ne'

/-! ### Section 2: Channel Norms & Nonvanishing -/

/-- The effective channel decomposes as $g_{m,n} = \eta^{1/2} C_{m,n}$. -/
theorem effectiveChannel_eq_sqrt_pathLossCoeff_mul_unitChannel
    (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    effectiveChannel P xPa m n = (Real.sqrt (pathLossCoeff P) : ℂ) * unitChannel P xPa m n := by
  simp only [effectiveChannel_apply, spatialChannel_apply, unitChannel_def]
  ring

private theorem norm_exp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem exp_neg_I_mul_ofReal_mul_star (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) * star (Complex.exp (-Complex.I * (θ : ℂ))) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_exp_neg_I_mul_ofReal, one_pow, Complex.ofReal_one]

/-- Every entry of the waveguide phase shift vector $\bm{\phi}$ lies on the unit circle. -/
theorem norm_phaseShiftVec (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) :
    ‖phaseShiftVec P xPa n‖ = 1 := by
  rw [phaseShiftVec_apply]
  exact norm_exp_neg_I_mul_ofReal (waveguidePhase P xPa n)

/-- Every entry of the waveguide phase shift vector $\bm{\phi}$ is nonzero. -/
theorem phaseShiftVec_ne_zero (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) :
    phaseShiftVec P xPa n ≠ 0 := by
  rw [phaseShiftVec_apply]
  exact Complex.exp_ne_zero _

/-- Multiplying $\phi_n$ by its complex conjugate yields $1$. -/
theorem phaseShiftVec_mul_star (P : UplinkPass N M) (xPa : Fin N → ℝ) (n : Fin N) :
    phaseShiftVec P xPa n * star (phaseShiftVec P xPa n) = 1 := by
  rw [phaseShiftVec_apply]
  exact exp_neg_I_mul_ofReal_mul_star (waveguidePhase P xPa n)

/-- The magnitude of $C_{m,n}$ equals $\|\mathbf{u}_m - \bm{\psi}_n^p\|^{-1}$ whenever $d > 0$. -/
theorem norm_unitChannel (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N)
    (hd : 0 < P.d) : ‖unitChannel P xPa m n‖ = (userPaDist P xPa m n)⁻¹ := by
  have hdist : 0 < userPaDist P xPa m n := userPaDist_pos P xPa m n hd
  rw [unitChannel_def, norm_div, norm_mul, norm_phaseShiftVec,
    norm_exp_neg_I_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg hdist.le, one_mul, one_div]

/-- Product $C_{m,n} \overline{C_{m,n}} = \|\mathbf{u}_m - \bm{\psi}_n^p\|^{-2}$ in $\mathbb{C}$. -/
theorem unitChannel_mul_conj (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N)
    (hd : 0 < P.d) :
    unitChannel P xPa m n * star (unitChannel P xPa m n) =
      (((userPaDist P xPa m n) ^ 2 : ℝ) : ℂ)⁻¹ := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_unitChannel P xPa m n hd, inv_pow, Complex.ofReal_inv]

/-- Magnitude $\|h_{m,n}\| = \frac{\eta^{1/2}}{\|\mathbf{u}_m - \bm{\psi}_n^p\|}$. -/
theorem norm_spatialChannel {P : UplinkPass N M} (hP : AdmissiblePass P)
    (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    ‖spatialChannel P xPa m n‖ = Real.sqrt (pathLossCoeff P) / userPaDist P xPa m n := by
  have hdist : 0 < userPaDist P xPa m n := userPaDist_pos P xPa m n hP.hd
  rw [spatialChannel_apply, norm_div, norm_mul, norm_exp_neg_I_mul_ofReal, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg hdist.le]

/-- Magnitude $\|g_{m,n}\| = \frac{\eta^{1/2}}{\|\mathbf{u}_m - \bm{\psi}_n^p\|}$. -/
theorem norm_effectiveChannel {P : UplinkPass N M} (hP : AdmissiblePass P)
    (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    ‖effectiveChannel P xPa m n‖ = Real.sqrt (pathLossCoeff P) / userPaDist P xPa m n := by
  rw [effectiveChannel_apply, norm_mul, norm_phaseShiftVec, one_mul,
    norm_spatialChannel hP xPa m n]

/-- Every entry $g_{m,n}$ of the effective channel vector is nonzero under `AdmissiblePass`. -/
theorem effectiveChannel_apply_ne_zero {P : UplinkPass N M} (hP : AdmissiblePass P)
    (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    effectiveChannel P xPa m n ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_effectiveChannel hP xPa m n]
  exact (div_pos (sqrt_pathLossCoeff_pos hP.hc hP.hfc) (userPaDist_pos P xPa m n hP.hd)).ne'

/-- Every user's effective channel vector $\mathbf{g}_m \in \mathbb{C}^N$ is nonzero under
`AdmissiblePass`. -/
theorem effectiveChannel_ne_zero {P : UplinkPass N M} (hP : AdmissiblePass P)
    (xPa : Fin N → ℝ) (m : Fin M) :
    effectiveChannel P xPa m ≠ 0 := by
  intro h
  exact effectiveChannel_apply_ne_zero hP xPa m ⟨0, hP.hN⟩ (congrFun h ⟨0, hP.hN⟩)

/-! ### Section 3: Rank-One & Covariance Matrix PosDef / Invertibility API -/

/-- The conjugate transpose of $\mathbf{g}\mathbf{g}^{\mathsf{H}}$ is itself. -/
@[simp, grind =]
theorem rankOneChannel_conjTranspose (g : Fin N → ℂ) :
    (rankOneChannel g)ᴴ = rankOneChannel g := by
  ext i j
  simp [rankOneChannel_apply, mul_comm]

/-- Every rank-one channel matrix $\mathbf{g}\mathbf{g}^{\mathsf{H}}$ is Hermitian. -/
theorem rankOneChannel_isHermitian (g : Fin N → ℂ) : (rankOneChannel g).IsHermitian :=
  rankOneChannel_conjTranspose g

/-- Every rank-one channel matrix $\mathbf{g}\mathbf{g}^{\mathsf{H}}$ is positive semidefinite. -/
theorem rankOneChannel_posSemidef (g : Fin N → ℂ) : (rankOneChannel g).PosSemidef := by
  rw [rankOneChannel_def]
  exact Matrix.posSemidef_vecMulVec_self_star g

/-- Matrix-vector product $(\mathbf{g}\mathbf{g}^{\mathsf{H}})\mathbf{v} =
(\mathbf{g}^{\mathsf{H}}\mathbf{v})\mathbf{g}$. -/
theorem rankOneChannel_mulVec (g v : Fin N → ℂ) :
    (rankOneChannel g) *ᵥ v = (star g ⬝ᵥ v) • g := by
  ext i
  simp only [mulVec, dotProduct, rankOneChannel_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form $\mathbf{v}^{\mathsf{H}}(\mathbf{g}\mathbf{g}^{\mathsf{H}})\mathbf{v} =
\|\mathbf{g}^{\mathsf{H}}\mathbf{v}\|^2$. -/
theorem star_dotProduct_rankOneChannel_mulVec (g v : Fin N → ℂ) :
    star v ⬝ᵥ (rankOneChannel g) *ᵥ v = ((‖star g ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  have hstar : star v ⬝ᵥ g = star (star g ⬝ᵥ v) := by
    rw [← star_dotProduct_star, star_star]
  rw [rankOneChannel_mulVec, dotProduct_smul, smul_eq_mul, hstar,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Real part $\Re(\mathbf{v}^{\mathsf{H}}(\mathbf{g}\mathbf{g}^{\mathsf{H}})\mathbf{v}) =
\|\mathbf{g}^{\mathsf{H}}\mathbf{v}\|^2$. -/
theorem re_star_dotProduct_rankOneChannel_mulVec (g v : Fin N → ℂ) :
    (star v ⬝ᵥ (rankOneChannel g) *ᵥ v).re = ‖star g ⬝ᵥ v‖ ^ 2 := by
  rw [star_dotProduct_rankOneChannel_mulVec, Complex.ofReal_re]

/-- Column-row factorization of $\mathbf{g}\mathbf{g}^{\mathsf{H}}$ over `Fin 1`. -/
theorem rankOneChannel_eq_replicateCol_mul_replicateRow (g : Fin N → ℂ) :
    rankOneChannel g = Matrix.replicateCol (Fin 1) g * Matrix.replicateRow (Fin 1) (star g) := by
  rw [rankOneChannel_def]
  exact Matrix.vecMulVec_eq (Fin 1) g (star g)

/-- Inserting $m \notin S$ into $S$ adds $p_m \mathbf{g}_m \mathbf{g}_m^{\mathsf{H}}$. -/
theorem interferenceMatrix_insert (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) {m : Fin M} (hm : m ∉ S) :
    interferenceMatrix P xPa p (insert m S) =
      interferenceMatrix P xPa p S +
        (p m : ℂ) • rankOneChannel (effectiveChannel P xPa m) := by
  simp only [interferenceMatrix_def, Finset.sum_insert hm]
  abel

/-- Rank-one decomposition $\mathbf{T}_m^{\mathrm{sic}} = \mathbf{J}_m^{\mathrm{sic}} +
p_m \mathbf{g}_m \mathbf{g}_m^{\mathsf{H}}$. -/
theorem sicTotalMatrix_eq_add_rankOne (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) :
    sicTotalMatrix P xPa p m =
      sicInterferenceMatrix P xPa p m +
        (p m : ℂ) • rankOneChannel (effectiveChannel P xPa m) := by
  have hset : Finset.univ.filter (fun i : Fin M ↦ m ≤ i) =
      insert m (Finset.univ.filter (fun i : Fin M ↦ m < i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      le_iff_eq_or_lt, eq_comm]
  have hm : m ∉ Finset.univ.filter (fun i : Fin M ↦ m < i) := by simp
  rw [sicTotalMatrix_def, sicInterferenceMatrix_def, hset,
    interferenceMatrix_insert P xPa p _ hm]

/-- Rank-one decomposition $\mathbf{T}_{\mathrm{full}} = \mathbf{J}_m^{\mathrm{nsic}} +
p_m \mathbf{g}_m \mathbf{g}_m^{\mathsf{H}}$. -/
theorem fullCovarianceMatrix_eq_add_rankOne (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) :
    fullCovarianceMatrix P xPa p =
      nsicInterferenceMatrix P xPa p m +
        (p m : ℂ) • rankOneChannel (effectiveChannel P xPa m) := by
  have hset : (Finset.univ : Finset (Fin M)) = insert m (Finset.univ.erase m) :=
    (Finset.insert_erase (Finset.mem_univ m)).symm
  have hm : m ∉ Finset.univ.erase m := Finset.notMem_erase m Finset.univ
  rw [fullCovarianceMatrix_def, nsicInterferenceMatrix_def]
  conv_lhs => rw [hset]
  exact interferenceMatrix_insert P xPa p _ hm

/-- The MMSE-nSIC interference matrix equals the MMSE-SIC interference matrix plus the covariance
of already-decoded users $i < m$. -/
theorem nsicInterferenceMatrix_eq_sicInterferenceMatrix_add
    (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) :
    nsicInterferenceMatrix P xPa p m =
      sicInterferenceMatrix P xPa p m +
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i < m),
          (p i : ℂ) • rankOneChannel (effectiveChannel P xPa i) := by
  have hpart : Finset.univ.erase m =
      Finset.univ.filter (fun i : Fin M ↦ m < i) ∪
        Finset.univ.filter (fun i : Fin M ↦ i < m) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, ne_iff_lt_or_gt, or_comm]
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin M ↦ m < i))
      (Finset.univ.filter (fun i : Fin M ↦ i < m)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  simp only [nsicInterferenceMatrix_def, sicInterferenceMatrix_def, interferenceMatrix_def,
    hpart, Finset.sum_union hdisj]
  abel

/-- For any subset $S$ with $p_i \ge 0$ and $\sigma > 0$, $\mathbf{J}_S$ is positive definite. -/
theorem interferenceMatrix_posDef (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i) :
    (interferenceMatrix P xPa p S).PosDef := by
  rw [interferenceMatrix_def]
  refine Matrix.PosDef.posSemidef_add ?_ ?_
  · refine Matrix.posSemidef_sum S fun i hi ↦ ?_
    have hpi : (0 : ℂ) ≤ (p i : ℂ) :=
      Complex.nonneg_iff.mpr ⟨hp i hi, (Complex.ofReal_im (p i)).symm⟩
    exact (rankOneChannel_posSemidef (effectiveChannel P xPa i)).smul hpi
  · have hsig2 : (0 : ℂ) < ((P.sigma ^ 2 : ℝ) : ℂ) :=
      Complex.pos_iff.mpr ⟨sq_pos_of_pos hsigma, (Complex.ofReal_im (P.sigma ^ 2)).symm⟩
    exact Matrix.PosDef.one.smul hsig2

/-- Under $\sigma > 0$ and nonnegative powers on $S$, $\mathbf{J}_S$ is positive semidefinite. -/
theorem interferenceMatrix_posSemidef (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i) :
    (interferenceMatrix P xPa p S).PosSemidef :=
  (interferenceMatrix_posDef P xPa p S hsigma hp).posSemidef

/-- Under $\sigma > 0$ and nonnegative powers on $S$, $\mathbf{J}_S$ is Hermitian. -/
theorem interferenceMatrix_isHermitian (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i) :
    (interferenceMatrix P xPa p S).IsHermitian :=
  (interferenceMatrix_posDef P xPa p S hsigma hp).isHermitian

/-- Under $\sigma > 0$ and nonnegative powers on $S$, $\mathbf{J}_S$ is invertible (`IsUnit`). -/
theorem interferenceMatrix_isUnit (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i) :
    IsUnit (interferenceMatrix P xPa p S) :=
  (interferenceMatrix_posDef P xPa p S hsigma hp).isUnit

/-- Under $\sigma > 0$ and nonnegative powers on $S$, $\det(\mathbf{J}_S) \neq 0$. -/
theorem interferenceMatrix_det_ne_zero (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i) :
    (interferenceMatrix P xPa p S).det ≠ 0 :=
  ((interferenceMatrix_posSemidef P xPa p S hsigma hp).posDef_iff_det_ne_zero).mp
    (interferenceMatrix_posDef P xPa p S hsigma hp)

/-- Under $\sigma > 0$ and nonnegative powers on $S$, $\mathbf{J}_S^{-1}$ is positive definite. -/
theorem interferenceMatrix_inv_posDef (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i) :
    (interferenceMatrix P xPa p S)⁻¹.PosDef :=
  (interferenceMatrix_posDef P xPa p S hsigma hp).inv

/-- Under $\sigma > 0$ and $p_i \ge 0$ on $S$, $\mathbf{J}_S^{-1}$ is positive semidefinite. -/
theorem interferenceMatrix_inv_posSemidef (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i) :
    (interferenceMatrix P xPa p S)⁻¹.PosSemidef :=
  (interferenceMatrix_inv_posDef P xPa p S hsigma hp).posSemidef

/-- Under $\sigma > 0$ and nonnegative powers on $S$, $\mathbf{J}_S^{-1}$ is Hermitian. -/
theorem interferenceMatrix_inv_isHermitian (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i) :
    (interferenceMatrix P xPa p S)⁻¹.IsHermitian :=
  (interferenceMatrix_inv_posDef P xPa p S hsigma hp).isHermitian

/-- Right-inverse identity $\mathbf{J}_S \mathbf{J}_S^{-1} = \mathbf{I}_N$. -/
theorem interferenceMatrix_mul_inv (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i) :
    interferenceMatrix P xPa p S * (interferenceMatrix P xPa p S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (interferenceMatrix_isUnit P xPa p S hsigma hp))

/-- Left-inverse identity $\mathbf{J}_S^{-1} \mathbf{J}_S = \mathbf{I}_N$. -/
theorem interferenceMatrix_inv_mul (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) (hsigma : 0 < P.sigma) (hp : ∀ i ∈ S, 0 ≤ p i) :
    (interferenceMatrix P xPa p S)⁻¹ * interferenceMatrix P xPa p S = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (interferenceMatrix_isUnit P xPa p S hsigma hp))

/-- The MMSE-SIC interference matrix $\mathbf{J}_m^{\mathrm{sic}}$ is positive definite. -/
theorem sicInterferenceMatrix_posDef (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) :
    (sicInterferenceMatrix P xPa p m).PosDef := by
  rw [sicInterferenceMatrix_def]
  exact interferenceMatrix_posDef P xPa p _ hsigma (fun i _ ↦ hp i)

/-- The MMSE-SIC total covariance matrix $\mathbf{T}_m^{\mathrm{sic}}$ is positive definite. -/
theorem sicTotalMatrix_posDef (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) :
    (sicTotalMatrix P xPa p m).PosDef := by
  rw [sicTotalMatrix_def]
  exact interferenceMatrix_posDef P xPa p _ hsigma (fun i _ ↦ hp i)

/-- The MMSE-nSIC interference matrix $\mathbf{J}_m^{\mathrm{nsic}}$ is positive definite. -/
theorem nsicInterferenceMatrix_posDef (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) :
    (nsicInterferenceMatrix P xPa p m).PosDef := by
  rw [nsicInterferenceMatrix_def]
  exact interferenceMatrix_posDef P xPa p _ hsigma (fun i _ ↦ hp i)

/-- The full multiuser covariance matrix $\mathbf{T}_{\mathrm{full}}$ is positive definite. -/
theorem fullCovarianceMatrix_posDef (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) :
    (fullCovarianceMatrix P xPa p).PosDef := by
  rw [fullCovarianceMatrix_def]
  exact interferenceMatrix_posDef P xPa p _ hsigma (fun i _ ↦ hp i)

/-- For Hermitian $\mathbf{A}$, $\Im(\mathbf{v}^{\mathsf{H}} \mathbf{A} \mathbf{v}) = 0$. -/
theorem quadForm_im_eq_zero {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (v : Fin N → ℂ) : (star v ⬝ᵥ A *ᵥ v).im = 0 :=
  hA.im_star_dotProduct_mulVec_self v

/-- For Hermitian $\mathbf{A}$, $\mathbf{v}^{\mathsf{H}} \mathbf{A} \mathbf{v}$ equals its real
part coerced to $\mathbb{C}$. -/
theorem quadForm_eq_re {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (v : Fin N → ℂ) : star v ⬝ᵥ A *ᵥ v = ((star v ⬝ᵥ A *ᵥ v).re : ℂ) :=
  (Complex.ext (Complex.ofReal_re _)
    ((Complex.ofReal_im _).trans (quadForm_im_eq_zero hA v).symm)).symm

/-- For positive semidefinite $\mathbf{A}$,
$\Re(\mathbf{v}^{\mathsf{H}} \mathbf{A} \mathbf{v}) \ge 0$. -/
theorem quadForm_re_nonneg {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef)
    (v : Fin N → ℂ) : 0 ≤ (star v ⬝ᵥ A *ᵥ v).re :=
  hA.re_dotProduct_nonneg v

/-- For positive definite $\mathbf{A}$ and $\mathbf{v} \neq 0$,
$\Re(\mathbf{v}^{\mathsf{H}} \mathbf{A} \mathbf{v}) > 0$. -/
theorem quadForm_re_pos {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef)
    {v : Fin N → ℂ} (hv : v ≠ 0) : 0 < (star v ⬝ᵥ A *ᵥ v).re :=
  hA.re_dotProduct_pos hv

/-- For Hermitian $\mathbf{A}$, `(quadInvTerm A g : ℂ)` equals
$\mathbf{g}^{\mathsf{H}} \mathbf{A}^{-1} \mathbf{g}$. -/
theorem coe_quadInvTerm_eq {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (g : Fin N → ℂ) : (quadInvTerm A g : ℂ) = star g ⬝ᵥ A⁻¹ *ᵥ g := by
  rw [quadInvTerm_def]
  exact (quadForm_eq_re hA.inv g).symm

/-- When $\mathbf{A}$ is positive semidefinite, `quadInvTerm A g` is nonnegative. -/
theorem quadInvTerm_nonneg {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef)
    (g : Fin N → ℂ) : 0 ≤ quadInvTerm A g := by
  rw [quadInvTerm_def]
  exact quadForm_re_nonneg hA.inv g

/-- When $\mathbf{A}$ is positive definite and $\mathbf{g} \neq 0$, `quadInvTerm A g > 0`. -/
theorem quadInvTerm_pos {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef)
    {g : Fin N → ℂ} (hg : g ≠ 0) : 0 < quadInvTerm A g := by
  rw [quadInvTerm_def]
  exact quadForm_re_pos hA.inv hg

/-- Under $\sigma > 0$ and nonnegative powers, every user's MMSE-SIC SINR is nonnegative. -/
theorem sicSinr_nonneg (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M)
    (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) : 0 ≤ sicSinr P xPa p m := by
  rw [sicSinr_def]
  exact mul_nonneg (hp m)
    (quadInvTerm_nonneg (sicInterferenceMatrix_posDef P xPa p m hsigma hp).posSemidef _)

/-- Under $\sigma > 0$ and nonnegative powers, every user's MMSE-nSIC SINR is nonnegative. -/
theorem nsicSinr_nonneg (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M)
    (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) : 0 ≤ nsicSinr P xPa p m := by
  rw [nsicSinr_def]
  exact mul_nonneg (hp m)
    (quadInvTerm_nonneg (nsicInterferenceMatrix_posDef P xPa p m hsigma hp).posSemidef _)

/-- Under $\sigma > 0$ and nonnegative powers, $\mathcal{R}_{\mathrm{sic}} \ge 0$. -/
theorem sumRateSic_nonneg (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ)
    (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) : 0 ≤ sumRateSic P xPa p := by
  rw [sumRateSic_def]
  exact Finset.sum_nonneg fun m _ ↦
    Real.log_nonneg (by linarith [sicSinr_nonneg P xPa p m hsigma hp])

/-- Under $\sigma > 0$ and nonnegative powers, $\mathcal{R}_{\mathrm{nsic}} \ge 0$. -/
theorem sumRateNsic_nonneg (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ)
    (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) : 0 ≤ sumRateNsic P xPa p := by
  rw [sumRateNsic_def]
  exact Finset.sum_nonneg fun m _ ↦
    Real.log_nonneg (by linarith [nsicSinr_nonneg P xPa p m hsigma hp])

/-- Under `AdmissiblePass`, nonnegative powers, and $p_m > 0$, user $m$'s MMSE-SIC SINR is
strictly positive. -/
theorem sicSinr_pos {P : UplinkPass N M} (hP : AdmissiblePass P) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) (hp : ∀ i, 0 ≤ p i) (hpm : 0 < p m) :
    0 < sicSinr P xPa p m := by
  rw [sicSinr_def]
  exact mul_pos hpm
    (quadInvTerm_pos (sicInterferenceMatrix_posDef P xPa p m hP.hsigma hp)
      (effectiveChannel_ne_zero hP xPa m))

/-- Under `AdmissiblePass`, nonnegative powers, and $p_m > 0$, user $m$'s MMSE-nSIC SINR is
strictly positive. -/
theorem nsicSinr_pos {P : UplinkPass N M} (hP : AdmissiblePass P) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) (hp : ∀ i, 0 ≤ p i) (hpm : 0 < p m) :
    0 < nsicSinr P xPa p m := by
  rw [nsicSinr_def]
  exact mul_pos hpm
    (quadInvTerm_pos (nsicInterferenceMatrix_posDef P xPa p m hP.hsigma hp)
      (effectiveChannel_ne_zero hP xPa m))

/-! ### Section 4: Matrix Determinant Lemma & Decoding-Order Invariance -/

private theorem isHermitian_det_im_eq_zero {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    A.det.im = 0 := by
  have hconj : star A.det = A.det := by
    rw [← Matrix.det_conjTranspose, hA.eq]
  exact Complex.conj_eq_iff_im.mp hconj

private theorem isHermitian_det_eq_re {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    A.det = (A.det.re : ℂ) :=
  Complex.ext rfl (by simp [isHermitian_det_im_eq_zero hA])

private theorem posDef_det_re_pos {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef) :
    0 < J.det.re := by
  have hdet : J.det = ((∏ i : Fin N, hJ.1.eigenvalues i : ℝ) : ℂ) :=
    hJ.1.det_eq_prod_eigenvalues.trans (by push_cast; rfl)
  rw [hdet, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hJ.eigenvalues_pos i

/-- Matrix determinant lemma for rank-one channel updates:
$\Re\det(\mathbf{J} + p_m \mathbf{g}\mathbf{g}^{\mathsf{H}}) =
\Re(\det \mathbf{J}) \cdot (1 + p_m \Re(\mathbf{g}^{\mathsf{H}} \mathbf{J}^{-1} \mathbf{g}))$. -/
theorem det_add_rankOneChannel_re {J : Matrix (Fin N) (Fin N) ℂ}
    (hJ : J.PosDef) (pm : ℝ) (g : Fin N → ℂ) :
    (J + (pm : ℂ) • rankOneChannel g).det.re = J.det.re * (1 + pm * quadInvTerm J g) := by
  have hsmul : (pm : ℂ) • rankOneChannel g = Matrix.vecMulVec ((pm : ℂ) • g) (star g) := by
    ext i j
    simp [rankOneChannel_apply, Matrix.vecMulVec_apply, mul_assoc]
  have hdet := Matrix.det_add_vecMulVec hJ.isUnit ((pm : ℂ) • g) (star g)
  rw [hsmul, hdet, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    ← coe_quadInvTerm_eq hJ.isHermitian g, isHermitian_det_eq_re hJ.isHermitian]
  have hcast : (J.det.re : ℂ) * (1 + (pm : ℂ) * (quadInvTerm J g : ℂ)) =
      (((J.det.re * (1 + pm * quadInvTerm J g)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re, Complex.ofReal_re]

private theorem det_tail_eq_mul_prod_sicSinrPerm (P : UplinkPass N M)
    (xPa : Fin N → ℝ) (p : Fin M → ℝ) (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (π : Equiv.Perm (Fin M)) :
    ∀ d : ℕ, d ≤ M →
      (interferenceMatrix P xPa p
        (Finset.univ.filter (fun i : Fin M ↦ M - d ≤ (π i).val))).det.re =
      (((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det.re *
        (∏ m ∈ Finset.univ.filter (fun i : Fin M ↦ M - d ≤ (π i).val),
          (1 + sicSinrPerm P xPa p π m)) := by
  intro d hd
  induction d with
  | zero =>
    have hempty : Finset.univ.filter (fun i : Fin M ↦ M ≤ (π i).val) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      exact (π i).isLt
    simp only [Nat.sub_zero, hempty, interferenceMatrix_def, Finset.sum_empty, zero_add,
      Finset.prod_empty, mul_one]
  | succ d ih =>
    have hd_lt : d < M := Nat.lt_of_succ_le hd
    let idx : Fin M := ⟨M - (d + 1), by omega⟩
    let m0 : Fin M := π.symm idx
    have hπm0 : (π m0).val = M - (d + 1) := by simp [m0, idx]
    have hset : Finset.univ.filter (fun i : Fin M ↦ M - (d + 1) ≤ (π i).val) =
        insert m0 (Finset.univ.filter (fun i : Fin M ↦ M - d ≤ (π i).val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun hi ↦ ?_, fun h ↦ by rcases h with rfl | hi <;> omega⟩
      by_cases h_eq : (π i).val = M - (d + 1)
      · exact Or.inl (π.injective (Fin.ext (h_eq.trans hπm0.symm)))
      · exact Or.inr (by omega)
    have hm0_not_mem : m0 ∉ Finset.univ.filter (fun i : Fin M ↦ M - d ≤ (π i).val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      omega
    have htail_eq : Finset.univ.filter (fun i : Fin M ↦ M - d ≤ (π i).val) =
        Finset.univ.filter (fun i : Fin M ↦ π m0 < π i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hπm0]
      omega
    rw [hset, Finset.prod_insert hm0_not_mem, interferenceMatrix_insert P xPa p _ hm0_not_mem]
    have hJ : (interferenceMatrix P xPa p
        (Finset.univ.filter (fun i : Fin M ↦ M - d ≤ (π i).val))).PosDef :=
      interferenceMatrix_posDef P xPa p _ hsigma (fun i _ ↦ hp i)
    rw [det_add_rankOneChannel_re hJ (p m0) (effectiveChannel P xPa m0), ih hd_lt.le]
    have hsinr : p m0 * quadInvTerm
        (interferenceMatrix P xPa p (Finset.univ.filter (fun i : Fin M ↦ M - d ≤ (π i).val)))
        (effectiveChannel P xPa m0) = sicSinrPerm P xPa p π m0 := by
      rw [sicSinrPerm_def, sicInterferenceMatrixPerm_def, htail_eq]
    rw [hsinr]
    ring

/-- For any decoding-order permutation $\pi \in S_M$, $\exp(\mathcal{R}_{\mathrm{sic}}(\pi))$
equals the determinant ratio
$\frac{\Re\det(\mathbf{T}_{\mathrm{full}})}{\Re\det(\sigma^2 \mathbf{I}_N)}$. -/
theorem exp_sumRateSicPerm_eq_det (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) (π : Equiv.Perm (Fin M)) :
    Real.exp (sumRateSicPerm P xPa p π) =
      (fullCovarianceMatrix P xPa p).det.re /
        (((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det.re := by
  have h0 : Finset.univ.filter (fun i : Fin M ↦ M - M ≤ (π i).val) = Finset.univ := by
    ext i
    simp
  have htel := det_tail_eq_mul_prod_sicSinrPerm P xPa p hsigma hp π M le_rfl
  rw [h0] at htel
  have hsig_posDef : (((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef :=
    Matrix.PosDef.one.smul
      (Complex.pos_iff.mpr ⟨sq_pos_of_pos hsigma, (Complex.ofReal_im (P.sigma ^ 2)).symm⟩)
  have hsig_det_pos : 0 < (((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det.re :=
    posDef_det_re_pos hsig_posDef
  have hexp : Real.exp (sumRateSicPerm P xPa p π) =
      ∏ m : Fin M, (1 + sicSinrPerm P xPa p π m) := by
    rw [sumRateSicPerm_def, Real.exp_sum]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hsinr_nonneg : 0 ≤ sicSinrPerm P xPa p π m := by
      rw [sicSinrPerm_def, sicInterferenceMatrixPerm_def]
      exact mul_nonneg (hp m)
        (quadInvTerm_nonneg
          (interferenceMatrix_posDef P xPa p _ hsigma (fun i _ ↦ hp i)).posSemidef _)
    exact Real.exp_log (by linarith)
  rw [hexp, fullCovarianceMatrix_def, htel, mul_div_cancel_left₀ _ hsig_det_pos.ne']

/-- Exponential of $\mathcal{R}_{\mathrm{sic}}$ as a determinant ratio. -/
theorem exp_sumRateSic_eq_det (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) :
    Real.exp (sumRateSic P xPa p) =
      (fullCovarianceMatrix P xPa p).det.re /
        (((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det.re := by
  rw [← sumRateSicPerm_refl P xPa p]
  exact exp_sumRateSicPerm_eq_det P xPa p hsigma hp (Equiv.refl (Fin M))

/-- Log-determinant identity for the MMSE-SIC sum-rate $\mathcal{R}_{\mathrm{sic}}$. -/
theorem sumRateSic_eq_log_det (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) :
    sumRateSic P xPa p =
      Real.log ((fullCovarianceMatrix P xPa p).det.re /
        (((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det.re) := by
  rw [← exp_sumRateSic_eq_det P xPa p hsigma hp, Real.log_exp]

/-- Decoding-order invariance of MMSE-SIC: the achievable uplink sum-rate under MMSE-SIC is
invariant under any permutation $\pi \in S_M$ of the user decoding order. -/
theorem sumRateSicPerm_eq_sumRateSic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) (π : Equiv.Perm (Fin M)) :
    sumRateSicPerm P xPa p π = sumRateSic P xPa p := by
  apply Real.exp_injective
  rw [exp_sumRateSicPerm_eq_det P xPa p hsigma hp π, exp_sumRateSic_eq_det P xPa p hsigma hp]

/-! ### Section 5: Feasibility, Compactness, Continuity & Global Maximizer Existence -/

/-- The conventional centered antenna position profile $x_n^p = 0$ is feasible when $0 \le D_x$. -/
theorem isFeasiblePosition_conventionalX (P : UplinkPass N M) (hDx : 0 ≤ P.Dx) :
    IsFeasiblePosition P (conventionalX N) := by
  rw [isFeasiblePosition_iff]
  intro _
  simp only [conventionalX_apply]
  exact ⟨by linarith, hDx⟩

/-- The zero power allocation $p_m = 0$ is feasible when $0 \le P_{\max}$. -/
theorem isFeasiblePower_zero (P : UplinkPass N M) (hPmax : 0 ≤ P.Pmax) :
    IsFeasiblePower P (fun _ ↦ 0) := by
  rw [isFeasiblePower_iff]
  exact fun _ ↦ ⟨le_rfl, hPmax⟩

/-- The uniform maximum-power allocation $p_m = P_{\max}$ is feasible when $0 \le P_{\max}$. -/
theorem isFeasiblePower_const_Pmax (P : UplinkPass N M) (hPmax : 0 ≤ P.Pmax) :
    IsFeasiblePower P (fun _ ↦ P.Pmax) := by
  rw [isFeasiblePower_iff]
  exact fun _ ↦ ⟨hPmax, le_rfl⟩

/-- The conventional centered antenna array with full user transmit power $p_m = P_{\max}$ is a
jointly feasible allocation whenever $0 \le D_x$ and $0 \le P_{\max}$. -/
theorem isFeasibleAllocation_conventional_maxPower (P : UplinkPass N M)
    (hDx : 0 ≤ P.Dx) (hPmax : 0 ≤ P.Pmax) :
    IsFeasibleAllocation P (conventionalX N) (fun _ ↦ P.Pmax) :=
  (isFeasibleAllocation_iff P _ _).mpr
    ⟨isFeasiblePosition_conventionalX P hDx, isFeasiblePower_const_Pmax P hPmax⟩

/-- The joint feasible allocation set is compact in `(Fin N → ℝ) × (Fin M → ℝ)`. -/
theorem isCompact_feasibleAllocation (P : UplinkPass N M) :
    IsCompact {z : (Fin N → ℝ) × (Fin M → ℝ) | IsFeasibleAllocation P z.1 z.2} := by
  have heq : {z : (Fin N → ℝ) × (Fin M → ℝ) | IsFeasibleAllocation P z.1 z.2} =
      (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-P.Dx) P.Dx) ×ˢ
        (Set.pi Set.univ fun _ : Fin M ↦ Set.Icc 0 P.Pmax) := by
    ext ⟨xPa, p⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ_pi, Set.mem_Icc,
      isFeasibleAllocation_iff, isFeasiblePosition_iff, isFeasiblePower_iff]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Whenever $0 \le D_x$ and $0 \le P_{\max}$, the feasible allocation set is nonempty. -/
theorem nonempty_feasibleAllocation (P : UplinkPass N M) (hDx : 0 ≤ P.Dx) (hPmax : 0 ≤ P.Pmax) :
    ({z : (Fin N → ℝ) × (Fin M → ℝ) | IsFeasibleAllocation P z.1 z.2}).Nonempty :=
  ⟨(conventionalX N, fun _ ↦ P.Pmax), isFeasibleAllocation_conventional_maxPower P hDx hPmax⟩

private theorem continuous_userPaDist (P : UplinkPass N M) (m : Fin M) (n : Fin N) :
    Continuous (fun xPa : Fin N → ℝ ↦ userPaDist P xPa m n) := by
  have heq : (fun xPa : Fin N → ℝ ↦ userPaDist P xPa m n) = fun xPa ↦
      Real.sqrt ((P.userX m - xPa n) ^ 2 + (P.userY m - waveguideY P n) ^ 2 + P.d ^ 2) :=
    funext fun xPa ↦ userPaDist_eq_sqrt P xPa m n
  rw [heq]
  fun_prop

private theorem continuous_phaseShiftVec (P : UplinkPass N M) (n : Fin N) :
    Continuous (fun xPa : Fin N → ℝ ↦ phaseShiftVec P xPa n) := by
  have heq : (fun xPa : Fin N → ℝ ↦ phaseShiftVec P xPa n) = fun xPa ↦
      Complex.exp (-Complex.I * (((2 * Real.pi / guidedWavelength P) * (xPa n - P.x0) : ℝ) : ℂ)) :=
    funext fun xPa ↦ by rw [phaseShiftVec_apply, waveguidePhase_def]
  rw [heq]
  fun_prop

private theorem continuous_spatialChannel {P : UplinkPass N M} (hd : 0 < P.d)
    (m : Fin M) (n : Fin N) :
    Continuous (fun xPa : Fin N → ℝ ↦ spatialChannel P xPa m n) := by
  have hdist : Continuous (fun xPa : Fin N → ℝ ↦ userPaDist P xPa m n) :=
    continuous_userPaDist P m n
  have hnum : Continuous (fun xPa : Fin N → ℝ ↦
      (Real.sqrt (pathLossCoeff P) : ℂ) *
        Complex.exp (-Complex.I *
          ((2 * Real.pi / wavelength P * userPaDist P xPa m n : ℝ) : ℂ))) := by
    fun_prop
  have hden : Continuous (fun xPa : Fin N → ℝ ↦ (userPaDist P xPa m n : ℂ)) :=
    Complex.continuous_ofReal.comp hdist
  have hne : ∀ xPa : Fin N → ℝ, (userPaDist P xPa m n : ℂ) ≠ 0 :=
    fun xPa ↦ Complex.ofReal_ne_zero.mpr (userPaDist_ne_zero P xPa m n hd)
  have heq : (fun xPa : Fin N → ℝ ↦ spatialChannel P xPa m n) = fun xPa ↦
      ((Real.sqrt (pathLossCoeff P) : ℂ) *
        Complex.exp (-Complex.I *
          ((2 * Real.pi / wavelength P * userPaDist P xPa m n : ℝ) : ℂ))) /
        (userPaDist P xPa m n : ℂ) :=
    funext fun xPa ↦ spatialChannel_apply P xPa m n
  rw [heq]
  exact hnum.div hden hne

private theorem continuous_effectiveChannel {P : UplinkPass N M} (hd : 0 < P.d) (m : Fin M) :
    Continuous (fun xPa : Fin N → ℝ ↦ effectiveChannel P xPa m) := by
  refine continuous_pi fun n ↦ ?_
  have heq : (fun xPa : Fin N → ℝ ↦ effectiveChannel P xPa m n) = fun xPa ↦
      phaseShiftVec P xPa n * spatialChannel P xPa m n :=
    funext fun xPa ↦ effectiveChannel_apply P xPa m n
  rw [heq]
  exact (continuous_phaseShiftVec P n).mul (continuous_spatialChannel hd m n)

private theorem continuous_finset_sum_aux {ι X Y : Type*} [TopologicalSpace X]
    [AddCommMonoid Y] [TopologicalSpace Y] [ContinuousAdd Y]
    (s : Finset ι) {f : ι → X → Y} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_finset_sum_aux {ι X Y : Type*} [TopologicalSpace X]
    [AddCommMonoid Y] [TopologicalSpace Y] [ContinuousAdd Y]
    {t : Set X} (s : Finset ι) {f : ι → X → Y} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_interferenceMatrix {P : UplinkPass N M} (hd : 0 < P.d)
    (S : Finset (Fin M)) :
    Continuous (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ interferenceMatrix P z.1 z.2 S) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ interferenceMatrix P z.1 z.2 S i j) = fun z ↦
      (∑ k ∈ S, (z.2 k : ℂ) * (effectiveChannel P z.1 k i * star (effectiveChannel P z.1 k j))) +
        ((P.sigma ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
    ext z
    simp [interferenceMatrix_def, rankOneChannel_apply, Matrix.sum_apply]
  rw [heq]
  refine (continuous_finset_sum_aux S fun k _ ↦ ?_).add continuous_const
  have hp : Continuous (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ (z.2 k : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply k).comp continuous_snd)
  have hgi : Continuous (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ effectiveChannel P z.1 k i) :=
    ((continuous_apply i).comp (continuous_effectiveChannel hd k)).comp continuous_fst
  have hgj : Continuous (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ star (effectiveChannel P z.1 k j)) :=
    continuous_star.comp
      (((continuous_apply j).comp (continuous_effectiveChannel hd k)).comp continuous_fst)
  exact hp.mul (hgi.mul hgj)

private theorem continuousOn_quadInvTerm_interferenceMatrix {P : UplinkPass N M}
    (hP : AdmissiblePass P) (S : Finset (Fin M)) (m : Fin M) :
    ContinuousOn
      (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦
        quadInvTerm (interferenceMatrix P z.1 z.2 S) (effectiveChannel P z.1 m))
      {z | ∀ i, 0 ≤ z.2 i} := by
  have hA : Continuous (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ interferenceMatrix P z.1 z.2 S) :=
    continuous_interferenceMatrix hP.hd S
  have hinv_eq : ∀ A : Matrix (Fin N) (Fin N) ℂ, A⁻¹ = A.det⁻¹ • A.adjugate := fun A ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hAinv : ContinuousOn
      (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ (interferenceMatrix P z.1 z.2 S)⁻¹)
      {z | ∀ i, 0 ≤ z.2 i} := by
    have hdet_ne : ∀ z ∈ {z : (Fin N → ℝ) × (Fin M → ℝ) | ∀ i, 0 ≤ z.2 i},
        (interferenceMatrix P z.1 z.2 S).det ≠ 0 :=
      fun z hz ↦ interferenceMatrix_det_ne_zero P z.1 z.2 S hP.hsigma (fun i _ ↦ hz i)
    have heq : (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ (interferenceMatrix P z.1 z.2 S)⁻¹) =
        fun z ↦ (interferenceMatrix P z.1 z.2 S).det⁻¹ •
          (interferenceMatrix P z.1 z.2 S).adjugate :=
      funext fun z ↦ hinv_eq _
    rw [heq]
    exact (hA.matrix_det.continuousOn.inv₀ hdet_ne).smul hA.matrix_adjugate.continuousOn
  have heq : (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦
      quadInvTerm (interferenceMatrix P z.1 z.2 S) (effectiveChannel P z.1 m)) =
      fun z ↦
        (∑ i : Fin N, star (effectiveChannel P z.1 m i) *
          ∑ j : Fin N, (interferenceMatrix P z.1 z.2 S)⁻¹ i j *
            effectiveChannel P z.1 m j).re := by
    ext z
    simp [quadInvTerm_def, dotProduct, mulVec]
  rw [heq]
  refine Complex.continuous_re.comp_continuousOn ?_
  refine continuousOn_finset_sum_aux Finset.univ fun i _ ↦ ?_
  have hsi : ContinuousOn (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦
      star (effectiveChannel P z.1 m i)) {z | ∀ k, 0 ≤ z.2 k} :=
    (continuous_star.comp
      (((continuous_apply i).comp (continuous_effectiveChannel hP.hd m)).comp
        continuous_fst)).continuousOn
  refine hsi.mul (continuousOn_finset_sum_aux Finset.univ fun j _ ↦ ?_)
  have hAij : ContinuousOn (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦
      (interferenceMatrix P z.1 z.2 S)⁻¹ i j) {z | ∀ k, 0 ≤ z.2 k} :=
    (continuous_apply_apply i j).comp_continuousOn hAinv
  have hgj : ContinuousOn (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦
      effectiveChannel P z.1 m j) {z | ∀ k, 0 ≤ z.2 k} :=
    (((continuous_apply j).comp (continuous_effectiveChannel hP.hd m)).comp
      continuous_fst).continuousOn
  exact hAij.mul hgj

/-- Under `AdmissiblePass`, the MMSE-SIC sum-rate is continuous on the nonnegative-power cone. -/
theorem continuous_sumRateSic {P : UplinkPass N M} (hP : AdmissiblePass P) :
    ContinuousOn (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ sumRateSic P z.1 z.2)
      {z | ∀ m, 0 ≤ z.2 m} := by
  have heq : (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ sumRateSic P z.1 z.2) =
      fun z ↦ ∑ m : Fin M, Real.log (1 + sicSinr P z.1 z.2 m) :=
    funext fun z ↦ sumRateSic_def P z.1 z.2
  rw [heq]
  refine continuousOn_finset_sum_aux Finset.univ fun m _ ↦ ?_
  have hsinr : ContinuousOn (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ sicSinr P z.1 z.2 m)
      {z | ∀ i, 0 ≤ z.2 i} := by
    have hsm : (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ sicSinr P z.1 z.2 m) =
        fun z ↦ z.2 m * quadInvTerm
          (interferenceMatrix P z.1 z.2 (Finset.univ.filter fun i ↦ m < i))
          (effectiveChannel P z.1 m) :=
      funext fun z ↦ by rw [sicSinr_def, sicInterferenceMatrix_def]
    rw [hsm]
    exact (((continuous_apply m).comp continuous_snd).continuousOn).mul
      (continuousOn_quadInvTerm_interferenceMatrix hP _ m)
  refine (continuousOn_const.add hsinr).log fun z hz ↦ ?_
  change 1 + sicSinr P z.1 z.2 m ≠ 0
  linarith [sicSinr_nonneg P z.1 z.2 m hP.hsigma hz]

/-- Under `AdmissiblePass`, the MMSE-nSIC sum-rate is continuous on the nonnegative-power cone. -/
theorem continuous_sumRateNsic {P : UplinkPass N M} (hP : AdmissiblePass P) :
    ContinuousOn (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ sumRateNsic P z.1 z.2)
      {z | ∀ m, 0 ≤ z.2 m} := by
  have heq : (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ sumRateNsic P z.1 z.2) =
      fun z ↦ ∑ m : Fin M, Real.log (1 + nsicSinr P z.1 z.2 m) :=
    funext fun z ↦ sumRateNsic_def P z.1 z.2
  rw [heq]
  refine continuousOn_finset_sum_aux Finset.univ fun m _ ↦ ?_
  have hsinr : ContinuousOn (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ nsicSinr P z.1 z.2 m)
      {z | ∀ i, 0 ≤ z.2 i} := by
    have hsm : (fun z : (Fin N → ℝ) × (Fin M → ℝ) ↦ nsicSinr P z.1 z.2 m) =
        fun z ↦ z.2 m * quadInvTerm
          (interferenceMatrix P z.1 z.2 (Finset.univ.erase m))
          (effectiveChannel P z.1 m) :=
      funext fun z ↦ by rw [nsicSinr_def, nsicInterferenceMatrix_def]
    rw [hsm]
    exact (((continuous_apply m).comp continuous_snd).continuousOn).mul
      (continuousOn_quadInvTerm_interferenceMatrix hP _ m)
  refine (continuousOn_const.add hsinr).log fun z hz ↦ ?_
  change 1 + nsicSinr P z.1 z.2 m ≠ 0
  linarith [nsicSinr_nonneg P z.1 z.2 m hP.hsigma hz]

/-- Under `AdmissiblePass`, the MMSE-SIC uplink sum-rate attains a global maximum over the compact
feasible allocation set. -/
theorem exists_isMaxOn_sumRateSic {P : UplinkPass N M} (hP : AdmissiblePass P) :
    ∃ xPaStar pStar, IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p, IsFeasibleAllocation P xPa p →
        sumRateSic P xPa p ≤ sumRateSic P xPaStar pStar := by
  have hsub : {z : (Fin N → ℝ) × (Fin M → ℝ) | IsFeasibleAllocation P z.1 z.2} ⊆
      {z | ∀ m, 0 ≤ z.2 m} := fun z hz m ↦ ((isFeasibleAllocation_iff P _ _).mp hz).2.nonneg m
  obtain ⟨⟨xPaStar, pStar⟩, hmem, hmax⟩ :=
    (isCompact_feasibleAllocation P).exists_isMaxOn
      (nonempty_feasibleAllocation P hP.Dx_nonneg hP.Pmax_nonneg)
      ((continuous_sumRateSic hP).mono hsub)
  refine ⟨xPaStar, pStar, hmem, fun xPa p hfeas ↦ ?_⟩
  exact isMaxOn_iff.mp hmax (xPa, p) hfeas

/-- Under `AdmissiblePass`, the MMSE-nSIC uplink sum-rate attains a global maximum over the compact
feasible allocation set. -/
theorem exists_isMaxOn_sumRateNsic {P : UplinkPass N M} (hP : AdmissiblePass P) :
    ∃ xPaStar pStar, IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p, IsFeasibleAllocation P xPa p →
        sumRateNsic P xPa p ≤ sumRateNsic P xPaStar pStar := by
  have hsub : {z : (Fin N → ℝ) × (Fin M → ℝ) | IsFeasibleAllocation P z.1 z.2} ⊆
      {z | ∀ m, 0 ≤ z.2 m} := fun z hz m ↦ ((isFeasibleAllocation_iff P _ _).mp hz).2.nonneg m
  obtain ⟨⟨xPaStar, pStar⟩, hmem, hmax⟩ :=
    (isCompact_feasibleAllocation P).exists_isMaxOn
      (nonempty_feasibleAllocation P hP.Dx_nonneg hP.Pmax_nonneg)
      ((continuous_sumRateNsic hP).mono hsub)
  refine ⟨xPaStar, pStar, hmem, fun xPa p hfeas ↦ ?_⟩
  exact isMaxOn_iff.mp hmax (xPa, p) hfeas

/-! ### Section 6: Power Saturation of MMSE-SIC Global Maximizers -/

/-- Strictly increasing any single user's transmit power strictly increases the MMSE-SIC uplink
sum-rate under `AdmissiblePass`. -/
theorem sumRateSic_lt_of_power_lt {P : UplinkPass N M} (hP : AdmissiblePass P)
    (xPa : Fin N → ℝ) (p : Fin M → ℝ) (hp : ∀ i, 0 ≤ p i) {m : Fin M} {q : ℝ} (hq : p m < q) :
    sumRateSic P xPa p < sumRateSic P xPa (Function.update p m q) := by
  let p' : Fin M → ℝ := Function.update p m q
  have hp' : ∀ i, 0 ≤ p' i := by
    intro i
    by_cases him : i = m
    · subst him
      simp only [p', Function.update_self]
      linarith [hp i]
    · simp only [p', Function.update_of_ne him]
      exact hp i
  have hcov : fullCovarianceMatrix P xPa p' =
      fullCovarianceMatrix P xPa p +
        ((q - p m : ℝ) : ℂ) • rankOneChannel (effectiveChannel P xPa m) := by
    rw [fullCovarianceMatrix_eq_add_rankOne P xPa p' m,
      fullCovarianceMatrix_eq_add_rankOne P xPa p m]
    have hnsic : nsicInterferenceMatrix P xPa p' m = nsicInterferenceMatrix P xPa p m := by
      simp only [nsicInterferenceMatrix_def, interferenceMatrix_def]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≠ m := (Finset.mem_erase.mp hi).1
      simp only [p', Function.update_of_ne him]
    rw [hnsic, add_assoc]
    congr 1
    rw [← add_smul]
    congr 1
    simp only [p', Function.update_self]
    push_cast
    ring
  have hJ : (fullCovarianceMatrix P xPa p).PosDef :=
    fullCovarianceMatrix_posDef P xPa p hP.hsigma hp
  have hdet_eq : (fullCovarianceMatrix P xPa p').det.re =
      (fullCovarianceMatrix P xPa p).det.re *
        (1 + (q - p m) * quadInvTerm (fullCovarianceMatrix P xPa p)
          (effectiveChannel P xPa m)) := by
    rw [hcov, det_add_rankOneChannel_re hJ (q - p m) (effectiveChannel P xPa m)]
  have hJdet_pos : 0 < (fullCovarianceMatrix P xPa p).det.re := posDef_det_re_pos hJ
  have hqinv_pos :
      0 < quadInvTerm (fullCovarianceMatrix P xPa p) (effectiveChannel P xPa m) :=
    quadInvTerm_pos hJ (effectiveChannel_ne_zero hP xPa m)
  have hfac : 1 < 1 + (q - p m) *
      quadInvTerm (fullCovarianceMatrix P xPa p) (effectiveChannel P xPa m) := by
    linarith [mul_pos (sub_pos.mpr hq) hqinv_pos]
  have hdet_lt :
      (fullCovarianceMatrix P xPa p).det.re < (fullCovarianceMatrix P xPa p').det.re := by
    rw [hdet_eq]
    nlinarith
  have hsig_posDef : (((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef :=
    Matrix.PosDef.one.smul
      (Complex.pos_iff.mpr ⟨sq_pos_of_pos hP.hsigma, (Complex.ofReal_im (P.sigma ^ 2)).symm⟩)
  have hsig_pos : 0 < (((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det.re :=
    posDef_det_re_pos hsig_posDef
  rw [sumRateSic_eq_log_det P xPa p hP.hsigma hp, sumRateSic_eq_log_det P xPa p' hP.hsigma hp']
  exact Real.log_lt_log (div_pos hJdet_pos hsig_pos) (div_lt_div_of_pos_right hdet_lt hsig_pos)

/-- For any fixed PA positions, uniform maximum transmit power $p_m = P_{\max}$ dominates every
feasible power allocation under MMSE-SIC. -/
theorem sumRateSic_le_const_Pmax {P : UplinkPass N M} (hP : AdmissiblePass P)
    (xPa : Fin N → ℝ) {p : Fin M → ℝ} (hp : IsFeasiblePower P p) :
    sumRateSic P xPa p ≤ sumRateSic P xPa (fun _ ↦ P.Pmax) := by
  classical
  suffices hS : ∀ S : Finset (Fin M),
      sumRateSic P xPa p ≤ sumRateSic P xPa (fun m ↦ if m ∈ S then P.Pmax else p m) by
    simpa using hS Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert m S hm ih =>
    let pS : Fin M → ℝ := fun i ↦ if i ∈ S then P.Pmax else p i
    have hpS_nonneg : ∀ i, 0 ≤ pS i := by
      intro i
      by_cases hi : i ∈ S
      · simp [pS, hi, hP.Pmax_nonneg]
      · simp [pS, hi, hp.nonneg i]
    have hupd : (fun i ↦ if i ∈ insert m S then P.Pmax else p i) =
        Function.update pS m P.Pmax := by
      ext i
      by_cases him : i = m
      · subst him
        simp
      · simp [pS, him]
    rw [hupd]
    have hm_le : pS m ≤ P.Pmax := by
      simp [pS, hm, hp.le_Pmax m]
    rcases lt_or_eq_of_le hm_le with hlt | heq
    · exact ih.trans (sumRateSic_lt_of_power_lt hP xPa pS hpS_nonneg hlt).le
    · have hsame : Function.update pS m P.Pmax = pS := by
        rw [← heq, Function.update_eq_self]
      rw [hsame]
      exact ih

/-- Every global maximizer of $\mathcal{R}_{\mathrm{sic}}$ over the feasible allocation set
saturates all individual user power budgets: $p_m^\star = P_{\max}$ for every $m$. -/
theorem isMaxOn_sumRateSic_power_eq_Pmax {P : UplinkPass N M} (hP : AdmissiblePass P)
    {xPaStar : Fin N → ℝ} {pStar : Fin M → ℝ}
    (hfeas : IsFeasibleAllocation P xPaStar pStar)
    (hmax : ∀ xPa p, IsFeasibleAllocation P xPa p →
      sumRateSic P xPa p ≤ sumRateSic P xPaStar pStar) :
    ∀ m, pStar m = P.Pmax := by
  have hfeas' := (isFeasibleAllocation_iff P xPaStar pStar).mp hfeas
  intro m
  rcases lt_or_eq_of_le (hfeas'.2.le_Pmax m) with hlt | heq
  · exfalso
    let p' : Fin M → ℝ := Function.update pStar m P.Pmax
    have hp'_feas : IsFeasiblePower P p' := by
      rw [isFeasiblePower_iff]
      intro i
      by_cases him : i = m
      · subst him
        simp [p', hP.Pmax_nonneg]
      · simp only [p', Function.update_of_ne him]
        exact ⟨hfeas'.2.nonneg i, hfeas'.2.le_Pmax i⟩
    have hlt_rate := sumRateSic_lt_of_power_lt hP xPaStar pStar hfeas'.2.nonneg hlt
    have hle_rate := hmax xPaStar p' ((isFeasibleAllocation_iff P _ _).mpr ⟨hfeas'.1, hp'_feas⟩)
    linarith
  · exact heq

/-- Every global maximizer of $\mathcal{R}_{\mathrm{sic}}$ has strictly positive transmit power
$p_m^\star > 0$ for every user $m$. -/
theorem isMaxOn_sumRateSic_power_pos {P : UplinkPass N M} (hP : AdmissiblePass P)
    {xPaStar : Fin N → ℝ} {pStar : Fin M → ℝ}
    (hfeas : IsFeasibleAllocation P xPaStar pStar)
    (hmax : ∀ xPa p, IsFeasibleAllocation P xPa p →
      sumRateSic P xPa p ≤ sumRateSic P xPaStar pStar) :
    ∀ m, 0 < pStar m := by
  intro m
  rw [isMaxOn_sumRateSic_power_eq_Pmax hP hfeas hmax m]
  exact hP.hPmax

/-- Every global maximizer of $\mathcal{R}_{\mathrm{sic}}$ achieves strictly positive MMSE-SIC SINR
for every user $m$. -/
theorem isMaxOn_sumRateSic_sicSinr_pos {P : UplinkPass N M} (hP : AdmissiblePass P)
    {xPaStar : Fin N → ℝ} {pStar : Fin M → ℝ}
    (hfeas : IsFeasibleAllocation P xPaStar pStar)
    (hmax : ∀ xPa p, IsFeasibleAllocation P xPa p →
      sumRateSic P xPa p ≤ sumRateSic P xPaStar pStar) :
    ∀ m, 0 < sicSinr P xPaStar pStar m :=
  fun m ↦ sicSinr_pos hP xPaStar pStar m
    (((isFeasibleAllocation_iff P xPaStar pStar).mp hfeas).2.nonneg)
    (isMaxOn_sumRateSic_power_pos hP hfeas hmax m)

/-! ### Section 7: Conventional ULA Phase-Invariance -/

/-- Purely spatial interference-plus-noise covariance matrix formed from $\mathbf{h}_i$ without
in-waveguide phase shifts. -/
noncomputable def spatialInterferenceMatrix (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ i ∈ S, (p i : ℂ) • rankOneChannel (spatialChannel P xPa i)) +
    ((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Definitional unfolding of `spatialInterferenceMatrix`. -/
theorem spatialInterferenceMatrix_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (S : Finset (Fin M)) :
    spatialInterferenceMatrix P xPa p S =
      (∑ i ∈ S, (p i : ℂ) • rankOneChannel (spatialChannel P xPa i)) +
        ((P.sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by rfl

/-- Purely spatial MMSE-SIC uplink sum-rate without in-waveguide phase shifts. -/
noncomputable def spatialSumRateSic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M,
    Real.log (1 + p m *
      quadInvTerm
        (spatialInterferenceMatrix P xPa p (Finset.univ.filter fun i ↦ m < i))
        (spatialChannel P xPa m))

/-- Definitional unfolding of `spatialSumRateSic`. -/
theorem spatialSumRateSic_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) :
    spatialSumRateSic P xPa p =
      ∑ m : Fin M,
        Real.log (1 + p m *
          quadInvTerm
            (spatialInterferenceMatrix P xPa p (Finset.univ.filter fun i ↦ m < i))
            (spatialChannel P xPa m)) := by rfl

/-- Purely spatial MMSE-nSIC uplink sum-rate without in-waveguide phase shifts. -/
noncomputable def spatialSumRateNsic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M,
    Real.log (1 + p m *
      quadInvTerm
        (spatialInterferenceMatrix P xPa p (Finset.univ.erase m))
        (spatialChannel P xPa m))

/-- Definitional unfolding of `spatialSumRateNsic`. -/
theorem spatialSumRateNsic_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) :
    spatialSumRateNsic P xPa p =
      ∑ m : Fin M,
        Real.log (1 + p m *
          quadInvTerm
            (spatialInterferenceMatrix P xPa p (Finset.univ.erase m))
            (spatialChannel P xPa m)) := by rfl

private theorem phaseShiftVec_conventionalX_eq (P : UplinkPass N M) (n : Fin N) :
    phaseShiftVec P (conventionalX N) n =
      Complex.exp (-Complex.I * (((2 * Real.pi / guidedWavelength P) * (0 - P.x0) : ℝ) : ℂ)) := by
  rw [phaseShiftVec_apply, waveguidePhase_def, conventionalX_apply]

/-- At the conventional centered array profile $x_n^p = 0$, the rank-one effective channel
outer product equals the purely spatial outer product. -/
theorem rankOneChannel_effectiveChannel_conventionalX (P : UplinkPass N M) (m : Fin M) :
    rankOneChannel (effectiveChannel P (conventionalX N) m) =
      rankOneChannel (spatialChannel P (conventionalX N) m) := by
  let θ0 : ℝ := (2 * Real.pi / guidedWavelength P) * (0 - P.x0)
  let c0 : ℂ := Complex.exp (-Complex.I * (θ0 : ℂ))
  have hc0 : c0 * star c0 = 1 := exp_neg_I_mul_ofReal_mul_star θ0
  ext i j
  simp only [rankOneChannel_apply, effectiveChannel_apply, phaseShiftVec_conventionalX_eq,
    star_mul']
  change c0 * spatialChannel P (conventionalX N) m i *
      (star c0 * star (spatialChannel P (conventionalX N) m j)) =
    spatialChannel P (conventionalX N) m i * star (spatialChannel P (conventionalX N) m j)
  calc
    c0 * spatialChannel P (conventionalX N) m i *
        (star c0 * star (spatialChannel P (conventionalX N) m j))
      = (c0 * star c0) *
          (spatialChannel P (conventionalX N) m i *
            star (spatialChannel P (conventionalX N) m j)) := by ring
    _ = spatialChannel P (conventionalX N) m i *
          star (spatialChannel P (conventionalX N) m j) := by rw [hc0, one_mul]

/-- At the conventional centered array profile $x_n^p = 0$, the quadratic inverse form of the
effective channel equals that of the purely spatial channel for every matrix $\mathbf{A}$. -/
theorem quadInvTerm_effectiveChannel_conventionalX (P : UplinkPass N M)
    (A : Matrix (Fin N) (Fin N) ℂ) (m : Fin M) :
    quadInvTerm A (effectiveChannel P (conventionalX N) m) =
      quadInvTerm A (spatialChannel P (conventionalX N) m) := by
  let θ0 : ℝ := (2 * Real.pi / guidedWavelength P) * (0 - P.x0)
  let c0 : ℂ := Complex.exp (-Complex.I * (θ0 : ℂ))
  have hc0 : c0 * star c0 = 1 := exp_neg_I_mul_ofReal_mul_star θ0
  have heff : effectiveChannel P (conventionalX N) m =
      c0 • spatialChannel P (conventionalX N) m := by
    ext n
    simp only [effectiveChannel_apply, phaseShiftVec_conventionalX_eq, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [quadInvTerm_def, quadInvTerm_def, heff, star_smul, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hmul : star c0 * (c0 * (star (spatialChannel P (conventionalX N) m) ⬝ᵥ
      A⁻¹ *ᵥ spatialChannel P (conventionalX N) m)) =
      star (spatialChannel P (conventionalX N) m) ⬝ᵥ
        A⁻¹ *ᵥ spatialChannel P (conventionalX N) m := by
    calc
      star c0 * (c0 * (star (spatialChannel P (conventionalX N) m) ⬝ᵥ
          A⁻¹ *ᵥ spatialChannel P (conventionalX N) m))
        = (c0 * star c0) * (star (spatialChannel P (conventionalX N) m) ⬝ᵥ
            A⁻¹ *ᵥ spatialChannel P (conventionalX N) m) := by ring
      _ = star (spatialChannel P (conventionalX N) m) ⬝ᵥ
            A⁻¹ *ᵥ spatialChannel P (conventionalX N) m := by rw [hc0, one_mul]
  rw [hmul]

private theorem interferenceMatrix_conventionalX_eq_spatial (P : UplinkPass N M)
    (p : Fin M → ℝ) (S : Finset (Fin M)) :
    interferenceMatrix P (conventionalX N) p S =
      spatialInterferenceMatrix P (conventionalX N) p S := by
  simp only [interferenceMatrix_def, spatialInterferenceMatrix_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rankOneChannel_effectiveChannel_conventionalX]

/-- At the conventional centered array profile $x_n^p = 0$, the MMSE-SIC sum-rate equals the
purely spatial-channel sum-rate, independent of the waveguide phase parameters. -/
theorem sumRateSic_conventionalX_eq_spatial (P : UplinkPass N M) (p : Fin M → ℝ) :
    sumRateSic P (conventionalX N) p = spatialSumRateSic P (conventionalX N) p := by
  rw [sumRateSic_def, spatialSumRateSic_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sicSinr_def, sicInterferenceMatrix_def, interferenceMatrix_conventionalX_eq_spatial,
    quadInvTerm_effectiveChannel_conventionalX]

/-- At the conventional centered array profile $x_n^p = 0$, the MMSE-nSIC sum-rate equals the
purely spatial-channel sum-rate, independent of the waveguide phase parameters. -/
theorem sumRateNsic_conventionalX_eq_spatial (P : UplinkPass N M) (p : Fin M → ℝ) :
    sumRateNsic P (conventionalX N) p = spatialSumRateNsic P (conventionalX N) p := by
  rw [sumRateNsic_def, spatialSumRateNsic_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nsicSinr_def, nsicInterferenceMatrix_def, interferenceMatrix_conventionalX_eq_spatial,
    quadInvTerm_effectiveChannel_conventionalX]

/-! ### Section 8: Post-SIC Residual Signal & MMSE Linear Combiner Optimality -/

/-- Post-SIC residual received signal vector for user $m$ after cancelling users $i < m$:
$\tilde{\mathbf{y}}_m = \mathbf{y} - \sum_{i < m} \sqrt{p_i} s_i \mathbf{g}_i$. -/
noncomputable def sicResidualSignal (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (s : Fin M → ℂ) (noise : Fin N → ℂ) (m : Fin M) : Fin N → ℂ :=
  receivedSignal P xPa p s noise -
    ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i < m),
      (Real.sqrt (p i) : ℂ) • (s i • effectiveChannel P xPa i)

/-- Definitional unfolding of `sicResidualSignal`. -/
theorem sicResidualSignal_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (s : Fin M → ℂ) (noise : Fin N → ℂ) (m : Fin M) :
    sicResidualSignal P xPa p s noise m =
      receivedSignal P xPa p s noise -
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i < m),
          (Real.sqrt (p i) : ℂ) • (s i • effectiveChannel P xPa i) := by rfl

private theorem receivedSignal_eq_sum_add (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (s : Fin M → ℂ) (noise : Fin N → ℂ) :
    receivedSignal P xPa p s noise =
      (∑ m : Fin M, (Real.sqrt (p m) : ℂ) • (s m • effectiveChannel P xPa m)) + noise := by
  ext n
  simp only [receivedSignal_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

/-- Post-SIC residual received signal decomposition into desired signal, residual interference,
and additive noise:
$\tilde{\mathbf{y}}_m = \sqrt{p_m} s_m \mathbf{g}_m +
\sum_{i > m} \sqrt{p_i} s_i \mathbf{g}_i + \mathbf{n}$. -/
theorem sicResidualSignal_eq (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (s : Fin M → ℂ) (noise : Fin N → ℂ) (m : Fin M) :
    sicResidualSignal P xPa p s noise m =
      (Real.sqrt (p m) : ℂ) • (s m • effectiveChannel P xPa m) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m < i),
          (Real.sqrt (p i) : ℂ) • (s i • effectiveChannel P xPa i)) +
        noise := by
  let f : Fin M → Fin N → ℂ := fun i ↦
    (Real.sqrt (p i) : ℂ) • (s i • effectiveChannel P xPa i)
  let sLt : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ i < m)
  let sGt : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ m < i)
  have hdisj : Disjoint sLt sGt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hm : m ∉ sLt ∪ sGt := by simp [sLt, sGt]
  have huniv : (Finset.univ : Finset (Fin M)) = insert m (sLt ∪ sGt) := by
    ext i
    simp only [sLt, sGt, Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i m with h | h | h <;> simp [h]
  rw [sicResidualSignal_def, receivedSignal_eq_sum_add]
  change (∑ i : Fin M, f i) + noise - ∑ i ∈ sLt, f i = f m + (∑ i ∈ sGt, f i) + noise
  rw [huniv, Finset.sum_insert hm, Finset.sum_union hdisj]
  abel

/-- Post-combining SINR $p_m |\mathbf{w}^{\mathsf{H}} \mathbf{g}|^2 /
\Re(\mathbf{w}^{\mathsf{H}} \mathbf{J} \mathbf{w})$ for a linear receive combiner $\mathbf{w}$. -/
noncomputable def combinerSinr (J : Matrix (Fin N) (Fin N) ℂ) (pm : ℝ)
    (g w : Fin N → ℂ) : ℝ :=
  pm * ‖star w ⬝ᵥ g‖ ^ 2 / (star w ⬝ᵥ J *ᵥ w).re

/-- Definitional unfolding of `combinerSinr`. -/
theorem combinerSinr_def (J : Matrix (Fin N) (Fin N) ℂ) (pm : ℝ) (g w : Fin N → ℂ) :
    combinerSinr J pm g w = pm * ‖star w ⬝ᵥ g‖ ^ 2 / (star w ⬝ᵥ J *ᵥ w).re := by rfl

/-- Linear MMSE receive combiner $\mathbf{w}_{\mathrm{mmse}} = \mathbf{J}^{-1} \mathbf{g}$
(up to positive scalar scaling, which leaves the post-combining SINR invariant). -/
noncomputable def mmseCombiner (J : Matrix (Fin N) (Fin N) ℂ) (g : Fin N → ℂ) : Fin N → ℂ :=
  J⁻¹ *ᵥ g

/-- Definitional unfolding of `mmseCombiner`. -/
theorem mmseCombiner_def (J : Matrix (Fin N) (Fin N) ℂ) (g : Fin N → ℂ) :
    mmseCombiner J g = J⁻¹ *ᵥ g := by rfl

private theorem posDef_mulVec_inv_mulVec {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef)
    (v : Fin N → ℂ) : J *ᵥ (J⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J
    ((Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit), Matrix.one_mulVec]

private theorem star_inv_mulVec_dotProduct {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef)
    (g v : Fin N → ℂ) : star (J⁻¹ *ᵥ g) ⬝ᵥ v = star g ⬝ᵥ (J⁻¹ *ᵥ v) := by
  rw [Matrix.star_mulVec, hJ.inv.isHermitian.eq, ← Matrix.dotProduct_mulVec]

private theorem norm_star_dotProduct_sq_le {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef)
    (g w : Fin N → ℂ) :
    ‖star w ⬝ᵥ g‖ ^ 2 ≤ quadInvTerm J g * (star w ⬝ᵥ J *ᵥ w).re := by
  by_cases hw : w = 0
  · subst hw; simp
  · let d : ℝ := (star w ⬝ᵥ J *ᵥ w).re
    let z : ℂ := star w ⬝ᵥ g
    let u : Fin N → ℂ := J⁻¹ *ᵥ g
    let v : Fin N → ℂ := (d : ℂ) • u - z • w
    have hu_g : star u ⬝ᵥ g = (quadInvTerm J g : ℂ) := by
      rw [star_inv_mulVec_dotProduct hJ g g, coe_quadInvTerm_eq hJ.isHermitian g]
    have hu_Jw : star u ⬝ᵥ J *ᵥ w = star z := by
      rw [star_inv_mulVec_dotProduct hJ g (J *ᵥ w), Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit),
        Matrix.one_mulVec, ← star_dotProduct_star, star_star]
    have hw_Jw : star w ⬝ᵥ J *ᵥ w = (d : ℂ) := quadForm_eq_re hJ.isHermitian w
    have hstar_v : star v = (d : ℂ) • star u - star z • star w := by ext i; simp [v]
    have hJv : J *ᵥ v = (d : ℂ) • g - z • (J *ᵥ w) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, posDef_mulVec_inv_mulVec hJ g]
    have hz_sq : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hquad : star v ⬝ᵥ J *ᵥ v = ((d * (d * quadInvTerm J g - ‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [hstar_v, hJv]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hu_g, hu_Jw, hw_Jw]
      trans (d : ℂ) * (d : ℂ) * (quadInvTerm J g : ℂ) - (d : ℂ) * (z * star z)
      · ring
      · rw [hz_sq]; push_cast; ring
    have hre_nonneg : 0 ≤ d * (d * quadInvTerm J g - ‖z‖ ^ 2) := by
      have h := quadForm_re_nonneg hJ.posSemidef v
      rwa [hquad, Complex.ofReal_re] at h
    nlinarith [nonneg_of_mul_nonneg_right hre_nonneg (quadForm_re_pos hJ hw)]

/-- Optimality upper bound for any linear receive combiner $\mathbf{w}$:
$\mathrm{SINR}(\mathbf{w}) \le p_m \Re(\mathbf{g}^{\mathsf{H}} \mathbf{J}^{-1} \mathbf{g})$. -/
theorem combinerSinr_le_quadInvTerm {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef)
    {pm : ℝ} (hpm : 0 ≤ pm) (g w : Fin N → ℂ) :
    combinerSinr J pm g w ≤ pm * quadInvTerm J g := by
  rw [combinerSinr_def]
  by_cases hw : w = 0
  · subst hw
    simp only [star_zero, zero_dotProduct, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div]
    exact mul_nonneg hpm (quadInvTerm_nonneg hJ.posSemidef g)
  · have hden : 0 < (star w ⬝ᵥ J *ᵥ w).re := quadForm_re_pos hJ hw
    rw [div_le_iff₀ hden, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_star_dotProduct_sq_le hJ g w) hpm

/-- The linear MMSE receive combiner $\mathbf{w}_{\mathrm{mmse}} = \mathbf{J}^{-1}\mathbf{g}$
attains the exact SINR upper bound $p_m \Re(\mathbf{g}^{\mathsf{H}} \mathbf{J}^{-1} \mathbf{g})$
whenever $\mathbf{g} \neq \mathbf{0}$. -/
theorem combinerSinr_mmseCombiner_eq {J : Matrix (Fin N) (Fin N) ℂ} (hJ : J.PosDef)
    (pm : ℝ) {g : Fin N → ℂ} (hg : g ≠ 0) :
    combinerSinr J pm g (mmseCombiner J g) = pm * quadInvTerm J g := by
  rw [combinerSinr_def, mmseCombiner_def]
  have hdot : star (J⁻¹ *ᵥ g) ⬝ᵥ g = (quadInvTerm J g : ℂ) := by
    rw [star_inv_mulVec_dotProduct hJ g g, coe_quadInvTerm_eq hJ.isHermitian g]
  have hq_pos : 0 < quadInvTerm J g := quadInvTerm_pos hJ hg
  have hnum : ‖star (J⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2 = quadInvTerm J g ^ 2 := by
    rw [hdot, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
  have hden : (star (J⁻¹ *ᵥ g) ⬝ᵥ J *ᵥ (J⁻¹ *ᵥ g)).re = quadInvTerm J g := by
    rw [posDef_mulVec_inv_mulVec hJ g, hdot, Complex.ofReal_re]
  rw [hnum, hden, mul_div_assoc, sq, mul_div_cancel_right₀ _ hq_pos.ne']

/-- Every linear receive combiner $\mathbf{w}$ achieves post-combining SINR at most
`sicSinr P xPa p m` under MMSE-SIC interference covariance $\mathbf{J}_m^{\mathrm{sic}}$. -/
theorem sicCombinerSinr_le_sicSinr (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) (w : Fin N → ℂ) :
    combinerSinr (sicInterferenceMatrix P xPa p m) (p m) (effectiveChannel P xPa m) w ≤
      sicSinr P xPa p m := by
  rw [sicSinr_def]
  exact combinerSinr_le_quadInvTerm (sicInterferenceMatrix_posDef P xPa p m hsigma hp) (hp m) _ w

/-- Under `AdmissiblePass`, the MMSE linear combiner achieves `sicSinr P xPa p m` (Eq. 3). -/
theorem sicCombinerSinr_mmseCombiner_eq {P : UplinkPass N M} (hP : AdmissiblePass P)
    (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) (hp : ∀ i, 0 ≤ p i) :
    combinerSinr (sicInterferenceMatrix P xPa p m) (p m) (effectiveChannel P xPa m)
        (mmseCombiner (sicInterferenceMatrix P xPa p m) (effectiveChannel P xPa m)) =
      sicSinr P xPa p m := by
  rw [sicSinr_def]
  exact combinerSinr_mmseCombiner_eq (sicInterferenceMatrix_posDef P xPa p m hP.hsigma hp) (p m)
    (effectiveChannel_ne_zero hP xPa m)

/-- Every linear receive combiner $\mathbf{w}$ achieves post-combining SINR at most
`nsicSinr P xPa p m` under MMSE-nSIC interference covariance $\mathbf{J}_m^{\mathrm{nsic}}$. -/
theorem nsicCombinerSinr_le_nsicSinr (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p : Fin M → ℝ) (m : Fin M) (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) (w : Fin N → ℂ) :
    combinerSinr (nsicInterferenceMatrix P xPa p m) (p m) (effectiveChannel P xPa m) w ≤
      nsicSinr P xPa p m := by
  rw [nsicSinr_def]
  exact combinerSinr_le_quadInvTerm (nsicInterferenceMatrix_posDef P xPa p m hsigma hp) (hp m) _ w

/-- Under `AdmissiblePass`, the MMSE linear combiner achieves `nsicSinr P xPa p m` (Eq. 4). -/
theorem nsicCombinerSinr_mmseCombiner_eq {P : UplinkPass N M} (hP : AdmissiblePass P)
    (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) (hp : ∀ i, 0 ≤ p i) :
    combinerSinr (nsicInterferenceMatrix P xPa p m) (p m) (effectiveChannel P xPa m)
        (mmseCombiner (nsicInterferenceMatrix P xPa p m) (effectiveChannel P xPa m)) =
      nsicSinr P xPa p m := by
  rw [nsicSinr_def]
  exact combinerSinr_mmseCombiner_eq (nsicInterferenceMatrix_posDef P xPa p m hP.hsigma hp) (p m)
    (effectiveChannel_ne_zero hP xPa m)

end Papers.arxiv_2504_16577
