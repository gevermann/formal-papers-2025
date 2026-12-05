module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.CylinderAndSkinDepth
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Positivity

/-!
# Experimental Realizations: Topoelectrical Circuits and Digital Quantum Circuits

This module formalizes the mathematical results in Supplemental Material Sections S8 and S9 of
arXiv:2507.17295v3 under standard Lean axioms:

1. **Topoelectrical circuit realization (Supp. Mat. S8)**:
   - Kirchhoff derivation, determinant, trace, and non-Hermitian / nonreciprocal structure of the
     negative impedance converter with current inversion (INIC) two-port admittance matrix.
   - Brick-wall topoelectrical Chern circuit Bloch Laplacian in Pauli form, its Hermitian baseline
     at $\nu_A = \nu_B = 1$, vanishing uniform loss at $\nu_A + \nu_B = 2$, and nonvanishing
     imaginary $\sigma_z$ component for $\nu_A \ne \nu_B$.
   - Unitary basis alignment $U$ mapping $(\sigma_x, \sigma_y, \sigma_z) \mapsto
     (-\sigma_x, \sigma_z, \sigma_y)$ and transforming `chernBlochHam` into `rotatedChernHam`,
     together with the exact Hermitian band-closing locus $m \in \{-2, 0, 2\}$.
   - Four-layer circuit Bloch Laplacian `circuitFourLayerHam` and its structural mismatch with
     `stackedQshBlochHam` (Eq. (3)): same-chirality inter-QSH coupling $\nu I_4$ vs.
     opposite-chirality coupling $\nu \sigma_x \otimes I_2$, persisting after block-diagonal
     sublattice basis alignment $I_4 \otimes U$.
   - Exact algebraic and numerical verification of the $f = 100\,\mathrm{kHz}$ circuit parameter
     benchmark.
2. **Digital superconducting quantum-circuit realization (Supp. Mat. S9)**:
   - Single-qubit Pauli rotations $R_x(\theta), R_y(\theta) \in \mathrm{U}(2)$, exact axis
     rotation $R_x(-\pi/2) e^{\gamma \delta t Z} R_x(\pi/2) = e^{\gamma \delta t Y}$, and
     trace-nonincreasing diagonal Kraus operator realization with exact rescaling factor
     $e^{-|\gamma \delta t|}$.
   - Two-qubit synthesis $(R_y(-\pi/2) \otimes R_y(-\pi/2)) e^{-i\nu\delta t Z \otimes Z}
     (R_y(\pi/2) \otimes R_y(\pi/2)) = e^{-i\nu\delta t X \otimes X}$.
   - Symmetric Strang–Trotter step identity at $\delta t = 0$, time-reversal unitarity
     $S(-\delta t) S(\delta t) = I$, exactness for commuting generators, and unitarity for
     Hermitian generators.

## Source correspondence

* `arxiv_v3.tex`:
  * Section S8 (`lines 1743–1911`, Fig. S5, Fig. S6): `inicAdmittance`, `inic_kirchhoff_currents`,
    `inicAdmittance_not_isHermitian`, `tccJ0`, `tccJx`, `tccJy`, `tccJz`, `tccLaplacian`,
    `tccLaplacian_hermitian_of_equal_inic`, `tccJz_im_ne_zero_of_ne`, `basisAlignUnitary`,
    `rotatedChernHam`, `basisAlignUnitary_conj_chernBlochHam`,
    `chernBlochHam_zero_det_eq_zero_iff`, `circuitFourLayerHam`,
    `erratum_sec_S8_block_four_ne_stackedQsh`, `example_100kHz_parameters`.
  * Section S9 (`lines 1913–1991`): `rotX`, `rotY`, `rotX_conj_pauliZ_pi_div_two`,
    `rotX_conj_exp_pauliZ`, `krausPump`, `krausPump_trace_nonincreasing`,
    `krausPump_eq_rescaled_exp_pauliZ`, `pauliZZ`, `pauliXX`, `rotY_conj_pauliZ_pi_div_two`,
    `rotY_kron_conj_exp_pauliZZ`, `strangTrotterStep`, `strangTrotterStep_zero`,
    `strangTrotterStep_time_reversal`, `strangTrotterStep_commute`.

## Formalization notes

In Supplemental Material Section S8 (`arxiv_v3.tex:1867–1883`, `eq:block_four`), the four-layer
circuit Bloch Laplacian couples layers $1 \leftrightarrow 3$ and $2 \leftrightarrow 4$ via
$\nu \mathbb{I}_2$ (same-chirality coupling $\nu \mathbb{I}_4$), whereas the target stacked-QSH
Hamiltonian of Eq. (3) couples layers $1 \leftrightarrow 4$ and $2 \leftrightarrow 3$ via
$\nu \sigma_x \otimes \mathbb{I}_2$ (opposite-chirality coupling). This structural difference is
recorded and proven in `circuitFourLayerHam_interQsh_sameChern` and
`erratum_sec_S8_block_four_ne_stackedQsh`.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix

/-! ### Part A: Topoelectrical Circuit Realization (Supp. Mat. S8) -/

section INICAdmittance

/-- Two-port admittance matrix of an INIC link with series resistor $R_0$ and resistance ratio
$\nu = R_b / R_a$:
$$Y_{\mathrm{INIC}}(R_0, \nu) =
  \frac{1}{R_0}\begin{pmatrix} -\nu & \nu \\ -1 & 1 \end{pmatrix}.$$ -/
noncomputable def inicAdmittance (R₀ ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / R₀ : ℝ) : ℂ) • !![-(ν : ℂ), (ν : ℂ); -1, 1]

/-- Definitional expansion of `inicAdmittance`. -/
theorem inicAdmittance_def (R₀ ν : ℝ) :
    inicAdmittance R₀ ν = ((1 / R₀ : ℝ) : ℂ) • !![-(ν : ℂ), (ν : ℂ); -1, 1] := by
  rfl

/-- Entry $(0, 0)$ of `inicAdmittance R₀ ν`. -/
@[simp, grind =]
theorem inicAdmittance_apply_zero_zero (R₀ ν : ℝ) :
    inicAdmittance R₀ ν 0 0 = (((-ν / R₀ : ℝ) : ℂ)) := by
  rw [inicAdmittance_def]
  simp [div_eq_mul_inv, mul_comm]

/-- Entry $(0, 1)$ of `inicAdmittance R₀ ν`. -/
@[simp, grind =]
theorem inicAdmittance_apply_zero_one (R₀ ν : ℝ) :
    inicAdmittance R₀ ν 0 1 = (((ν / R₀ : ℝ) : ℂ)) := by
  rw [inicAdmittance_def]
  simp [div_eq_mul_inv, mul_comm]

/-- Entry $(1, 0)$ of `inicAdmittance R₀ ν`. -/
@[simp, grind =]
theorem inicAdmittance_apply_one_zero (R₀ ν : ℝ) :
    inicAdmittance R₀ ν 1 0 = (((-1 / R₀ : ℝ) : ℂ)) := by
  rw [inicAdmittance_def]
  simp [div_eq_mul_inv]

/-- Entry $(1, 1)$ of `inicAdmittance R₀ ν`. -/
@[simp, grind =]
theorem inicAdmittance_apply_one_one (R₀ ν : ℝ) :
    inicAdmittance R₀ ν 1 1 = (((1 / R₀ : ℝ) : ℂ)) := by
  rw [inicAdmittance_def]
  simp

/-- Kirchhoff derivation of the INIC current-voltage relations (`eq:INIC_currents` and
`eq:INIC_link_Lap`): under the ideal op-amp KCL balance $(V_{\mathrm{oa}} - V_j) / R_b =
(V_j - V_l) / R_0$ with $I_{\mathrm{in}} = (V_j - V_{\mathrm{oa}}) / R_a$ and
$I_{\mathrm{out}} = (V_j - V_l) / R_0$, the input current satisfies
$I_{\mathrm{in}} = -\frac{R_b}{R_a R_0}(V_j - V_l)$ and the two-port current vector equals
`inicAdmittance R_0 (R_b / R_a) *ᵥ ![V_j, V_l]`. -/
theorem inic_kirchhoff_currents {R_a R_b R_0 : ℝ} (hRa : R_a ≠ 0) (hRb : R_b ≠ 0) (hR0 : R_0 ≠ 0)
    {V_j V_l V_oa I_in I_out : ℂ}
    (hKCL : (V_oa - V_j) / (R_b : ℂ) = (V_j - V_l) / (R_0 : ℂ))
    (hIn : I_in = (V_j - V_oa) / (R_a : ℂ))
    (hOut : I_out = (V_j - V_l) / (R_0 : ℂ)) :
    I_in = -(((R_b / (R_a * R_0) : ℝ) : ℂ)) * (V_j - V_l) ∧
      ![I_in, -I_out] = inicAdmittance R_0 (R_b / R_a) *ᵥ ![V_j, V_l] := by
  have hRaC : (R_a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRa
  have hRbC : (R_b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRb
  have hR0C : (R_0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0
  have hVoa : V_oa - V_j = (R_b : ℂ) / (R_0 : ℂ) * (V_j - V_l) := by
    have h1 : (R_b : ℂ) * ((V_oa - V_j) / (R_b : ℂ)) =
        (R_b : ℂ) * ((V_j - V_l) / (R_0 : ℂ)) := congr_arg ((R_b : ℂ) * ·) hKCL
    rw [mul_div_cancel₀ _ hRbC] at h1
    rw [h1]
    ring
  have hIin_eq : I_in = -(((R_b / (R_a * R_0) : ℝ) : ℂ)) * (V_j - V_l) := by
    rw [hIn]
    have hneg : V_j - V_oa = -(V_oa - V_j) := by ring
    rw [hneg, hVoa]
    push_cast
    field_simp [hRaC, hR0C]
  refine ⟨hIin_eq, ?_⟩
  ext i
  fin_cases i
  · change I_in = (inicAdmittance R_0 (R_b / R_a) *ᵥ ![V_j, V_l]) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, inicAdmittance_apply_zero_zero, inicAdmittance_apply_zero_one, hIin_eq]
    push_cast
    field_simp [hRaC, hR0C]
    ring
  · change -I_out = (inicAdmittance R_0 (R_b / R_a) *ᵥ ![V_j, V_l]) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, inicAdmittance_apply_one_zero, inicAdmittance_apply_one_one, hOut]
    push_cast
    field_simp [hR0C]
    ring

/-- The INIC two-port admittance matrix is singular: $\det Y_{\mathrm{INIC}}(R_0, \nu) = 0$. -/
@[simp]
theorem inicAdmittance_det (R₀ ν : ℝ) : (inicAdmittance R₀ ν).det = 0 := by
  simp only [Matrix.det_fin_two, inicAdmittance_apply_zero_zero, inicAdmittance_apply_zero_one,
    inicAdmittance_apply_one_zero, inicAdmittance_apply_one_one]
  push_cast
  ring

/-- Trace of the INIC two-port admittance matrix:
$\mathrm{tr}\,Y_{\mathrm{INIC}}(R_0, \nu) = (1 - \nu) / R_0$. -/
@[simp]
theorem inicAdmittance_trace (R₀ ν : ℝ) :
    (inicAdmittance R₀ ν).trace = (((1 - ν) / R₀ : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, inicAdmittance_apply_zero_zero,
    inicAdmittance_apply_one_one]
  push_cast
  ring

/-- Characterization of Hermiticity for the INIC admittance matrix: for $R_0 \ne 0$,
$Y_{\mathrm{INIC}}(R_0, \nu)$ is Hermitian if and only if $\nu = -1$. -/
theorem inicAdmittance_isHermitian_iff {R₀ ν : ℝ} (hR₀ : R₀ ≠ 0) :
    (inicAdmittance R₀ ν).IsHermitian ↔ ν = -1 := by
  constructor
  · intro hH
    have h01 := congr_fun (congr_fun hH.eq 0) 1
    simp only [Matrix.conjTranspose_apply, inicAdmittance_apply_zero_one,
      inicAdmittance_apply_one_zero, Complex.star_def, Complex.conj_ofReal] at h01
    have hreal : (-1 / R₀ : ℝ) = ν / R₀ := Complex.ofReal_injective h01
    have hmul : (-1 / R₀ : ℝ) * R₀ = (ν / R₀) * R₀ := congr_arg (· * R₀) hreal
    rw [div_mul_cancel₀ _ hR₀, div_mul_cancel₀ _ hR₀] at hmul
    exact hmul.symm
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- For any $R_0 \ne 0$ and $\nu \ne -1$ (in particular all positive resistance ratios
$\nu = R_b / R_a > 0$), the INIC admittance matrix is non-Hermitian and nonreciprocal. -/
theorem inicAdmittance_not_isHermitian {R₀ ν : ℝ} (hR₀ : R₀ ≠ 0) (hν : ν ≠ -1) :
    (inicAdmittance R₀ ν)ᴴ ≠ inicAdmittance R₀ ν := by
  intro hH
  exact hν ((inicAdmittance_isHermitian_iff hR₀).mp hH)

end INICAdmittance

section TCCLaplacian

/-- Identity-channel Bloch coefficient $J_0(k_x, k_y; \omega)$ of the topoelectrical Chern circuit
Laplacian (`eq:J0`). -/
noncomputable def tccJ0 (kx ky ω C₀ Cg L₀ R₀ νA νB : ℝ) : ℂ :=
  ((3 * C₀ + Cg - 1 / (ω ^ 2 * L₀) : ℝ) : ℂ) -
    Complex.I *
      (((1 / (ω * R₀) * (1 - (νA + νB) / 2) *
        (3 - Real.cos kx - Real.cos ky - Real.cos (kx - ky)) : ℝ) : ℂ))

/-- Definitional expansion of `tccJ0`. -/
theorem tccJ0_def (kx ky ω C₀ Cg L₀ R₀ νA νB : ℝ) :
    tccJ0 kx ky ω C₀ Cg L₀ R₀ νA νB =
      ((3 * C₀ + Cg - 1 / (ω ^ 2 * L₀) : ℝ) : ℂ) -
        Complex.I *
          (((1 / (ω * R₀) * (1 - (νA + νB) / 2) *
            (3 - Real.cos kx - Real.cos ky - Real.cos (kx - ky)) : ℝ) : ℂ)) := by
  rfl

/-- Pauli-$\sigma_x$ Bloch coefficient $J_x(k_x, k_y) = -C_0(1 + \cos k_x + \cos k_y)$ (`eq:Jx`). -/
noncomputable def tccJx (kx ky C₀ : ℝ) : ℂ :=
  ((-C₀ * (1 + Real.cos kx + Real.cos ky) : ℝ) : ℂ)

/-- Definitional expansion of `tccJx`. -/
theorem tccJx_def (kx ky C₀ : ℝ) :
    tccJx kx ky C₀ = ((-C₀ * (1 + Real.cos kx + Real.cos ky) : ℝ) : ℂ) := by
  rfl

/-- Pauli-$\sigma_y$ Bloch coefficient $J_y(k_x, k_y) = -C_0(\sin k_x + \sin k_y)$ (`eq:Jy`). -/
noncomputable def tccJy (kx ky C₀ : ℝ) : ℂ :=
  ((-C₀ * (Real.sin kx + Real.sin ky) : ℝ) : ℂ)

/-- Definitional expansion of `tccJy`. -/
theorem tccJy_def (kx ky C₀ : ℝ) :
    tccJy kx ky C₀ = ((-C₀ * (Real.sin kx + Real.sin ky) : ℝ) : ℂ) := by
  rfl

/-- Pauli-$\sigma_z$ Bloch coefficient $J_z(k_x, k_y; \omega)$ of the topoelectrical Chern circuit
Laplacian (`eq:Jz`). -/
noncomputable def tccJz (kx ky ω Δ R₀ νA νB : ℝ) : ℂ :=
  ((Δ + 1 / (ω * R₀) * (1 + (νA + νB) / 2) *
      (Real.sin kx - Real.sin ky - Real.sin (kx - ky)) : ℝ) : ℂ) +
    Complex.I *
      (((1 / (ω * R₀) * ((νA - νB) / 2) *
        (3 - Real.cos kx - Real.cos ky - Real.cos (kx - ky)) : ℝ) : ℂ))

/-- Definitional expansion of `tccJz`. -/
theorem tccJz_def (kx ky ω Δ R₀ νA νB : ℝ) :
    tccJz kx ky ω Δ R₀ νA νB =
      ((Δ + 1 / (ω * R₀) * (1 + (νA + νB) / 2) *
          (Real.sin kx - Real.sin ky - Real.sin (kx - ky)) : ℝ) : ℂ) +
        Complex.I *
          (((1 / (ω * R₀) * ((νA - νB) / 2) *
            (3 - Real.cos kx - Real.cos ky - Real.cos (kx - ky)) : ℝ) : ℂ)) := by
  rfl

/-- Grounded brick-wall topoelectrical Chern circuit Bloch Laplacian (`eq:TCC_Pauli`):
$J_{\mathrm{TCC}}(k; \omega) = i\omega(J_0 I_2 + J_x \sigma_x + J_y \sigma_y + J_z \sigma_z)$. -/
noncomputable def tccLaplacian (kx ky ω C₀ Cg Δ L₀ R₀ νA νB : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.I * (ω : ℂ)) •
    (tccJ0 kx ky ω C₀ Cg L₀ R₀ νA νB • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      QuantumInformation.pauliVecMat
        (tccJx kx ky C₀) (tccJy kx ky C₀) (tccJz kx ky ω Δ R₀ νA νB))

/-- Definitional expansion of `tccLaplacian`. -/
theorem tccLaplacian_def (kx ky ω C₀ Cg Δ L₀ R₀ νA νB : ℝ) :
    tccLaplacian kx ky ω C₀ Cg Δ L₀ R₀ νA νB =
      (Complex.I * (ω : ℂ)) •
        (tccJ0 kx ky ω C₀ Cg L₀ R₀ νA νB • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          QuantumInformation.pauliVecMat
            (tccJx kx ky C₀) (tccJy kx ky C₀) (tccJz kx ky ω Δ R₀ νA νB)) := by
  rfl

/-- When the INIC ratios are balanced around unity ($\nu_A + \nu_B = 2$), the imaginary uniform-loss
part of $J_0$ vanishes identically. -/
theorem tccJ0_im_eq_zero_of_sum_eq_two (kx ky ω C₀ Cg L₀ R₀ : ℝ) {νA νB : ℝ}
    (hsum : νA + νB = 2) :
    (tccJ0 kx ky ω C₀ Cg L₀ R₀ νA νB).im = 0 := by
  rw [tccJ0_def]
  have hzero : 1 - (νA + νB) / 2 = 0 := by linarith
  rw [hzero]
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, sub_zero, Complex.ofReal_im]

/-- At equal unit INIC ratios $\nu_A = \nu_B = 1$ with $\omega \ne 0$, the reduced Bloch circuit
Laplacian $(i\omega)^{-1} J_{\mathrm{TCC}}(k; \omega)$ is Hermitian. -/
theorem tccLaplacian_hermitian_of_equal_inic (kx ky ω C₀ Cg Δ L₀ R₀ : ℝ) (hω : ω ≠ 0) :
    ((Complex.I * (ω : ℂ))⁻¹ • tccLaplacian kx ky ω C₀ Cg Δ L₀ R₀ 1 1).IsHermitian := by
  have hiω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  rw [tccLaplacian_def, smul_smul, inv_mul_cancel₀ hiω, one_smul]
  have hJ0 : tccJ0 kx ky ω C₀ Cg L₀ R₀ 1 1 = ((3 * C₀ + Cg - 1 / (ω ^ 2 * L₀) : ℝ) : ℂ) := by
    rw [tccJ0_def]; norm_num
  have hJz : tccJz kx ky ω Δ R₀ 1 1 =
      ((Δ + 1 / (ω * R₀) * (1 + (1 + 1) / 2) *
        (Real.sin kx - Real.sin ky - Real.sin (kx - ky)) : ℝ) : ℂ) := by
    rw [tccJz_def]; norm_num
  rw [hJ0, tccJx_def, tccJy_def, hJz]
  refine Matrix.IsHermitian.add ?_ (QuantumInformation.pauliVecMat_ofReal_isHermitian _ _ _)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

/-- Detuning $\nu_A \ne \nu_B$ generates a nonzero imaginary part in $J_z$ whenever
$\omega \ne 0$, $R_0 \ne 0$, and $3 - \cos k_x - \cos k_y - \cos(k_x - k_y) \ne 0$. -/
theorem tccJz_im_ne_zero_of_ne {kx ky ω Δ R₀ νA νB : ℝ} (hω : ω ≠ 0) (hR₀ : R₀ ≠ 0)
    (hν : νA ≠ νB) (hk : 3 - Real.cos kx - Real.cos ky - Real.cos (kx - ky) ≠ 0) :
    (tccJz kx ky ω Δ R₀ νA νB).im ≠ 0 := by
  rw [tccJz_def]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]
  have h1 : 1 / (ω * R₀) ≠ 0 := one_div_ne_zero (mul_ne_zero hω hR₀)
  have h2 : (νA - νB) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hν) two_ne_zero
  exact mul_ne_zero (mul_ne_zero h1 h2) hk

end TCCLaplacian

section BasisAlignment

/-- Unitary basis-alignment matrix $U = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -i \\ i & -1
\end{pmatrix}$ (`eq:Urotate`). -/
noncomputable def basisAlignUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, -Complex.I; Complex.I, -1]

/-- Definitional expansion of `basisAlignUnitary`. -/
theorem basisAlignUnitary_def :
    basisAlignUnitary = ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, -Complex.I; Complex.I, -1] := by
  rfl

private lemma basisAlignUnitary_eq_pauliVec :
    basisAlignUnitary =
      QuantumInformation.pauliVecMat 0 ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  ext i j
  rw [basisAlignUnitary_def]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `basisAlignUnitary` is Hermitian ($U^\dagger = U$). -/
theorem basisAlignUnitary_isHermitian : basisAlignUnitary.IsHermitian := by
  rw [basisAlignUnitary_eq_pauliVec]
  simpa using QuantumInformation.pauliVecMat_ofReal_isHermitian 0 (1 / Real.sqrt 2)
    (1 / Real.sqrt 2)

private lemma inv_sqrt_two_sq_complex :
    (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

/-- `basisAlignUnitary` belongs to the unitary group $\mathrm{U}(2)$ (`eq:Urotate`). -/
theorem basisAlignUnitary_mem_unitaryGroup :
    basisAlignUnitary ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, basisAlignUnitary_isHermitian.eq,
    basisAlignUnitary_eq_pauliVec, QuantumInformation.pauliVecMat_mul_self]
  have hsum : (0 : ℂ) ^ 2 + ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 1 := by
    rw [inv_sqrt_two_sq_complex]; norm_num
  rw [hsum, one_smul]

private lemma basisAlignUnitary_conj_pauliVec (dx dy dz : ℂ) :
    basisAlignUnitary * QuantumInformation.pauliVecMat dx dy dz * basisAlignUnitaryᴴ =
      QuantumInformation.pauliVecMat (-dx) dz dy := by
  rw [basisAlignUnitary_isHermitian.eq, basisAlignUnitary_eq_pauliVec]
  set s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hs2 : s ^ 2 = 1 / 2 := inv_sqrt_two_sq_complex
  rw [QuantumInformation.pauliVecMat_mul_pauliVecMat, add_mul, smul_mul_assoc, one_mul,
    smul_mul_assoc, QuantumInformation.pauliVecMat_mul_pauliVecMat, smul_add, smul_smul,
    smul_smul, Complex.I_mul_I, neg_one_smul]
  have hscalar : Complex.I * ((s * dz - s * dy) * 0 + (s * dx - 0 * dz) * s +
      (0 * dy - s * dx) * s) = 0 := by ring
  rw [hscalar, zero_smul, zero_add, ← QuantumInformation.pauliVecMat_smul,
    ← QuantumInformation.pauliVecMat_neg, ← QuantumInformation.pauliVecMat_add]
  congr 1
  · calc
      (0 * dx + s * dy + s * dz) * 0 +
          -((s * dx - 0 * dz) * s - (0 * dy - s * dx) * s) = -2 * s ^ 2 * dx := by ring
      _ = -dx := by rw [hs2]; ring
  · calc
      (0 * dx + s * dy + s * dz) * s +
          -((0 * dy - s * dx) * 0 - (s * dz - s * dy) * s) = 2 * s ^ 2 * dz := by ring
      _ = dz := by rw [hs2]; ring
  · calc
      (0 * dx + s * dy + s * dz) * s +
          -((s * dz - s * dy) * s - (s * dx - 0 * dz) * 0) = 2 * s ^ 2 * dy := by ring
      _ = dy := by rw [hs2]; ring

/-- Unitary basis alignment on Pauli-$\sigma_x$: $U \sigma_x U^\dagger = -\sigma_x$
(`eq:Urotate`). -/
theorem basisAlignUnitary_conj_pauliX :
    basisAlignUnitary * QuantumInformation.pauliXMat.map Complex.ofReal * basisAlignUnitaryᴴ =
      -QuantumInformation.pauliXMat.map Complex.ofReal := by
  rw [← QuantumInformation.pauliVecMat_one_zero_zero, basisAlignUnitary_conj_pauliVec]
  simpa using QuantumInformation.pauliVecMat_neg 1 0 0

/-- Unitary basis alignment on Pauli-$\sigma_y$: $U \sigma_y U^\dagger = \sigma_z$
(`eq:Urotate`). -/
theorem basisAlignUnitary_conj_pauliY :
    basisAlignUnitary * QuantumInformation.pauliYMat * basisAlignUnitaryᴴ =
      QuantumInformation.pauliZMat.map Complex.ofReal := by
  rw [← QuantumInformation.pauliVecMat_zero_one_zero, basisAlignUnitary_conj_pauliVec]
  simpa using QuantumInformation.pauliVecMat_zero_zero_one

/-- Unitary basis alignment on Pauli-$\sigma_z$: $U \sigma_z U^\dagger = \sigma_y$
(`eq:Urotate`). -/
theorem basisAlignUnitary_conj_pauliZ :
    basisAlignUnitary * QuantumInformation.pauliZMat.map Complex.ofReal * basisAlignUnitaryᴴ =
      QuantumInformation.pauliYMat := by
  rw [← QuantumInformation.pauliVecMat_zero_zero_one, basisAlignUnitary_conj_pauliVec]
  simpa using QuantumInformation.pauliVecMat_zero_one_zero

/-- Rotated single-layer target Chern Hamiltonian (`eq:Hprime`):
$H'_{\mathrm{Ch}} = -(m + \cos k_x + \cos k_y)\sigma_x + (\sin k_y)\sigma_y +
(i\gamma + \sin k_x)\sigma_z$. -/
noncomputable def rotatedChernHam (kx ky m γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat
    ((-(m + Real.cos kx + Real.cos ky) : ℝ) : ℂ)
    ((Real.sin ky : ℝ) : ℂ)
    (Complex.I * γ + Real.sin kx)

/-- Definitional expansion of `rotatedChernHam`. -/
theorem rotatedChernHam_def (kx ky m γ : ℝ) :
    rotatedChernHam kx ky m γ =
      QuantumInformation.pauliVecMat
        ((-(m + Real.cos kx + Real.cos ky) : ℝ) : ℂ)
        ((Real.sin ky : ℝ) : ℂ)
        (Complex.I * γ + Real.sin kx) := by
  rfl

/-- Unitary equivalence between the main-text Chern Bloch Hamiltonian and the rotated circuit
target Hamiltonian (`eq:Urotate`–`eq:Hprime`):
$U H_{\mathrm{Ch}}(\mathbf{k}, m, \gamma) U^\dagger = H'_{\mathrm{Ch}}(\mathbf{k}, m, \gamma)$. -/
theorem basisAlignUnitary_conj_chernBlochHam (kx ky m γ : ℝ) :
    basisAlignUnitary * chernBlochHam kx ky m γ * basisAlignUnitaryᴴ =
      rotatedChernHam kx ky m γ := by
  rw [chernBlochHam_def, rotatedChernHam_def, basisAlignUnitary_conj_pauliVec]
  simp

/-- `rotatedChernHam` and `chernBlochHam` have identical determinants for all parameters. -/
theorem rotatedChernHam_det (kx ky m γ : ℝ) :
    (rotatedChernHam kx ky m γ).det = (chernBlochHam kx ky m γ).det := by
  rw [rotatedChernHam_def, chernBlochHam_det, QuantumInformation.pauliVecMat_det]
  push_cast
  ring

/-- Hermitian band closings of the single-layer Chern Bloch Hamiltonian (`arxiv_v3.tex:1848`):
at $\gamma = 0$, $\det H_{\mathrm{Ch}}(k_x, k_y, m, 0) = 0$ admits a solution $(k_x, k_y)$ if and
only if $m \in \{-2, 0, 2\}$. -/
theorem chernBlochHam_zero_det_eq_zero_iff (m : ℝ) :
    (∃ kx ky : ℝ, (chernBlochHam kx ky m 0).det = 0) ↔ m = -2 ∨ m = 0 ∨ m = 2 := by
  constructor
  · rintro ⟨kx, ky, hdet⟩
    rw [chernBlochHam_det] at hdet
    simp only [Complex.ofReal_zero, mul_zero, zero_add, neg_eq_zero] at hdet
    have hre := congr_arg Complex.re hdet
    norm_cast at hre
    have h1 : (m + Real.cos kx + Real.cos ky) ^ 2 = 0 := by nlinarith
    have h2 : Real.sin kx ^ 2 = 0 := by nlinarith
    have h3 : Real.sin ky ^ 2 = 0 := by nlinarith
    have hm : m + Real.cos kx + Real.cos ky = 0 := sq_eq_zero_iff.mp h1
    have hcx_sq : Real.cos kx ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq kx]
    have hcy_sq : Real.cos ky ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq ky]
    have hcx : Real.cos kx = 1 ∨ Real.cos kx = -1 := sq_eq_one_iff.mp hcx_sq
    have hcy : Real.cos ky = 1 ∨ Real.cos ky = -1 := sq_eq_one_iff.mp hcy_sq
    rcases hcx with hcx | hcx <;> rcases hcy with hcy | hcy <;>
      [left; (right; left); (right; left); (right; right)] <;> linarith
  · rintro (rfl | rfl | rfl)
    · refine ⟨0, 0, ?_⟩
      rw [chernBlochHam_det]; norm_num
    · refine ⟨0, Real.pi, ?_⟩
      rw [chernBlochHam_det]; norm_num
    · refine ⟨Real.pi, Real.pi, ?_⟩
      rw [chernBlochHam_det]; norm_num

/-- Identical Hermitian band-closing locus $m \in \{-2, 0, 2\}$ for `rotatedChernHam`. -/
theorem rotatedChernHam_zero_det_eq_zero_iff (m : ℝ) :
    (∃ kx ky : ℝ, (rotatedChernHam kx ky m 0).det = 0) ↔ m = -2 ∨ m = 0 ∨ m = 2 := by
  simp_rw [rotatedChernHam_det]
  exact chernBlochHam_zero_det_eq_zero_iff m

end BasisAlignment

section FourLayerCircuitAndBenchmarks

/-- Four-layer dimensionless Bloch circuit Laplacian of Supplemental Material Section S8
(`eq:block_four`, `arxiv_v3.tex:1874–1881`), with intra-QSH coupling $\mu \mathbb{I}_2$ between
layers $1 \leftrightarrow 2$ and $3 \leftrightarrow 4$, and same-chirality inter-QSH coupling
$\nu \mathbb{I}_2$ between layers $1 \leftrightarrow 3$ and $2 \leftrightarrow 4$. -/
noncomputable def circuitFourLayerHam (kx ky m γ μ ν : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun a b ↦
    if stackCopyIdx a = 0 ∧ stackCopyIdx b = 0 then
      if stackChernIdx a = 0 ∧ stackChernIdx b = 0 then
        rotatedChernHam kx ky m γ (stackSpinIdx a) (stackSpinIdx b)
      else if stackChernIdx a = 1 ∧ stackChernIdx b = 1 then
        rotatedChernHam kx ky (-m) γ (stackSpinIdx a) (stackSpinIdx b)
      else if stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then
        (μ : ℂ)
      else 0
    else if stackCopyIdx a = 1 ∧ stackCopyIdx b = 1 then
      if stackChernIdx a = 0 ∧ stackChernIdx b = 0 then
        rotatedChernHam kx ky m (-γ) (stackSpinIdx a) (stackSpinIdx b)
      else if stackChernIdx a = 1 ∧ stackChernIdx b = 1 then
        rotatedChernHam kx ky (-m) (-γ) (stackSpinIdx a) (stackSpinIdx b)
      else if stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then
        (μ : ℂ)
      else 0
    else if stackCopyIdx a ≠ stackCopyIdx b ∧
        stackChernIdx a = stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then
      (ν : ℂ)
    else 0

/-- Entrywise evaluation of `circuitFourLayerHam`. -/
@[simp]
theorem circuitFourLayerHam_apply (kx ky m γ μ ν : ℝ) (a b : Fin 8) :
    circuitFourLayerHam kx ky m γ μ ν a b =
      if stackCopyIdx a = 0 ∧ stackCopyIdx b = 0 then
        if stackChernIdx a = 0 ∧ stackChernIdx b = 0 then
          rotatedChernHam kx ky m γ (stackSpinIdx a) (stackSpinIdx b)
        else if stackChernIdx a = 1 ∧ stackChernIdx b = 1 then
          rotatedChernHam kx ky (-m) γ (stackSpinIdx a) (stackSpinIdx b)
        else if stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then
          (μ : ℂ)
        else 0
      else if stackCopyIdx a = 1 ∧ stackCopyIdx b = 1 then
        if stackChernIdx a = 0 ∧ stackChernIdx b = 0 then
          rotatedChernHam kx ky m (-γ) (stackSpinIdx a) (stackSpinIdx b)
        else if stackChernIdx a = 1 ∧ stackChernIdx b = 1 then
          rotatedChernHam kx ky (-m) (-γ) (stackSpinIdx a) (stackSpinIdx b)
        else if stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then
          (μ : ℂ)
        else 0
      else if stackCopyIdx a ≠ stackCopyIdx b ∧
          stackChernIdx a = stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then
        (ν : ℂ)
      else 0 := by
  rfl

/-- In `circuitFourLayerHam` (`eq:block_four`), the inter-QSH $\nu$-coupling connects layers of the
same chirality ($1 \leftrightarrow 3$ at $(0, 4)$ and $2 \leftrightarrow 4$ at $(2, 6)$), whereas
in `stackedQshBlochHam` (Eq. (3)) it connects layers of opposite chirality ($1 \leftrightarrow 4$ at
$(0, 6)$ and $2 \leftrightarrow 3$ at $(2, 4)$). -/
theorem circuitFourLayerHam_interQsh_sameChern (kx ky m γ μ ν : ℝ) :
    (circuitFourLayerHam kx ky m γ μ ν 0 4 = (ν : ℂ) ∧
      circuitFourLayerHam kx ky m γ μ ν 2 6 = (ν : ℂ) ∧
      circuitFourLayerHam kx ky m γ μ ν 0 6 = 0 ∧
      circuitFourLayerHam kx ky m γ μ ν 2 4 = 0) ∧
    (stackedQshBlochHam kx ky m m m m γ (-γ) μ ν 0 4 = 0 ∧
      stackedQshBlochHam kx ky m m m m γ (-γ) μ ν 2 6 = 0 ∧
      stackedQshBlochHam kx ky m m m m γ (-γ) μ ν 0 6 = (ν : ℂ) ∧
      stackedQshBlochHam kx ky m m m m γ (-γ) μ ν 2 4 = (ν : ℂ)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [circuitFourLayerHam_apply, stackedQshBlochHam_apply, stackCopyIdx_def,
      stackChernIdx_def, stackSpinIdx_def]

/-- Block-diagonal sublattice basis alignment $I_4 \otimes U$ acting identically on each of the four
$2 \times 2$ Chern-layer blocks. -/
noncomputable def fourLayerBasisAlign : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun a b ↦
    if stackCopyIdx a = stackCopyIdx b ∧ stackChernIdx a = stackChernIdx b then
      basisAlignUnitary (stackSpinIdx a) (stackSpinIdx b)
    else 0

/-- Entrywise evaluation of `fourLayerBasisAlign`. -/
@[simp]
theorem fourLayerBasisAlign_apply (a b : Fin 8) :
    fourLayerBasisAlign a b =
      if stackCopyIdx a = stackCopyIdx b ∧ stackChernIdx a = stackChernIdx b then
        basisAlignUnitary (stackSpinIdx a) (stackSpinIdx b)
      else 0 := by
  rfl

private lemma fourLayerBasisAlign_conj_entry_zero (M : Matrix (Fin 8) (Fin 8) ℂ) (b : Fin 8) :
    (fourLayerBasisAlign * M * fourLayerBasisAlignᴴ) 0 b =
      ∑ s : Fin 2, ∑ t : Fin 2,
        basisAlignUnitary 0 s *
          M ⟨s.val, by omega⟩ ⟨(b.val / 2) * 2 + t.val, by omega⟩ *
          star (basisAlignUnitary (stackSpinIdx b) t) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ c : Fin 8, (fourLayerBasisAlign * M) 0 c =
      basisAlignUnitary 0 0 * M 0 c + basisAlignUnitary 0 1 * M 1 c := by
    intro c
    rw [Matrix.mul_apply, Fin.sum_univ_eight]
    simp [fourLayerBasisAlign_apply, stackCopyIdx_def, stackChernIdx_def, stackSpinIdx_def]
  simp_rw [h1]
  rw [Fin.sum_univ_eight, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases b <;>
    simp [fourLayerBasisAlign_apply, Matrix.conjTranspose_apply, stackCopyIdx_def,
      stackChernIdx_def, stackSpinIdx_def] <;>
    ring

/-- Structural divergence between Supplemental Material Eq. `eq:block_four` and Eq. (3): for any
$\nu \ne 0$, `circuitFourLayerHam` disagrees with `stackedQshBlochHam` both directly and after
applying the sublattice basis alignment $I_4 \otimes U$ (the $(0, 4)$ inter-QSH entry is $\nu \ne 0$
in `circuitFourLayerHam` versus $0$ in $(I_4 \otimes U) H_{\mathrm{stacked-QSH}}
(I_4 \otimes U)^\dagger$, while the $(0, 6)$ entry is $0$ versus $\nu$). -/
theorem erratum_sec_S8_block_four_ne_stackedQsh (kx ky m γ μ : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    circuitFourLayerHam kx ky m γ μ ν ≠ stackedQshBlochHam kx ky m m m m γ (-γ) μ ν ∧
      (fourLayerBasisAlign * stackedQshBlochHam kx ky m m m m γ (-γ) μ ν *
        fourLayerBasisAlignᴴ) 0 4 = 0 ∧
      (fourLayerBasisAlign * stackedQshBlochHam kx ky m m m m γ (-γ) μ ν *
        fourLayerBasisAlignᴴ) 0 6 = (ν : ℂ) ∧
      circuitFourLayerHam kx ky m γ μ ν ≠
        fourLayerBasisAlign * stackedQshBlochHam kx ky m m m m γ (-γ) μ ν *
          fourLayerBasisAlignᴴ := by
  have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  have hU00 : basisAlignUnitary 0 0 * star (basisAlignUnitary 0 0) +
      basisAlignUnitary 0 1 * star (basisAlignUnitary 0 1) = 1 := by
    have hm := Matrix.mem_unitaryGroup_iff.mp basisAlignUnitary_mem_unitaryGroup
    have h00 := congr_fun (congr_fun hm 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply] using h00
  have hrot04 :
      (fourLayerBasisAlign * stackedQshBlochHam kx ky m m m m γ (-γ) μ ν *
        fourLayerBasisAlignᴴ) 0 4 = 0 := by
    rw [fourLayerBasisAlign_conj_entry_zero, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [stackedQshBlochHam_apply, stackCopyIdx_def, stackChernIdx_def, stackSpinIdx_def]
  have hrot06 :
      (fourLayerBasisAlign * stackedQshBlochHam kx ky m m m m γ (-γ) μ ν *
        fourLayerBasisAlignᴴ) 0 6 = (ν : ℂ) := by
    rw [fourLayerBasisAlign_conj_entry_zero, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hsum :
        (basisAlignUnitary 0 0 *
            stackedQshBlochHam kx ky m m m m γ (-γ) μ ν ⟨0, by omega⟩ ⟨(6 : Fin 8).val / 2 * 2 +
              0, by omega⟩ *
            star (basisAlignUnitary (stackSpinIdx 6) 0) +
          basisAlignUnitary 0 0 *
            stackedQshBlochHam kx ky m m m m γ (-γ) μ ν ⟨0, by omega⟩ ⟨(6 : Fin 8).val / 2 * 2 +
              1, by omega⟩ *
            star (basisAlignUnitary (stackSpinIdx 6) 1)) +
        (basisAlignUnitary 0 1 *
            stackedQshBlochHam kx ky m m m m γ (-γ) μ ν ⟨1, by omega⟩ ⟨(6 : Fin 8).val / 2 * 2 +
              0, by omega⟩ *
            star (basisAlignUnitary (stackSpinIdx 6) 0) +
          basisAlignUnitary 0 1 *
            stackedQshBlochHam kx ky m m m m γ (-γ) μ ν ⟨1, by omega⟩ ⟨(6 : Fin 8).val / 2 * 2 +
              1, by omega⟩ *
            star (basisAlignUnitary (stackSpinIdx 6) 1)) =
        basisAlignUnitary 0 0 * (ν : ℂ) * star (basisAlignUnitary 0 0) +
          basisAlignUnitary 0 1 * (ν : ℂ) * star (basisAlignUnitary 0 1) := by
      simp [stackedQshBlochHam_apply, stackCopyIdx_def, stackChernIdx_def, stackSpinIdx_def]
    calc
      _ = basisAlignUnitary 0 0 * (ν : ℂ) * star (basisAlignUnitary 0 0) +
            basisAlignUnitary 0 1 * (ν : ℂ) * star (basisAlignUnitary 0 1) := hsum
      _ = (ν : ℂ) * (basisAlignUnitary 0 0 * star (basisAlignUnitary 0 0) +
            basisAlignUnitary 0 1 * star (basisAlignUnitary 0 1)) := by ring
      _ = (ν : ℂ) := by rw [hU00, mul_one]
  refine ⟨?_, hrot04, hrot06, ?_⟩
  · intro heq
    have h04 := congr_fun (congr_fun heq 0) 4
    have hsame := circuitFourLayerHam_interQsh_sameChern kx ky m γ μ ν
    rw [hsame.1.1, hsame.2.1] at h04
    exact hνC h04
  · intro heq
    have h04 := congr_fun (congr_fun heq 0) 4
    have hsame := circuitFourLayerHam_interQsh_sameChern kx ky m γ μ ν
    rw [hsame.1.1, hrot04] at h04
    exact hνC h04

/-- Exact algebraic and numerical verification of the $f = 100\,\mathrm{kHz}$ topoelectrical
circuit benchmark (`eq:base_numbers`–`eq:munu_pick`, `arxiv_v3.tex:1886–1909`):
with $C_0 = 10^{-7}\,\mathrm{F}$, $R_0 = 100\,\Omega$, $\omega_0 = 2\pi \cdot 10^5$,
$\nu_A = 9/8$, $\nu_B = 7/8$, and $C_\mu = C_\nu = 5 \cdot 10^{-8}\,\mathrm{F}$,
we have $(\nu_A + \nu_B)/2 = 1$, $\gamma = (\nu_A - \nu_B)/(2 R_0 \omega_0 C_0) = 1/(16\pi)
\in (0.019, 0.021)$, and $C_\mu / C_0 = C_\nu / C_0 = 1/2$. -/
theorem example_100kHz_parameters :
    let C₀ : ℝ := (10 : ℝ)⁻¹ ^ 7
    let R₀ : ℝ := 100
    let ω₀ : ℝ := 2 * Real.pi * (10 : ℝ) ^ 5
    let νA : ℝ := 9 / 8
    let νB : ℝ := 7 / 8
    let Cμ : ℝ := 5 * (10 : ℝ)⁻¹ ^ 8
    let Cν : ℝ := 5 * (10 : ℝ)⁻¹ ^ 8
    let γ_pick : ℝ := (νA - νB) / (2 * R₀ * ω₀ * C₀)
    (νA + νB) / 2 = 1 ∧
      γ_pick = 1 / (16 * Real.pi) ∧
      (19 / 1000 : ℝ) < γ_pick ∧ γ_pick < (21 / 1000 : ℝ) ∧
      Cμ / C₀ = 1 / 2 ∧ Cν / C₀ = 1 / 2 := by
  dsimp only
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hγ : ((9 / 8 : ℝ) - 7 / 8) / (2 * 100 * (2 * Real.pi * 10 ^ 5) * (10 : ℝ)⁻¹ ^ 7) =
      1 / (16 * Real.pi) := by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    field_simp [hpi_ne]
    ring
  refine ⟨by norm_num, hγ, ?_, ?_, by norm_num, by norm_num⟩
  · rw [hγ, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [hγ, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

end FourLayerCircuitAndBenchmarks

/-! ### Part B: Digital Superconducting Quantum-Circuit Realization (Supp. Mat. S9) -/

section SingleQubitGatesAndKraus

/-- Single-qubit Pauli-$X$ rotation gate $R_x(\theta) = \exp(-i (\theta / 2) \sigma_x)$. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) •
    QuantumInformation.pauliXMat.map Complex.ofReal)

/-- Definitional expansion of `rotX`. -/
theorem rotX_def (θ : ℝ) :
    rotX θ = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) •
      QuantumInformation.pauliXMat.map Complex.ofReal) := by
  rfl

/-- Single-qubit Pauli-$Y$ rotation gate $R_y(\theta) = \exp(-i (\theta / 2) \sigma_y)$. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • QuantumInformation.pauliYMat)

/-- Definitional expansion of `rotY`. -/
theorem rotY_def (θ : ℝ) :
    rotY θ =
      NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • QuantumInformation.pauliYMat) := by
  rfl

/-- Every Pauli-$X$ rotation $R_x(\theta)$ lies in $\mathrm{U}(2)$. -/
theorem rotX_mem_unitaryGroup (θ : ℝ) : rotX θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [rotX_def, ← QuantumInformation.pauliVecMat_one_zero_zero]
  simpa using QuantumInformation.exp_neg_I_smul_pauliVecMat_mem_unitaryGroup (θ / 2) 1 0 0

/-- Every Pauli-$Y$ rotation $R_y(\theta)$ lies in $\mathrm{U}(2)$. -/
theorem rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [rotY_def, ← QuantumInformation.pauliVecMat_zero_one_zero]
  simpa using QuantumInformation.exp_neg_I_smul_pauliVecMat_mem_unitaryGroup (θ / 2) 0 1 0

/-- Inverse relation $R_x(-\theta) R_x(\theta) = I_2$. -/
theorem rotX_neg_mul_rotX (θ : ℝ) : rotX (-θ) * rotX θ = 1 := by
  rw [rotX_def, rotX_def]
  have hneg : ((-Complex.I * (((-θ) / 2 : ℝ) : ℂ)) •
      QuantumInformation.pauliXMat.map Complex.ofReal) =
      -((-Complex.I * ((θ / 2 : ℝ) : ℂ)) •
        QuantumInformation.pauliXMat.map Complex.ofReal) := by
    rw [← neg_smul]
    congr 1
    push_cast
    ring
  rw [hneg, Matrix.exp_neg_mul_exp]

/-- Inverse relation $R_x(\theta) R_x(-\theta) = I_2$. -/
theorem rotX_mul_rotX_neg (θ : ℝ) : rotX θ * rotX (-θ) = 1 := by
  simpa using rotX_neg_mul_rotX (-θ)

/-- Inverse relation $R_y(-\theta) R_y(\theta) = I_2$. -/
theorem rotY_neg_mul_rotY (θ : ℝ) : rotY (-θ) * rotY θ = 1 := by
  rw [rotY_def, rotY_def]
  have hneg : ((-Complex.I * (((-θ) / 2 : ℝ) : ℂ)) • QuantumInformation.pauliYMat) =
      -((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • QuantumInformation.pauliYMat) := by
    rw [← neg_smul]
    congr 1
    push_cast
    ring
  rw [hneg, Matrix.exp_neg_mul_exp]

/-- Inverse relation $R_y(\theta) R_y(-\theta) = I_2$. -/
theorem rotY_mul_rotY_neg (θ : ℝ) : rotY θ * rotY (-θ) = 1 := by
  simpa using rotY_neg_mul_rotY (-θ)

private lemma rotX_closed_form (θ : ℝ) :
    rotX θ = Complex.cos ((θ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * Complex.sin ((θ / 2 : ℝ) : ℂ)) •
        QuantumInformation.pauliXMat.map Complex.ofReal := by
  rw [rotX_def, QuantumInformation.exp_neg_I_smul_pauliXMat]

private lemma rotY_closed_form (θ : ℝ) :
    rotY θ = Complex.cos ((θ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * Complex.sin ((θ / 2 : ℝ) : ℂ)) • QuantumInformation.pauliYMat := by
  rw [rotY_def, QuantumInformation.exp_neg_I_smul_pauliYMat]

private lemma sqrt_two_div_two_sq_complex :
    (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

/-- Exact single-qubit basis rotation (`arxiv_v3.tex:1934, 1940`):
$R_x(-\pi/2) Z R_x(\pi/2) = Y$. -/
theorem rotX_conj_pauliZ_pi_div_two :
    rotX (-(Real.pi / 2)) * QuantumInformation.pauliZMat.map Complex.ofReal *
      rotX (Real.pi / 2) = QuantumInformation.pauliYMat := by
  rw [rotX_closed_form, rotX_closed_form]
  have harg : (Real.pi / 2 / 2 : ℝ) = Real.pi / 4 := by ring
  have hneg_arg : (-(Real.pi / 2) / 2 : ℝ) = -(Real.pi / 4) := by ring
  rw [harg, hneg_arg, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  set c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hc2 : c ^ 2 = 1 / 2 := sqrt_two_div_two_sq_complex
  rw [← QuantumInformation.pauliVecMat_one_zero_zero,
    ← QuantumInformation.pauliVecMat_zero_zero_one,
    ← QuantumInformation.pauliVecMat_zero_one_zero]
  set X := QuantumInformation.pauliVecMat 1 0 0
  set Y := QuantumInformation.pauliVecMat 0 1 0
  set Z := QuantumInformation.pauliVecMat 0 0 1
  have hXZ : X * Z = (-Complex.I) • Y := by
    simp [X, Y, Z, QuantumInformation.pauliVecMat_mul_pauliVecMat,
      ← QuantumInformation.pauliVecMat_smul, ← QuantumInformation.pauliVecMat_neg]
  have hZX : Z * X = Complex.I • Y := by
    simp [X, Y, Z, QuantumInformation.pauliVecMat_mul_pauliVecMat]
  have hYX : Y * X = (-Complex.I) • Z := by
    simp [X, Y, Z, QuantumInformation.pauliVecMat_mul_pauliVecMat,
      ← QuantumInformation.pauliVecMat_smul, ← QuantumInformation.pauliVecMat_neg]
  have hL : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * -c) • X) * Z =
      c • Z + c • Y := by
    rw [sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hXZ, smul_smul, sub_eq_add_neg,
      ← neg_smul]
    congr 2
    calc -(Complex.I * -c * -Complex.I) = -(Complex.I * Complex.I) * c := by ring
      _ = c := by rw [Complex.I_mul_I]; ring
  rw [hL, mul_sub, add_mul, add_mul, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_one, mul_one,
    hZX, hYX, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : Complex.I * c * c * Complex.I = -(c ^ 2) := by
    calc Complex.I * c * c * Complex.I = (Complex.I * Complex.I) * c ^ 2 := by ring
      _ = -(c ^ 2) := by rw [Complex.I_mul_I]; ring
  have h2 : Complex.I * c * c * -Complex.I = c ^ 2 := by
    calc Complex.I * c * c * -Complex.I = -(Complex.I * Complex.I) * c ^ 2 := by ring
      _ = c ^ 2 := by rw [Complex.I_mul_I]; ring
  rw [h1, h2, ← sq, hc2]
  module

/-- Exact axis-aligned nonunitary pump rotation (`arxiv_v3.tex:1934, 1940`):
$R_x(-\pi/2) \exp(\gamma \delta t Z) R_x(\pi/2) = \exp(\gamma \delta t Y)$. -/
theorem rotX_conj_exp_pauliZ (γ δt : ℝ) :
    rotX (-(Real.pi / 2)) *
      NormedSpace.exp (((γ * δt : ℝ) : ℂ) • QuantumInformation.pauliZMat.map Complex.ofReal) *
      rotX (Real.pi / 2) =
      NormedSpace.exp (((γ * δt : ℝ) : ℂ) • QuantumInformation.pauliYMat) := by
  have hscalar : ((γ * δt : ℝ) : ℂ) = -Complex.I * (Complex.I * ((γ * δt : ℝ) : ℂ)) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [hscalar, QuantumInformation.exp_neg_I_smul_pauliZMat,
    QuantumInformation.exp_neg_I_smul_pauliYMat]
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_smul_comm, smul_mul_assoc,
    rotX_neg_mul_rotX, rotX_conj_pauliZ_pi_div_two]

/-- Diagonal single-qubit Kraus operator implementing amplitude-damping nonunitary pumping
(`arxiv_v3.tex:1938`):
$K(p, q) = \sqrt{1 - p}\,|0\rangle\langle 0| + \sqrt{1 - q}\,|1\rangle\langle 1|$. -/
noncomputable def krausPump (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.sqrt (1 - p) : ℝ) : ℂ), ((Real.sqrt (1 - q) : ℝ) : ℂ)]

/-- Definitional expansion of `krausPump`. -/
theorem krausPump_def (p q : ℝ) :
    krausPump p q =
      Matrix.diagonal ![((Real.sqrt (1 - p) : ℝ) : ℂ), ((Real.sqrt (1 - q) : ℝ) : ℂ)] := by
  rfl

/-- Every diagonal Kraus pump operator `krausPump p q` is Hermitian. -/
theorem krausPump_isHermitian (p q : ℝ) : (krausPump p q).IsHermitian := by
  rw [krausPump_def, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Trace-nonincreasing Kraus bound ($K^\dagger K \le I_2$): for $p, q \in [0, 1]$ and every
state vector $v \in \mathbb{C}^2$, $\|K(p, q) v\|_2^2 \le \|v\|_2^2$. -/
theorem krausPump_trace_nonincreasing {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : Fin 2 → ℂ) :
    ∑ i : Fin 2, ‖(krausPump p q *ᵥ v) i‖ ^ 2 ≤ ∑ i : Fin 2, ‖v i‖ ^ 2 := by
  rw [krausPump_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.mulVec_diagonal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr hp1), Real.sq_sqrt (sub_nonneg.mpr hq1)]
  have hv0 : 0 ≤ ‖v 0‖ ^ 2 := sq_nonneg _
  have hv1 : 0 ≤ ‖v 1‖ ^ 2 := sq_nonneg _
  nlinarith

private lemma exp_pauliZ_diagonal (c : ℂ) :
    NormedSpace.exp (c • QuantumInformation.pauliZMat.map Complex.ofReal) =
      Matrix.diagonal ![Complex.exp c, Complex.exp (-c)] := by
  have hZ : c • QuantumInformation.pauliZMat.map Complex.ofReal =
      Matrix.diagonal ![c, -c] := by
    rw [← QuantumInformation.pauliVecMat_zero_zero_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hZ, Matrix.exp_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]

/-- Exact Kraus realization of the rescaled nonunitary $Z$-pump (`arxiv_v3.tex:1936–1940`):
setting $p = 1 - e^{2(\gamma \delta t - |\gamma \delta t|)}$ and
$q = 1 - e^{2(-\gamma \delta t - |\gamma \delta t|)}$ ensures $p, q \in [0, 1]$ and
$K(p, q) = e^{-|\gamma \delta t|} \exp(\gamma \delta t Z)$. -/
theorem krausPump_eq_rescaled_exp_pauliZ (γ δt : ℝ) :
    let c : ℝ := |γ * δt|
    let p : ℝ := 1 - Real.exp (2 * (γ * δt - c))
    let q : ℝ := 1 - Real.exp (2 * (-γ * δt - c))
    (0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1) ∧
      krausPump p q = ((Real.exp (-c) : ℝ) : ℂ) •
        NormedSpace.exp (((γ * δt : ℝ) : ℂ) • QuantumInformation.pauliZMat.map Complex.ofReal) := by
  dsimp only
  have hle1 : γ * δt - |γ * δt| ≤ 0 := sub_nonpos.mpr (le_abs_self _)
  have hle2 : -γ * δt - |γ * δt| ≤ 0 := by linarith [neg_le_abs (γ * δt)]
  have hexp1_le : Real.exp (2 * (γ * δt - |γ * δt|)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp2_le : Real.exp (2 * (-γ * δt - |γ * δt|)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp1_pos : 0 < Real.exp (2 * (γ * δt - |γ * δt|)) := Real.exp_pos _
  have hexp2_pos : 0 < Real.exp (2 * (-γ * δt - |γ * δt|)) := Real.exp_pos _
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  rw [krausPump_def, exp_pauliZ_diagonal]
  have hsqrt0 : Real.sqrt (1 - (1 - Real.exp (2 * (γ * δt - |γ * δt|)))) =
      Real.exp (-|γ * δt|) * Real.exp (γ * δt) := by
    rw [sub_sub_cancel, ← Real.exp_add]
    have hsq : Real.exp (2 * (γ * δt - |γ * δt|)) =
        Real.exp (-|γ * δt| + γ * δt) * Real.exp (-|γ * δt| + γ * δt) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_mul_self (le_of_lt (Real.exp_pos _))]
  have hsqrt1 : Real.sqrt (1 - (1 - Real.exp (2 * (-γ * δt - |γ * δt|)))) =
      Real.exp (-|γ * δt|) * Real.exp (-(γ * δt)) := by
    rw [sub_sub_cancel, ← Real.exp_add]
    have hsq : Real.exp (2 * (-γ * δt - |γ * δt|)) =
        Real.exp (-|γ * δt| + -(γ * δt)) * Real.exp (-|γ * δt| + -(γ * δt)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_mul_self (le_of_lt (Real.exp_pos _))]
  rw [hsqrt0, hsqrt1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]

/-- Conjugating the rescaled diagonal Kraus operator by $R_x(\mp \pi / 2)$ yields the rescaled
nonunitary $\sigma_y$ pump $e^{-|\gamma \delta t|} \exp(\gamma \delta t Y)$
(`arxiv_v3.tex:1934–1940`). -/
theorem rotX_conj_krausPump_eq_rescaled_exp_pauliY (γ δt : ℝ) :
    let c : ℝ := |γ * δt|
    let p : ℝ := 1 - Real.exp (2 * (γ * δt - c))
    let q : ℝ := 1 - Real.exp (2 * (-γ * δt - c))
    rotX (-(Real.pi / 2)) * krausPump p q * rotX (Real.pi / 2) =
      ((Real.exp (-c) : ℝ) : ℂ) •
        NormedSpace.exp (((γ * δt : ℝ) : ℂ) • QuantumInformation.pauliYMat) := by
  dsimp only
  rw [(krausPump_eq_rescaled_exp_pauliZ γ δt).2, mul_smul_comm, smul_mul_assoc,
    rotX_conj_exp_pauliZ]

end SingleQubitGatesAndKraus

section TwoQubitSynthesis

/-- Two-qubit Pauli $Z \otimes Z$ generator. -/
noncomputable def pauliZZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·)
    (QuantumInformation.pauliZMat.map Complex.ofReal)
    (QuantumInformation.pauliZMat.map Complex.ofReal)

/-- Definitional expansion of `pauliZZ`. -/
theorem pauliZZ_def :
    pauliZZ = Matrix.kroneckerMap (· * ·)
      (QuantumInformation.pauliZMat.map Complex.ofReal)
      (QuantumInformation.pauliZMat.map Complex.ofReal) := by
  rfl

/-- Two-qubit Pauli $X \otimes X$ generator. -/
noncomputable def pauliXX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·)
    (QuantumInformation.pauliXMat.map Complex.ofReal)
    (QuantumInformation.pauliXMat.map Complex.ofReal)

/-- Definitional expansion of `pauliXX`. -/
theorem pauliXX_def :
    pauliXX = Matrix.kroneckerMap (· * ·)
      (QuantumInformation.pauliXMat.map Complex.ofReal)
      (QuantumInformation.pauliXMat.map Complex.ofReal) := by
  rfl

/-- Single-qubit $R_y$ conjugation flips the sign of $X$:
$R_y(-\pi/2) Z R_y(\pi/2) = -X$. -/
theorem rotY_conj_pauliZ_pi_div_two :
    rotY (-(Real.pi / 2)) * QuantumInformation.pauliZMat.map Complex.ofReal *
      rotY (Real.pi / 2) = -(QuantumInformation.pauliXMat.map Complex.ofReal) := by
  rw [rotY_closed_form, rotY_closed_form]
  have harg : (Real.pi / 2 / 2 : ℝ) = Real.pi / 4 := by ring
  have hneg_arg : (-(Real.pi / 2) / 2 : ℝ) = -(Real.pi / 4) := by ring
  rw [harg, hneg_arg, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  set c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hc2 : c ^ 2 = 1 / 2 := sqrt_two_div_two_sq_complex
  rw [← QuantumInformation.pauliVecMat_zero_one_zero,
    ← QuantumInformation.pauliVecMat_zero_zero_one,
    ← QuantumInformation.pauliVecMat_one_zero_zero]
  set X := QuantumInformation.pauliVecMat 1 0 0
  set Y := QuantumInformation.pauliVecMat 0 1 0
  set Z := QuantumInformation.pauliVecMat 0 0 1
  have hYZ : Y * Z = Complex.I • X := by
    simp [X, Y, Z, QuantumInformation.pauliVecMat_mul_pauliVecMat]
  have hZY : Z * Y = (-Complex.I) • X := by
    simp [X, Y, Z, QuantumInformation.pauliVecMat_mul_pauliVecMat,
      ← QuantumInformation.pauliVecMat_smul, ← QuantumInformation.pauliVecMat_neg]
  have hXY : X * Y = Complex.I • Z := by
    simp [X, Y, Z, QuantumInformation.pauliVecMat_mul_pauliVecMat]
  have hL : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * -c) • Y) * Z =
      c • Z - c • X := by
    rw [sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hYZ, smul_smul]
    congr 2
    calc Complex.I * -c * Complex.I = -(Complex.I * Complex.I) * c := by ring
      _ = c := by rw [Complex.I_mul_I]; ring
  rw [hL, mul_sub, sub_mul, sub_mul, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_one, mul_one,
    hZY, hXY, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : Complex.I * c * c * -Complex.I = c ^ 2 := by
    calc Complex.I * c * c * -Complex.I = -(Complex.I * Complex.I) * c ^ 2 := by ring
      _ = c ^ 2 := by rw [Complex.I_mul_I]; ring
  have h2 : Complex.I * c * c * Complex.I = -(c ^ 2) := by
    calc Complex.I * c * c * Complex.I = (Complex.I * Complex.I) * c ^ 2 := by ring
      _ = -(c ^ 2) := by rw [Complex.I_mul_I]; ring
  rw [h1, h2, ← sq, hc2]
  module

/-- Two-qubit generator conjugation: the two minus signs cancel, yielding
$(R_y(-\pi/2) \otimes R_y(-\pi/2)) (Z \otimes Z) (R_y(\pi/2) \otimes R_y(\pi/2)) = X \otimes X$. -/
theorem rotY_kron_conj_pauliZZ :
    Matrix.kroneckerMap (· * ·) (rotY (-(Real.pi / 2))) (rotY (-(Real.pi / 2))) *
      pauliZZ *
      Matrix.kroneckerMap (· * ·) (rotY (Real.pi / 2)) (rotY (Real.pi / 2)) = pauliXX := by
  rw [pauliZZ_def, pauliXX_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    rotY_conj_pauliZ_pi_div_two]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply]

private lemma pauliZZ_mul_self : pauliZZ * pauliZZ = 1 := by
  rw [pauliZZ_def, ← Matrix.mul_kronecker_mul]
  have hZ2 : QuantumInformation.pauliZMat.map Complex.ofReal *
      QuantumInformation.pauliZMat.map Complex.ofReal = 1 := by
    rw [← QuantumInformation.pauliVecMat_zero_zero_one, QuantumInformation.pauliVecMat_mul_self]
    simp
  rw [hZ2]
  exact Matrix.one_kronecker_one

private lemma pauliXX_mul_self : pauliXX * pauliXX = 1 := by
  rw [pauliXX_def, ← Matrix.mul_kronecker_mul]
  have hX2 : QuantumInformation.pauliXMat.map Complex.ofReal *
      QuantumInformation.pauliXMat.map Complex.ofReal = 1 := by
    rw [← QuantumInformation.pauliVecMat_one_zero_zero, QuantumInformation.pauliVecMat_mul_self]
    simp
  rw [hX2]
  exact Matrix.one_kronecker_one

private lemma exp_neg_I_smul_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M * M = 1) (t : ℂ) :
    NormedSpace.exp ((-Complex.I * t) • M) =
      Complex.cos t • (1 : Matrix ι ι ℂ) - (Complex.I * Complex.sin t) • M := by
  have hsq : ((-Complex.I) • M) * ((-Complex.I) • M) = (-(1 ^ 2 : ℂ)) • (1 : Matrix ι ι ℂ) := by
    rw [smul_mul_smul_comm, hM]
    simp
  have hexp := Matrix.exp_smul_of_sq_eq_neg_sq ((-Complex.I) • M) t 1 hsq one_ne_zero
  rw [smul_smul, mul_comm t (-Complex.I)] at hexp
  rw [hexp, one_mul, div_one, smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg,
    mul_comm (Complex.sin t) Complex.I]

/-- Exact two-qubit $Z \otimes Z \to X \otimes X$ coupling synthesis (`arxiv_v3.tex:1953`):
$(R_y(-\pi/2) \otimes R_y(-\pi/2)) \exp(-i\nu\delta t Z \otimes Z)
(R_y(\pi/2) \otimes R_y(\pi/2)) = \exp(-i\nu\delta t X \otimes X)$. -/
theorem rotY_kron_conj_exp_pauliZZ (ν δt : ℝ) :
    Matrix.kroneckerMap (· * ·) (rotY (-(Real.pi / 2))) (rotY (-(Real.pi / 2))) *
      NormedSpace.exp ((-Complex.I * ((ν * δt : ℝ) : ℂ)) • pauliZZ) *
      Matrix.kroneckerMap (· * ·) (rotY (Real.pi / 2)) (rotY (Real.pi / 2)) =
      NormedSpace.exp ((-Complex.I * ((ν * δt : ℝ) : ℂ)) • pauliXX) := by
  rw [exp_neg_I_smul_involution pauliZZ pauliZZ_mul_self,
    exp_neg_I_smul_involution pauliXX pauliXX_mul_self]
  have hinv : Matrix.kroneckerMap (· * ·) (rotY (-(Real.pi / 2))) (rotY (-(Real.pi / 2))) *
      Matrix.kroneckerMap (· * ·) (rotY (Real.pi / 2)) (rotY (Real.pi / 2)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, rotY_neg_mul_rotY]
    exact Matrix.one_kronecker_one
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hinv,
    mul_smul_comm, smul_mul_assoc, rotY_kron_conj_pauliZZ]

end TwoQubitSynthesis

section StrangTrotter

/-- Symmetric Strang–Trotter step (`arxiv_v3.tex:1964–1968`):
$S(A, B; \delta t) =
  \exp(-i\frac{\delta t}{2} A) \exp(-i \delta t B) \exp(-i\frac{\delta t}{2} A)$. -/
noncomputable def strangTrotterStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (δt : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * ((δt / 2 : ℝ) : ℂ)) • A) *
    NormedSpace.exp ((-Complex.I * (δt : ℂ)) • B) *
    NormedSpace.exp ((-Complex.I * ((δt / 2 : ℝ) : ℂ)) • A)

/-- Definitional expansion of `strangTrotterStep`. -/
theorem strangTrotterStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (δt : ℝ) :
    strangTrotterStep A B δt =
      NormedSpace.exp ((-Complex.I * ((δt / 2 : ℝ) : ℂ)) • A) *
        NormedSpace.exp ((-Complex.I * (δt : ℂ)) • B) *
        NormedSpace.exp ((-Complex.I * ((δt / 2 : ℝ) : ℂ)) • A) := by
  rfl

/-- At $\delta t = 0$, the symmetric Strang–Trotter step reduces to the identity matrix. -/
@[simp]
theorem strangTrotterStep_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : strangTrotterStep A B 0 = 1 := by
  simp [strangTrotterStep_def]

/-- Exact time-reversal symmetry of the Strang–Trotter step:
$S(A, B; -\delta t) S(A, B; \delta t) = I$. -/
theorem strangTrotterStep_time_reversal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (δt : ℝ) :
    strangTrotterStep A B (-δt) * strangTrotterStep A B δt = 1 := by
  rw [strangTrotterStep_def, strangTrotterStep_def]
  have hA : (-Complex.I * (((-δt) / 2 : ℝ) : ℂ)) • A =
      -((-Complex.I * ((δt / 2 : ℝ) : ℂ)) • A) := by
    rw [← neg_smul]; congr 1; push_cast; ring
  have hB : (-Complex.I * ((-δt : ℝ) : ℂ)) • B = -((-Complex.I * (δt : ℂ)) • B) := by
    rw [← neg_smul]; congr 1; push_cast; ring
  rw [hA, hB]
  set X := (-Complex.I * ((δt / 2 : ℝ) : ℂ)) • A
  set Y := (-Complex.I * (δt : ℂ)) • B
  calc
    NormedSpace.exp (-X) * NormedSpace.exp (-Y) * NormedSpace.exp (-X) *
        (NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp X)
        = NormedSpace.exp (-X) * (NormedSpace.exp (-Y) *
            ((NormedSpace.exp (-X) * NormedSpace.exp X) * NormedSpace.exp Y)) *
            NormedSpace.exp X := by simp only [mul_assoc]
    _ = NormedSpace.exp (-X) * (NormedSpace.exp (-Y) * NormedSpace.exp Y) *
          NormedSpace.exp X := by rw [Matrix.exp_neg_mul_exp, one_mul]
    _ = NormedSpace.exp (-X) * NormedSpace.exp X := by rw [Matrix.exp_neg_mul_exp, mul_one]
    _ = 1 := Matrix.exp_neg_mul_exp X

/-- For commuting generators $A B = B A$, the symmetric Strang–Trotter step is exact:
$S(A, B; \delta t) = \exp(-i\delta t (A + B))$. -/
theorem strangTrotterStep_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : Commute A B) (δt : ℝ) :
    strangTrotterStep A B δt = NormedSpace.exp ((-Complex.I * (δt : ℂ)) • (A + B)) := by
  rw [strangTrotterStep_def]
  have hcomm1 : Commute ((-Complex.I * ((δt / 2 : ℝ) : ℂ)) • A) ((-Complex.I * (δt : ℂ)) • B) :=
    (hAB.smul_left _).smul_right _
  have hcomm2 : Commute ((-Complex.I * ((δt / 2 : ℝ) : ℂ)) • A +
      (-Complex.I * (δt : ℂ)) • B) ((-Complex.I * ((δt / 2 : ℝ) : ℂ)) • A) :=
    (Commute.refl _).add_left hcomm1.symm
  rw [← Matrix.exp_add_of_commute _ _ hcomm1, ← Matrix.exp_add_of_commute _ _ hcomm2]
  congr 1
  rw [add_assoc, add_comm ((-Complex.I * (δt : ℂ)) • B), ← add_assoc, ← add_smul, smul_add]
  congr 1
  rw [← mul_add]
  congr 1
  push_cast
  ring

/-- For Hermitian generators $A$ and $B$, the symmetric Strang–Trotter step is unitary. -/
theorem strangTrotterStep_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (δt : ℝ) :
    strangTrotterStep A B δt ∈ Matrix.unitaryGroup ι ℂ := by
  rw [strangTrotterStep_def]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (exp_neg_I_smul_mem_unitaryGroup_of_isHermitian hA (δt / 2))
      (exp_neg_I_smul_mem_unitaryGroup_of_isHermitian hB δt))
    (exp_neg_I_smul_mem_unitaryGroup_of_isHermitian hA (δt / 2))

end StrangTrotter

end Papers.arxiv_2507_17295
