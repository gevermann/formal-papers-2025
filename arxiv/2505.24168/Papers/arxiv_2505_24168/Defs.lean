module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Minze Chen,
   Zhanwei Wang, Tianqi Mao, Dezhi Zheng, Kaibin Huang, "Rydberg Atomic Receivers for Multi-Band
   Communications and Sensing", arXiv:2505.24168 (v3), https://arxiv.org/abs/2505.24168. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_24168/README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Band Rydberg Atomic Receiver Signal and Quantum Model Definitions

Foundational signal-processing and quantum-mechanical definitions for multi-band Rydberg atomic
receivers from Mingyao Cui, Qunsong Zeng, Minze Chen, Zhanwei Wang, Tianqi Mao, Dezhi Zheng, and
Kaibin Huang, *Rydberg Atomic Receivers for Multi-Band Communications and Sensing*
(`arXiv:2505.24168v3`, `manuscript_arxiv.tex`), formalized under standard Lean axioms:

1. **Incident Multi-Band Signal and Heterodyne Baseband Model**:
   - `Papers.arxiv_2505_24168.heterodyneBaseband`, `rfBandSignal`, `multiBandRfSignal`:
     per-band heterodyne complex baseband envelope, passband waveform, and `N`-band superposition.
   - `Papers.arxiv_2505_24168.losChannelCoeff`, `commDataSignal`,
     `exactSensingDataSignal`, `sensingDataSignal`, and `norm_exactSensingDataSignal_sub_le`:
     free-space line-of-sight channel coefficient, QAM communication baseband symbol, exact and
     narrowband displacement-sensing baseband signals with negative phase shift `-((ω / c) * d)`,
     and explicit narrowband phase-offset Lipschitz error bound.
2. **Laser and Radio-Frequency Rabi Frequencies**:
   - `Papers.arxiv_2505_24168.laserRabiFreq`, `rfRabiFreq`, and `rfRabiFreq_eq_rabiPhasor`:
     transition Rabi frequencies and exact phasor representation in terms of reference and data
     Rabi magnitudes and relative phase offset.
3. **`(N + 3)`-Level Basis Indexing and Dark Rydberg Subspace**:
   - `Papers.arxiv_2505_24168.rfLevelIndex`, `fin_val_two_add_three`, `fin_add_three_rec`,
     `sum_fin_add_three`, `rfEntry`, `embedRfVec`, and `darkRydbergSubspace`: canonical
     `Fin (N + 3)` indexing of `|g₀⟩`, `|g₁⟩`, `|e₀⟩`, and radio-frequency-coupled Rydberg states
     `|e₁⟩, ..., |e_N⟩`, together with the `ℂ`-linear dark Rydberg subspace orthogonal to the Rabi
     vector.
4. **Hamiltonian, Lindblad Master Equation, and Optical/Photocurrent Readout**:
   - `Papers.arxiv_2505_24168.levelDecay`, `rydbergHamiltonian`, `fullLindbladRelaxation`,
     `lindbladRelaxation`, `lindbladRelaxation_eq_full_zeroTail`, `lindbladRHS`,
     `absorptionCoeff`, `probeLaserPowerFromRho`, `equivInputPhotocurrent`, `photocurrentFromRho`,
     `rho0`, and `saturationGamma`.

## Main declarations

- `Papers.arxiv_2505_24168.heterodyneBaseband`, `Papers.arxiv_2505_24168.multiBandRfSignal`
- `Papers.arxiv_2505_24168.losChannelCoeff`, `Papers.arxiv_2505_24168.commDataSignal`,
  `Papers.arxiv_2505_24168.sensingDataSignal`
- `Papers.arxiv_2505_24168.norm_exactSensingDataSignal_sub_le`
- `Papers.arxiv_2505_24168.laserRabiFreq`, `Papers.arxiv_2505_24168.rfRabiFreq`
- `Papers.arxiv_2505_24168.rfRabiFreq_eq_rabiPhasor`
- `Papers.arxiv_2505_24168.rfLevelIndex`, `Papers.arxiv_2505_24168.darkRydbergSubspace`
- `Papers.arxiv_2505_24168.rydbergHamiltonian`, `Papers.arxiv_2505_24168.lindbladRHS`
- `Papers.arxiv_2505_24168.exists_fullLindbladRelaxation_half_factor_counterexample`
- `Papers.arxiv_2505_24168.absorptionCoeff`, `Papers.arxiv_2505_24168.probeLaserPowerFromRho`
- `Papers.arxiv_2505_24168.equivInputPhotocurrent`,
  `Papers.arxiv_2505_24168.photocurrentFromRho`
- `Papers.arxiv_2505_24168.rho0`, `Papers.arxiv_2505_24168.saturationGamma`

## Source correspondence

- Section II-A, Eqs.,, (3),,: `multiBandRfSignal`, `rfBandSignal`, `heterodyneBaseband`,
  `losChannelCoeff`, `commDataSignal`, `exactSensingDataSignal`, `sensingDataSignal`, and
  narrowband approximation bound `norm_exactSensingDataSignal_sub_le`.
- Section II-B.1–2, Eqs., (7),,: `laserRabiFreq`, `rfRabiFreq`, `rfRabiFreq_eq_rabiPhasor`,
  `rfLevelIndex`, `rydbergHamiltonian`.
- Section II-B.3–4, Eqs.,,,: `levelDecay`, `fullLindbladRelaxation`, `lindbladRelaxation`,
  `lindbladRelaxation_eq_full_zeroTail`, `lindbladRHS`, `absorptionCoeff`,
  `probeLaserPowerFromRho`, `equivInputPhotocurrent`, `photocurrentFromRho`.
- Section III-A, Theorem 1: `darkRydbergSubspace`, `rho0`, `saturationGamma`.

## Formalization notes

- In Eq. (`\label{eq:decay}`, `manuscript_arxiv.tex:358-376`, `arXiv:2505.24168v3`), literal
  substitution of $\gamma_{ij} = (\gamma_i + \gamma_j)/2$ into $-\frac{\gamma_{ij}}{2}\rho_{ij}$
  yields $-\frac{\gamma_i + \gamma_j}{4}\rho_{ij}$, whereas physical Lindblad relaxation and the
  simplified operator (`manuscript_arxiv.tex:378-390`) require
  $-\frac{\gamma_i + \gamma_j}{2}\rho_{ij}$ (`fullLindbladRelaxation`, witnessed by
  `exists_fullLindbladRelaxation_half_factor_counterexample`). See
  `Papers/arxiv_2505_24168/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24168

open Complex Matrix
open scoped BigOperators Matrix

/-! ### Incident Multi-Band Signal and Heterodyne Baseband Model -/

/-- Composite heterodyne complex baseband envelope `Er + Es * exp (I * (δ * t))` formed by a
reference local-oscillator phasor `Er`, a data phasor `Es`, and intermediate-frequency offset
`δ` at time `t`. -/
noncomputable def heterodyneBaseband (Er Es : ℂ) (δ t : ℝ) : ℂ :=
  Er + Es * Complex.exp (Complex.I * ((δ * t : ℝ) : ℂ))

/-- Definitional unfolding of `heterodyneBaseband`. -/
theorem heterodyneBaseband_def (Er Es : ℂ) (δ t : ℝ) :
    heterodyneBaseband Er Es δ t =
      Er + Es * Complex.exp (Complex.I * ((δ * t : ℝ) : ℂ)) := by rfl

@[simp]
theorem heterodyneBaseband_zero_data (Er : ℂ) (δ t : ℝ) :
    heterodyneBaseband Er 0 δ t = Er := by
  simp [heterodyneBaseband_def]

/-- Real passband radio-frequency waveform `Re (heterodyneBaseband Er Es δ t * exp (I * ω * t))`
at carrier angular frequency `ω` and intermediate-frequency offset `δ`. -/
noncomputable def rfBandSignal (Er Es : ℂ) (ω δ t : ℝ) : ℝ :=
  (heterodyneBaseband Er Es δ t * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re

/-- Definitional unfolding of `rfBandSignal`. -/
theorem rfBandSignal_def (Er Es : ℂ) (ω δ t : ℝ) :
    rfBandSignal Er Es ω δ t =
      (heterodyneBaseband Er Es δ t * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re := by rfl

/-- Superposition `∑ n, rfBandSignal (Er n) (Es n) (ω n) (δ n) t` of `N` passband radio-frequency
signals across `N` disjoint carrier bands. -/
noncomputable def multiBandRfSignal {N : ℕ} (Er Es : Fin N → ℂ) (ω δ : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ n : Fin N, rfBandSignal (Er n) (Es n) (ω n) (δ n) t

/-- Definitional unfolding of `multiBandRfSignal`. -/
theorem multiBandRfSignal_def {N : ℕ} (Er Es : Fin N → ℂ) (ω δ : Fin N → ℝ) (t : ℝ) :
    multiBandRfSignal Er Es ω δ t =
      ∑ n : Fin N, rfBandSignal (Er n) (Es n) (ω n) (δ n) t := by rfl

/-- Line-of-sight free-space channel coefficient
`√(Z₀ * Ps / (2 * π * r ^ 2)) * exp (-I * ((ω + δ) * τ))` for vacuum impedance `Z₀`, transmit
power `Ps`, link distance `r`, angular carrier frequency `ω`, intermediate-frequency offset `δ`, and
propagation delay `τ`. -/
noncomputable def losChannelCoeff (Z₀ Ps r ω δ τ : ℝ) : ℂ :=
  ((Real.sqrt (Z₀ * Ps / (2 * Real.pi * r ^ 2)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((ω + δ) * τ : ℝ) : ℂ))

/-- Definitional unfolding of `losChannelCoeff`. -/
theorem losChannelCoeff_def (Z₀ Ps r ω δ τ : ℝ) :
    losChannelCoeff Z₀ Ps r ω δ τ =
      ((Real.sqrt (Z₀ * Ps / (2 * Real.pi * r ^ 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((ω + δ) * τ : ℝ) : ℂ)) := by rfl

private theorem norm_exp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- Complex modulus of `losChannelCoeff Z₀ Ps r ω δ τ`. -/
theorem norm_losChannelCoeff (Z₀ Ps r ω δ τ : ℝ) :
    ‖losChannelCoeff Z₀ Ps r ω δ τ‖ = Real.sqrt (Z₀ * Ps / (2 * Real.pi * r ^ 2)) := by
  rw [losChannelCoeff_def, norm_mul, Complex.norm_real, norm_exp_neg_I_mul_ofReal, mul_one]
  exact Real.norm_of_nonneg (Real.sqrt_nonneg _)

/-- Flat-fading wireless communication baseband data phasor `h * s` for effective channel gain `h`
and modulated constellation symbol `s`. -/
noncomputable def commDataSignal (h s : ℂ) : ℂ := h * s

/-- Definitional unfolding of `commDataSignal`. -/
theorem commDataSignal_def (h s : ℂ) : commDataSignal h s = h * s := by rfl

/-- Complex modulus of the communication baseband data phasor. -/
theorem norm_commDataSignal (h s : ℂ) : ‖commDataSignal h s‖ = ‖h‖ * ‖s‖ := by
  rw [commDataSignal_def, norm_mul]

/-- Exact wireless displacement-sensing baseband data phasor `h * exp (-I * (((ω + δ) / c) * d))`
including intermediate-frequency offset `δ` for target displacement `d` and speed of light `c`. -/
noncomputable def exactSensingDataSignal (h : ℂ) (ω δ c d : ℝ) : ℂ :=
  h * Complex.exp (-Complex.I * ((((ω + δ) / c) * d : ℝ) : ℂ))

/-- Definitional unfolding of `exactSensingDataSignal`. -/
theorem exactSensingDataSignal_def (h : ℂ) (ω δ c d : ℝ) :
    exactSensingDataSignal h ω δ c d =
      h * Complex.exp (-Complex.I * ((((ω + δ) / c) * d : ℝ) : ℂ)) := by rfl

/-- Narrowband wireless displacement-sensing baseband data phasor `h * exp (-I * ((ω / c) * d))` at
carrier angular frequency `ω`, speed of light `c`, and target displacement `d`. -/
noncomputable def sensingDataSignal (h : ℂ) (ω c d : ℝ) : ℂ :=
  h * Complex.exp (-Complex.I * (((ω / c) * d : ℝ) : ℂ))

/-- Definitional unfolding of `sensingDataSignal`. -/
theorem sensingDataSignal_def (h : ℂ) (ω c d : ℝ) :
    sensingDataSignal h ω c d =
      h * Complex.exp (-Complex.I * (((ω / c) * d : ℝ) : ℂ)) := by rfl

@[simp]
theorem exactSensingDataSignal_zero_offset (h : ℂ) (ω c d : ℝ) :
    exactSensingDataSignal h ω 0 c d = sensingDataSignal h ω c d := by
  simp [exactSensingDataSignal_def, sensingDataSignal_def]

/-- Complex modulus of the narrowband sensing baseband data phasor. -/
theorem norm_sensingDataSignal (h : ℂ) (ω c d : ℝ) :
    ‖sensingDataSignal h ω c d‖ = ‖h‖ := by
  rw [sensingDataSignal_def, norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]

/-- Quantitative Lipschitz error bound between the exact sensing baseband signal and its
narrowband carrier-phase approximation for positive speed `0 < c`: the approximation error is
bounded by `‖h‖ * (|δ| * |d| / c)`. -/
theorem norm_exactSensingDataSignal_sub_le (h : ℂ) {c : ℝ} (hc : 0 < c) (ω δ d : ℝ) :
    ‖exactSensingDataSignal h ω δ c d - sensingDataSignal h ω c d‖ ≤
      ‖h‖ * (|δ| * |d| / c) := by
  have hexp : Complex.exp (-Complex.I * ((((ω + δ) / c) * d : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (((ω / c) * d : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (((δ / c) * d : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hdiff : exactSensingDataSignal h ω δ c d - sensingDataSignal h ω c d =
      sensingDataSignal h ω c d *
        (Complex.exp (-Complex.I * (((δ / c) * d : ℝ) : ℂ)) - 1) := by
    rw [exactSensingDataSignal_def, sensingDataSignal_def, hexp]
    ring
  rw [hdiff, norm_mul, norm_sensingDataSignal h ω c d]
  have hrew : -Complex.I * (((δ / c) * d : ℝ) : ℂ) = Complex.I * ((-((δ / c) * d) : ℝ) : ℂ) := by
    push_cast; ring
  have hbound : ‖Complex.exp (-Complex.I * (((δ / c) * d : ℝ) : ℂ)) - 1‖ ≤ |δ| * |d| / c := by
    rw [hrew]
    calc ‖Complex.exp (Complex.I * ((-((δ / c) * d) : ℝ) : ℂ)) - 1‖
        ≤ ‖-((δ / c) * d)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |δ| * |d| / c := by
        rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hc, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg h)

/-! ### Laser and Radio-Frequency Rabi Frequencies -/

/-- Optical or radio-frequency transition Rabi frequency `(μ / ħ) * ‖E‖` associated with dipole
moment `μ`, reduced Planck constant `ħ`, and complex field amplitude `E`. -/
noncomputable def laserRabiFreq (μ ħ : ℝ) (E : ℂ) : ℝ :=
  (μ / ħ) * ‖E‖

/-- Definitional unfolding of `laserRabiFreq`. -/
theorem laserRabiFreq_def (μ ħ : ℝ) (E : ℂ) :
    laserRabiFreq μ ħ E = (μ / ħ) * ‖E‖ := by rfl

/-- Instantaneous radio-frequency Rabi envelope `(μ / ħ) * ‖heterodyneBaseband Er Es δ t‖` driven
by reference phasor `Er` and data phasor `Es` at intermediate-frequency offset `δ`. -/
noncomputable def rfRabiFreq (μ ħ : ℝ) (Er Es : ℂ) (δ t : ℝ) : ℝ :=
  (μ / ħ) * ‖heterodyneBaseband Er Es δ t‖

/-- Definitional unfolding of `rfRabiFreq`. -/
theorem rfRabiFreq_def (μ ħ : ℝ) (Er Es : ℂ) (δ t : ℝ) :
    rfRabiFreq μ ħ Er Es δ t = (μ / ħ) * ‖heterodyneBaseband Er Es δ t‖ := by rfl

@[simp]
theorem rfRabiFreq_zero_data (μ ħ : ℝ) (Er : ℂ) (δ t : ℝ) :
    rfRabiFreq μ ħ Er 0 δ t = laserRabiFreq μ ħ Er := by
  simp [rfRabiFreq_def, laserRabiFreq_def]

/-- Exact phasor representation of the heterodyne radio-frequency Rabi envelope: for `0 ≤ μ` and
`0 < ħ`, `rfRabiFreq μ ħ Er Es δ t` equals `‖Ωr + Ωs * exp (I * (δ * t + φ))‖` where
`Ωr = laserRabiFreq μ ħ Er`, `Ωs = laserRabiFreq μ ħ Es`, and `φ = arg Es - arg Er`. -/
theorem rfRabiFreq_eq_rabiPhasor {μ ħ : ℝ} (hμ : 0 ≤ μ) (hħ : 0 < ħ)
    (Er Es : ℂ) (δ t : ℝ) :
    let Ωr := laserRabiFreq μ ħ Er
    let Ωs := laserRabiFreq μ ħ Es
    let φ := Complex.arg Es - Complex.arg Er
    rfRabiFreq μ ħ Er Es δ t =
      ‖(Ωr : ℂ) + (Ωs : ℂ) * Complex.exp (Complex.I * ((δ * t + φ : ℝ) : ℂ))‖ := by
  dsimp only
  rw [rfRabiFreq_def, heterodyneBaseband_def, laserRabiFreq_def, laserRabiFreq_def]
  have hc : 0 ≤ μ / ħ := div_nonneg hμ hħ.le
  by_cases hEr : Er = 0
  · subst hEr
    simp only [norm_zero, mul_zero, zero_add, Complex.ofReal_zero, norm_mul,
      norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg Es))]
  · have hEr_pos : 0 < ‖Er‖ := norm_pos_iff.mpr hEr
    have hEr_c : (‖Er‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEr_pos.ne'
    let ur : ℂ := Er / (‖Er‖ : ℂ)
    have hur_eq : ur = Complex.exp ((Complex.arg Er : ℂ) * Complex.I) := by
      dsimp [ur]
      rw [div_eq_iff hEr_c, mul_comm]
      exact (Complex.norm_mul_exp_arg_mul_I Er).symm
    have hur_norm : ‖ur‖ = 1 := by
      dsimp [ur]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hEr_pos.le, div_self hEr_pos.ne']
    have hfactor : Er + Es * Complex.exp (Complex.I * ((δ * t : ℝ) : ℂ)) =
        ur * ((‖Er‖ : ℂ) + (‖Es‖ : ℂ) *
          Complex.exp (Complex.I * ((δ * t + (Complex.arg Es - Complex.arg Er) : ℝ) : ℂ))) := by
      rw [mul_add]
      have h1 : ur * (‖Er‖ : ℂ) = Er := div_mul_cancel₀ Er hEr_c
      have h2 : ur * ((‖Es‖ : ℂ) *
          Complex.exp (Complex.I * ((δ * t + (Complex.arg Es - Complex.arg Er) : ℝ) : ℂ))) =
          Es * Complex.exp (Complex.I * ((δ * t : ℝ) : ℂ)) := by
        rw [hur_eq]
        calc
          Complex.exp ((Complex.arg Er : ℂ) * Complex.I) * ((‖Es‖ : ℂ) *
              Complex.exp (Complex.I * ((δ * t + (Complex.arg Es - Complex.arg Er) : ℝ) : ℂ)))
            = (‖Es‖ : ℂ) * (Complex.exp ((Complex.arg Er : ℂ) * Complex.I) *
                Complex.exp
                  (Complex.I * ((δ * t + (Complex.arg Es - Complex.arg Er) : ℝ) : ℂ))) := by
              ring
          _ = (‖Es‖ : ℂ) * Complex.exp (((Complex.arg Es : ℂ) * Complex.I) +
                Complex.I * ((δ * t : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
          _ = ((‖Es‖ : ℂ) * Complex.exp ((Complex.arg Es : ℂ) * Complex.I)) *
                Complex.exp (Complex.I * ((δ * t : ℝ) : ℂ)) := by
              rw [Complex.exp_add, mul_assoc]
          _ = Es * Complex.exp (Complex.I * ((δ * t : ℝ) : ℂ)) := by
              rw [Complex.norm_mul_exp_arg_mul_I Es]
      rw [h1, h2]
    have hscale : (((μ / ħ) * ‖Er‖ : ℝ) : ℂ) + (((μ / ħ) * ‖Es‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((δ * t + (Complex.arg Es - Complex.arg Er) : ℝ) : ℂ)) =
        ((μ / ħ : ℝ) : ℂ) * ((‖Er‖ : ℂ) + (‖Es‖ : ℂ) *
          Complex.exp (Complex.I * ((δ * t + (Complex.arg Es - Complex.arg Er) : ℝ) : ℂ))) := by
      push_cast
      ring
    rw [hfactor, norm_mul, hur_norm, one_mul, hscale, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc]

/-! ### `(N + 3)`-Level Basis Indexing and Dark Rydberg Subspace -/

@[scoped simp]
theorem two_mod_add_three (N : ℕ) : 2 % (N + 3) = 2 := by
  exact Nat.mod_eq_of_lt (by omega)

@[scoped simp]
theorem two_mod_three_add (N : ℕ) : 2 % (3 + N) = 2 := by
  exact Nat.mod_eq_of_lt (by omega)

/-- Value of `(2 : Fin (N + 3))` equals `2`. -/
theorem fin_val_two_add_three (N : ℕ) : ((2 : Fin (N + 3)) : ℕ) = 2 := by
  exact two_mod_add_three N

@[scoped simp]
theorem one_ne_two_fin_add_three (N : ℕ) : (1 : Fin (N + 3)) ≠ 2 := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

@[scoped simp]
theorem two_ne_one_fin_add_three (N : ℕ) : (2 : Fin (N + 3)) ≠ 1 := by
  exact (one_ne_two_fin_add_three N).symm

/-- Basis index `⟨n + 3, _⟩ : Fin (N + 3)` of the `n`-th radio-frequency-coupled Rydberg state in
an `(N + 3)`-level atomic basis ordered as `|g₀⟩, |g₁⟩, |e₀⟩, |e₁⟩, ..., |e_N⟩`. -/
def rfLevelIndex {N : ℕ} (n : Fin N) : Fin (N + 3) :=
  ⟨n.1 + 3, by omega⟩

/-- Definitional unfolding of `rfLevelIndex`. -/
theorem rfLevelIndex_def {N : ℕ} (n : Fin N) :
    rfLevelIndex n = ⟨n.1 + 3, by omega⟩ := by rfl

@[simp]
theorem rfLevelIndex_val {N : ℕ} (n : Fin N) :
    (rfLevelIndex n).1 = n.1 + 3 := by rfl

/-- Injectivity of `rfLevelIndex`. -/
theorem rfLevelIndex_injective (N : ℕ) :
    Function.Injective (rfLevelIndex (N := N)) := by
  intro m n h
  ext
  have hv := congrArg Fin.val h
  simp only [rfLevelIndex_val] at hv
  omega

@[simp]
theorem rfLevelIndex_ne_zero {N : ℕ} (n : Fin N) : rfLevelIndex n ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

@[simp]
theorem rfLevelIndex_ne_one {N : ℕ} (n : Fin N) : rfLevelIndex n ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

@[simp]
theorem rfLevelIndex_ne_two {N : ℕ} (n : Fin N) : rfLevelIndex n ≠ 2 := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

@[simp]
theorem zero_ne_rfLevelIndex {N : ℕ} (n : Fin N) : (0 : Fin (N + 3)) ≠ rfLevelIndex n := by
  exact (rfLevelIndex_ne_zero n).symm

@[simp]
theorem one_ne_rfLevelIndex {N : ℕ} (n : Fin N) : (1 : Fin (N + 3)) ≠ rfLevelIndex n := by
  exact (rfLevelIndex_ne_one n).symm

@[simp]
theorem two_ne_rfLevelIndex {N : ℕ} (n : Fin N) : (2 : Fin (N + 3)) ≠ rfLevelIndex n := by
  exact (rfLevelIndex_ne_two n).symm

@[simp]
theorem rfLevelIndex_inj {N : ℕ} (m n : Fin N) :
    (rfLevelIndex m = rfLevelIndex n) ↔ (m = n) := by
  exact (rfLevelIndex_injective N).eq_iff

private theorem rfLevelIndex_val_ne_zero {N : ℕ} (n : Fin N) : (rfLevelIndex n).1 ≠ 0 := by
  simp

private theorem rfLevelIndex_val_ne_one {N : ℕ} (n : Fin N) : (rfLevelIndex n).1 ≠ 1 := by
  simp

/-- Case-analysis eliminator partitioning `Fin (N + 3)` into the ground state `0`, intermediate
excited state `1`, initial Rydberg state `2`, and radio-frequency Rydberg states
`rfLevelIndex n`. -/
theorem fin_add_three_rec {N : ℕ} {P : Fin (N + 3) → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (hrf : ∀ n : Fin N, P (rfLevelIndex n))
    (i : Fin (N + 3)) : P i := by
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · exact (Fin.ext (by simp [hi0]) : i = 0) ▸ h0
  · rcases eq_or_ne i.1 1 with hi1 | hi1
    · exact (Fin.ext (by simp [hi1]) : i = 1) ▸ h1
    · rcases eq_or_ne i.1 2 with hi2 | hi2
      · exact (Fin.ext (by simp [hi2]) : i = 2) ▸ h2
      · have hi_rf : i = rfLevelIndex ⟨i.1 - 3, by omega⟩ := by
          ext
          simp only [rfLevelIndex_val]
          omega
        exact hi_rf ▸ hrf ⟨i.1 - 3, by omega⟩

/-- Decomposition of any finite sum over `Fin (N + 3)` into the three lower levels `0, 1, 2` and
the sum over `rfLevelIndex n` for `n : Fin N`. -/
theorem sum_fin_add_three {M : Type*} [AddCommMonoid M] (N : ℕ) (f : Fin (N + 3) → M) :
    ∑ i : Fin (N + 3), f i =
      f 0 + f 1 + f 2 + ∑ n : Fin N, f (rfLevelIndex n) := by
  have h_succ : ∀ k : ℕ, ∀ g : Fin (k + 1) → M,
      ∑ i : Fin (k + 1), g i = g 0 + ∑ i : Fin k, g i.succ := fun k g ↦ Fin.sum_univ_succ g
  rw [h_succ (N + 2) f, h_succ (N + 1) (fun i ↦ f i.succ),
    h_succ N (fun i ↦ f i.succ.succ)]
  have h1' : (0 : Fin (N + 2)).succ = 1 := rfl
  have h2' : (0 : Fin (N + 1)).succ.succ = 2 := by ext; simp
  have hrf : ∀ n : Fin N, n.succ.succ.succ = rfLevelIndex n := fun n ↦ by ext; simp
  simp only [h1', h2', hrf]
  abel

/-- Extension of a real `N`-band vector `Ω : Fin N → ℝ` to `Fin (N + 3)`, equal to `Ω (i - 3)` on
radio-frequency Rydberg levels `3 ≤ i` and `0` on `0, 1, 2`. -/
noncomputable def rfEntry {N : ℕ} (Ω : Fin N → ℝ) (i : Fin (N + 3)) : ℝ :=
  if h : 3 ≤ i.1 then Ω ⟨i.1 - 3, by omega⟩ else 0

/-- Definitional unfolding of `rfEntry`. -/
theorem rfEntry_def {N : ℕ} (Ω : Fin N → ℝ) (i : Fin (N + 3)) :
    rfEntry Ω i = if h : 3 ≤ i.1 then Ω ⟨i.1 - 3, by omega⟩ else 0 := by rfl

@[simp]
theorem rfEntry_zero {N : ℕ} (Ω : Fin N → ℝ) : rfEntry Ω 0 = 0 := by
  simp [rfEntry_def]

@[simp]
theorem rfEntry_one {N : ℕ} (Ω : Fin N → ℝ) : rfEntry Ω 1 = 0 := by
  simp [rfEntry_def]

@[simp]
theorem rfEntry_two {N : ℕ} (Ω : Fin N → ℝ) : rfEntry Ω 2 = 0 := by
  simp [rfEntry_def]

@[simp]
theorem rfEntry_rf {N : ℕ} (Ω : Fin N → ℝ) (n : Fin N) :
    rfEntry Ω (rfLevelIndex n) = Ω n := by
  simp [rfEntry_def]

/-- Zero-padded embedding of a complex `N`-band vector `v : Fin N → ℂ` into the radio-frequency
Rydberg block `3 ≤ i` of `Fin (N + 3) → ℂ`. -/
noncomputable def embedRfVec {N : ℕ} (v : Fin N → ℂ) (i : Fin (N + 3)) : ℂ :=
  if h : 3 ≤ i.1 then v ⟨i.1 - 3, by omega⟩ else 0

/-- Definitional unfolding of `embedRfVec`. -/
theorem embedRfVec_def {N : ℕ} (v : Fin N → ℂ) (i : Fin (N + 3)) :
    embedRfVec v i = if h : 3 ≤ i.1 then v ⟨i.1 - 3, by omega⟩ else 0 := by rfl

@[simp]
theorem embedRfVec_zero {N : ℕ} (v : Fin N → ℂ) : embedRfVec v 0 = 0 := by
  simp [embedRfVec_def]

@[simp]
theorem embedRfVec_one {N : ℕ} (v : Fin N → ℂ) : embedRfVec v 1 = 0 := by
  simp [embedRfVec_def]

@[simp]
theorem embedRfVec_two {N : ℕ} (v : Fin N → ℂ) : embedRfVec v 2 = 0 := by
  simp [embedRfVec_def]

@[simp]
theorem embedRfVec_rf {N : ℕ} (v : Fin N → ℂ) (n : Fin N) :
    embedRfVec v (rfLevelIndex n) = v n := by
  simp [embedRfVec_def]

/-- Dark Rydberg `ℂ`-submodule `{v : Fin N → ℂ | ∑ n, (Ω n : ℂ) * v n = 0}` consisting of
superpositions of the `N` upper Rydberg states whose transition amplitude to `|e₀⟩` cancels. -/
def darkRydbergSubspace {N : ℕ} (Ω : Fin N → ℝ) : Submodule ℂ (Fin N → ℂ) where
  carrier := {v | ∑ n : Fin N, (Ω n : ℂ) * v n = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hu hv ⊢
    rw [hu, hv, add_zero]
  smul_mem' c {v} hv := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hv ⊢
    have h : ∑ n : Fin N, (Ω n : ℂ) * (c * v n) = c * ∑ n : Fin N, (Ω n : ℂ) * v n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [h, hv, mul_zero]

@[simp]
theorem mem_darkRydbergSubspace_iff {N : ℕ} {Ω : Fin N → ℝ} {v : Fin N → ℂ} :
    v ∈ darkRydbergSubspace Ω ↔ ∑ n : Fin N, (Ω n : ℂ) * v n = 0 := by rfl

/-! ### Hamiltonian, Lindblad Master Equation, and Optical Readout -/

/-- Level-dependent spontaneous decay rate on `Fin (N + 3)`: `0` on the ground state `0`,
dominant decay rate `γ₂` on state `1`, and `γTail ⟨i - 2, _⟩` on Rydberg states `2 ≤ i`. -/
noncomputable def levelDecay {N : ℕ} (γ₂ : ℝ) (γTail : Fin (N + 1) → ℝ) (i : Fin (N + 3)) : ℝ :=
  if _ : i.1 = 0 then 0
  else if _ : i.1 = 1 then γ₂
  else γTail ⟨i.1 - 2, by omega⟩

/-- Definitional unfolding of `levelDecay`. -/
theorem levelDecay_def {N : ℕ} (γ₂ : ℝ) (γTail : Fin (N + 1) → ℝ) (i : Fin (N + 3)) :
    levelDecay γ₂ γTail i =
      if _ : i.1 = 0 then 0
      else if _ : i.1 = 1 then γ₂
      else γTail ⟨i.1 - 2, by omega⟩ := by rfl

@[simp]
theorem levelDecay_zero {N : ℕ} (γ₂ : ℝ) (γTail : Fin (N + 1) → ℝ) :
    levelDecay γ₂ γTail 0 = 0 := by
  simp [levelDecay_def]

@[simp]
theorem levelDecay_one {N : ℕ} (γ₂ : ℝ) (γTail : Fin (N + 1) → ℝ) :
    levelDecay γ₂ γTail 1 = γ₂ := by
  simp [levelDecay_def]

@[simp]
theorem levelDecay_two {N : ℕ} (γ₂ : ℝ) (γTail : Fin (N + 1) → ℝ) :
    levelDecay γ₂ γTail 2 = γTail 0 := by
  simp [levelDecay_def]

@[simp]
theorem levelDecay_rfLevel {N : ℕ} (γ₂ : ℝ) (γTail : Fin (N + 1) → ℝ) (n : Fin N) :
    levelDecay γ₂ γTail (rfLevelIndex n) = γTail n.succ := by
  rw [levelDecay_def]
  split_ifs with h0 h1
  · exact absurd h0 (rfLevelIndex_val_ne_zero n)
  · exact absurd h1 (rfLevelIndex_val_ne_one n)
  · rfl

/-- Resonant rotating-wave `(N + 3) × (N + 3)` interaction Hamiltonian coupling `0 ↔ 1` with Rabi
frequency `Ωp`, `1 ↔ 2` with `Ωc`, and `2 ↔ rfLevelIndex n` with `Ω n`, scaled by `ħ / 2`. -/
noncomputable def rydbergHamiltonian {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then ((ħ / 2 : ℝ) : ℂ) * (Ωp : ℂ)
    else if (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then ((ħ / 2 : ℝ) : ℂ) * (Ωc : ℂ)
    else if i.1 = 2 ∧ 3 ≤ j.1 then ((ħ / 2 : ℝ) : ℂ) * (rfEntry Ω j : ℂ)
    else if j.1 = 2 ∧ 3 ≤ i.1 then ((ħ / 2 : ℝ) : ℂ) * (rfEntry Ω i : ℂ)
    else 0

/-- Entrywise unfolding of `rydbergHamiltonian`. -/
theorem rydbergHamiltonian_def {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) (i j : Fin (N + 3)) :
    rydbergHamiltonian ħ Ωp Ωc Ω i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then ((ħ / 2 : ℝ) : ℂ) * (Ωp : ℂ)
      else if (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then ((ħ / 2 : ℝ) : ℂ) * (Ωc : ℂ)
      else if i.1 = 2 ∧ 3 ≤ j.1 then ((ħ / 2 : ℝ) : ℂ) * (rfEntry Ω j : ℂ)
      else if j.1 = 2 ∧ 3 ≤ i.1 then ((ħ / 2 : ℝ) : ℂ) * (rfEntry Ω i : ℂ)
      else 0 := by rfl

@[simp]
theorem rydbergHamiltonian_zero_zero {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    rydbergHamiltonian ħ Ωp Ωc Ω 0 0 = 0 := by simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_zero_one {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    rydbergHamiltonian ħ Ωp Ωc Ω 0 1 = ((ħ / 2 : ℝ) : ℂ) * (Ωp : ℂ) := by
  simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_zero_two {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    rydbergHamiltonian ħ Ωp Ωc Ω 0 2 = 0 := by simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_zero_rf {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    rydbergHamiltonian ħ Ωp Ωc Ω 0 (rfLevelIndex n) = 0 := by simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_one_zero {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    rydbergHamiltonian ħ Ωp Ωc Ω 1 0 = ((ħ / 2 : ℝ) : ℂ) * (Ωp : ℂ) := by
  simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_one_one {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    rydbergHamiltonian ħ Ωp Ωc Ω 1 1 = 0 := by simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_one_two {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    rydbergHamiltonian ħ Ωp Ωc Ω 1 2 = ((ħ / 2 : ℝ) : ℂ) * (Ωc : ℂ) := by
  simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_one_rf {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    rydbergHamiltonian ħ Ωp Ωc Ω 1 (rfLevelIndex n) = 0 := by simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_two_zero {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    rydbergHamiltonian ħ Ωp Ωc Ω 2 0 = 0 := by simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_two_one {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    rydbergHamiltonian ħ Ωp Ωc Ω 2 1 = ((ħ / 2 : ℝ) : ℂ) * (Ωc : ℂ) := by
  simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_two_two {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    rydbergHamiltonian ħ Ωp Ωc Ω 2 2 = 0 := by simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_two_rf {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    rydbergHamiltonian ħ Ωp Ωc Ω 2 (rfLevelIndex n) = ((ħ / 2 : ℝ) : ℂ) * (Ω n : ℂ) := by
  simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_rf_zero {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    rydbergHamiltonian ħ Ωp Ωc Ω (rfLevelIndex n) 0 = 0 := by simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_rf_one {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    rydbergHamiltonian ħ Ωp Ωc Ω (rfLevelIndex n) 1 = 0 := by simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_rf_two {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    rydbergHamiltonian ħ Ωp Ωc Ω (rfLevelIndex n) 2 = ((ħ / 2 : ℝ) : ℂ) * (Ω n : ℂ) := by
  simp [rydbergHamiltonian_def]

@[simp]
theorem rydbergHamiltonian_rf_rf {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) (m n : Fin N) :
    rydbergHamiltonian ħ Ωp Ωc Ω (rfLevelIndex m) (rfLevelIndex n) = 0 := by
  simp [rydbergHamiltonian_def]

/-- Full noncoherent Lindblad relaxation superoperator on `(N + 3) × (N + 3)` density matrices
with excited-state decay rate `γ₂` and upper-level decay rates `γTail : Fin (N + 1) → ℝ`. -/
noncomputable def fullLindbladRelaxation {N : ℕ} (γ₂ : ℝ) (γTail : Fin (N + 1) → ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then
      (γ₂ : ℂ) * ρ 1 1 +
        ∑ n : Fin N, (γTail n.succ : ℂ) * ρ (rfLevelIndex n) (rfLevelIndex n)
    else if i.1 = 1 ∧ j.1 = 1 then
      (γTail 0 : ℂ) * ρ 2 2 - (γ₂ : ℂ) * ρ 1 1
    else if i = j then
      -(levelDecay γ₂ γTail i : ℂ) * ρ i i
    else
      -(((levelDecay γ₂ γTail i + levelDecay γ₂ γTail j) / 2 : ℝ) : ℂ) * ρ i j

/-- Entrywise unfolding of `fullLindbladRelaxation`. -/
theorem fullLindbladRelaxation_def {N : ℕ} (γ₂ : ℝ) (γTail : Fin (N + 1) → ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) (i j : Fin (N + 3)) :
    fullLindbladRelaxation γ₂ γTail ρ i j =
      if i.1 = 0 ∧ j.1 = 0 then
        (γ₂ : ℂ) * ρ 1 1 +
          ∑ n : Fin N, (γTail n.succ : ℂ) * ρ (rfLevelIndex n) (rfLevelIndex n)
      else if i.1 = 1 ∧ j.1 = 1 then
        (γTail 0 : ℂ) * ρ 2 2 - (γ₂ : ℂ) * ρ 1 1
      else if i = j then
        -(levelDecay γ₂ γTail i : ℂ) * ρ i i
      else
        -(((levelDecay γ₂ γTail i + levelDecay γ₂ γTail j) / 2 : ℝ) : ℂ) * ρ i j := by rfl

/-- Simplified noncoherent Lindblad relaxation superoperator retaining the dominant decay rate
`γ₂` of the intermediate excited state `1` while neglecting upper Rydberg level decays. -/
noncomputable def lindbladRelaxation {N : ℕ} (γ₂ : ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then (γ₂ : ℂ) * ρ 1 1
    else if i.1 = 1 ∧ j.1 = 1 then -(γ₂ : ℂ) * ρ 1 1
    else if i.1 = 1 ∨ j.1 = 1 then -((γ₂ / 2 : ℝ) : ℂ) * ρ i j
    else 0

/-- Entrywise unfolding of `lindbladRelaxation`. -/
theorem lindbladRelaxation_def {N : ℕ} (γ₂ : ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) (i j : Fin (N + 3)) :
    lindbladRelaxation γ₂ ρ i j =
      if i.1 = 0 ∧ j.1 = 0 then (γ₂ : ℂ) * ρ 1 1
      else if i.1 = 1 ∧ j.1 = 1 then -(γ₂ : ℂ) * ρ 1 1
      else if i.1 = 1 ∨ j.1 = 1 then -((γ₂ / 2 : ℝ) : ℂ) * ρ i j
      else 0 := by rfl

/-- The simplified relaxation operator coincides with `fullLindbladRelaxation` when all upper
Rydberg decay rates vanish (`γTail = 0`). -/
theorem lindbladRelaxation_eq_full_zeroTail {N : ℕ} (γ₂ : ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) :
    lindbladRelaxation γ₂ ρ = fullLindbladRelaxation γ₂ 0 ρ := by
  ext i j
  simp only [lindbladRelaxation_def, fullLindbladRelaxation_def]
  induction i using fin_add_three_rec <;> induction j using fin_add_three_rec <;> simp

open scoped ComplexOrder in
/-- Counterexample witnessing that literal Eq. combined with
`γ_{ij} = (γ_i + γ_j)/2` (`manuscript_arxiv.tex:364, 376`) yields `-((γ_i + γ_j) / 4) * ρ_{ij}`,
differing by a factor of `2` from `fullLindbladRelaxation` (and at `γTail = 0` from
`lindbladRelaxation`) on a Hermitian, positive-semidefinite, unit-trace density matrix with
strictly positive decay rates. -/
theorem exists_fullLindbladRelaxation_half_factor_counterexample :
    let N : ℕ := 1
    let γ₂ : ℝ := 4
    let γTail : Fin (N + 1) → ℝ := ![2, 1]
    let ψ : Fin (N + 3) → ℂ := fun _ ↦ (1 / 2 : ℂ)
    let ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ := Matrix.vecMulVec ψ (star ψ)
    ρ.IsHermitian ∧ ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      0 < γ₂ ∧ (∀ k : Fin (N + 1), 0 < γTail k) ∧
      fullLindbladRelaxation γ₂ γTail ρ 1 2 = (-3 / 4 : ℂ) ∧
      -(((levelDecay γ₂ γTail 1 + levelDecay γ₂ γTail 2) / 4 : ℝ) : ℂ) * ρ 1 2 = (-3 / 8 : ℂ) ∧
      fullLindbladRelaxation γ₂ γTail ρ 1 2 ≠
        -(((levelDecay γ₂ γTail 1 + levelDecay γ₂ γTail 2) / 4 : ℝ) : ℂ) * ρ 1 2 ∧
      lindbladRelaxation γ₂ ρ 1 2 = fullLindbladRelaxation γ₂ 0 ρ 1 2 ∧
      lindbladRelaxation γ₂ ρ 1 2 = (-1 / 2 : ℂ) ∧
      lindbladRelaxation γ₂ ρ 1 2 ≠
        -(((levelDecay (N := N) γ₂ 0 1 + levelDecay (N := N) γ₂ 0 2) / 4 : ℝ) : ℂ) *
          ρ 1 2 := by
  intro N γ₂ γTail ψ ρ
  have hPsd : ρ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
  have hHerm : ρ.IsHermitian := hPsd.isHermitian
  have hTr : Matrix.trace ρ = 1 := by
    simp only [ρ, ψ, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
    norm_num
  have hγ₂ : 0 < γ₂ := by norm_num [γ₂]
  have hγTail : ∀ k : Fin (N + 1), 0 < γTail k :=
    Fin.forall_fin_two.mpr ⟨by simp [γTail], by simp [γTail]⟩
  have hρ12 : ρ 1 2 = (1 / 4 : ℂ) := by
    simp [ρ, ψ, Matrix.vecMulVec_apply]
    norm_num
  have hFull : fullLindbladRelaxation γ₂ γTail ρ 1 2 = (-3 / 4 : ℂ) := by
    rw [fullLindbladRelaxation_def]
    simp [N, γ₂, γTail, hρ12]
    norm_num
  have hLit :
      -(((levelDecay γ₂ γTail 1 + levelDecay γ₂ γTail 2) / 4 : ℝ) : ℂ) * ρ 1 2 =
        (-3 / 8 : ℂ) := by
    simp [N, γ₂, γTail, hρ12]
    norm_num
  have hEq : lindbladRelaxation γ₂ ρ 1 2 = fullLindbladRelaxation γ₂ 0 ρ 1 2 := by
    rw [lindbladRelaxation_eq_full_zeroTail]
  have hSimp : lindbladRelaxation γ₂ ρ 1 2 = (-1 / 2 : ℂ) := by
    rw [lindbladRelaxation_def]
    simp [γ₂, hρ12]
    norm_num
  have hLit0 :
      -(((levelDecay (N := N) γ₂ 0 1 + levelDecay (N := N) γ₂ 0 2) / 4 : ℝ) : ℂ) * ρ 1 2 =
        (-1 / 4 : ℂ) := by
    simp [N, γ₂, hρ12]
    norm_num
  refine ⟨hHerm, hPsd, hTr, hγ₂, hγTail, hFull, hLit, ?_, hEq, hSimp, ?_⟩
  · rw [hFull, hLit]
    norm_num
  · rw [hSimp, hLit0]
    norm_num

/-- Right-hand side `(I / ħ) • (ρ * H - H * ρ) + lindbladRelaxation γ₂ ρ` of the `(N + 3)`-level
Lindblad master equation. -/
noncomputable def lindbladRHS {N : ℕ} (ħ Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ :=
  (Complex.I / (ħ : ℂ)) •
      (ρ * rydbergHamiltonian ħ Ωp Ωc Ω - rydbergHamiltonian ħ Ωp Ωc Ω * ρ) +
    lindbladRelaxation γ₂ ρ

/-- Definitional unfolding of `lindbladRHS`. -/
theorem lindbladRHS_def {N : ℕ} (ħ Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) :
    lindbladRHS ħ Ωp Ωc γ₂ Ω ρ =
      (Complex.I / (ħ : ℂ)) •
          (ρ * rydbergHamiltonian ħ Ωp Ωc Ω - rydbergHamiltonian ħ Ωp Ωc Ω * ρ) +
        lindbladRelaxation γ₂ ρ := by rfl

/-- Optical Beer–Lambert absorption coefficient `2 * N₀ * μg0g1 ^ 2 * kp * L / (ε₀ * ħ * Ωp)` of a
vapor cell of atomic density `N₀`, probe dipole moment `μg0g1`, probe wavenumber `kp`, length `L`,
vacuum permittivity `ε₀`, reduced Planck constant `ħ`, and probe Rabi frequency `Ωp`. -/
noncomputable def absorptionCoeff (N₀ μg0g1 kp L ε₀ ħ Ωp : ℝ) : ℝ :=
  2 * N₀ * μg0g1 ^ 2 * kp * L / (ε₀ * ħ * Ωp)

/-- Definitional unfolding of `absorptionCoeff`. -/
theorem absorptionCoeff_def (N₀ μg0g1 kp L ε₀ ħ Ωp : ℝ) :
    absorptionCoeff N₀ μg0g1 kp L ε₀ ħ Ωp =
      2 * N₀ * μg0g1 ^ 2 * kp * L / (ε₀ * ħ * Ωp) := by rfl

/-- Strict positivity of the vapor-cell optical absorption coefficient for positive physical
parameters and nonzero probe transition dipole moment. -/
theorem absorptionCoeff_pos {N₀ μg0g1 kp L ε₀ ħ Ωp : ℝ}
    (hN₀ : 0 < N₀) (hμ : μg0g1 ≠ 0) (hkp : 0 < kp) (hL : 0 < L)
    (hε₀ : 0 < ε₀) (hħ : 0 < ħ) (hΩp : 0 < Ωp) :
    0 < absorptionCoeff N₀ μg0g1 kp L ε₀ ħ Ωp := by
  rw [absorptionCoeff_def]
  exact div_pos
    (mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two hN₀) (sq_pos_of_ne_zero hμ)) hkp) hL)
    (mul_pos (mul_pos hε₀ hħ) hΩp)

/-- Output probe-laser power `Pin * exp (-C₀ * Im (ρ 0 1))` leaving the vapor cell for input
probe power `Pin`, optical absorption coefficient `C₀`, and density matrix `ρ`. -/
noncomputable def probeLaserPowerFromRho {N : ℕ} (Pin C₀ : ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) : ℝ :=
  Pin * Real.exp (-C₀ * (ρ 0 1).im)

/-- Definitional unfolding of `probeLaserPowerFromRho`. -/
theorem probeLaserPowerFromRho_def {N : ℕ} (Pin C₀ : ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) :
    probeLaserPowerFromRho Pin C₀ ρ = Pin * Real.exp (-C₀ * (ρ 0 1).im) := by rfl

/-- Equivalent input photocurrent `I_in = q * η * Pin / (ħ * ωp)` induced by probe power `Pin`,
elementary charge `q`, quantum efficiency `η`, reduced Planck constant `ħ`, and probe frequency
`ωp`. -/
noncomputable def equivInputPhotocurrent (q η Pin ħ ωp : ℝ) : ℝ :=
  q * η * Pin / (ħ * ωp)

/-- Definitional unfolding of `equivInputPhotocurrent`. -/
theorem equivInputPhotocurrent_def (q η Pin ħ ωp : ℝ) :
    equivInputPhotocurrent q η Pin ħ ωp = q * η * Pin / (ħ * ωp) := by rfl

/-- Strict positivity of `equivInputPhotocurrent` for positive physical parameters. -/
theorem equivInputPhotocurrent_pos {q η Pin ħ ωp : ℝ}
    (hq : 0 < q) (hη : 0 < η) (hPin : 0 < Pin) (hħ : 0 < ħ) (hωp : 0 < ωp) :
    0 < equivInputPhotocurrent q η Pin ħ ωp := by
  rw [equivInputPhotocurrent_def]
  positivity

/-- Photodetector output photocurrent `(q * η / (ħ * ωp)) * probeLaserPowerFromRho Pin C₀ ρ`
converted from the transmitted probe-laser power. -/
noncomputable def photocurrentFromRho {N : ℕ} (q η Pin ħ ωp C₀ : ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) : ℝ :=
  (q * η / (ħ * ωp)) * probeLaserPowerFromRho Pin C₀ ρ

/-- Definitional unfolding of `photocurrentFromRho`. -/
theorem photocurrentFromRho_def {N : ℕ} (q η Pin ħ ωp C₀ : ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) :
    photocurrentFromRho q η Pin ħ ωp C₀ ρ =
      (q * η / (ħ * ωp)) * probeLaserPowerFromRho Pin C₀ ρ := by rfl

/-- Equivalence `photocurrentFromRho = equivInputPhotocurrent * exp (-C₀ * Im (ρ 0 1))`. -/
theorem photocurrentFromRho_eq_equivInput {N : ℕ} (q η Pin ħ ωp C₀ : ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) :
    photocurrentFromRho q η Pin ħ ωp C₀ ρ =
      equivInputPhotocurrent q η Pin ħ ωp * Real.exp (-C₀ * (ρ 0 1).im) := by
  rw [photocurrentFromRho_def, probeLaserPowerFromRho_def, equivInputPhotocurrent_def]
  ring

/-- Probe-transition coherence amplitude scale `γ₂ * Ωp / (γ₂ ^ 2 + 2 * Ωp ^ 2)`. -/
noncomputable def rho0 (Ωp γ₂ : ℝ) : ℝ :=
  γ₂ * Ωp / (γ₂ ^ 2 + 2 * Ωp ^ 2)

/-- Definitional unfolding of `rho0`. -/
theorem rho0_def (Ωp γ₂ : ℝ) :
    rho0 Ωp γ₂ = γ₂ * Ωp / (γ₂ ^ 2 + 2 * Ωp ^ 2) := by rfl

/-- Strict positivity of `rho0 Ωp γ₂` for `0 < Ωp` and `0 < γ₂`. -/
theorem rho0_pos {Ωp γ₂ : ℝ} (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) : 0 < rho0 Ωp γ₂ := by
  rw [rho0_def]
  exact div_pos (mul_pos hγ₂ hΩp)
    (add_pos (pow_pos hγ₂ 2) (mul_pos zero_lt_two (pow_pos hΩp 2)))

/-- Effective multi-band saturation Rabi frequency
`√(2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) / (γ₂ ^ 2 + 2 * Ωp ^ 2))`. -/
noncomputable def saturationGamma (Ωp Ωc γ₂ : ℝ) : ℝ :=
  Real.sqrt (2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) / (γ₂ ^ 2 + 2 * Ωp ^ 2))

/-- Definitional unfolding of `saturationGamma`. -/
theorem saturationGamma_def (Ωp Ωc γ₂ : ℝ) :
    saturationGamma Ωp Ωc γ₂ =
      Real.sqrt (2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) / (γ₂ ^ 2 + 2 * Ωp ^ 2)) := by rfl

/-- Square of `saturationGamma Ωp Ωc γ₂` when `0 < Ωp` and `0 < γ₂`. -/
theorem saturationGamma_sq {Ωp Ωc γ₂ : ℝ} (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) :
    saturationGamma Ωp Ωc γ₂ ^ 2 =
      2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) / (γ₂ ^ 2 + 2 * Ωp ^ 2) := by
  rw [saturationGamma_def]
  exact Real.sq_sqrt (div_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg Ωp))
      (add_nonneg (sq_nonneg Ωc) (sq_nonneg Ωp)))
    (add_pos (pow_pos hγ₂ 2) (mul_pos zero_lt_two (pow_pos hΩp 2))).le)

/-- Strict positivity of `saturationGamma Ωp Ωc γ₂` for `0 < Ωp` and `0 < γ₂`. -/
theorem saturationGamma_pos {Ωp Ωc γ₂ : ℝ} (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) :
    0 < saturationGamma Ωp Ωc γ₂ := by
  rw [saturationGamma_def]
  exact Real.sqrt_pos.mpr (div_pos
    (mul_pos (mul_pos zero_lt_two (pow_pos hΩp 2))
      (add_pos_of_nonneg_of_pos (sq_nonneg Ωc) (pow_pos hΩp 2)))
    (add_pos (pow_pos hγ₂ 2) (mul_pos zero_lt_two (pow_pos hΩp 2))))

end Papers.arxiv_2505_24168
