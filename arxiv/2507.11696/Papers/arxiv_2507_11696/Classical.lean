module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alice C. Quillen, Nathan Skerrett,
Damian R. Sowinski, and Abobakar Sediq Miakhel, "Notions of Adiabatic Drift in the Quantized
Harper model", arXiv:2507.11696v2, https://arxiv.org/abs/2507.11696.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2507_11696/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Classical Pendulum, Harper Phase Space, Adiabaticity Ratios, and Mathieu Rescaling

This module formalizes the classical Hamiltonian models, phase-space separatrices, adiabaticity
and Kruskal-Neishtadt-Henrard (KNH) resonance-capture formulas, Landau-Zener transition
relations, and quantum-pendulum Mathieu equation rescalings from Sections 1-3 and Appendices B
and C of Quillen, Skerrett, Sowinski, and Miakhel (`arXiv:2507.11696v2`, `Qdrift_v03.tex`).

## Main declarations

- `pendulumHamiltonian`, `shiftedPendulumHamiltonian`, `classicalHarperHamiltonian`: classical
  pendulum and shifted Harper Hamiltonians on phase space `(p, φ)`.
- `separatrixEnergyUpper`, `separatrixEnergyLower`, `separatrixEnergy`,
  `separatrixMomentumHalfWidth`: hyperbolic fixed-point separatrix energies `±(|a| - |ε|)` and
  momentum half-width `arccos(1 - 2 * ε / a)`.
- `librationFreq`, `classicalAdiabaticRatio`, `pendulumSeparatrixArea`,
  `pendulumSeparatrixAreaRate`, `upperSeparatrixSweepRate`, `knhCaptureProb`: libration frequency
  `ω₀ = √(a * ε)`, classical adiabatic parameter `β_ad = (Δb / T) / (a * ε)`, pendulum
  separatrix area `16 * √(ε / a)`, and KNH capture probability `P_c`.
- `effectivePlanck`, `quantumAdiabaticParam`, `tendsto_quantumAdiabaticParam_inv_atTop`,
  `landauZenerGamma`, `landauZenerDiabaticProb`, `landauZenerHalfProbGap`,
  `circulatingLevelDriftRate`, `circulatingEnergyDriftRate`, `circulatingHalfProbGap`: quantum
  adiabaticity parameter `γ_{Q,ad}` and its semi-classical inverse limit `γ_{Q,ad}⁻¹ → 0`,
  single-level drift rate `Ė`, and Landau-Zener diabatic transition formulas.
- `mathieuPerturbationParam`, `mathieuEnergyScale`, `mathieuEnergyScalePaper`,
  `mathieu_ode_of_pendulum_schrodinger`, `mathieu_ode_of_pendulum_schrodinger_shifted`,
  `mathieu_parameters_of_effectivePlanck`, `harperWellSpacingRatio`,
  `pendulumWellSpacingRatio`, `pendulumWellSpacingRatioPaper`,
  `inv_sq_harperWellSpacingRatio_eq_mathieuPerturbationParam`: quantum pendulum to Mathieu
  equation rescaling and harmonic-well energy-spacing ratios.
- `harmonicOscillatorSecondOrderEnergy`, `hasDerivAt_pendulumSeparatrixArea`: second-order
  harmonic-oscillator perturbation shift (Section 2.2) and exact separatrix area derivative.

## Source correspondence

- Section 1 (`sec:intro`): `eqn:pend`, `eqn:pend2`, `eqn:Harp`, `eqn:Esep`, and Figure 1a.
- Section 2.2 (`sec:heu`): harmonic-oscillator second-order perturbation energy shift.
- Section 3: `eqn:omega_0`, `eqn:beta`, `eqn:pcap`, `eqn:gamma_ad`, the separatrix area
  integral, and the semi-classical limit `N → ∞` (`Qdrift_v03.tex:923-934`).
- Appendix B (`ap:LZ`): `eqn:P_D`, `eqn:Gamma`, `eqn:phalf`, `eqn:DotE`, `eqn:alpha`,
  `eqn:de_min_half`.
- Appendix C (`ap:mathieu`): `eqn:Sch`, `eqn:qdon`, `eqn:scale_q`, `eqn:scale_E`, `eqn:C6`,
  `eqn:limit`.

## Source notes

See `Papers/arxiv_2507_11696/README.md` (`## Formalization Notes`) regarding:
- `eqn:de_min_half` (`Qdrift_v03.tex:2518`): omits a factor of `2` under the radical
  (`circulatingHalfProbGap` vs `landauZenerHalfProbGap_circulating`).
- `Qdrift_v03.tex:931`: states `γ_{Q,ad} → 0` in the semi-classical limit `N → ∞`, whereas
  `γ_{Q,ad} = Γ_ad⁻¹ ∝ N` diverges and `Γ_ad = γ_{Q,ad}⁻¹ → 0`
  (`tendsto_quantumAdiabaticParam_inv_atTop`).
- Appendix C (`ap:mathieu`): displayed `eqn:scale_E` (`Qdrift_v03.tex:2585`,
  `mathieuEnergyScalePaper`) places `a` in the denominator instead of the numerator
  (`mathieuEnergyScale`), and `Qdrift_v03.tex:2666, 2671` (`eqn:limit`,
  `pendulumWellSpacingRatioPaper`) drop the factor `2` in the denominator of
  `ħ / (2 * √(I * V₀))` (`pendulumWellSpacingRatio`).
-/

@[expose] public section

namespace Papers.arxiv_2507_11696

/-! ### Section 1: Classical Pendulum and Harper Hamiltonians -/

/-- Classical pendulum Hamiltonian `H_pend(p, φ) = p^2 / 2 - ε * cos φ`. -/
noncomputable def pendulumHamiltonian (ε p φ : ℝ) : ℝ :=
  p ^ 2 / 2 - ε * Real.cos φ

/-- Definitional expansion of `pendulumHamiltonian`. -/
theorem pendulumHamiltonian_def (ε p φ : ℝ) :
    pendulumHamiltonian ε p φ = p ^ 2 / 2 - ε * Real.cos φ := rfl

@[simp, grind =]
theorem pendulumHamiltonian_apply (ε p φ : ℝ) :
    pendulumHamiltonian ε p φ = p ^ 2 / 2 - ε * Real.cos φ := rfl

/-- At the hyperbolic fixed point `(p, φ) = (0, π)`, `pendulumHamiltonian ε 0 π = ε` and both
partial derivatives vanish. -/
theorem pendulumHamiltonian_hyperbolic_fixedPoint (ε : ℝ) :
    pendulumHamiltonian ε 0 Real.pi = ε ∧
      HasDerivAt (fun p ↦ pendulumHamiltonian ε p Real.pi) 0 0 ∧
      HasDerivAt (fun φ ↦ pendulumHamiltonian ε 0 φ) 0 Real.pi := by
  refine ⟨by simp, ?_, ?_⟩
  · simpa [pendulumHamiltonian] using
      ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).sub_const (ε * Real.cos Real.pi)
  · have hcos : HasDerivAt (fun φ : ℝ ↦ ε * Real.cos φ) 0 Real.pi := by
      simpa using (Real.hasDerivAt_cos Real.pi).const_mul ε
    have hsub := (hasDerivAt_const Real.pi ((0 : ℝ) ^ 2 / 2)).sub hcos
    rw [sub_zero] at hsub
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Shifted three-parameter classical pendulum Hamiltonian
`H_pend'(p, φ) = a * (p - b)^2 / 2 - ε * cos φ`. -/
noncomputable def shiftedPendulumHamiltonian (a b ε p φ : ℝ) : ℝ :=
  a * (p - b) ^ 2 / 2 - ε * Real.cos φ

/-- Definitional expansion of `shiftedPendulumHamiltonian`. -/
theorem shiftedPendulumHamiltonian_def (a b ε p φ : ℝ) :
    shiftedPendulumHamiltonian a b ε p φ = a * (p - b) ^ 2 / 2 - ε * Real.cos φ := rfl

@[simp, grind =]
theorem shiftedPendulumHamiltonian_apply (a b ε p φ : ℝ) :
    shiftedPendulumHamiltonian a b ε p φ = a * (p - b) ^ 2 / 2 - ε * Real.cos φ := rfl

theorem shiftedPendulumHamiltonian_one_zero (ε p φ : ℝ) :
    shiftedPendulumHamiltonian 1 0 ε p φ = pendulumHamiltonian ε p φ := by
  simp

/-- Classical Harper Hamiltonian `H_Harper'(p, φ) = a * cos(p - b) + ε * cos φ`. -/
noncomputable def classicalHarperHamiltonian (a b ε p φ : ℝ) : ℝ :=
  a * Real.cos (p - b) + ε * Real.cos φ

/-- Definitional expansion of `classicalHarperHamiltonian`. -/
theorem classicalHarperHamiltonian_def (a b ε p φ : ℝ) :
    classicalHarperHamiltonian a b ε p φ = a * Real.cos (p - b) + ε * Real.cos φ := rfl

@[simp, grind =]
theorem classicalHarperHamiltonian_apply (a b ε p φ : ℝ) :
    classicalHarperHamiltonian a b ε p φ = a * Real.cos (p - b) + ε * Real.cos φ := rfl

/-- Upper separatrix energy `|a| - |ε|` of the classical Harper Hamiltonian. -/
def separatrixEnergyUpper (a ε : ℝ) : ℝ :=
  |a| - |ε|

/-- Lower separatrix energy `-(|a| - |ε|)` of the classical Harper Hamiltonian. -/
def separatrixEnergyLower (a ε : ℝ) : ℝ :=
  -(|a| - |ε|)

/-- Signed separatrix energy `±(|a| - |ε|)` indexed by `s : Bool`. -/
def separatrixEnergy (a ε : ℝ) (s : Bool) : ℝ :=
  if s then separatrixEnergyUpper a ε else separatrixEnergyLower a ε

theorem separatrixEnergyUpper_def (a ε : ℝ) :
    separatrixEnergyUpper a ε = |a| - |ε| := rfl

theorem separatrixEnergyLower_def (a ε : ℝ) :
    separatrixEnergyLower a ε = -(|a| - |ε|) := rfl

theorem separatrixEnergy_def (a ε : ℝ) (s : Bool) :
    separatrixEnergy a ε s = if s then separatrixEnergyUpper a ε else separatrixEnergyLower a ε :=
  rfl

@[simp, grind =]
theorem separatrixEnergy_true (a ε : ℝ) :
    separatrixEnergy a ε true = |a| - |ε| := rfl

@[simp, grind =]
theorem separatrixEnergy_false (a ε : ℝ) :
    separatrixEnergy a ε false = -(|a| - |ε|) := rfl

/-- When `|a| ≠ |ε|`, the two separatrix energies `|a| - |ε|` and `-(|a| - |ε|)` are distinct;
when `|a| = |ε|`, both equal `0`. -/
theorem separatrixEnergy_dichotomy (a ε : ℝ) :
    (|a| ≠ |ε| → separatrixEnergy a ε true ≠ separatrixEnergy a ε false) ∧
      (|a| = |ε| → separatrixEnergy a ε true = 0 ∧ separatrixEnergy a ε false = 0) := by
  refine ⟨fun hne heq ↦ ?_, fun heq ↦ ?_⟩
  · simp only [separatrixEnergy_true, separatrixEnergy_false] at heq
    exact hne (sub_eq_zero.mp (by linarith))
  · simp [heq]

/-- For any parameters `a`, `b`, `ε`, there exist critical points `(p₁, φ₁)` and `(p₂, φ₂)` of
`classicalHarperHamiltonian a b ε` attaining energies `separatrixEnergyUpper a ε` and
`separatrixEnergyLower a ε`. -/
theorem classicalHarperHamiltonian_hyperbolic_energies (a b ε : ℝ) :
    ∃ p₁ φ₁ p₂ φ₂ : ℝ,
      HasDerivAt (fun p ↦ classicalHarperHamiltonian a b ε p φ₁) 0 p₁ ∧
      HasDerivAt (fun φ ↦ classicalHarperHamiltonian a b ε p₁ φ) 0 φ₁ ∧
      HasDerivAt (fun p ↦ classicalHarperHamiltonian a b ε p φ₂) 0 p₂ ∧
      HasDerivAt (fun φ ↦ classicalHarperHamiltonian a b ε p₂ φ) 0 φ₂ ∧
      classicalHarperHamiltonian a b ε p₁ φ₁ = separatrixEnergyUpper a ε ∧
      classicalHarperHamiltonian a b ε p₂ φ₂ = separatrixEnergyLower a ε := by
  have hderiv : ∀ p₀ φ₀ : ℝ,
      Real.sin (p₀ - b) = 0 → Real.sin φ₀ = 0 →
        HasDerivAt (fun p ↦ classicalHarperHamiltonian a b ε p φ₀) 0 p₀ ∧
        HasDerivAt (fun φ ↦ classicalHarperHamiltonian a b ε p₀ φ) 0 φ₀ := by
    intro p₀ φ₀ hp₀ hφ₀
    refine ⟨?_, ?_⟩
    · have hp : HasDerivAt (fun p : ℝ ↦ a * Real.cos (p - b)) 0 p₀ := by
        simpa [hp₀] using
          ((Real.hasDerivAt_cos (p₀ - b)).comp p₀ ((hasDerivAt_id p₀).sub_const b)).const_mul a
      exact hp.add_const (ε * Real.cos φ₀)
    · have hφ : HasDerivAt (fun φ : ℝ ↦ ε * Real.cos φ) 0 φ₀ := by
        simpa [hφ₀] using (Real.hasDerivAt_cos φ₀).const_mul ε
      have hφ' := (hasDerivAt_const φ₀ (a * Real.cos (p₀ - b))).add hφ
      rw [zero_add] at hφ'
      exact hφ'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 ε with hε | hε
  · refine ⟨b, Real.pi, b + Real.pi, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hderiv b Real.pi (by simp) Real.sin_pi).1
    · exact (hderiv b Real.pi (by simp) Real.sin_pi).2
    · exact (hderiv (b + Real.pi) 0 (by simp) Real.sin_zero).1
    · exact (hderiv (b + Real.pi) 0 (by simp) Real.sin_zero).2
    · simp only [classicalHarperHamiltonian_apply, separatrixEnergyUpper_def, abs_of_nonneg ha,
        abs_of_nonneg hε, sub_self, Real.cos_zero, Real.cos_pi]; ring
    · simp only [classicalHarperHamiltonian_apply, separatrixEnergyLower_def, abs_of_nonneg ha,
        abs_of_nonneg hε, add_sub_cancel_left, Real.cos_zero, Real.cos_pi]; ring
  · refine ⟨b, 0, b + Real.pi, Real.pi, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hderiv b 0 (by simp) Real.sin_zero).1
    · exact (hderiv b 0 (by simp) Real.sin_zero).2
    · exact (hderiv (b + Real.pi) Real.pi (by simp) Real.sin_pi).1
    · exact (hderiv (b + Real.pi) Real.pi (by simp) Real.sin_pi).2
    · simp only [classicalHarperHamiltonian_apply, separatrixEnergyUpper_def, abs_of_nonneg ha,
        abs_of_nonpos hε, sub_self, Real.cos_zero]; ring
    · simp only [classicalHarperHamiltonian_apply, separatrixEnergyLower_def, abs_of_nonneg ha,
        abs_of_nonpos hε, add_sub_cancel_left, Real.cos_pi]; ring
  · refine ⟨b + Real.pi, Real.pi, b, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hderiv (b + Real.pi) Real.pi (by simp) Real.sin_pi).1
    · exact (hderiv (b + Real.pi) Real.pi (by simp) Real.sin_pi).2
    · exact (hderiv b 0 (by simp) Real.sin_zero).1
    · exact (hderiv b 0 (by simp) Real.sin_zero).2
    · simp only [classicalHarperHamiltonian_apply, separatrixEnergyUpper_def, abs_of_nonpos ha,
        abs_of_nonneg hε, add_sub_cancel_left, Real.cos_pi]; ring
    · simp only [classicalHarperHamiltonian_apply, separatrixEnergyLower_def, abs_of_nonpos ha,
        abs_of_nonneg hε, sub_self, Real.cos_zero]; ring
  · refine ⟨b + Real.pi, 0, b, Real.pi, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hderiv (b + Real.pi) 0 (by simp) Real.sin_zero).1
    · exact (hderiv (b + Real.pi) 0 (by simp) Real.sin_zero).2
    · exact (hderiv b Real.pi (by simp) Real.sin_pi).1
    · exact (hderiv b Real.pi (by simp) Real.sin_pi).2
    · simp only [classicalHarperHamiltonian_apply, separatrixEnergyUpper_def, abs_of_nonpos ha,
        abs_of_nonpos hε, add_sub_cancel_left, Real.cos_pi, Real.cos_zero]; ring
    · simp only [classicalHarperHamiltonian_apply, separatrixEnergyLower_def, abs_of_nonpos ha,
        abs_of_nonpos hε, sub_self, Real.cos_zero, Real.cos_pi]; ring

/-- Every critical point `(p₀, φ₀)` of `classicalHarperHamiltonian a b ε` on the lattice
`p₀ - b = m * π` (`m : ℤ`) and `φ₀ = n * π` (`n : ℤ`) whose second partial derivatives
`-a * cos(p₀ - b)` and `-ε * cos φ₀` have opposite signs attains energy
`separatrixEnergyUpper a ε` or `separatrixEnergyLower a ε`. -/
theorem classicalHarperHamiltonian_eq_separatrixEnergy_of_saddle {a b ε p₀ φ₀ : ℝ} {m n : ℤ}
    (hp₀ : p₀ - b = m * Real.pi) (hφ₀ : φ₀ = n * Real.pi)
    (hsaddle : (-a * Real.cos (p₀ - b)) * (-ε * Real.cos φ₀) < 0) :
    classicalHarperHamiltonian a b ε p₀ φ₀ = separatrixEnergyUpper a ε ∨
      classicalHarperHamiltonian a b ε p₀ φ₀ = separatrixEnergyLower a ε := by
  have hcos_abs : ∀ k : ℤ, |Real.cos ((k : ℝ) * Real.pi)| = 1 := fun k ↦ by
    rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show ((q + q : ℤ) : ℝ) * Real.pi = (q : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_int_mul_two_pi, abs_one]
    · rw [show ((2 * q + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (q : ℝ) * (2 * Real.pi) by
          push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi, abs_neg, abs_one]
  set u : ℝ := a * Real.cos (p₀ - b)
  set v : ℝ := ε * Real.cos φ₀
  have hu_abs : |u| = |a| := by rw [abs_mul, hp₀, hcos_abs m, mul_one]
  have hv_abs : |v| = |ε| := by rw [abs_mul, hφ₀, hcos_abs n, mul_one]
  have huv : u * v < 0 := by
    linarith [show (-a * Real.cos (p₀ - b)) * (-ε * Real.cos φ₀) = u * v by ring]
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · exfalso; linarith [mul_nonneg hu hv]
  · left
    rw [classicalHarperHamiltonian_apply, separatrixEnergyUpper_def, ← hu_abs, ← hv_abs,
      abs_of_nonneg hu, abs_of_nonpos hv]
    ring
  · right
    rw [classicalHarperHamiltonian_apply, separatrixEnergyLower_def, ← hu_abs, ← hv_abs,
      abs_of_nonpos hu, abs_of_nonneg hv]
    ring
  · exfalso; linarith [mul_nonneg_of_nonpos_of_nonpos hu hv]

/-- Separatrix momentum half-width `arccos(1 - 2 * ε / a)` at angle `φ = 0`. -/
noncomputable def separatrixMomentumHalfWidth (a ε : ℝ) : ℝ :=
  Real.arccos (1 - 2 * ε / a)

theorem separatrixMomentumHalfWidth_def (a ε : ℝ) :
    separatrixMomentumHalfWidth a ε = Real.arccos (1 - 2 * ε / a) := rfl

/-- When `0 < a` and `0 ≤ ε ≤ a`, the separatrix momentum half-width lies in `[0, π]` and lies on
the upper separatrix level set `H_Harper(p, 0) = a - ε` (at `b = 0`). -/
theorem classicalHarperHamiltonian_separatrix_halfWidth {a ε : ℝ} (ha : 0 < a) (hε0 : 0 ≤ ε)
    (hεa : ε ≤ a) :
    0 ≤ separatrixMomentumHalfWidth a ε ∧
      separatrixMomentumHalfWidth a ε ≤ Real.pi ∧
      classicalHarperHamiltonian a 0 ε (separatrixMomentumHalfWidth a ε) 0 =
        separatrixEnergyUpper a ε := by
  have hdiv0 : 0 ≤ ε / a := div_nonneg hε0 ha.le
  have hdiv1 : ε / a ≤ 1 := (div_le_one ha).mpr hεa
  have hmul : 2 * ε / a = 2 * (ε / a) := by ring
  have hlo : -1 ≤ 1 - 2 * ε / a := by linarith
  have hhi : 1 - 2 * ε / a ≤ 1 := by linarith
  refine ⟨Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
  rw [classicalHarperHamiltonian_apply, sub_zero, separatrixMomentumHalfWidth_def,
    Real.cos_arccos hlo hhi, Real.cos_zero, separatrixEnergyUpper_def, abs_of_pos ha,
    abs_of_nonneg hε0]
  have hane : a ≠ 0 := ha.ne'
  field_simp [hane]
  ring

/-! ### Section 3: Classical Adiabaticity Ratio and KNH Capture Probability -/

/-- Resonance libration frequency `ω₀ = √(a * ε)`. -/
noncomputable def librationFreq (a ε : ℝ) : ℝ :=
  Real.sqrt (a * ε)

theorem librationFreq_def (a ε : ℝ) : librationFreq a ε = Real.sqrt (a * ε) := rfl

/-- Classical adiabaticity ratio `β_ad = (Δb / T) / (a * ε)`. -/
noncomputable def classicalAdiabaticRatio (a ε db T : ℝ) : ℝ :=
  (db / T) / (a * ε)

theorem classicalAdiabaticRatio_def (a ε db T : ℝ) :
    classicalAdiabaticRatio a ε db T = (db / T) / (a * ε) := rfl

/-- Relation `β_ad = (Δb / T) / ω₀^2` when `0 ≤ a * ε`. -/
theorem classicalAdiabaticRatio_eq_div_sq_librationFreq {a ε : ℝ} (haε : 0 ≤ a * ε) (db T : ℝ) :
    classicalAdiabaticRatio a ε db T = (db / T) / (librationFreq a ε) ^ 2 := by
  rw [classicalAdiabaticRatio_def, librationFreq_def, Real.sq_sqrt haε]

/-- Classical pendulum separatrix phase-space area
`V_res = 2 * √(2 * ε / a) * ∫ φ in 0..2π, √(1 + cos φ)`. -/
noncomputable def pendulumSeparatrixArea (a ε : ℝ) : ℝ :=
  2 * Real.sqrt (2 * ε / a) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (1 + Real.cos φ)

theorem pendulumSeparatrixArea_def (a ε : ℝ) :
    pendulumSeparatrixArea a ε =
      2 * Real.sqrt (2 * ε / a) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (1 + Real.cos φ) := rfl

private lemma integral_sqrt_one_add_cos :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (1 + Real.cos φ) = 4 * Real.sqrt 2 := by
  have hpoint : ∀ φ : ℝ, Real.sqrt (1 + Real.cos φ) = Real.sqrt 2 * |Real.cos (φ / 2)| := fun φ ↦ by
    have hcos : 1 + Real.cos φ = 2 * (Real.cos (φ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h2
      linarith
    rw [hcos, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  simp_rw [hpoint, intervalIntegral.integral_const_mul]
  have hcomp : ∫ x in (0 : ℝ)..(2 * Real.pi), |Real.cos (x / 2)| =
      2 * ∫ u in (0 : ℝ)..Real.pi, |Real.cos u| := by
    have hc := intervalIntegral.integral_comp_div (fun u : ℝ ↦ |Real.cos u|)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ)) (by norm_num)
    simpa [zero_div, show 2 * Real.pi / 2 = Real.pi by ring] using hc
  have hint1 :
      IntervalIntegrable (fun u : ℝ ↦ |Real.cos u|) MeasureTheory.volume 0 (Real.pi / 2) :=
    Real.continuous_cos.abs.intervalIntegrable _ _
  have hint2 :
      IntervalIntegrable (fun u : ℝ ↦ |Real.cos u|) MeasureTheory.volume (Real.pi / 2) Real.pi :=
    Real.continuous_cos.abs.intervalIntegrable _ _
  have hsplit : ∫ u in (0 : ℝ)..Real.pi, |Real.cos u| =
      (∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u|) +
        (∫ u in (Real.pi / 2)..Real.pi, |Real.cos u|) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hpos : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u| = 1 := by
    have hcongr : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u| =
        ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by positivity)] at hu
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _),
      Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hneg : ∫ u in (Real.pi / 2)..Real.pi, |Real.cos u| = 1 := by
    have hcongr : ∫ u in (Real.pi / 2)..Real.pi, |Real.cos u| =
        ∫ u in (Real.pi / 2)..Real.pi, -Real.cos u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
      have hcos_le : Real.cos u ≤ 0 := by
        have hsin : 0 ≤ Real.sin (u - Real.pi / 2) :=
          Real.sin_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2, Real.pi_pos]⟩
        rw [Real.sin_sub_pi_div_two] at hsin
        linarith
      exact abs_of_nonpos hcos_le
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _),
      Real.sin_pi, Real.sin_pi_div_two]
    ring
  rw [hcomp, hsplit, hpos, hneg]
  ring

/-- Closed-form evaluation of the classical pendulum separatrix phase-space area:
`V_res = 16 * √(ε / a)` for `0 < a` and `0 ≤ ε`. -/
theorem pendulumSeparatrixArea_eq {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) :
    pendulumSeparatrixArea a ε = 16 * Real.sqrt (ε / a) := by
  have hdiv : 0 ≤ ε / a := div_nonneg hε ha.le
  rw [pendulumSeparatrixArea_def, integral_sqrt_one_add_cos]
  have hmul : 2 * Real.sqrt (2 * ε / a) * (4 * Real.sqrt 2) =
      8 * (Real.sqrt 2 * Real.sqrt (2 * (ε / a))) := by
    rw [show 2 * ε / a = 2 * (ε / a) by ring]
    ring
  rw [hmul, ← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (2 * (ε / a)) = 2 ^ 2 * (ε / a) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- Time derivative of pendulum separatrix area `dV_res/dt = 8 * (dε/dt) / √(ε * a)`. -/
noncomputable def pendulumSeparatrixAreaRate (a ε dε : ℝ) : ℝ :=
  8 * dε / Real.sqrt (ε * a)

/-- Phase-space area sweep rate of the upper separatrix `dV_+/dt = 2 * π * (db/dt)`. -/
noncomputable def upperSeparatrixSweepRate (db : ℝ) : ℝ :=
  2 * Real.pi * db

/-- KNH resonance capture probability `P_c = (dε / db) * (4 / (π * √(ε * a)))`. -/
noncomputable def knhCaptureProb (a ε dε db : ℝ) : ℝ :=
  (dε / db) * (4 / (Real.pi * Real.sqrt (ε * a)))

theorem pendulumSeparatrixAreaRate_def (a ε dε : ℝ) :
    pendulumSeparatrixAreaRate a ε dε = 8 * dε / Real.sqrt (ε * a) := rfl

theorem upperSeparatrixSweepRate_def (db : ℝ) :
    upperSeparatrixSweepRate db = 2 * Real.pi * db := rfl

theorem knhCaptureProb_def (a ε dε db : ℝ) :
    knhCaptureProb a ε dε db = (dε / db) * (4 / (Real.pi * Real.sqrt (ε * a))) := rfl

/-- Equivalence between `knhCaptureProb a ε dε db` and the volume-rate ratio
`(dV_res/dt) / (dV_+/dt)` for `0 < a`, `0 < ε`, and `db ≠ 0`. -/
theorem knhCaptureProb_eq_ratio {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (dε : ℝ) {db : ℝ}
    (hdb : db ≠ 0) :
    knhCaptureProb a ε dε db = pendulumSeparatrixAreaRate a ε dε / upperSeparatrixSweepRate db := by
  rw [knhCaptureProb_def, pendulumSeparatrixAreaRate_def, upperSeparatrixSweepRate_def]
  have hsq : Real.sqrt (ε * a) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hε ha)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hdb, hsq, hpi]
  ring

/-! ### Section 3 & Appendix B: Quantum Adiabaticity and Landau-Zener Formulas -/

/-- Effective Planck constant `ħ = 2 * π / N` for the quantized Harper model on an
`N`-dimensional Hilbert space. -/
noncomputable def effectivePlanck (N : ℕ) : ℝ :=
  2 * Real.pi / (N : ℝ)

theorem effectivePlanck_def (N : ℕ) : effectivePlanck N = 2 * Real.pi / (N : ℝ) := rfl

/-- Quantum Landau-Zener adiabaticity parameter
`γ_{Q,ad} = (N / (2 * π^2 * ε)) * (Δb / T)`. -/
noncomputable def quantumAdiabaticParam (N : ℕ) (ε db T : ℝ) : ℝ :=
  (N : ℝ) / (2 * Real.pi ^ 2 * ε) * (db / T)

theorem quantumAdiabaticParam_def (N : ℕ) (ε db T : ℝ) :
    quantumAdiabaticParam N ε db T = (N : ℝ) / (2 * Real.pi ^ 2 * ε) * (db / T) := rfl

/-- Equivalence `γ_{Q,ad} = ((ħ * a * (db / T)) / π) / (ħ * √(a * ε))^2` with `ħ = 2 * π / N`
for `0 < a`, `0 < ε`, and `N ≠ 0`. -/
theorem quantumAdiabaticParam_eq_gamma_inv {N : ℕ} [NeZero N] {a ε : ℝ} (ha : 0 < a)
    (hε : 0 < ε) (db T : ℝ) :
    quantumAdiabaticParam N ε db T =
      ((effectivePlanck N * a * (db / T)) / Real.pi) /
        (effectivePlanck N * librationFreq a ε) ^ 2 := by
  rw [quantumAdiabaticParam_def, effectivePlanck_def, librationFreq_def]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hane : a ≠ 0 := ha.ne'
  have hεne : ε ≠ 0 := hε.ne'
  rw [mul_pow, Real.sq_sqrt (mul_pos ha hε).le]
  field_simp [hN, hpi, hane, hεne]

/-- Semi-classical limit (`Qdrift_v03.tex:923-934`): for fixed nonzero `ε`, `Δb`, and `T`,
the inverse quantum adiabaticity parameter `Γ_ad = γ_{Q,ad}⁻¹` tends to `0` as `N → ∞`. -/
theorem tendsto_quantumAdiabaticParam_inv_atTop {ε db T : ℝ} (hε : ε ≠ 0) (hdb : db ≠ 0)
    (hT : T ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (quantumAdiabaticParam N ε db T)⁻¹) Filter.atTop (nhds 0) := by
  have heq : ∀ᶠ N : ℕ in Filter.atTop,
      (quantumAdiabaticParam N ε db T)⁻¹ = (2 * Real.pi ^ 2 * ε * T / db) / (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [quantumAdiabaticParam_def]
    field_simp [hN0, hε, hdb, hT]
  exact ((tendsto_const_nhds (x := 2 * Real.pi ^ 2 * ε * T / db)).div_atTop
    tendsto_natCast_atTop_atTop).congr' (heq.mono fun _ h ↦ h.symm)

/-- Landau-Zener adiabaticity parameter `Γ = A^2 / (ħ * α)`, where `2 * A` is the minimum
energy gap at the avoided crossing and `α` is the energy drift rate. -/
noncomputable def landauZenerGamma (A hbar α : ℝ) : ℝ :=
  A ^ 2 / (hbar * α)

theorem landauZenerGamma_def (A hbar α : ℝ) :
    landauZenerGamma A hbar α = A ^ 2 / (hbar * α) := rfl

/-- Landau-Zener diabatic transition probability `P_D = exp(-2 * π * Γ)`. -/
noncomputable def landauZenerDiabaticProb (Γ : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * Γ)

theorem landauZenerDiabaticProb_def (Γ : ℝ) :
    landauZenerDiabaticProb Γ = Real.exp (-2 * Real.pi * Γ) := rfl

/-- Minimum energy gap `dE_{min,p1/2} = 2 * √(ħ * α * log 2 / (2 * π))` corresponding to
diabatic transition probability `P_D = 1/2`. -/
noncomputable def landauZenerHalfProbGap (hbar α : ℝ) : ℝ :=
  2 * Real.sqrt (hbar * α * Real.log 2 / (2 * Real.pi))

theorem landauZenerHalfProbGap_def (hbar α : ℝ) :
    landauZenerHalfProbGap hbar α = 2 * Real.sqrt (hbar * α * Real.log 2 / (2 * Real.pi)) := rfl

/-- Characterization of the `P_D = 1/2` threshold: for `0 ≤ A`, `0 < ħ`, and `0 < α`,
`exp(-2 * π * A^2 / (ħ * α)) = 1/2` if and only if
`2 * A = 2 * √(ħ * α * log 2 / (2 * π))`. -/
theorem landauZenerDiabaticProb_eq_half_iff {A hbar α : ℝ} (hA : 0 ≤ A) (hhbar : 0 < hbar)
    (hα : 0 < α) :
    landauZenerDiabaticProb (landauZenerGamma A hbar α) = 1 / 2 ↔
      2 * A = landauZenerHalfProbGap hbar α := by
  rw [landauZenerDiabaticProb_def, landauZenerGamma_def, landauZenerHalfProbGap_def]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hden : (0 : ℝ) < hbar * α := mul_pos hhbar hα
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hrad : 0 ≤ hbar * α * Real.log 2 / (2 * Real.pi) := by positivity
  rw [show (1 : ℝ) / 2 = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
  rw [Real.exp_eq_exp]
  constructor
  · intro h
    have hsq : A ^ 2 = hbar * α * Real.log 2 / (2 * Real.pi) := by
      have h1 : 2 * Real.pi * (A ^ 2 / (hbar * α)) = Real.log 2 := by linarith
      field_simp [hden.ne', hpi.ne'] at h1 ⊢
      linarith
    have hA_eq : A = Real.sqrt (hbar * α * Real.log 2 / (2 * Real.pi)) := by
      rw [← Real.sqrt_sq hA, hsq]
    rw [hA_eq]
  · intro h
    have hA_eq : A = Real.sqrt (hbar * α * Real.log 2 / (2 * Real.pi)) := by linarith
    have hsq : A ^ 2 = hbar * α * Real.log 2 / (2 * Real.pi) := by
      rw [hA_eq, Real.sq_sqrt hrad]
    rw [hsq]
    field_simp [hden.ne', hpi.ne']

/-- Heuristic relative energy drift rate in the circulating region
`α ≈ (4 * (|a| + |ε|) / π) * (Δb / T)`. -/
noncomputable def circulatingEnergyDriftRate (a ε db T : ℝ) : ℝ :=
  4 * (|a| + |ε|) / Real.pi * (db / T)

theorem circulatingEnergyDriftRate_def (a ε db T : ℝ) :
    circulatingEnergyDriftRate a ε db T = 4 * (|a| + |ε|) / Real.pi * (db / T) := rfl

/-- Single-level circulating energy drift rate
`Ė = (4 * (|a| + |ε|) / N) * (ḃ / (2 * π / N))` (`eqn:DotE`). -/
noncomputable def circulatingLevelDriftRate (N : ℕ) (a ε bdot : ℝ) : ℝ :=
  (4 * (|a| + |ε|) / (N : ℝ)) * (bdot / (2 * Real.pi / (N : ℝ)))

theorem circulatingLevelDriftRate_def (N : ℕ) (a ε bdot : ℝ) :
    circulatingLevelDriftRate N a ε bdot =
      (4 * (|a| + |ε|) / (N : ℝ)) * (bdot / (2 * Real.pi / (N : ℝ))) := rfl

/-- Simplification of the single-level circulating energy drift rate for `N ≠ 0`:
`Ė = 2 * (|a| + |ε|) / π * ḃ`. -/
theorem circulatingLevelDriftRate_eq {N : ℕ} [NeZero N] (a ε bdot : ℝ) :
    circulatingLevelDriftRate N a ε bdot = 2 * (|a| + |ε|) / Real.pi * bdot := by
  rw [circulatingLevelDriftRate_def]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hN, hpi]
  ring

/-- Relative energy drift rate `α = 2 * Ė` between two crossing levels (`eqn:alpha`). -/
theorem two_mul_circulatingLevelDriftRate_eq_circulatingEnergyDriftRate {N : ℕ} [NeZero N]
    (a ε db T : ℝ) :
    2 * circulatingLevelDriftRate N a ε (db / T) = circulatingEnergyDriftRate a ε db T := by
  rw [circulatingLevelDriftRate_eq, circulatingEnergyDriftRate_def]
  ring

/-- Heuristic half-probability gap estimate `dE_{min,p1/2}` stated in equation `eqn:de_min_half`
of the paper: `2 * √((log 2 / π^2) * (|a| + |ε|) * (Δb / (T / ħ)))`. -/
noncomputable def circulatingHalfProbGap (N : ℕ) (a ε db T : ℝ) : ℝ :=
  2 * Real.sqrt (Real.log 2 / Real.pi ^ 2 * (|a| + |ε|) * (db / (T / effectivePlanck N)))

theorem circulatingHalfProbGap_def (N : ℕ) (a ε db T : ℝ) :
    circulatingHalfProbGap N a ε db T =
      2 * Real.sqrt (Real.log 2 / Real.pi ^ 2 * (|a| + |ε|) * (db / (T / effectivePlanck N))) := rfl

/-- Exact algebraic substitution of `circulatingEnergyDriftRate` and `ħ = 2 * π / N` into
`landauZenerHalfProbGap`: yields `2 * √((2 * log 2 / π^2) * (|a| + |ε|) * (Δb / (T / ħ)))`. -/
theorem landauZenerHalfProbGap_circulating {N : ℕ} [NeZero N] (a ε db T : ℝ) :
    landauZenerHalfProbGap (effectivePlanck N) (circulatingEnergyDriftRate a ε db T) =
      2 * Real.sqrt
        (2 * Real.log 2 / Real.pi ^ 2 * (|a| + |ε|) * (db / (T / effectivePlanck N))) := by
  rw [landauZenerHalfProbGap_def, effectivePlanck_def, circulatingEnergyDriftRate_def]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  congr 2
  field_simp [hN, hpi]
  ring

/-! ### Appendix C: Quantum Pendulum to Mathieu Equation Rescaling -/

/-- Mathieu equation perturbation parameter `q = (ε / a) * (N / π)^2` (`eqn:scale_q`). -/
noncomputable def mathieuPerturbationParam (N : ℕ) (a ε : ℝ) : ℝ :=
  ε / a * ((N : ℝ) / Real.pi) ^ 2

theorem mathieuPerturbationParam_def (N : ℕ) (a ε : ℝ) :
    mathieuPerturbationParam N a ε = ε / a * ((N : ℝ) / Real.pi) ^ 2 := rfl

/-- Repaired Mathieu equation eigenvalue to Harper energy rescaling
`E = (a * λ / 2) * (π / N)^2 + c` (matching `I = 1 / a` in `eqn:qdon`). -/
noncomputable def mathieuEnergyScale (N : ℕ) (a lam c : ℝ) : ℝ :=
  a * lam / 2 * (Real.pi / (N : ℝ)) ^ 2 + c

theorem mathieuEnergyScale_def (N : ℕ) (a lam c : ℝ) :
    mathieuEnergyScale N a lam c = a * lam / 2 * (Real.pi / (N : ℝ)) ^ 2 + c := rfl

/-- Literal displayed `eqn:scale_E` formula `E = λ / (2 * a) * (π / N)^2 + c`
(`Qdrift_v03.tex:2585`, placing `a` in the denominator rather than the numerator). -/
noncomputable def mathieuEnergyScalePaper (N : ℕ) (a lam c : ℝ) : ℝ :=
  lam / (2 * a) * (Real.pi / (N : ℝ)) ^ 2 + c

theorem mathieuEnergyScalePaper_def (N : ℕ) (a lam c : ℝ) :
    mathieuEnergyScalePaper N a lam c = lam / (2 * a) * (Real.pi / (N : ℝ)) ^ 2 + c := rfl

/-- Exact differential-equation equivalence between the quantum pendulum Schrödinger equation
`-(ħ^2 / (2 * I)) * ψ''(φ) - V₀ * cos(φ) * ψ(φ) = E * ψ(φ)` and the Mathieu equation
`χ''(z) + (λ - 2 * q * cos(2 * z)) * χ(z) = 0` under `χ(z) = ψ(2 * z)`,
`λ = 8 * I * E / ħ^2`, and `q = -4 * I * V₀ / ħ^2`. -/
theorem mathieu_ode_of_pendulum_schrodinger {ψ : ℝ → ℂ} {hbar I V₀ E : ℂ}
    (hhbar : hbar ≠ 0) (hI : I ≠ 0)
    (hdiff1 : Differentiable ℝ ψ) (hdiff2 : Differentiable ℝ (deriv ψ))
    (hsch : ∀ φ : ℝ,
      -(hbar ^ 2 / (2 * I)) * deriv (deriv ψ) φ - (V₀ * (Real.cos φ : ℂ)) * ψ φ = E * ψ φ) :
    let χ : ℝ → ℂ := fun z ↦ ψ (2 * z)
    let lam : ℂ := 8 * I * E / hbar ^ 2
    let q : ℂ := -4 * I * V₀ / hbar ^ 2
    ∀ z : ℝ, deriv (deriv χ) z + (lam - 2 * q * (Real.cos (2 * z) : ℂ)) * χ z = 0 := by
  intro χ lam q z
  have h1 : ∀ y : ℝ, deriv χ y = 2 * deriv ψ (2 * y) := fun y ↦ by
    have hmul : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    have hd : HasDerivAt (fun x : ℝ ↦ ψ (2 * x)) ((2 : ℝ) • deriv ψ (2 * y)) y :=
      (hdiff1 (2 * y)).hasDerivAt.scomp y hmul
    rw [hd.deriv, Complex.real_smul]
    norm_num
  have h2 : deriv (deriv χ) z = 4 * deriv (deriv ψ) (2 * z) := by
    rw [show deriv χ = fun y : ℝ ↦ (2 : ℂ) * deriv ψ (2 * y) from funext h1]
    have hmul : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
    have hd : HasDerivAt (fun x : ℝ ↦ (2 : ℂ) * deriv ψ (2 * x))
        ((2 : ℂ) * ((2 : ℝ) • deriv (deriv ψ) (2 * z))) z :=
      ((hdiff2 (2 * z)).hasDerivAt.scomp z hmul).const_mul (2 : ℂ)
    rw [hd.deriv, Complex.real_smul]
    norm_num
    ring
  have hsch_z := hsch (2 * z)
  rw [h2]
  dsimp [χ, lam, q]
  have hid : (4 : ℂ) * deriv (deriv ψ) (2 * z) +
      (8 * I * E / hbar ^ 2 - 2 * (-4 * I * V₀ / hbar ^ 2) * (Real.cos (2 * z) : ℂ)) * ψ (2 * z) =
      -(8 * I / hbar ^ 2) *
        (-(hbar ^ 2 / (2 * I)) * deriv (deriv ψ) (2 * z) -
          V₀ * (Real.cos (2 * z) : ℂ) * ψ (2 * z) - E * ψ (2 * z)) := by
    field_simp [hhbar, hI]
    ring
  rw [hid, sub_eq_zero.mpr hsch_z, mul_zero]

/-- Shifted differential-equation equivalence between the quantum pendulum Schrödinger equation
`-(ħ^2 / (2 * I)) * ψ''(φ) - V₀ * cos(φ) * ψ(φ) = E * ψ(φ)` and the Mathieu equation
`χ''(z) + (λ - 2 * q * cos(2 * z)) * χ(z) = 0` under `χ(z) = ψ(2 * z + π)`,
`λ = 8 * I * E / ħ^2`, and positive `q = 4 * I * V₀ / ħ^2` (`eqn:qdon`). -/
theorem mathieu_ode_of_pendulum_schrodinger_shifted {ψ : ℝ → ℂ} {hbar I V₀ E : ℂ}
    (hhbar : hbar ≠ 0) (hI : I ≠ 0)
    (hdiff1 : Differentiable ℝ ψ) (hdiff2 : Differentiable ℝ (deriv ψ))
    (hsch : ∀ φ : ℝ,
      -(hbar ^ 2 / (2 * I)) * deriv (deriv ψ) φ - (V₀ * (Real.cos φ : ℂ)) * ψ φ = E * ψ φ) :
    let χ : ℝ → ℂ := fun z ↦ ψ (2 * z + Real.pi)
    let lam : ℂ := 8 * I * E / hbar ^ 2
    let q : ℂ := 4 * I * V₀ / hbar ^ 2
    ∀ z : ℝ, deriv (deriv χ) z + (lam - 2 * q * (Real.cos (2 * z) : ℂ)) * χ z = 0 := by
  intro χ lam q z
  have h1 : ∀ y : ℝ, deriv χ y = 2 * deriv ψ (2 * y + Real.pi) := fun y ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + Real.pi) 2 y := by
      simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).add_const Real.pi
    have hd : HasDerivAt (fun x : ℝ ↦ ψ (2 * x + Real.pi))
        ((2 : ℝ) • deriv ψ (2 * y + Real.pi)) y :=
      (hdiff1 (2 * y + Real.pi)).hasDerivAt.scomp y hlin
    rw [hd.deriv, Complex.real_smul]
    norm_num
  have h2 : deriv (deriv χ) z = 4 * deriv (deriv ψ) (2 * z + Real.pi) := by
    rw [show deriv χ = fun y : ℝ ↦ (2 : ℂ) * deriv ψ (2 * y + Real.pi) from funext h1]
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + Real.pi) 2 z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℝ)).add_const Real.pi
    have hcomp := (hdiff2 (2 * z + Real.pi)).hasDerivAt.scomp z hlin
    have hd := hcomp.const_mul (2 : ℂ)
    change HasDerivAt (fun x : ℝ ↦ (2 : ℂ) * deriv ψ (2 * x + Real.pi))
        ((2 : ℂ) * ((2 : ℝ) • deriv (deriv ψ) (2 * z + Real.pi))) z at hd
    rw [hd.deriv, Complex.real_smul]
    norm_num
    ring
  have hsch_z := hsch (2 * z + Real.pi)
  rw [Real.cos_add_pi] at hsch_z
  rw [h2]
  dsimp [χ, lam, q]
  have hid : (4 : ℂ) * deriv (deriv ψ) (2 * z + Real.pi) +
      (8 * I * E / hbar ^ 2 - 2 * (4 * I * V₀ / hbar ^ 2) * (Real.cos (2 * z) : ℂ)) *
        ψ (2 * z + Real.pi) =
      -(8 * I / hbar ^ 2) *
        (-(hbar ^ 2 / (2 * I)) * deriv (deriv ψ) (2 * z + Real.pi) -
          V₀ * ((-Real.cos (2 * z) : ℝ) : ℂ) * ψ (2 * z + Real.pi) -
          E * ψ (2 * z + Real.pi)) := by
    push_cast
    field_simp [hhbar, hI]
    ring
  rw [hid]
  have hsch_z' : -(hbar ^ 2 / (2 * I)) * deriv (deriv ψ) (2 * z + Real.pi) -
      V₀ * ((-Real.cos (2 * z) : ℝ) : ℂ) * ψ (2 * z + Real.pi) = E * ψ (2 * z + Real.pi) := by
    simpa [mul_assoc] using hsch_z
  rw [sub_eq_zero.mpr hsch_z', mul_zero]

/-- Consistency of the Mathieu rescaling `q = (ε / a) * (N / π)^2` and
`E = (a * λ / 2) * (π / N)^2` with `ħ = 2 * π / N`, moment of inertia `I = 1 / a`, and
potential amplitude `V₀ = ε` (`eqn:qdon`, `eqn:scale_q`, repaired `eqn:scale_E`). -/
theorem mathieu_parameters_of_effectivePlanck {N : ℕ} [NeZero N] {a : ℝ} (ha : a ≠ 0)
    (ε lam : ℝ) :
    let hbar : ℝ := effectivePlanck N
    let I : ℝ := 1 / a
    let V₀ : ℝ := ε
    let q : ℝ := 4 * I * V₀ / hbar ^ 2
    let E : ℝ := lam * hbar ^ 2 / (8 * I)
    q = mathieuPerturbationParam N a ε ∧ E = mathieuEnergyScale N a lam 0 := by
  intro hbar I V₀ q E
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [mathieuPerturbationParam_def, mathieuEnergyScale_def]
  dsimp [q, E, hbar, I, V₀, effectivePlanck]
  refine ⟨?_, ?_⟩ <;> { field_simp [ha, hN, hpi]; ring }

/-- Harper harmonic-well spacing-to-width ratio `ΔE / (2 * ε) = ħ * ω₀ / (2 * ε)`
(`eqn:C6`). -/
noncomputable def harperWellSpacingRatio (N : ℕ) (a ε : ℝ) : ℝ :=
  effectivePlanck N * librationFreq a ε / (2 * ε)

theorem harperWellSpacingRatio_def (N : ℕ) (a ε : ℝ) :
    harperWellSpacingRatio N a ε = effectivePlanck N * librationFreq a ε / (2 * ε) := rfl

/-- Closed-form identity `harperWellSpacingRatio N a ε = √(a / ε) * (π / N)` for `a > 0`,
`ε > 0`, and `N ≠ 0` (`eqn:C6`). -/
theorem harperWellSpacingRatio_eq {N : ℕ} [NeZero N] {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    harperWellSpacingRatio N a ε = Real.sqrt (a / ε) * (Real.pi / (N : ℝ)) := by
  rw [harperWellSpacingRatio_def, effectivePlanck_def, librationFreq_def,
    Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hε_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  field_simp [hN, hε.ne', hsqε]
  nlinarith [hε_sq]

/-- Pendulum harmonic-well spacing-to-width ratio
`ΔE_Sch / (2 * V₀) = ħ * √(V₀ / I) / (2 * V₀)`. -/
noncomputable def pendulumWellSpacingRatio (hbar I V₀ : ℝ) : ℝ :=
  hbar * Real.sqrt (V₀ / I) / (2 * V₀)

theorem pendulumWellSpacingRatio_def (hbar I V₀ : ℝ) :
    pendulumWellSpacingRatio hbar I V₀ = hbar * Real.sqrt (V₀ / I) / (2 * V₀) := rfl

/-- Simplified pendulum well spacing-to-width ratio `ħ / (2 * √(I * V₀))` for `I > 0` and
`V₀ > 0`. -/
theorem pendulumWellSpacingRatio_eq {I V₀ : ℝ} (hI : 0 < I) (hV₀ : 0 < V₀) (hbar : ℝ) :
    pendulumWellSpacingRatio hbar I V₀ = hbar / (2 * Real.sqrt (I * V₀)) := by
  rw [pendulumWellSpacingRatio_def, Real.sqrt_div hV₀.le, Real.sqrt_mul hI.le]
  have hsqI : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hI).ne'
  have hsqV : Real.sqrt V₀ ≠ 0 := (Real.sqrt_pos.mpr hV₀).ne'
  field_simp [hV₀.ne', hsqI, hsqV]
  rw [Real.sq_sqrt hV₀.le]

/-- Literal displayed pendulum ratio `ħ / √(I * V₀)` in `Qdrift_v03.tex:2666, 2671`
(`eqn:limit`), omitting the factor of `2` in the denominator. -/
noncomputable def pendulumWellSpacingRatioPaper (hbar I V₀ : ℝ) : ℝ :=
  hbar / Real.sqrt (I * V₀)

theorem pendulumWellSpacingRatioPaper_def (hbar I V₀ : ℝ) :
    pendulumWellSpacingRatioPaper hbar I V₀ = hbar / Real.sqrt (I * V₀) := rfl

/-- Exact matching of the Harper and pendulum well-spacing ratios under `ħ = 2π / N`,
`I = 1 / a`, and `V₀ = ε` (repaired `eqn:limit`). -/
theorem harperWellSpacingRatio_eq_pendulumWellSpacingRatio {N : ℕ} [NeZero N] {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) :
    harperWellSpacingRatio N a ε = pendulumWellSpacingRatio (effectivePlanck N) (1 / a) ε ∧
      harperWellSpacingRatio N a ε = effectivePlanck N / (2 * Real.sqrt ((1 / a) * ε)) := by
  have hI : 0 < 1 / a := one_div_pos.mpr ha
  have hp := pendulumWellSpacingRatio_eq hI hε (effectivePlanck N)
  have hr : harperWellSpacingRatio N a ε =
      effectivePlanck N / (2 * Real.sqrt ((1 / a) * ε)) := by
    rw [harperWellSpacingRatio_eq ha hε, effectivePlanck_def, Real.sqrt_div ha.le,
      show (1 / a) * ε = ε / a by ring, Real.sqrt_div hε.le]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsqε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    field_simp [hN, hsqa, hsqε]
  exact ⟨hr.trans hp.symm, hr⟩

/-- Equivalence between fixing the Harper well-spacing ratio and fixing the Mathieu perturbation
parameter `q = (harperWellSpacingRatio N a ε)⁻¹ ^ 2` (`Qdrift_v03.tex:2684-2690`). -/
theorem inv_sq_harperWellSpacingRatio_eq_mathieuPerturbationParam {N : ℕ} [NeZero N] {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) :
    (harperWellSpacingRatio N a ε)⁻¹ ^ 2 = mathieuPerturbationParam N a ε := by
  rw [harperWellSpacingRatio_eq ha hε, mathieuPerturbationParam_def, inv_pow, mul_pow,
    Real.sq_sqrt (div_nonneg ha.le hε.le)]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [ha.ne', hε.ne', hN, hpi]

/-! ### Section 2.2 & Section 3: Separatrix Area Derivative and Harmonic-Oscillator Shift -/

/-- Exact derivative of the classical pendulum separatrix area with respect to `ε`:
`dV_res/dε = 8 / √(ε * a)` for `0 < a` and `0 < ε`, giving `V̇_res = 8 * ε̇ / ω₀`. -/
theorem hasDerivAt_pendulumSeparatrixArea {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    HasDerivAt (fun x ↦ pendulumSeparatrixArea a x) (8 / Real.sqrt (ε * a)) ε := by
  have hev : (fun x ↦ pendulumSeparatrixArea a x) =ᶠ[nhds ε]
      (fun x ↦ 16 * Real.sqrt (x / a)) := by
    filter_upwards [Ioi_mem_nhds hε] with x hx
    exact pendulumSeparatrixArea_eq ha hx.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / a) (1 / a) ε := (hasDerivAt_id ε).div_const a
  have hne : ε / a ≠ 0 := (div_pos hε ha).ne'
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x / a))
      (((1 / 2 : ℝ) * (ε / a) ^ ((1 / 2 : ℝ) - 1)) * (1 / a)) ε := by
    have hr := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hne)).comp ε hdiv
    simpa only [Function.comp_def, ← Real.sqrt_eq_rpow] using hr
  have hmul : HasDerivAt (fun x : ℝ ↦ 16 * Real.sqrt (x / a))
      (16 * (((1 / 2 : ℝ) * (ε / a) ^ ((1 / 2 : ℝ) - 1)) * (1 / a))) ε := hsqrt.const_mul 16
  convert hmul using 1
  have hpos : 0 < ε / a := div_pos hε ha
  have hrpow : (ε / a) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (ε / a))⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow]
  rw [hrpow, Real.sqrt_mul hε.le, Real.sqrt_div hε.le]
  have hsqε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have ha_sq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  field_simp [hsqε, hsqa, ha.ne']
  nlinarith [ha_sq]

/-- Second-order perturbed harmonic-oscillator energy level under `V̂ = b p̂ = b (a - a†)/(√2 i)`
(Section 2.2): `E_n(b) = n + (b^2 / 2) * (-(n + 1) + n)`. -/
noncomputable def harmonicOscillatorSecondOrderEnergy (n : ℕ) (b : ℝ) : ℝ :=
  (n : ℝ) + b ^ 2 / 2 * ((Real.sqrt (n + 1 : ℝ)) ^ 2 / (-1 : ℝ) + (Real.sqrt (n : ℝ)) ^ 2 / 1)

theorem harmonicOscillatorSecondOrderEnergy_def (n : ℕ) (b : ℝ) :
    harmonicOscillatorSecondOrderEnergy n b =
      (n : ℝ) +
        b ^ 2 / 2 * ((Real.sqrt (n + 1 : ℝ)) ^ 2 / (-1 : ℝ) + (Real.sqrt (n : ℝ)) ^ 2 / 1) := rfl

/-- Exact simplification `E_n(b) = n - b^2 / 2`: the second-order shift is uniform across all
harmonic-oscillator levels `n`, leaving energy-level spacings invariant to second order in `b`. -/
theorem harmonicOscillatorSecondOrderEnergy_eq (n : ℕ) (b : ℝ) :
    harmonicOscillatorSecondOrderEnergy n b = (n : ℝ) - b ^ 2 / 2 := by
  rw [harmonicOscillatorSecondOrderEnergy_def, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- Uniformity of spacing: `E_{n+1}(b) - E_n(b) = 1` for every `n : ℕ` and `b : ℝ`. -/
theorem harmonicOscillatorSecondOrderEnergy_spacing (n : ℕ) (b : ℝ) :
    harmonicOscillatorSecondOrderEnergy (n + 1) b -
      harmonicOscillatorSecondOrderEnergy n b = 1 := by
  rw [harmonicOscillatorSecondOrderEnergy_eq, harmonicOscillatorSecondOrderEnergy_eq]
  push_cast
  ring

end Papers.arxiv_2507_11696
