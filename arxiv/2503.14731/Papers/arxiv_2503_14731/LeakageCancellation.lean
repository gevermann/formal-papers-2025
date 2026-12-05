module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Chiaro, Yaxing Zhang, "Active Leakage
   Cancellation in Single Qubit Gates", arXiv:2503.14731, https://arxiv.org/abs/2503.14731, DOI:
   https://doi.org/10.1103/4kz9-w97h. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_14731.Defs
public import Papers.arxiv_2503_14731.PulseSpectra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Analysis of the Active Leakage Cancellation Drive (Appendix B, Part 1)

Formalizes the three-level Schrödinger leakage integral (`eq:c2`), DRAG integration by parts,
ideal two-level Bloch evolution (`eq:c1`, `eq:theta_t`), orthogonal basis reduction, symmetry and
phase fixing, and the main simultaneous leakage cancellation equations (`eq:condition_1`,
`eq:condition_2`, `eq:condition_1_final`, `eq:condition_2_final`, `main.tex:158-216`) of
Ben Chiaro and Yaxing Zhang, *"Active Leakage Cancellation in Single Qubit Gates"*
(`arXiv:2503.14731`, DOI: `10.1103/4kz9-w97h`).

## Main definitions

* `blochAngle`, `centeredBlochAngle`: Bloch rotation angles `θ(t)` and `θ̃(t)` (`eq:theta_t`,
  `main.tex:189, 191`).
* `idealC0`, `idealC1`, `idealC1Deriv`: ideal two-level `|0⟩`, `|1⟩` amplitudes and derivative
  (`eq:c1`, `main.tex:186-187`).
* `leakageIntegral`, `idealLeakageAmp`: integrated-by-parts state `|2⟩` leakage amplitude
  (`eq:c2`, `main.tex:178-179`).
* `mainCosIntegral`, `mainSinIntegral`, `alcCosIntegral`, `alcSinIntegral`: half-interval
  cancellation integrals (`eq:condition_1_final`, `eq:condition_2_final`, `main.tex:211-212`).

## Main results

* `qutrit_leakage_integral_eq`, `qutrit_leakage_ibp`, `qutrit_leakage_drag_alc_eq`: exact
  three-level Schrödinger integral equation and DRAG integration by parts (`eq:c2`,
  `main.tex:176-179`).
* `idealBlochUnitary_mulVec_zero`, `idealBlochUnitary_mulVec_one`, `hasDerivAt_idealC1`,
  `idealC1_plus_basis`, `idealC1_minus_basis`: exact two-level Rabi evolution and orthogonal basis
  amplitudes (`eq:c1`, `main.tex:186-195`).
* `idealLeakageAmp_forall_eq_zero_iff_conditions`: equivalence of computational-subspace leakage
  cancellation with the complex system (`eq:condition_1`, `eq:condition_2`, `main.tex:199-201`).
* `alc_phase_sin_eq_zero`: symmetry-forced reality and phase condition `sin φ_alc = 0`
  (`main.tex:203`).
* `leakage_cancellation_conditions_iff`: main equivalence with the two real half-interval
  equations (`eq:condition_1_final`, `eq:condition_2_final`, `main.tex:211-216`).
-/

public section

namespace Papers.arxiv_2503_14731

open Complex Matrix MeasureTheory Real
open scoped Matrix ComplexConjugate

/-! ### Definitions -/

/-- Time-dependent Bloch rotation angle `θ(t)` (`eq:theta_t`, `main.tex:189`). -/
noncomputable def blochAngle (F : ℝ → ℝ) (t_gate t : ℝ) : ℝ :=
  (π / (2 * t_gate)) * ∫ s in (-t_gate / 2)..t, F s

/-- Centered Bloch rotation angle `θ̃(t)` (`main.tex:191`). -/
noncomputable def centeredBlochAngle (F : ℝ → ℝ) (t_gate t : ℝ) : ℝ :=
  (π / (2 * t_gate)) * ∫ s in (0 : ℝ)..t, F s

/-- Ideal computational-subspace `|0⟩` amplitude `c₀(t)` (`main.tex:186-187`). -/
noncomputable def idealC0 (F : ℝ → ℝ) (t_gate : ℝ) (c₀ c₁ : ℂ) (t : ℝ) : ℂ :=
  c₀ * (Real.cos (blochAngle F t_gate t / 2) : ℂ) -
    I * c₁ * (Real.sin (blochAngle F t_gate t / 2) : ℂ)

/-- Ideal computational-subspace `|1⟩` amplitude `c₁(t)` (`eq:c1`, `main.tex:186-187`). -/
noncomputable def idealC1 (F : ℝ → ℝ) (t_gate : ℝ) (c₀ c₁ : ℂ) (t : ℝ) : ℂ :=
  c₁ * (Real.cos (blochAngle F t_gate t / 2) : ℂ) -
    I * c₀ * (Real.sin (blochAngle F t_gate t / 2) : ℂ)

/-- Exact time derivative `ċ₁(t)` of the ideal two-level `|1⟩` amplitude. -/
noncomputable def idealC1Deriv (F : ℝ → ℝ) (t_gate : ℝ) (c₀ c₁ : ℂ) (t : ℝ) : ℂ :=
  -I * ((π / (4 * t_gate) * F t : ℝ) : ℂ) * idealC0 F t_gate c₀ c₁ t

/-- Integrated-by-parts state `|2⟩` leakage amplitude functional (`eq:c2`, line 2,
`main.tex:178-179`). -/
noncomputable def leakageIntegral (F : ℝ → ℝ) (t_gate η A_main A_alc δ_alc φ_alc : ℝ)
    (c₁ c₁' : ℝ → ℂ) : ℂ :=
  -I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
    ∫ t in (-t_gate / 2)..(t_gate / 2),
      Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) *
        (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) * c₁' t -
          I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) * c₁ t)

/-- First-order state `|2⟩` leakage amplitude evaluated along the ideal computational-subspace
trajectory `(idealC0, idealC1)` (`main.tex:184-195`). -/
noncomputable def idealLeakageAmp (F : ℝ → ℝ) (t_gate η A_main A_alc δ_alc φ_alc : ℝ)
    (c₀ c₁ : ℂ) : ℂ :=
  leakageIntegral F t_gate η A_main A_alc δ_alc φ_alc
    (idealC1 F t_gate c₀ c₁) (idealC1Deriv F t_gate c₀ c₁)

/-- Main-drive cosine half-interval integral in Eq. (`eq:condition_1_final`, `main.tex:211`). -/
noncomputable def mainCosIntegral (F : ℝ → ℝ) (t_gate η : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(t_gate / 2),
    F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2) * Real.cos (2 * π * η * t)

/-- Main-drive sine half-interval integral in Eq. (`eq:condition_2_final`, `main.tex:212`). -/
noncomputable def mainSinIntegral (F : ℝ → ℝ) (t_gate η : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(t_gate / 2),
    F t ^ 2 * Real.sin (centeredBlochAngle F t_gate t / 2) * Real.sin (2 * π * η * t)

/-- ALC-drive cosine half-interval integral in Eq. (`eq:condition_1_final`, `main.tex:211`),
parametrized by the residual detuning `ε = η + δ_alc`. -/
noncomputable def alcCosIntegral (F : ℝ → ℝ) (t_gate ε : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(t_gate / 2),
    deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2) * Real.cos (2 * π * ε * t)

/-- ALC-drive sine half-interval integral in Eq. (`eq:condition_2_final`, `main.tex:212`),
parametrized by the residual detuning `ε = η + δ_alc`. -/
noncomputable def alcSinIntegral (F : ℝ → ℝ) (t_gate ε : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(t_gate / 2),
    deriv F t * Real.cos (centeredBlochAngle F t_gate t / 2) * Real.sin (2 * π * ε * t)

/-! ### Semantic equations for downstream modules -/

/-- Explicit integral formula for `centeredBlochAngle`. -/
theorem centeredBlochAngle_eq (F : ℝ → ℝ) (t_gate t : ℝ) :
    centeredBlochAngle F t_gate t = (π / (2 * t_gate)) * ∫ s in (0 : ℝ)..t, F s := by
  rfl

/-- Explicit integral formula for `mainCosIntegral`. -/
theorem mainCosIntegral_eq (F : ℝ → ℝ) (t_gate η : ℝ) :
    mainCosIntegral F t_gate η =
      ∫ t in (0 : ℝ)..(t_gate / 2),
        F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2) * Real.cos (2 * π * η * t) := by
  rfl

/-- Explicit integral formula for `mainSinIntegral`. -/
theorem mainSinIntegral_eq (F : ℝ → ℝ) (t_gate η : ℝ) :
    mainSinIntegral F t_gate η =
      ∫ t in (0 : ℝ)..(t_gate / 2),
        F t ^ 2 * Real.sin (centeredBlochAngle F t_gate t / 2) * Real.sin (2 * π * η * t) := by
  rfl

/-- Explicit integral formula for `alcCosIntegral`. -/
theorem alcCosIntegral_eq (F : ℝ → ℝ) (t_gate ε : ℝ) :
    alcCosIntegral F t_gate ε =
      ∫ t in (0 : ℝ)..(t_gate / 2),
        deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2) * Real.cos (2 * π * ε * t) := by
  rfl

/-- Explicit integral formula for `alcSinIntegral`. -/
theorem alcSinIntegral_eq (F : ℝ → ℝ) (t_gate ε : ℝ) :
    alcSinIntegral F t_gate ε =
      ∫ t in (0 : ℝ)..(t_gate / 2),
        deriv F t * Real.cos (centeredBlochAngle F t_gate t / 2) * Real.sin (2 * π * ε * t) := by
  rfl

/-! ### Part 1: Three-level Schrödinger equation and DRAG integration by parts (`eq:c2`) -/

/-- **Appendix B, Eq. (`eq:c2`, line 1, `main.tex:176-177`)**:
Exact integral representation of the final `|2⟩` leakage amplitude `c₂(t_gate / 2)` for any
three-level wavefunction solving the rotating-frame RWA Schrödinger equation with
`c₂(-t_gate / 2) = 0`. -/
theorem qutrit_leakage_integral_eq (t_gate η : ℝ) (Ω : ℝ → ℂ) (ψ : ℝ → Fin 3 → ℂ)
    (hinit : ψ (-t_gate / 2) 2 = 0)
    (hschr : ∀ t ∈ Set.uIcc (-t_gate / 2) (t_gate / 2),
      HasDerivAt (fun s ↦ ψ s 2) ((-2 * π * I) * (rwaHamiltonian 3 η Ω t *ᵥ ψ t) 2) t)
    (hint : IntervalIntegrable
      (fun t ↦ Complex.exp ((-2 * π * η * t : ℝ) * I) * conj (Ω t) * ψ t 1)
      volume (-t_gate / 2) (t_gate / 2)) :
    ψ (t_gate / 2) 2 =
      -I * (Real.sqrt 2 : ℂ) * (π : ℂ) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) * conj (Ω t) * ψ t 1 := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp ((-2 * π * η * t : ℝ) * I) * ψ t 2
  let g' : ℝ → ℂ := fun t ↦
    (-I * (Real.sqrt 2 : ℂ) * (π : ℂ)) *
      (Complex.exp ((-2 * π * η * t : ℝ) * I) * conj (Ω t) * ψ t 1)
  have hg : ∀ t ∈ Set.uIcc (-t_gate / 2) (t_gate / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ ((-2 * π * η * s : ℝ) : ℂ) * I)
        (((-2 * π * η : ℝ) : ℂ) * I) t := by
      have h1 : (fun s : ℝ ↦ ((-2 * π * η * s : ℝ) : ℂ) * I) =
          fun s : ℝ ↦ ((s : ℂ) * (((-2 * π * η : ℝ) : ℂ) * I)) := by
        funext s; push_cast; ring
      rw [h1]
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const (((-2 * π * η : ℝ) : ℂ) * I)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (((-2 * π * η * s : ℝ) : ℂ) * I))
        (Complex.exp (((-2 * π * η * t : ℝ) : ℂ) * I) * (((-2 * π * η : ℝ) : ℂ) * I)) t :=
      hlin.cexp
    have hprod := hexp.mul (hschr t ht)
    have hrhs : Complex.exp (((-2 * π * η * t : ℝ) : ℂ) * I) * (((-2 * π * η : ℝ) : ℂ) * I) *
        ψ t 2 + Complex.exp (((-2 * π * η * t : ℝ) : ℂ) * I) *
          ((-2 * π * I) * (rwaHamiltonian 3 η Ω t *ᵥ ψ t) 2) = g' t := by
      rw [rwaHamiltonian_mulVec_two]
      simp only [g']
      push_cast
      ring
    rwa [hrhs] at hprod
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hint.const_mul _)
  have hval : g (t_gate / 2) - g (-t_gate / 2) =
      Complex.exp ((-2 * π * η * (t_gate / 2) : ℝ) * I) * ψ (t_gate / 2) 2 := by
    simp [g, hinit]
  rw [hval] at hftc
  have hmul := congrArg (fun z : ℂ ↦ Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I) * z)
    hftc.symm
  have hcancel : Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I) *
      (Complex.exp ((-2 * π * η * (t_gate / 2) : ℝ) * I) * ψ (t_gate / 2) 2) =
      ψ (t_gate / 2) 2 := by
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : ((2 * π * η * (t_gate / 2) : ℝ) : ℂ) * I +
        ((-2 * π * η * (t_gate / 2) : ℝ) : ℂ) * I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [hcancel] at hmul
  rw [hmul]
  have hpull : Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I) *
      ∫ t in (-t_gate / 2)..(t_gate / 2), g' t =
      -I * (Real.sqrt 2 : ℂ) * (π : ℂ) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I) *
            (Complex.exp ((-2 * π * η * t : ℝ) * I) * conj (Ω t) * ψ t 1) := by
    simp only [g', intervalIntegral.integral_const_mul]
    ring
  rw [hpull]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

private lemma continuousOn_drag_alc_conj {F : ℝ → ℝ} {s : Set ℝ}
    (hF_cont : ContinuousOn F s) (hF'_cont : ContinuousOn (deriv F) s)
    (η A_main A_alc δ_alc φ_alc : ℝ) :
    ContinuousOn
      (fun t ↦ conj (mainDrive F A_main 1 (-η) 0 t + alcDrive F A_alc δ_alc φ_alc t)) s := by
  refine ContinuousOn.comp Complex.continuous_conj.continuousOn ?_ (Set.mapsTo_univ _ _)
  have hmain_cont : ContinuousOn (fun t ↦ mainDrive F A_main 1 (-η) 0 t) s := by
    have hfun : (fun t ↦ mainDrive F A_main 1 (-η) 0 t) =
        fun t ↦ (A_main : ℂ) * ((F t : ℂ) +
          I * ((1 / (2 * π * (-η)) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ)) *
          Complex.exp ((2 * π * 0 * t : ℝ) * I) :=
      funext fun t ↦ mainDrive_eq F A_main 1 (-η) 0 t
    rw [hfun]
    exact (continuousOn_const.mul
      ((Complex.continuous_ofReal.comp_continuousOn hF_cont).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF'_cont)))).mul
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp ((2 * π * 0 * t : ℝ) * I)).continuousOn
  have halc_cont : ContinuousOn (fun t ↦ alcDrive F A_alc δ_alc φ_alc t) s := by
    have hfun : (fun t ↦ alcDrive F A_alc δ_alc φ_alc t) =
        fun t ↦ I * (A_alc : ℂ) * ((1 / (2 * π * δ_alc) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
          Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I) :=
      funext fun t ↦ alcDrive_eq F A_alc δ_alc φ_alc t
    rw [hfun]
    exact (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hF'_cont)).mul
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I)).continuousOn
  exact hmain_cont.add halc_cont

/-- **Appendix B, Eq. (`eq:c2`, line 2, `main.tex:178-179`)**:
Exact integration by parts for the primary DRAG drive (`α = 1`, `Δ = -η`, `δ_main = 0`) together
with the ALC drive, assuming `F` vanishes at the pulse endpoints `±t_gate / 2`. -/
theorem qutrit_leakage_ibp (F : ℝ → ℝ) (t_gate η A_main A_alc δ_alc φ_alc : ℝ)
    (c₁ c₁' : ℝ → ℂ)
    (hη : η ≠ 0) (hδ : δ_alc ≠ 0)
    (hF_left : F (-t_gate / 2) = 0) (hF_right : F (t_gate / 2) = 0)
    (hF_diff : ∀ t ∈ Set.uIcc (-t_gate / 2) (t_gate / 2), HasDerivAt F (deriv F t) t)
    (hF'_cont : ContinuousOn (deriv F) (Set.uIcc (-t_gate / 2) (t_gate / 2)))
    (hc₁_diff : ∀ t ∈ Set.uIcc (-t_gate / 2) (t_gate / 2), HasDerivAt c₁ (c₁' t) t)
    (hc₁'_int : IntervalIntegrable c₁' volume (-t_gate / 2) (t_gate / 2)) :
    -I * (Real.sqrt 2 : ℂ) * (π : ℂ) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) *
            conj (mainDrive F A_main 1 (-η) 0 t + alcDrive F A_alc δ_alc φ_alc t) * c₁ t =
      leakageIntegral F t_gate η A_main A_alc δ_alc φ_alc c₁ c₁' := by
  let Ω : ℝ → ℂ := fun t ↦ mainDrive F A_main 1 (-η) 0 t + alcDrive F A_alc δ_alc φ_alc t
  have hF_cont : ContinuousOn F (Set.uIcc (-t_gate / 2) (t_gate / 2)) :=
    fun t ht ↦ (hF_diff t ht).continuousAt.continuousWithinAt
  have hc₁_cont : ContinuousOn c₁ (Set.uIcc (-t_gate / 2) (t_gate / 2)) :=
    fun t ht ↦ (hc₁_diff t ht).continuousAt.continuousWithinAt
  let E : ℝ → ℂ := fun t ↦ Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I)
  have hE_cont : Continuous E := by fun_prop
  have hE_deriv : ∀ t : ℝ, HasDerivAt E ((-2 * π * η * I) * E t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ ((2 * π * η * (t_gate / 2 - s) : ℝ) : ℂ) * I)
        (((-2 * π * η : ℝ) : ℂ) * I) t := by
      have h1 : (fun s : ℝ ↦ ((2 * π * η * (t_gate / 2 - s) : ℝ) : ℂ) * I) =
          fun s : ℝ ↦ (((2 * π * η * (t_gate / 2) : ℝ) : ℂ) * I) +
            (s : ℂ) * (((-2 * π * η : ℝ) : ℂ) * I) := by
        funext s; push_cast; ring
      rw [h1]
      have hderiv := ((hasDerivAt_id t).ofReal_comp.mul_const
        (((-2 * π * η : ℝ) : ℂ) * I)).const_add (((2 * π * η * (t_gate / 2) : ℝ) : ℂ) * I)
      simpa only [id_eq, Complex.ofReal_one, one_mul] using hderiv
    have hce := hlin.cexp
    convert hce using 1
    simp only [E]
    push_cast
    ring
  let u : ℝ → ℂ := fun t ↦ (I / (η : ℂ)) * E t * (F t : ℂ) * c₁ t
  let u' : ℝ → ℂ := fun t ↦
    E t * ((2 * π : ℂ) * (F t : ℂ) * c₁ t +
      (I / (η : ℂ)) * ((deriv F t : ℝ) : ℂ) * c₁ t +
      (I / (η : ℂ)) * (F t : ℂ) * c₁' t)
  have hu_deriv : ∀ t ∈ Set.uIcc (-t_gate / 2) (t_gate / 2), HasDerivAt u (u' t) t := by
    intro t ht
    have h1 := ((hE_deriv t).const_mul (I / (η : ℂ))).mul (hF_diff t ht).ofReal_comp
    have h2 := h1.mul (hc₁_diff t ht)
    have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
    have hval : ((I / (η : ℂ)) * ((-2 * π * η * I) * E t) * (F t : ℂ) +
        (I / (η : ℂ)) * E t * ((deriv F t : ℝ) : ℂ)) * c₁ t +
        (I / (η : ℂ)) * E t * (F t : ℂ) * c₁' t = u' t := by
      simp only [u']
      field_simp [hηc]
      linear_combination -2 * (π : ℂ) * E t * (F t : ℂ) * c₁ t * (η : ℂ) * Complex.I_sq
    simp only [Pi.mul_apply] at h2
    change HasDerivAt u _ t at h2
    rwa [hval] at h2
  have hu'_int : IntervalIntegrable u' volume (-t_gate / 2) (t_gate / 2) := by
    have h1 : IntervalIntegrable (fun t ↦ E t * ((2 * π : ℂ) * (F t : ℂ) * c₁ t))
        volume (-t_gate / 2) (t_gate / 2) :=
      (hE_cont.continuousOn.mul
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF_cont)).mul
          hc₁_cont)).intervalIntegrable
    have h2 : IntervalIntegrable
        (fun t ↦ E t * ((I / (η : ℂ)) * ((deriv F t : ℝ) : ℂ) * c₁ t))
        volume (-t_gate / 2) (t_gate / 2) :=
      (hE_cont.continuousOn.mul
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF'_cont)).mul
          hc₁_cont)).intervalIntegrable
    have h3 : IntervalIntegrable (fun t ↦ E t * ((I / (η : ℂ)) * (F t : ℂ) * c₁' t))
        volume (-t_gate / 2) (t_gate / 2) := by
      have hcont : ContinuousOn (fun t ↦ E t * ((I / (η : ℂ)) * (F t : ℂ)))
          (Set.uIcc (-t_gate / 2) (t_gate / 2)) :=
        hE_cont.continuousOn.mul
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF_cont))
      simpa [mul_assoc] using hc₁'_int.continuousOn_mul hcont
    have hsum := (h1.add h2).add h3
    refine hsum.congr fun t _ ↦ ?_
    simp only [u']
    ring
  have hibp_zero : ∫ t in (-t_gate / 2)..(t_gate / 2), u' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hu_deriv hu'_int]
    simp [u, hF_left, hF_right]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have hδc : (δ_alc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  have hpoint : ∀ t : ℝ,
      (2 * π : ℂ) * (E t * conj (Ω t) * c₁ t) -
        E t * (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) * c₁' t -
          I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) * c₁ t) =
      (A_main : ℂ) * u' t := by
    intro t
    have hΩ : conj (Ω t) =
        (A_main : ℂ) * ((F t : ℂ) + I * ((1 / (2 * π * η) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ)) -
          I * (A_alc : ℂ) * ((1 / (2 * π * δ_alc) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) := by
      simp only [Ω, mainDrive_eq, alcDrive_eq, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      have h0 : Complex.exp ((2 * π * (0 : ℝ) * t : ℝ) * I) = 1 := by simp
      have hconj_alc : conj (Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I)) =
          Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      rw [h0, map_one, hconj_alc]
      push_cast
      field_simp [hpi, hηc, hδc]
      ring
    rw [hΩ]
    simp only [u']
    push_cast
    field_simp [hpi, hηc, hδc]
    ring
  have hΩ_cont := continuousOn_drag_alc_conj hF_cont hF'_cont η A_main A_alc δ_alc φ_alc
  have hLHS_int : IntervalIntegrable (fun t ↦ (2 * π : ℂ) * (E t * conj (Ω t) * c₁ t))
      volume (-t_gate / 2) (t_gate / 2) :=
    (continuousOn_const.mul ((hE_cont.continuousOn.mul hΩ_cont).mul hc₁_cont)).intervalIntegrable
  have hRHS_int : IntervalIntegrable
      (fun t ↦ E t * (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) * c₁' t -
        I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
          Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) * c₁ t))
      volume (-t_gate / 2) (t_gate / 2) := by
    have hdiff := hLHS_int.sub (hu'_int.const_mul (A_main : ℂ))
    refine hdiff.congr fun t _ ↦ ?_
    rw [← hpoint t, sub_sub_cancel]
  have hint_eq : ∫ t in (-t_gate / 2)..(t_gate / 2), (2 * π : ℂ) * (E t * conj (Ω t) * c₁ t) =
      ∫ t in (-t_gate / 2)..(t_gate / 2),
        E t * (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) * c₁' t -
          I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) * c₁ t) := by
    have hsub : (∫ t in (-t_gate / 2)..(t_gate / 2), (2 * π : ℂ) * (E t * conj (Ω t) * c₁ t)) -
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          E t * (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) * c₁' t -
            I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
              Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) * c₁ t) = 0 := by
      rw [← intervalIntegral.integral_sub hLHS_int hRHS_int]
      have hcongr : ∫ t in (-t_gate / 2)..(t_gate / 2),
          ((2 * π : ℂ) * (E t * conj (Ω t) * c₁ t) -
            E t * (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) * c₁' t -
              I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
                Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) * c₁ t)) =
          ∫ t in (-t_gate / 2)..(t_gate / 2), (A_main : ℂ) * u' t :=
        intervalIntegral.integral_congr fun t _ ↦ hpoint t
      rw [hcongr, intervalIntegral.integral_const_mul, hibp_zero, mul_zero]
    exact sub_eq_zero.mp hsub
  rw [leakageIntegral]
  have hscale : -I * (Real.sqrt 2 : ℂ) * (π : ℂ) *
      ∫ t in (-t_gate / 2)..(t_gate / 2), E t * conj (Ω t) * c₁ t =
      -I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
        ∫ t in (-t_gate / 2)..(t_gate / 2), (2 * π : ℂ) * (E t * conj (Ω t) * c₁ t) := by
    rw [intervalIntegral.integral_const_mul]
    push_cast
    ring
  rw [hscale, hint_eq]

/-- Combined Eq. (`eq:c2`, `main.tex:176-179`): final `|2⟩` amplitude of a three-level qutrit
solution under primary DRAG + ALC drive equals `leakageIntegral`. -/
theorem qutrit_leakage_drag_alc_eq (F : ℝ → ℝ) (t_gate η A_main A_alc δ_alc φ_alc : ℝ)
    (ψ : ℝ → Fin 3 → ℂ) (c₁' : ℝ → ℂ)
    (hη : η ≠ 0) (hδ : δ_alc ≠ 0)
    (hF_left : F (-t_gate / 2) = 0) (hF_right : F (t_gate / 2) = 0)
    (hF_diff : ∀ t ∈ Set.uIcc (-t_gate / 2) (t_gate / 2), HasDerivAt F (deriv F t) t)
    (hF'_cont : ContinuousOn (deriv F) (Set.uIcc (-t_gate / 2) (t_gate / 2)))
    (hc₁_diff : ∀ t ∈ Set.uIcc (-t_gate / 2) (t_gate / 2), HasDerivAt (fun s ↦ ψ s 1) (c₁' t) t)
    (hc₁'_int : IntervalIntegrable c₁' volume (-t_gate / 2) (t_gate / 2))
    (hinit : ψ (-t_gate / 2) 2 = 0)
    (hschr : ∀ t ∈ Set.uIcc (-t_gate / 2) (t_gate / 2),
      HasDerivAt (fun s ↦ ψ s 2)
        ((-2 * π * I) *
          (rwaHamiltonian 3 η
            (fun s ↦ mainDrive F A_main 1 (-η) 0 s + alcDrive F A_alc δ_alc φ_alc s) t *ᵥ
            ψ t) 2) t) :
    ψ (t_gate / 2) 2 =
      leakageIntegral F t_gate η A_main A_alc δ_alc φ_alc (fun s ↦ ψ s 1) c₁' := by
  have hF_cont : ContinuousOn F (Set.uIcc (-t_gate / 2) (t_gate / 2)) :=
    fun t ht ↦ (hF_diff t ht).continuousAt.continuousWithinAt
  have hc₁_cont : ContinuousOn (fun s ↦ ψ s 1) (Set.uIcc (-t_gate / 2) (t_gate / 2)) :=
    fun t ht ↦ (hc₁_diff t ht).continuousAt.continuousWithinAt
  have hΩ_cont := continuousOn_drag_alc_conj hF_cont hF'_cont η A_main A_alc δ_alc φ_alc
  have hint : IntervalIntegrable
      (fun t ↦ Complex.exp ((-2 * π * η * t : ℝ) * I) *
        conj (mainDrive F A_main 1 (-η) 0 t + alcDrive F A_alc δ_alc φ_alc t) * ψ t 1)
      volume (-t_gate / 2) (t_gate / 2) :=
    (((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp ((-2 * π * η * t : ℝ) * I)).continuousOn.mul hΩ_cont).mul
      hc₁_cont).intervalIntegrable
  rw [qutrit_leakage_integral_eq t_gate η _ ψ hinit hschr hint]
  exact qutrit_leakage_ibp F t_gate η A_main A_alc δ_alc φ_alc (fun s ↦ ψ s 1) c₁'
    hη hδ hF_left hF_right hF_diff hF'_cont hc₁_diff hc₁'_int

/-! ### Part 2: Bloch rotation angle and ideal two-level evolution (`eq:c1`, `eq:theta_t`) -/

/-- For an even pulse `F(-s) = F(s)`, the centered rotation angle `θ̃(t)` is odd
(`main.tex:193`). -/
theorem centeredBlochAngle_neg {F : ℝ → ℝ} (hF_even : ∀ s, F (-s) = F s) (t_gate t : ℝ) :
    centeredBlochAngle F t_gate (-t) = -centeredBlochAngle F t_gate t := by
  unfold centeredBlochAngle
  have hsub : ∫ s in (0 : ℝ)..(-t), F s = -∫ s in (0 : ℝ)..t, F s := by
    have hcomp := intervalIntegral.integral_comp_neg (f := F) (a := (0 : ℝ)) (b := t)
    simp only [neg_zero, hF_even] at hcomp
    rw [intervalIntegral.integral_symm, ← hcomp]
  rw [hsub]
  ring

/-- Derivative of `blochAngle F t_gate`. -/
theorem hasDerivAt_blochAngle {F : ℝ → ℝ} (hF_cont : Continuous F) (t_gate t : ℝ) :
    HasDerivAt (blochAngle F t_gate) ((π / (2 * t_gate)) * F t) t := by
  unfold blochAngle
  have hftc : HasDerivAt (fun x ↦ ∫ s in (-t_gate / 2)..x, F s) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable (μ := volume) _ _)
      (hF_cont.stronglyMeasurableAtFilter volume (nhds t)) hF_cont.continuousAt
  exact hftc.const_mul (π / (2 * t_gate))

/-- Derivative of `centeredBlochAngle F t_gate`. -/
theorem hasDerivAt_centeredBlochAngle {F : ℝ → ℝ} (hF_cont : Continuous F) (t_gate t : ℝ) :
    HasDerivAt (centeredBlochAngle F t_gate) ((π / (2 * t_gate)) * F t) t := by
  unfold centeredBlochAngle
  have hftc : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, F s) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable (μ := volume) _ _)
      (hF_cont.stronglyMeasurableAtFilter volume (nhds t)) hF_cont.continuousAt
  exact hftc.const_mul (π / (2 * t_gate))

/-- `blochAngle F t_gate` is continuous whenever `F` is continuous. -/
@[fun_prop]
theorem continuous_blochAngle {F : ℝ → ℝ} (hF_cont : Continuous F) (t_gate : ℝ) :
    Continuous (blochAngle F t_gate) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_blochAngle hF_cont t_gate t).continuousAt

/-- `centeredBlochAngle F t_gate` is continuous whenever `F` is continuous. -/
@[fun_prop]
theorem continuous_centeredBlochAngle {F : ℝ → ℝ} (hF_cont : Continuous F) (t_gate : ℝ) :
    Continuous (centeredBlochAngle F t_gate) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_centeredBlochAngle hF_cont t_gate t).continuousAt

/-- For an even continuous pulse normalized so `∫_{-t_gate/2}^{t_gate/2} F = t_gate`,
`θ(t) = π / 4 + θ̃(t)` (`eq:theta_t`, `main.tex:189`). -/
theorem blochAngle_eq_pi_div_four_add_centered {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_cont : Continuous F) (hF_even : ∀ s, F (-s) = F s)
    (hF_area : ∫ s in (-t_gate / 2)..(t_gate / 2), F s = t_gate) (t : ℝ) :
    blochAngle F t_gate t = π / 4 + centeredBlochAngle F t_gate t := by
  have hhalf : ∫ s in (-t_gate / 2)..(0 : ℝ), F s = t_gate / 2 := by
    have hsym : ∫ s in (-t_gate / 2)..(0 : ℝ), F s = ∫ s in (0 : ℝ)..(t_gate / 2), F s := by
      have hcomp := intervalIntegral.integral_comp_neg (f := F) (a := (0 : ℝ)) (b := t_gate / 2)
      simp only [neg_zero, hF_even] at hcomp
      simpa [neg_div] using hcomp.symm
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (-t_gate / 2) 0)
      (hF_cont.intervalIntegrable (μ := volume) 0 (t_gate / 2))
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (μ := volume) (-t_gate / 2) 0)
    (hF_cont.intervalIntegrable (μ := volume) 0 t)
  unfold blochAngle centeredBlochAngle
  rw [← hsplit, hhalf]
  field_simp [ht_pos.ne']
  ring

/-- The rotation angle starts at `θ(-t_gate / 2) = 0` (`main.tex:193`). -/
@[simp]
theorem blochAngle_neg_half (F : ℝ → ℝ) (t_gate : ℝ) :
    blochAngle F t_gate (-t_gate / 2) = 0 := by
  simp [blochAngle]

/-- The rotation angle ends at `θ(t_gate / 2) = π / 2` for a normalized pulse (`main.tex:193`). -/
theorem blochAngle_pos_half {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_area : ∫ s in (-t_gate / 2)..(t_gate / 2), F s = t_gate) :
    blochAngle F t_gate (t_gate / 2) = π / 2 := by
  unfold blochAngle
  rw [hF_area]
  field_simp [ht_pos.ne']

/-- The centered rotation angle satisfies `θ̃(t_gate / 2) = π / 4` (`main.tex:193, 230`). -/
theorem centeredBlochAngle_pos_half {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_cont : Continuous F) (hF_even : ∀ s, F (-s) = F s)
    (hF_area : ∫ s in (-t_gate / 2)..(t_gate / 2), F s = t_gate) :
    centeredBlochAngle F t_gate (t_gate / 2) = π / 4 := by
  have h1 := blochAngle_eq_pi_div_four_add_centered ht_pos hF_cont hF_even hF_area (t_gate / 2)
  rw [blochAngle_pos_half ht_pos hF_area] at h1
  linarith

/-- For a nonnegative even normalized pulse, `|θ̃(t)| ≤ π / 4` on `[-t_gate / 2, t_gate / 2]`
(`main.tex:230`). -/
theorem abs_centeredBlochAngle_le_pi_div_four {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_cont : Continuous F) (hF_even : ∀ s, F (-s) = F s)
    (hF_nonneg : ∀ s, 0 ≤ F s)
    (hF_area : ∫ s in (-t_gate / 2)..(t_gate / 2), F s = t_gate)
    {t : ℝ} (ht : |t| ≤ t_gate / 2) :
    |centeredBlochAngle F t_gate t| ≤ π / 4 := by
  have hmono : ∀ a b : ℝ, a ≤ b →
      centeredBlochAngle F t_gate a ≤ centeredBlochAngle F t_gate b := by
    intro a b hab
    unfold centeredBlochAngle
    have hcoeff : 0 ≤ π / (2 * t_gate) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoeff
    have hdiff : (∫ s in (0 : ℝ)..b, F s) - (∫ s in (0 : ℝ)..a, F s) = ∫ s in a..b, F s := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (μ := volume) 0 a)
        (hF_cont.intervalIntegrable (μ := volume) a b)
      linarith
    have hnonneg : 0 ≤ ∫ s in a..b, F s :=
      intervalIntegral.integral_nonneg hab fun s _ ↦ hF_nonneg s
    linarith
  have hmax := centeredBlochAngle_pos_half ht_pos hF_cont hF_even hF_area
  have hmin : centeredBlochAngle F t_gate (-t_gate / 2) = -(π / 4) := by
    rw [show -t_gate / 2 = -(t_gate / 2) by ring, centeredBlochAngle_neg hF_even, hmax]
  rw [abs_le] at ht ⊢
  exact ⟨by linarith [hmono (-t_gate / 2) t (by linarith [ht.1])],
    by linarith [hmono t (t_gate / 2) ht.2]⟩

/-- Component `0` of `idealBlochUnitary (blochAngle F t_gate t) *ᵥ ![c₀, c₁]` is `idealC0`
(`main.tex:186-187`). -/
theorem idealBlochUnitary_mulVec_zero (F : ℝ → ℝ) (t_gate : ℝ) (c₀ c₁ : ℂ) (t : ℝ) :
    (idealBlochUnitary (blochAngle F t_gate t) *ᵥ ![c₀, c₁]) 0 = idealC0 F t_gate c₀ c₁ t := by
  rw [idealBlochUnitary_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_mulVec, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, pauliX_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, ↓reduceIte, zero_ne_one, idealC0]
  ring

/-- Component `1` of `idealBlochUnitary (blochAngle F t_gate t) *ᵥ ![c₀, c₁]` is `idealC1`
(`eq:c1`, `main.tex:186-187`). -/
theorem idealBlochUnitary_mulVec_one (F : ℝ → ℝ) (t_gate : ℝ) (c₀ c₁ : ℂ) (t : ℝ) :
    (idealBlochUnitary (blochAngle F t_gate t) *ᵥ ![c₀, c₁]) 1 = idealC1 F t_gate c₀ c₁ t := by
  rw [idealBlochUnitary_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_mulVec, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, pauliX_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, ↓reduceIte, one_ne_zero, idealC1]
  ring

/-- `idealC1` satisfies the ideal two-level Schrödinger equation
`ċ₁(t) = -i (π / (4 t_gate)) F(t) c₀(t)`. -/
theorem hasDerivAt_idealC1 {F : ℝ → ℝ} (hF_cont : Continuous F) (t_gate : ℝ) (c₀ c₁ : ℂ)
    (t : ℝ) :
    HasDerivAt (idealC1 F t_gate c₀ c₁) (idealC1Deriv F t_gate c₀ c₁ t) t := by
  have hθ : HasDerivAt (fun s ↦ blochAngle F t_gate s / 2) ((π / (4 * t_gate)) * F t) t := by
    have h1 := (hasDerivAt_blochAngle hF_cont t_gate t).div_const 2
    have hval : π / (2 * t_gate) * F t / 2 = π / (4 * t_gate) * F t := by ring
    rwa [hval] at h1
  have hcos : HasDerivAt (fun s ↦ (Real.cos (blochAngle F t_gate s / 2) : ℂ))
      ((-Real.sin (blochAngle F t_gate t / 2) * (π / (4 * t_gate) * F t) : ℝ) : ℂ) t :=
    hθ.cos.ofReal_comp
  have hsin : HasDerivAt (fun s ↦ (Real.sin (blochAngle F t_gate s / 2) : ℂ))
      ((Real.cos (blochAngle F t_gate t / 2) * (π / (4 * t_gate) * F t) : ℝ) : ℂ) t :=
    hθ.sin.ofReal_comp
  have hsub := (hcos.const_mul c₁).sub (hsin.const_mul (I * c₀))
  have hval : c₁ * ((-Real.sin (blochAngle F t_gate t / 2) * (π / (4 * t_gate) * F t) : ℝ) : ℂ) -
      I * c₀ * ((Real.cos (blochAngle F t_gate t / 2) * (π / (4 * t_gate) * F t) : ℝ) : ℂ) =
      idealC1Deriv F t_gate c₀ c₁ t := by
    unfold idealC1Deriv idealC0
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    set s := (Real.sin (blochAngle F t_gate t / 2) : ℂ)
    set c := (Real.cos (blochAngle F t_gate t / 2) : ℂ)
    set k := ((π / (4 * t_gate) : ℝ) : ℂ) * (F t : ℂ)
    linear_combination -c₁ * s * k * Complex.I_sq
  rwa [hval] at hsub

private lemma exp_neg_ofReal_mul_I (x : ℝ) :
    Complex.exp ((-x : ℝ) * I) = (Real.cos x : ℂ) - I * (Real.sin x : ℂ) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- For the initial state `(|1⟩ + |0⟩) / √2`, the ideal `|1⟩` amplitude is
`c₁(t) = (1 / √2) exp(-i θ(t) / 2)` (`main.tex:195`). -/
theorem idealC1_plus_basis (F : ℝ → ℝ) (t_gate t : ℝ) :
    idealC1 F t_gate ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((-(blochAngle F t_gate t / 2) : ℝ) * I) := by
  unfold idealC1
  rw [exp_neg_ofReal_mul_I]
  ring

/-- For the initial state `(|1⟩ - |0⟩) / √2`, the ideal `|1⟩` amplitude is
`c₁(t) = (1 / √2) exp(+i θ(t) / 2)` (`main.tex:195`). -/
theorem idealC1_minus_basis (F : ℝ → ℝ) (t_gate t : ℝ) :
    idealC1 F t_gate ((-(1 / Real.sqrt 2) : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((blochAngle F t_gate t / 2 : ℝ) * I) := by
  unfold idealC1
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- Exact derivative of `idealC1` on the `(|1⟩ + |0⟩) / √2` basis state. -/
theorem idealC1Deriv_plus_basis (F : ℝ → ℝ) (t_gate t : ℝ) :
    idealC1Deriv F t_gate ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t =
      -I * ((π / (4 * t_gate) * F t : ℝ) : ℂ) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((-(blochAngle F t_gate t / 2) : ℝ) * I)) := by
  unfold idealC1Deriv idealC0
  rw [exp_neg_ofReal_mul_I]
  ring

/-- Exact derivative of `idealC1` on the `(|1⟩ - |0⟩) / √2` basis state. -/
theorem idealC1Deriv_minus_basis (F : ℝ → ℝ) (t_gate t : ℝ) :
    idealC1Deriv F t_gate ((-(1 / Real.sqrt 2) : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t =
      I * ((π / (4 * t_gate) * F t : ℝ) : ℂ) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((blochAngle F t_gate t / 2 : ℝ) * I)) := by
  unfold idealC1Deriv idealC0
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-! ### Part 3: Basis reduction and complex cancellation conditions (`eq:condition_1`–`2`) -/

/-- Linearity of `idealLeakageAmp` in the initial computational state `(c₀, c₁)` expressed in the
orthogonal basis `(|1⟩ ± |0⟩) / √2` (`main.tex:195`). -/
theorem idealLeakageAmp_basis_decomp {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF'_cont : Continuous (deriv F)) (t_gate η A_main A_alc δ_alc φ_alc : ℝ) (c₀ c₁ : ℂ) :
    idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc c₀ c₁ =
      ((c₁ + c₀) / (Real.sqrt 2 : ℂ)) *
        idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) +
      ((c₁ - c₀) / (Real.sqrt 2 : ℂ)) *
        idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc
          ((-(1 / Real.sqrt 2) : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hsq2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  let α := (c₁ + c₀) / (Real.sqrt 2 : ℂ)
  let β := (c₁ - c₀) / (Real.sqrt 2 : ℂ)
  have hc0 : c₀ = α * ((1 / Real.sqrt 2 : ℝ) : ℂ) + β * ((-(1 / Real.sqrt 2) : ℝ) : ℂ) := by
    simp only [α, β]
    push_cast
    field_simp [hsq2]
    linear_combination c₀ * hsq2_sq
  have hc1 : c₁ = α * ((1 / Real.sqrt 2 : ℝ) : ℂ) + β * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [α, β]
    push_cast
    field_simp [hsq2]
    linear_combination c₁ * hsq2_sq
  have hθ_cont : Continuous (blochAngle F t_gate) := continuous_blochAngle hF_cont t_gate
  have hint : ∀ a b : ℂ, IntervalIntegrable
      (fun t ↦ Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) *
        (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) * idealC1Deriv F t_gate a b t -
          I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) * idealC1 F t_gate a b t))
      volume (-t_gate / 2) (t_gate / 2) := by
    intro a b
    have hc0_cont : Continuous (idealC0 F t_gate a b) := by unfold idealC0; fun_prop
    have hc1_cont : Continuous (idealC1 F t_gate a b) := by unfold idealC1; fun_prop
    have hc1'_cont : Continuous (idealC1Deriv F t_gate a b) := by unfold idealC1Deriv; fun_prop
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hpoint : ∀ t : ℝ,
      Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) *
        (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) * idealC1Deriv F t_gate c₀ c₁ t -
          I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) * idealC1 F t_gate c₀ c₁ t) =
      α * (Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) *
        (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) *
            idealC1Deriv F t_gate ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t -
          I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) *
            idealC1 F t_gate ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t)) +
      β * (Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) *
        (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) *
            idealC1Deriv F t_gate ((-(1 / Real.sqrt 2) : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t -
          I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) *
            idealC1 F t_gate ((-(1 / Real.sqrt 2) : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t)) := by
    intro t
    have h1 : idealC1 F t_gate c₀ c₁ t =
        α * idealC1 F t_gate ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t +
        β * idealC1 F t_gate ((-(1 / Real.sqrt 2) : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t := by
      unfold idealC1; rw [hc0, hc1]; ring
    have h2 : idealC1Deriv F t_gate c₀ c₁ t =
        α * idealC1Deriv F t_gate ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t +
        β * idealC1Deriv F t_gate ((-(1 / Real.sqrt 2) : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t := by
      unfold idealC1Deriv idealC0; rw [hc0, hc1]; ring
    rw [h1, h2]
    ring
  unfold idealLeakageAmp leakageIntegral
  rw [intervalIntegral.integral_congr (fun t _ ↦ hpoint t),
    intervalIntegral.integral_add ((hint _ _).const_mul α) ((hint _ _).const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Vanishing leakage for all computational initial states is equivalent to vanishing leakage on
the two orthogonal initial states `(|1⟩ ± |0⟩) / √2` (`main.tex:195`). -/
theorem idealLeakageAmp_forall_eq_zero_iff_basis {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF'_cont : Continuous (deriv F)) (t_gate η A_main A_alc δ_alc φ_alc : ℝ) :
    (∀ c₀ c₁ : ℂ, idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc c₀ c₁ = 0) ↔
      idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) = 0 ∧
      idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc
          ((-(1 / Real.sqrt 2) : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) = 0 := by
  constructor
  · intro h
    exact ⟨h _ _, h _ _⟩
  · rintro ⟨h1, h2⟩ c₀ c₁
    rw [idealLeakageAmp_basis_decomp hF_cont hF'_cont, h1, h2]
    ring

/-- **Appendix B, Eq. (`eq:condition_1`, `main.tex:199`)**:
Vanishing of the `(|1⟩ + |0⟩) / √2` leakage amplitude is equivalent to Eq. (`eq:condition_1`). -/
theorem idealLeakageAmp_plus_eq_zero_iff {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_cont : Continuous F) (hF'_cont : Continuous (deriv F)) (hF_even : ∀ s, F (-s) = F s)
    (hF_area : ∫ s in (-t_gate / 2)..(t_gate / 2), F s = t_gate)
    (η A_main A_alc δ_alc φ_alc : ℝ) :
    idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) = 0 ↔
      -((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) *
          ∫ t in (-t_gate / 2)..(t_gate / 2),
            Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
              Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) =
        I * ((A_alc / δ_alc : ℝ) : ℂ) *
          ∫ t in (-t_gate / 2)..(t_gate / 2),
            Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
              Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) := by
  have hθ_eq : ∀ t : ℝ, blochAngle F t_gate t = π / 4 + centeredBlochAngle F t_gate t :=
    blochAngle_eq_pi_div_four_add_centered ht_pos hF_cont hF_even hF_area
  have hTilde_cont : Continuous (centeredBlochAngle F t_gate) :=
    continuous_centeredBlochAngle hF_cont t_gate
  let P : ℂ := -I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
    Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I) *
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    Complex.exp ((-(π / 8) : ℝ) * I)
  have hP_ne : P ≠ 0 := by
    simp only [P]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · exact neg_ne_zero.mpr Complex.I_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact Complex.exp_ne_zero _
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact Complex.exp_ne_zero _
  let L_integrand : ℝ → ℂ := fun t ↦
    Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
      Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I)
  let R_integrand : ℝ → ℂ := fun t ↦
    Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
      Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I)
  have hL_int : IntervalIntegrable L_integrand volume (-t_gate / 2) (t_gate / 2) :=
    (by fun_prop : Continuous L_integrand).intervalIntegrable _ _
  have hR_int : IntervalIntegrable R_integrand volume (-t_gate / 2) (t_gate / 2) :=
    (by fun_prop : Continuous R_integrand).intervalIntegrable _ _
  have hfactor : idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      P * (-((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) *
          (∫ t in (-t_gate / 2)..(t_gate / 2), L_integrand t) -
        I * ((A_alc / δ_alc : ℝ) : ℂ) *
          (∫ t in (-t_gate / 2)..(t_gate / 2), R_integrand t)) := by
    unfold idealLeakageAmp leakageIntegral
    have hpt : ∀ t : ℝ,
        Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) *
          (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) *
              idealC1Deriv F t_gate ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t -
            I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
              Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) *
              idealC1 F t_gate ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) t) =
        (Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I) *
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((-(π / 8) : ℝ) * I)) *
        (-((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) * L_integrand t -
          I * ((A_alc / δ_alc : ℝ) : ℂ) * R_integrand t) := by
      intro t
      rw [idealC1_plus_basis, idealC1Deriv_plus_basis, hθ_eq t]
      have hexp1 : Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) =
          Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I) *
            Complex.exp ((-2 * π * η * t : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp ((-((π / 4 + centeredBlochAngle F t_gate t) / 2) : ℝ) * I) =
          Complex.exp ((-(π / 8) : ℝ) * I) *
            Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp3 : Complex.exp ((-2 * π * η * t : ℝ) * I) *
          Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) =
          Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp1, hexp2]
      simp only [L_integrand, R_integrand]
      rw [← hexp3]
      set e1 := Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I)
      set e2 := Complex.exp ((-2 * π * η * t : ℝ) * I)
      set e3 := Complex.exp ((-(π / 8) : ℝ) * I)
      set e4 := Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I)
      set e5 := Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I)
      push_cast
      linear_combination e1 * e2 * e3 * e4 * ((A_main : ℂ) / η) *
        ((π : ℂ) / (4 * t_gate)) * (F t : ℂ) ^ 2 * (1 / (Real.sqrt 2 : ℂ)) * Complex.I_sq
    rw [intervalIntegral.integral_congr (fun t _ ↦ hpt t), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hL_int.const_mul _) (hR_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [P]
    ring
  rw [hfactor, mul_eq_zero, or_iff_right hP_ne, sub_eq_zero]

/-- **Appendix B, Eq. (`eq:condition_2`, `main.tex:200`)**:
Vanishing of the `(|1⟩ - |0⟩) / √2` leakage amplitude is equivalent to Eq. (`eq:condition_2`). -/
theorem idealLeakageAmp_minus_eq_zero_iff {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_cont : Continuous F) (hF'_cont : Continuous (deriv F)) (hF_even : ∀ s, F (-s) = F s)
    (hF_area : ∫ s in (-t_gate / 2)..(t_gate / 2), F s = t_gate)
    (η A_main A_alc δ_alc φ_alc : ℝ) :
    idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc
        ((-(1 / Real.sqrt 2) : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) = 0 ↔
      ((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) *
          ∫ t in (-t_gate / 2)..(t_gate / 2),
            Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
              Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I) =
        I * ((A_alc / δ_alc : ℝ) : ℂ) *
          ∫ t in (-t_gate / 2)..(t_gate / 2),
            Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
              Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I) := by
  have hθ_eq : ∀ t : ℝ, blochAngle F t_gate t = π / 4 + centeredBlochAngle F t_gate t :=
    blochAngle_eq_pi_div_four_add_centered ht_pos hF_cont hF_even hF_area
  have hTilde_cont : Continuous (centeredBlochAngle F t_gate) :=
    continuous_centeredBlochAngle hF_cont t_gate
  let P : ℂ := -I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
    Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I) *
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    Complex.exp ((π / 8 : ℝ) * I)
  have hP_ne : P ≠ 0 := by
    simp only [P]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · exact neg_ne_zero.mpr Complex.I_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact Complex.exp_ne_zero _
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact Complex.exp_ne_zero _
  let L_integrand : ℝ → ℂ := fun t ↦
    Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
      Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I)
  let R_integrand : ℝ → ℂ := fun t ↦
    Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
      Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I)
  have hL_int : IntervalIntegrable L_integrand volume (-t_gate / 2) (t_gate / 2) :=
    (by fun_prop : Continuous L_integrand).intervalIntegrable _ _
  have hR_int : IntervalIntegrable R_integrand volume (-t_gate / 2) (t_gate / 2) :=
    (by fun_prop : Continuous R_integrand).intervalIntegrable _ _
  have hfactor : idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc
      ((-(1 / Real.sqrt 2) : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      P * (((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) *
          (∫ t in (-t_gate / 2)..(t_gate / 2), L_integrand t) -
        I * ((A_alc / δ_alc : ℝ) : ℂ) *
          (∫ t in (-t_gate / 2)..(t_gate / 2), R_integrand t)) := by
    unfold idealLeakageAmp leakageIntegral
    have hpt : ∀ t : ℝ,
        Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) *
          (-I * ((A_main / η : ℝ) : ℂ) * (F t : ℂ) *
              idealC1Deriv F t_gate ((-(1 / Real.sqrt 2) : ℝ) : ℂ)
                ((1 / Real.sqrt 2 : ℝ) : ℂ) t -
            I * ((A_alc / δ_alc : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
              Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) *
              idealC1 F t_gate ((-(1 / Real.sqrt 2) : ℝ) : ℂ)
                ((1 / Real.sqrt 2 : ℝ) : ℂ) t) =
        (Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I) *
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((π / 8 : ℝ) * I)) *
        (((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) * L_integrand t -
          I * ((A_alc / δ_alc : ℝ) : ℂ) * R_integrand t) := by
      intro t
      rw [idealC1_minus_basis, idealC1Deriv_minus_basis, hθ_eq t]
      have hexp1 : Complex.exp ((2 * π * η * (t_gate / 2 - t) : ℝ) * I) =
          Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I) *
            Complex.exp ((-2 * π * η * t : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp (((π / 4 + centeredBlochAngle F t_gate t) / 2 : ℝ) * I) =
          Complex.exp ((π / 8 : ℝ) * I) *
            Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp3 : Complex.exp ((-2 * π * η * t : ℝ) * I) *
          Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I) =
          Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp1, hexp2]
      simp only [L_integrand, R_integrand]
      rw [← hexp3]
      set e1 := Complex.exp ((2 * π * η * (t_gate / 2) : ℝ) * I)
      set e2 := Complex.exp ((-2 * π * η * t : ℝ) * I)
      set e3 := Complex.exp ((π / 8 : ℝ) * I)
      set e4 := Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I)
      set e5 := Complex.exp ((-2 * π * δ_alc * t - φ_alc : ℝ) * I)
      push_cast
      linear_combination -e1 * e2 * e3 * e4 * ((A_main : ℂ) / η) *
        ((π : ℂ) / (4 * t_gate)) * (F t : ℂ) ^ 2 * (1 / (Real.sqrt 2 : ℂ)) * Complex.I_sq
    rw [intervalIntegral.integral_congr (fun t _ ↦ hpt t), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hL_int.const_mul _) (hR_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [P]
    ring
  rw [hfactor, mul_eq_zero, or_iff_right hP_ne, sub_eq_zero]

/-- **Appendix B, Eqs. (`eq:condition_1`, `eq:condition_2`, `main.tex:195-202`)**:
Simultaneous cancellation of leakage for all computational-subspace initial states is equivalent to
the pair of complex integral equations (`eq:condition_1`) and (`eq:condition_2`). -/
theorem idealLeakageAmp_forall_eq_zero_iff_conditions {F : ℝ → ℝ} {t_gate : ℝ}
    (ht_pos : 0 < t_gate) (hF_cont : Continuous F) (hF'_cont : Continuous (deriv F))
    (hF_even : ∀ s, F (-s) = F s)
    (hF_area : ∫ s in (-t_gate / 2)..(t_gate / 2), F s = t_gate)
    (η A_main A_alc δ_alc φ_alc : ℝ) :
    (∀ c₀ c₁ : ℂ, idealLeakageAmp F t_gate η A_main A_alc δ_alc φ_alc c₀ c₁ = 0) ↔
      (-((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) *
          ∫ t in (-t_gate / 2)..(t_gate / 2),
            Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
              Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) =
        I * ((A_alc / δ_alc : ℝ) : ℂ) *
          ∫ t in (-t_gate / 2)..(t_gate / 2),
            Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
              Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I)) ∧
      (((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) *
          ∫ t in (-t_gate / 2)..(t_gate / 2),
            Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
              Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I) =
        I * ((A_alc / δ_alc : ℝ) : ℂ) *
          ∫ t in (-t_gate / 2)..(t_gate / 2),
            Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
              Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I)) := by
  rw [idealLeakageAmp_forall_eq_zero_iff_basis hF_cont hF'_cont,
    idealLeakageAmp_plus_eq_zero_iff ht_pos hF_cont hF'_cont hF_even hF_area,
    idealLeakageAmp_minus_eq_zero_iff ht_pos hF_cont hF'_cont hF_even hF_area]

/-! ### Part 4: Pulse symmetry, reality, phase fixing, and main cancellation equations -/

/-- The derivative of a differentiable even function is odd. -/
theorem deriv_odd_of_even {F : ℝ → ℝ} (hF_diff : Differentiable ℝ F) (hF_even : ∀ s, F (-s) = F s)
    (t : ℝ) :
    deriv F (-t) = -deriv F t := by
  have h1 : HasDerivAt (fun s ↦ F (-s)) (deriv F (-t) * (-1)) t :=
    (hF_diff (-t)).hasDerivAt.comp t (hasDerivAt_id t).neg
  have h2 : (fun s ↦ F (-s)) = F := funext hF_even
  rw [h2] at h1
  have heq := h1.unique (hF_diff t).hasDerivAt
  linarith

private lemma integral_symm_conj_eq_two_mul_re {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_symm : ∀ t, g (-t) = conj (g t)) (a : ℝ) :
    ∫ t in (-a)..a, g t = ((2 * ∫ t in (0 : ℝ)..a, (g t).re : ℝ) : ℂ) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-a) 0)
    (hg_cont.intervalIntegrable (μ := volume) 0 a)
  rw [← hsplit]
  have hleft : ∫ t in (-a)..(0 : ℝ), g t = ∫ t in (0 : ℝ)..a, conj (g t) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := a)
    simp only [neg_zero, hg_symm] at hcomp
    exact hcomp.symm
  have hconj_int : IntervalIntegrable (fun t ↦ conj (g t)) volume 0 a :=
    (Complex.continuous_conj.comp hg_cont).intervalIntegrable (μ := volume) 0 a
  rw [hleft, ← intervalIntegral.integral_add hconj_int
    (hg_cont.intervalIntegrable (μ := volume) 0 a)]
  have hpt : ∀ t : ℝ, conj (g t) + g t = ((2 * (g t).re : ℝ) : ℂ) := fun t ↦ by
    rw [add_comm, Complex.add_conj]
  rw [intervalIntegral.integral_congr (fun t _ ↦ hpt t)]
  have hcast : ∫ t in (0 : ℝ)..a, ((2 * (g t).re : ℝ) : ℂ) =
      ((∫ t in (0 : ℝ)..a, (2 * (g t).re : ℝ) : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hcast, intervalIntegral.integral_const_mul]

private lemma lhs_condition_1_real {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_even : ∀ s, F (-s) = F s) (t_gate η : ℝ) :
    ∫ t in (-t_gate / 2)..(t_gate / 2),
        Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
          Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) =
      ((2 * ∫ t in (0 : ℝ)..(t_gate / 2),
        F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 + 2 * π * η * t) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦
    Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
      Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I)
  have hTilde_cont : Continuous (centeredBlochAngle F t_gate) :=
    continuous_centeredBlochAngle hF_cont t_gate
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_symm : ∀ t, g (-t) = conj (g t) := by
    intro t
    simp only [g, hF_even t, centeredBlochAngle_neg hF_even, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj]
    congr 1
    · congr 1
      · congr 1
        simp only [Complex.conj_I]
        push_cast; ring
    · congr 1
      simp only [Complex.conj_I]
      push_cast; ring
  have hre : ∀ t, (g t).re =
      F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 + 2 * π * η * t) := by
    intro t
    have hcomb : g t = ((F t ^ 2 : ℝ) : ℂ) *
        Complex.exp ((-(centeredBlochAngle F t_gate t / 2 + 2 * π * η * t) : ℝ) * I) := by
      simp only [g]
      rw [mul_comm (Complex.exp _) ((F t ^ 2 : ℝ) : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hcomb, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  change ∫ t in (-t_gate / 2)..(t_gate / 2), g t = _
  have hsym := integral_symm_conj_eq_two_mul_re hg_cont hg_symm (t_gate / 2)
  rw [show -t_gate / 2 = -(t_gate / 2) by ring, hsym]
  simp_rw [hre]

private lemma lhs_condition_2_real {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_even : ∀ s, F (-s) = F s) (t_gate η : ℝ) :
    ∫ t in (-t_gate / 2)..(t_gate / 2),
        Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
          Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I) =
      ((2 * ∫ t in (0 : ℝ)..(t_gate / 2),
        F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 - 2 * π * η * t) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦
    Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
      Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I)
  have hTilde_cont : Continuous (centeredBlochAngle F t_gate) :=
    continuous_centeredBlochAngle hF_cont t_gate
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_symm : ∀ t, g (-t) = conj (g t) := by
    intro t
    simp only [g, hF_even t, centeredBlochAngle_neg hF_even, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj]
    congr 1
    · congr 1
      · congr 1
        simp only [Complex.conj_I]
        push_cast; ring
    · congr 1
      simp only [Complex.conj_I]
      push_cast; ring
  have hre : ∀ t, (g t).re =
      F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 - 2 * π * η * t) := by
    intro t
    have hcomb : g t = ((F t ^ 2 : ℝ) : ℂ) *
        Complex.exp (((centeredBlochAngle F t_gate t / 2 - 2 * π * η * t : ℝ)) * I) := by
      simp only [g]
      rw [mul_comm (Complex.exp _) ((F t ^ 2 : ℝ) : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hcomb, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  change ∫ t in (-t_gate / 2)..(t_gate / 2), g t = _
  have hsym := integral_symm_conj_eq_two_mul_re hg_cont hg_symm (t_gate / 2)
  rw [show -t_gate / 2 = -(t_gate / 2) by ring, hsym]
  simp_rw [hre]

private lemma rhs_condition_1_real {F : ℝ → ℝ} (hF_diff : Differentiable ℝ F)
    (hF'_cont : Continuous (deriv F)) (hF_even : ∀ s, F (-s) = F s) (t_gate ε : ℝ) :
    I * ∫ t in (-t_gate / 2)..(t_gate / 2),
        Complex.exp ((-2 * π * ε * t : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
          Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) =
      ((2 * ∫ t in (0 : ℝ)..(t_gate / 2),
        deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2 + 2 * π * ε * t) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦
    I * (Complex.exp ((-2 * π * ε * t : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
      Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I))
  have hTilde_cont : Continuous (centeredBlochAngle F t_gate) :=
    continuous_centeredBlochAngle hF_diff.continuous t_gate
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_symm : ∀ t, g (-t) = conj (g t) := by
    intro t
    simp only [g, deriv_odd_of_even hF_diff hF_even t, centeredBlochAngle_neg hF_even, map_mul,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj]
    have h1 : ((-2 * π * ε * -t : ℝ) : ℂ) * I = ((-2 * π * ε * t : ℝ) : ℂ) * -I := by
      push_cast; ring
    have h2 : ((-(-centeredBlochAngle F t_gate t / 2) : ℝ) : ℂ) * I =
        ((-(centeredBlochAngle F t_gate t / 2) : ℝ) : ℂ) * -I := by
      push_cast; ring
    rw [h1, h2, Complex.ofReal_neg]
    ring
  have hre : ∀ t, (g t).re =
      deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2 + 2 * π * ε * t) := by
    intro t
    have hcomb : g t = I * ((deriv F t : ℝ) : ℂ) *
        Complex.exp ((-(centeredBlochAngle F t_gate t / 2 + 2 * π * ε * t) : ℝ) * I) := by
      simp only [g]
      rw [mul_assoc I, mul_comm (Complex.exp _) ((deriv F t : ℝ) : ℂ),
        mul_assoc ((deriv F t : ℝ) : ℂ), ← Complex.exp_add]
      have harg : (((-2 * π * ε * t : ℝ) : ℂ) * I +
          ((-(centeredBlochAngle F t_gate t / 2) : ℝ) : ℂ) * I) =
          ((-(centeredBlochAngle F t_gate t / 2 + 2 * π * ε * t) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg]
    rw [hcomb, Complex.mul_re, Complex.mul_re, Complex.mul_im]
    simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hpull : I * ∫ t in (-t_gate / 2)..(t_gate / 2),
      Complex.exp ((-2 * π * ε * t : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
        Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) =
      ∫ t in (-t_gate / 2)..(t_gate / 2), g t := by
    rw [← intervalIntegral.integral_const_mul]
  rw [hpull]
  have hsym := integral_symm_conj_eq_two_mul_re hg_cont hg_symm (t_gate / 2)
  rw [show -t_gate / 2 = -(t_gate / 2) by ring, hsym]
  simp_rw [hre]

private lemma rhs_condition_2_real {F : ℝ → ℝ} (hF_diff : Differentiable ℝ F)
    (hF'_cont : Continuous (deriv F)) (hF_even : ∀ s, F (-s) = F s) (t_gate ε : ℝ) :
    I * ∫ t in (-t_gate / 2)..(t_gate / 2),
        Complex.exp ((-2 * π * ε * t : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
          Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I) =
      ((-2 * ∫ t in (0 : ℝ)..(t_gate / 2),
        deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2 - 2 * π * ε * t) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦
    I * (Complex.exp ((-2 * π * ε * t : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
      Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I))
  have hTilde_cont : Continuous (centeredBlochAngle F t_gate) :=
    continuous_centeredBlochAngle hF_diff.continuous t_gate
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_symm : ∀ t, g (-t) = conj (g t) := by
    intro t
    simp only [g, deriv_odd_of_even hF_diff hF_even t, centeredBlochAngle_neg hF_even, map_mul,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj]
    have h1 : ((-2 * π * ε * -t : ℝ) : ℂ) * I = ((-2 * π * ε * t : ℝ) : ℂ) * -I := by
      push_cast; ring
    have h2 : ((-centeredBlochAngle F t_gate t / 2 : ℝ) : ℂ) * I =
        ((centeredBlochAngle F t_gate t / 2 : ℝ) : ℂ) * -I := by
      push_cast; ring
    rw [h1, h2, Complex.ofReal_neg]
    ring
  have hre : ∀ t, (g t).re =
      -(deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2 - 2 * π * ε * t)) := by
    intro t
    have hcomb : g t = I * ((deriv F t : ℝ) : ℂ) *
        Complex.exp (((centeredBlochAngle F t_gate t / 2 - 2 * π * ε * t : ℝ)) * I) := by
      simp only [g]
      rw [mul_assoc I, mul_comm (Complex.exp _) ((deriv F t : ℝ) : ℂ),
        mul_assoc ((deriv F t : ℝ) : ℂ), ← Complex.exp_add]
      have harg : (((-2 * π * ε * t : ℝ) : ℂ) * I +
          ((centeredBlochAngle F t_gate t / 2 : ℝ) : ℂ) * I) =
          (((centeredBlochAngle F t_gate t / 2 - 2 * π * ε * t : ℝ)) : ℂ) * I := by
        push_cast; ring
      rw [harg]
    rw [hcomb, Complex.mul_re, Complex.mul_re, Complex.mul_im]
    simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hpull : I * ∫ t in (-t_gate / 2)..(t_gate / 2),
      Complex.exp ((-2 * π * ε * t : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
        Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I) =
      ∫ t in (-t_gate / 2)..(t_gate / 2), g t := by
    rw [← intervalIntegral.integral_const_mul]
  rw [hpull]
  have hsym := integral_symm_conj_eq_two_mul_re hg_cont hg_symm (t_gate / 2)
  rw [show -t_gate / 2 = -(t_gate / 2) by ring, hsym]
  simp only [hre, intervalIntegral.integral_neg]
  push_cast
  ring

/-- **Appendix B (`main.tex:203`)**:
For an even `C¹` pulse, if Eq. (`eq:condition_1`) is satisfied and the phase-stripped ALC
coefficient is nonzero, then `sin φ_alc = 0` (so `φ_alc ∈ π ℤ`; by `alcDrive_add_pi`, setting
`φ_alc = 0` is without loss of generality for signed real `A_alc`). -/
theorem alc_phase_sin_eq_zero {F : ℝ → ℝ} (hF_diff : Differentiable ℝ F)
    (hF'_cont : Continuous (deriv F)) (hF_even : ∀ s, F (-s) = F s)
    (t_gate η A_main A_alc δ_alc φ_alc : ℝ)
    (hcond1 : -((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
            Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) =
      I * ((A_alc / δ_alc : ℝ) : ℂ) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I))
    (hrhs_ne : (A_alc / δ_alc) *
      (∫ t in (0 : ℝ)..(t_gate / 2),
        deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2 + 2 * π * (η + δ_alc) * t)) ≠ 0) :
    Real.sin φ_alc = 0 := by
  have hpull_phi : ∫ t in (-t_gate / 2)..(t_gate / 2),
        Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
          Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) =
      Complex.exp ((-φ_alc : ℝ) * I) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((-2 * π * (η + δ_alc) * t : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : Complex.exp ((-2 * π * (η + δ_alc) * t - φ_alc : ℝ) * I) =
        Complex.exp ((-φ_alc : ℝ) * I) * Complex.exp ((-2 * π * (η + δ_alc) * t : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]
    ring
  rw [lhs_condition_1_real hF_diff.continuous hF_even, hpull_phi] at hcond1
  have hrhs_rew : I * ((A_alc / δ_alc : ℝ) : ℂ) *
      (Complex.exp ((-φ_alc : ℝ) * I) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((-2 * π * (η + δ_alc) * t : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I)) =
      Complex.exp ((-φ_alc : ℝ) * I) *
        (((A_alc / δ_alc : ℝ) : ℂ) *
          (I * ∫ t in (-t_gate / 2)..(t_gate / 2),
            Complex.exp ((-2 * π * (η + δ_alc) * t : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
              Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I))) := by ring
  rw [hrhs_rew, rhs_condition_1_real hF_diff hF'_cont hF_even] at hcond1
  have him := congrArg Complex.im hcond1
  simp only [Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
  have hprod : Real.sin φ_alc * ((A_alc / δ_alc) *
      ∫ t in (0 : ℝ)..(t_gate / 2),
        deriv F t *
          Real.sin (centeredBlochAngle F t_gate t / 2 + 2 * π * (η + δ_alc) * t)) = 0 := by
    linarith
  exact (mul_eq_zero.mp hprod).resolve_right hrhs_ne

/-- **Appendix B, Eqs. (B7)-(B8) (`main.tex:205-206`)**:
For `φ_alc = 0` and an even `C¹` normalized pulse, simultaneous leakage cancellation is equivalent
to the two real half-interval equations (`main.tex:205-206`). -/
theorem leakage_cancellation_half_interval_iff {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_diff : Differentiable ℝ F) (hF'_cont : Continuous (deriv F))
    (hF_even : ∀ s, F (-s) = F s)
    (hF_area : ∫ s in (-t_gate / 2)..(t_gate / 2), F s = t_gate)
    (η A_main A_alc δ_alc : ℝ) :
    (∀ c₀ c₁ : ℂ, idealLeakageAmp F t_gate η A_main A_alc δ_alc 0 c₀ c₁ = 0) ↔
      (-(π / (4 * t_gate)) * (A_main / η) *
          ∫ t in (0 : ℝ)..(t_gate / 2),
            F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 + 2 * π * η * t) =
        (A_alc / δ_alc) *
          ∫ t in (0 : ℝ)..(t_gate / 2),
            deriv F t *
              Real.sin (centeredBlochAngle F t_gate t / 2 + 2 * π * (η + δ_alc) * t)) ∧
      ((π / (4 * t_gate)) * (A_main / η) *
          ∫ t in (0 : ℝ)..(t_gate / 2),
            F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 - 2 * π * η * t) =
        -(A_alc / δ_alc) *
          ∫ t in (0 : ℝ)..(t_gate / 2),
            deriv F t *
              Real.sin (centeredBlochAngle F t_gate t / 2 - 2 * π * (η + δ_alc) * t)) := by
  rw [idealLeakageAmp_forall_eq_zero_iff_conditions ht_pos hF_diff.continuous hF'_cont hF_even
    hF_area]
  have h1 : (-((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
            Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I) =
      I * ((A_alc / δ_alc : ℝ) : ℂ) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((-2 * π * (η + δ_alc) * t - (0 : ℝ) : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((-(centeredBlochAngle F t_gate t / 2) : ℝ) * I)) ↔
      (-(π / (4 * t_gate)) * (A_main / η) *
          ∫ t in (0 : ℝ)..(t_gate / 2),
            F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 + 2 * π * η * t) =
        (A_alc / δ_alc) *
          ∫ t in (0 : ℝ)..(t_gate / 2),
            deriv F t *
              Real.sin (centeredBlochAngle F t_gate t / 2 + 2 * π * (η + δ_alc) * t)) := by
    simp only [sub_zero]
    rw [lhs_condition_1_real hF_diff.continuous hF_even,
      mul_comm I ((A_alc / δ_alc : ℝ) : ℂ), mul_assoc ((A_alc / δ_alc : ℝ) : ℂ),
      rhs_condition_1_real hF_diff hF'_cont hF_even]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
    constructor <;> intro h <;> linarith
  have h2 : (((π / (4 * t_gate) * (A_main / η) : ℝ) : ℂ) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((-2 * π * η * t : ℝ) * I) * ((F t ^ 2 : ℝ) : ℂ) *
            Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I) =
      I * ((A_alc / δ_alc : ℝ) : ℂ) *
        ∫ t in (-t_gate / 2)..(t_gate / 2),
          Complex.exp ((-2 * π * (η + δ_alc) * t - (0 : ℝ) : ℝ) * I) * ((deriv F t : ℝ) : ℂ) *
            Complex.exp ((centeredBlochAngle F t_gate t / 2 : ℝ) * I)) ↔
      ((π / (4 * t_gate)) * (A_main / η) *
          ∫ t in (0 : ℝ)..(t_gate / 2),
            F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 - 2 * π * η * t) =
        -(A_alc / δ_alc) *
          ∫ t in (0 : ℝ)..(t_gate / 2),
            deriv F t *
              Real.sin (centeredBlochAngle F t_gate t / 2 - 2 * π * (η + δ_alc) * t)) := by
    simp only [sub_zero]
    rw [lhs_condition_2_real hF_diff.continuous hF_even,
      mul_comm I ((A_alc / δ_alc : ℝ) : ℂ), mul_assoc ((A_alc / δ_alc : ℝ) : ℂ),
      rhs_condition_2_real hF_diff hF'_cont hF_even]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
    constructor <;> intro h <;> linarith
  exact and_congr h1 h2

/-- **Main Theorem of Appendix B, Eqs. (`eq:condition_1_final`, `eq:condition_2_final`,
`main.tex:211-216`)**:
For an even `C¹` normalized pulse and `φ_alc = 0`, simultaneous leakage cancellation for all
initial computational states is equivalent to the two real equations (`eq:condition_1_final`) and
(`eq:condition_2_final`). -/
theorem leakage_cancellation_conditions_iff {F : ℝ → ℝ} {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (hF_diff : Differentiable ℝ F) (hF'_cont : Continuous (deriv F))
    (hF_even : ∀ s, F (-s) = F s)
    (hF_area : ∫ s in (-t_gate / 2)..(t_gate / 2), F s = t_gate)
    (η A_main A_alc δ_alc : ℝ) :
    (∀ c₀ c₁ : ℂ, idealLeakageAmp F t_gate η A_main A_alc δ_alc 0 c₀ c₁ = 0) ↔
      (-(π / (4 * t_gate)) * (A_main / η) * mainCosIntegral F t_gate η =
        (A_alc / δ_alc) * alcCosIntegral F t_gate (η + δ_alc)) ∧
      ((π / (4 * t_gate)) * (A_main / η) * mainSinIntegral F t_gate η =
        (A_alc / δ_alc) * alcSinIntegral F t_gate (η + δ_alc)) := by
  rw [leakage_cancellation_half_interval_iff ht_pos hF_diff hF'_cont hF_even hF_area]
  have hF_cont : Continuous F := hF_diff.continuous
  have hTilde_cont : Continuous (centeredBlochAngle F t_gate) :=
    continuous_centeredBlochAngle hF_cont t_gate
  have hL_add : IntervalIntegrable
      (fun t ↦ F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 + 2 * π * η * t))
      volume 0 (t_gate / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hL_sub : IntervalIntegrable
      (fun t ↦ F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 - 2 * π * η * t))
      volume 0 (t_gate / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hR_add : IntervalIntegrable
      (fun t ↦ deriv F t *
        Real.sin (centeredBlochAngle F t_gate t / 2 + 2 * π * (η + δ_alc) * t))
      volume 0 (t_gate / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hR_sub : IntervalIntegrable
      (fun t ↦ deriv F t *
        Real.sin (centeredBlochAngle F t_gate t / 2 - 2 * π * (η + δ_alc) * t))
      volume 0 (t_gate / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hL1 : (∫ t in (0 : ℝ)..(t_gate / 2),
        F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 + 2 * π * η * t)) +
      (∫ t in (0 : ℝ)..(t_gate / 2),
        F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 - 2 * π * η * t)) =
      2 * mainCosIntegral F t_gate η := by
    rw [← intervalIntegral.integral_add hL_add hL_sub, mainCosIntegral,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.cos_add, Real.cos_sub]
    ring
  have hL2 : (∫ t in (0 : ℝ)..(t_gate / 2),
        F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 - 2 * π * η * t)) -
      (∫ t in (0 : ℝ)..(t_gate / 2),
        F t ^ 2 * Real.cos (centeredBlochAngle F t_gate t / 2 + 2 * π * η * t)) =
      2 * mainSinIntegral F t_gate η := by
    rw [← intervalIntegral.integral_sub hL_sub hL_add, mainSinIntegral,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hR1 : (∫ t in (0 : ℝ)..(t_gate / 2),
        deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2 + 2 * π * (η + δ_alc) * t)) +
      (∫ t in (0 : ℝ)..(t_gate / 2),
        deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2 - 2 * π * (η + δ_alc) * t)) =
      2 * alcCosIntegral F t_gate (η + δ_alc) := by
    rw [← intervalIntegral.integral_add hR_add hR_sub, alcCosIntegral,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.sin_add, Real.sin_sub]
    ring
  have hR2 : (∫ t in (0 : ℝ)..(t_gate / 2),
        deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2 + 2 * π * (η + δ_alc) * t)) -
      (∫ t in (0 : ℝ)..(t_gate / 2),
        deriv F t * Real.sin (centeredBlochAngle F t_gate t / 2 - 2 * π * (η + δ_alc) * t)) =
      2 * alcSinIntegral F t_gate (η + δ_alc) := by
    rw [← intervalIntegral.integral_sub hR_add hR_sub, alcSinIntegral,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.sin_add, Real.sin_sub]
    ring
  set C := π / (4 * t_gate) * (A_main / η)
  set D := A_alc / δ_alc
  constructor
  · rintro ⟨heq1, heq2⟩
    constructor
    · linear_combination (1 / 2) * heq1 - (1 / 2) * heq2 + (1 / 2) * C * hL1 + (1 / 2) * D * hR1
    · linear_combination (1 / 2) * heq1 + (1 / 2) * heq2 - (1 / 2) * C * hL2 + (1 / 2) * D * hR2
  · rintro ⟨hf1, hf2⟩
    constructor
    · linear_combination hf1 + hf2 - (1 / 2) * C * hL1 + (1 / 2) * C * hL2 -
        (1 / 2) * D * hR1 - (1 / 2) * D * hR2
    · linear_combination -hf1 + hf2 + (1 / 2) * C * hL1 + (1 / 2) * C * hL2 +
        (1 / 2) * D * hR1 - (1 / 2) * D * hR2

end Papers.arxiv_2503_14731
