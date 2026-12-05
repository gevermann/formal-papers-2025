module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avatar Tulsi, "Sandwich test for Quantum
   Phase Estimation", arXiv:2507.23716, https://arxiv.org/abs/2507.23716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2507_23716.Sprotis

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Single-Layer Sandwich Test and Finite-Sample Phase Estimation

This module formalizes the single-layer Sandwich test from Section II (`main.tex:101-138`) of
Avatar Tulsi, *"Sandwich test for Quantum Phase Estimation"* (`arXiv:2507.23716`), including its
generalization to arbitrary pairs of unitary operators (`main.tex:95`), the exact amplitude and
`sin ω_{a+b}` inversion identities (Eqs. `sandwichoperator`, `rthetadefined`, `sin_omega_ab`,
`theta_ab`), two-angle ambiguity resolution (`main.tex:132`), and a rigorous finite-sample
mean-squared-error bound demonstrating that `Θ(m s_min^{-6})` projective measurements suffice to
estimate `ω_{a+b}` to circular mean squared error at most `1 / m` (`main.tex:134-138`, Eq. `smin`).

## Main definitions

* `Papers.arxiv_2507_23716.sandwichOp`: general Sandwich operator `V₁ R_ψ^φ V₂`.
* `Papers.arxiv_2507_23716.sandwichPowOp`: power Sandwich operator `S = U^a R_ψ^φ U^b`.
* `Papers.arxiv_2507_23716.overlapMod`, `Papers.arxiv_2507_23716.overlapArg`:
  modulus `r_k = |⟨ψ | U^k | ψ⟩|` and principal argument `θ_k = arg ⟨ψ | U^k | ψ⟩`.
* `Papers.arxiv_2507_23716.sandwichAmp`, `Papers.arxiv_2507_23716.sandwichOmega`:
  amplitude `s_{ab} = |⟨ψ | S | ψ⟩|` and relative phase `ω_{a+b} = θ_a + θ_b - θ_{a+b} + φ`.
* `Papers.arxiv_2507_23716.sinOmegaFormula`, `Papers.arxiv_2507_23716.clampedSinOmega`:
  the empirical `sin ω_{a+b}` inversion formula and its `[-1, 1]`-clamped estimator.
* `Papers.arxiv_2507_23716.twoAnglePhaseEst`: two-angle circular phase estimator using
  `φ₁ = π / 4` and `φ₂ = 3 π / 4`.

## Main results

* `Papers.arxiv_2507_23716.inner_sandwichOp` and `Papers.arxiv_2507_23716.inner_sandwichPowOp`:
  exact amplitude expansion (`main.tex:95, 118`).
* `Papers.arxiv_2507_23716.sandwichAmp_eq_sqrt`: exact modulus identity (`main.tex:121`).
* `Papers.arxiv_2507_23716.sin_sandwichOmega_eq`: exact `sin ω_{a+b}` formula (`main.tex:126`).
* `Papers.arxiv_2507_23716.exp_I_phase_diff_unique_of_two_angles`: two values of `φ` with
  `sin(φ₂ - φ₁) ≠ 0` resolve the `sin ω` ambiguity (`main.tex:132`).
* `Papers.arxiv_2507_23716.clampedSinOmega_sq_error_le`,
  `Papers.arxiv_2507_23716.bernoulli_sampleMean_mse_le`, and
  `Papers.arxiv_2507_23716.twoAnglePhaseEst_mse_le`:
  `Θ(m s_min^{-6})` projective measurements achieve MSE `≤ 1 / m` (`main.tex:136-138`).
-/

public section

namespace Papers.arxiv_2507_23716

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

/-! ### General and Power Sandwich Operators -/

section SandwichOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The general two-unitary Sandwich operator `V₁ R_ψ^φ V₂` (`main.tex:95`). -/
noncomputable def sandwichOp (V₁ V₂ : H ≃ₗᵢ[ℂ] H) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    H ≃ₗᵢ[ℂ] H :=
  V₂.trans ((sprotisOp ψ hψ φ).trans V₁)

/-- Composition characterization of `sandwichOp`:
`sandwichOp V₁ V₂ ψ hψ φ = V₂.trans (R_ψ^φ.trans V₁)`. -/
theorem sandwichOp_eq_trans (V₁ V₂ : H ≃ₗᵢ[ℂ] H) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    sandwichOp V₁ V₂ ψ hψ φ = V₂.trans ((sprotisOp ψ hψ φ).trans V₁) := by
  rfl

/-- Action of the general Sandwich operator: `(V₁ R_ψ^φ V₂) v = V₁ (R_ψ^φ (V₂ v))`. -/
theorem sandwichOp_apply (V₁ V₂ : H ≃ₗᵢ[ℂ] H) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) (v : H) :
    sandwichOp V₁ V₂ ψ hψ φ v = V₁ (sprotisOp ψ hψ φ (V₂ v)) := by
  rfl

/-- Exact inner product of the general Sandwich operator (`main.tex:95, 118`):
`⟨ψ | V₁ R_ψ^φ V₂ | ψ⟩ = ⟨ψ | V₁ V₂ | ψ⟩ + Φ(φ) ⟨ψ | V₁ | ψ⟩ ⟨ψ | V₂ | ψ⟩`. -/
theorem inner_sandwichOp (V₁ V₂ : H ≃ₗᵢ[ℂ] H) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    ⟪ψ, sandwichOp V₁ V₂ ψ hψ φ ψ⟫_ℂ =
      ⟪ψ, V₁ (V₂ ψ)⟫_ℂ + sprotisPhase φ * ⟪ψ, V₁ ψ⟫_ℂ * ⟪ψ, V₂ ψ⟫_ℂ := by
  rw [sandwichOp_apply, sprotisOp_apply, map_add, map_smul, map_smul, inner_add_right,
    inner_smul_right, inner_smul_right]
  ring

/-- The power Sandwich operator `S = U^a R_ψ^φ U^b` (`main.tex:105`, Eq. `sandwichoperator`). -/
noncomputable def sandwichPowOp (U : H ≃ₗᵢ[ℂ] H) (a b : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    H ≃ₗᵢ[ℂ] H :=
  sandwichOp (U ^ a) (U ^ b) ψ hψ φ

/-- Action of `S = U^a R_ψ^φ U^b`:
`(sandwichPowOp U a b ψ hψ φ) v = (U ^ a) (R_ψ^φ ((U ^ b) v))`. -/
theorem sandwichPowOp_apply (U : H ≃ₗᵢ[ℂ] H) (a b : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) (v : H) :
    sandwichPowOp U a b ψ hψ φ v = (U ^ a) (sprotisOp ψ hψ φ ((U ^ b) v)) := by
  rfl

/-- Exact inner product of `S = U^a R_ψ^φ U^b` (`main.tex:118`):
`⟨ψ | U^a R_ψ^φ U^b | ψ⟩ = ⟨ψ | U^{a+b} | ψ⟩ + Φ(φ) ⟨ψ | U^a | ψ⟩ ⟨ψ | U^b | ψ⟩`. -/
theorem inner_sandwichPowOp (U : H ≃ₗᵢ[ℂ] H) (a b : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    ⟪ψ, sandwichPowOp U a b ψ hψ φ ψ⟫_ℂ =
      ⟪ψ, (U ^ (a + b)) ψ⟫_ℂ +
        sprotisPhase φ * ⟪ψ, (U ^ a) ψ⟫_ℂ * ⟪ψ, (U ^ b) ψ⟫_ℂ := by
  rw [sandwichPowOp, inner_sandwichOp, pow_add]
  rfl

/-- Modulus `r_k = |⟨ψ | U^k | ψ⟩|` (`main.tex:109-111, 142`). -/
noncomputable def overlapMod (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (k : ℕ) : ℝ :=
  ‖⟪ψ, (U ^ k) ψ⟫_ℂ‖

/-- Principal argument `θ_k = arg ⟨ψ | U^k | ψ⟩` (`main.tex:109-111, 142, 160`). -/
noncomputable def overlapArg (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (k : ℕ) : ℝ :=
  Complex.arg ⟪ψ, (U ^ k) ψ⟫_ℂ

/-- Nonnegativity of `r_k`. -/
theorem overlapMod_nonneg (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (k : ℕ) : 0 ≤ overlapMod U ψ k :=
  norm_nonneg _

/-- For a unit state `ψ`, `r_k ≤ 1`. -/
theorem overlapMod_le_one (U : H ≃ₗᵢ[ℂ] H) {ψ : H} (hψ : ‖ψ‖ = 1) (k : ℕ) :
    overlapMod U ψ k ≤ 1 := by
  calc
    overlapMod U ψ k = ‖⟪ψ, (U ^ k) ψ⟫_ℂ‖ := rfl
    _ ≤ ‖ψ‖ * ‖(U ^ k) ψ‖ := norm_inner_le_norm ψ ((U ^ k) ψ)
    _ = 1 := by rw [(U ^ k).norm_map, hψ, mul_one]

/-- At `k = 0`, `r_0 = 1` for any unit state `ψ`. -/
theorem overlapMod_zero (U : H ≃ₗᵢ[ℂ] H) {ψ : H} (hψ : ‖ψ‖ = 1) :
    overlapMod U ψ 0 = 1 := by
  simp [overlapMod, inner_self_eq_norm_sq_to_K, hψ]

/-- At `k = 0`, `θ_0 = 0` for any unit state `ψ`. -/
theorem overlapArg_zero (U : H ≃ₗᵢ[ℂ] H) {ψ : H} (hψ : ‖ψ‖ = 1) :
    overlapArg U ψ 0 = 0 := by
  simp [overlapArg, inner_self_eq_norm_sq_to_K, hψ]

/-- Polar decomposition `r_k exp(i θ_k) = ⟨ψ | U^k | ψ⟩` (`main.tex:109-111, 142`). -/
theorem overlapMod_mul_exp_arg (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (k : ℕ) :
    (overlapMod U ψ k : ℂ) * Complex.exp (Complex.I * (overlapArg U ψ k : ℂ)) =
      ⟪ψ, (U ^ k) ψ⟫_ℂ := by
  simpa only [overlapMod, overlapArg, mul_comm Complex.I] using
    Complex.norm_mul_exp_arg_mul_I ⟪ψ, (U ^ k) ψ⟫_ℂ

/-- The Sandwich amplitude `s_{ab} = |⟨ψ | S | ψ⟩|` (`main.tex:112`, Eq. `rthetadefined`). -/
noncomputable def sandwichAmp (U : H ≃ₗᵢ[ℂ] H) (a b : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) : ℝ :=
  ‖⟪ψ, sandwichPowOp U a b ψ hψ φ ψ⟫_ℂ‖

/-- The relative phase `ω_{a+b} = θ_a + θ_b - θ_{a+b} + φ` (`main.tex:130`, Eq. `theta_ab`). -/
def sandwichOmega (θa θb θab φ : ℝ) : ℝ :=
  θa + θb - θab + φ

/-- Explicit linear relation for `sandwichOmega`: `ω_{a+b} - φ = θ_a + θ_b - θ_{a+b}`
(`main.tex:130`). -/
theorem sandwichOmega_sub_phi (θa θb θab φ : ℝ) :
    sandwichOmega θa θb θab φ - φ = θa + θb - θab := by
  simp only [sandwichOmega]; ring

/-- Rearrangement reproducing Eq. `theta_ab` (`main.tex:130`):
`θ_{a+b} = θ_a + θ_b - ω_{a+b} + φ`. -/
theorem theta_add_eq_of_sandwichOmega (θa θb θab φ : ℝ) :
    θab = θa + θb - sandwichOmega θa θb θab φ + φ := by
  simp only [sandwichOmega]
  ring

/-! ### Polar Modulus Identity and `sin ω_{a+b}` Inversion -/

/-- Pure complex-number Sandwich squared-modulus identity (`main.tex:119-122`):
`|r_{ab} e^{i θ_{ab}} + Φ(φ) r_a r_b e^{i(θ_a + θ_b)}|² =
 r_{ab}² + 4 r_a² r_b² sin² φ - 4 r_{ab} r_a r_b sin φ sin(θ_a + θ_b - θ_{ab} + φ)`. -/
theorem norm_sq_sandwich_polar (ra rb rab θa θb θab φ : ℝ) :
    ‖(rab : ℂ) * Complex.exp (Complex.I * (θab : ℂ)) +
        sprotisPhase φ * ((ra : ℂ) * Complex.exp (Complex.I * (θa : ℂ))) *
          ((rb : ℂ) * Complex.exp (Complex.I * (θb : ℂ)))‖ ^ 2 =
      rab ^ 2 + 4 * ra ^ 2 * rb ^ 2 * Real.sin φ ^ 2 -
        4 * rab * ra * rb * Real.sin φ * Real.sin (sandwichOmega θa θb θab φ) := by
  set ω : ℝ := sandwichOmega θa θb θab φ
  have hfactor :
      (rab : ℂ) * Complex.exp (Complex.I * (θab : ℂ)) +
          sprotisPhase φ * ((ra : ℂ) * Complex.exp (Complex.I * (θa : ℂ))) *
            ((rb : ℂ) * Complex.exp (Complex.I * (θb : ℂ))) =
        Complex.exp (Complex.I * (θab : ℂ)) *
          ((rab : ℂ) +
            (2 * (ra : ℂ) * (rb : ℂ) * (Real.sin φ : ℂ)) *
              (Complex.I * Complex.exp (Complex.I * (ω : ℂ)))) := by
    rw [sprotisPhase_eq_two_sin_mul_exp]
    have hpi : Complex.exp (Complex.I * ((φ + Real.pi / 2 : ℝ) : ℂ)) =
        Complex.I * Complex.exp (Complex.I * (φ : ℂ)) := by
      push_cast
      rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi / 2 : ℂ),
        Complex.exp_pi_div_two_mul_I]
      ring
    rw [hpi]
    have hexp :
        Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (θa : ℂ)) *
          Complex.exp (Complex.I * (θb : ℂ)) =
        Complex.exp (Complex.I * (θab : ℂ)) * Complex.exp (Complex.I * (ω : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [ω, sandwichOmega]
      push_cast
      ring
    calc
      (rab : ℂ) * Complex.exp (Complex.I * (θab : ℂ)) +
          2 * (Real.sin φ : ℂ) * (Complex.I * Complex.exp (Complex.I * (φ : ℂ))) *
            ((ra : ℂ) * Complex.exp (Complex.I * (θa : ℂ))) *
            ((rb : ℂ) * Complex.exp (Complex.I * (θb : ℂ)))
        = (rab : ℂ) * Complex.exp (Complex.I * (θab : ℂ)) +
            (2 * (ra : ℂ) * (rb : ℂ) * (Real.sin φ : ℂ)) * Complex.I *
              (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (θa : ℂ)) *
                Complex.exp (Complex.I * (θb : ℂ))) := by ring
      _ = (rab : ℂ) * Complex.exp (Complex.I * (θab : ℂ)) +
            (2 * (ra : ℂ) * (rb : ℂ) * (Real.sin φ : ℂ)) * Complex.I *
              (Complex.exp (Complex.I * (θab : ℂ)) * Complex.exp (Complex.I * (ω : ℂ))) := by
        rw [hexp]
      _ = Complex.exp (Complex.I * (θab : ℂ)) *
            ((rab : ℂ) +
              (2 * (ra : ℂ) * (rb : ℂ) * (Real.sin φ : ℂ)) *
                (Complex.I * Complex.exp (Complex.I * (ω : ℂ)))) := by ring
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have heuler : Complex.I * Complex.exp (Complex.I * (ω : ℂ)) =
      ((-Real.sin ω : ℝ) : ℂ) + ((Real.cos ω : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (ω : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.ofReal_neg]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [heuler]
  set z : ℂ :=
    ((rab - 2 * ra * rb * Real.sin φ * Real.sin ω : ℝ) : ℂ) +
      ((2 * ra * rb * Real.sin φ * Real.cos ω : ℝ) : ℂ) * Complex.I
  have hz :
      (rab : ℂ) +
          (2 * (ra : ℂ) * (rb : ℂ) * (Real.sin φ : ℂ)) *
            (((-Real.sin ω : ℝ) : ℂ) + ((Real.cos ω : ℝ) : ℂ) * Complex.I) = z := by
    simp only [z]
    push_cast
    ring
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : z.re = rab - 2 * ra * rb * Real.sin φ * Real.sin ω := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : z.im = 2 * ra * rb * Real.sin φ * Real.cos ω := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre, him]
  have hsc := Real.sin_sq_add_cos_sq ω
  calc
    (rab - 2 * ra * rb * Real.sin φ * Real.sin ω) *
        (rab - 2 * ra * rb * Real.sin φ * Real.sin ω) +
      2 * ra * rb * Real.sin φ * Real.cos ω * (2 * ra * rb * Real.sin φ * Real.cos ω)
      = rab ^ 2 + 4 * ra ^ 2 * rb ^ 2 * Real.sin φ ^ 2 * (Real.sin ω ^ 2 + Real.cos ω ^ 2) -
          4 * rab * ra * rb * Real.sin φ * Real.sin ω := by ring
    _ = rab ^ 2 + 4 * ra ^ 2 * rb ^ 2 * Real.sin φ ^ 2 -
          4 * rab * ra * rb * Real.sin φ * Real.sin ω := by rw [hsc]; ring

/-- Nonnegativity of `sandwichAmp`. -/
theorem sandwichAmp_nonneg (U : H ≃ₗᵢ[ℂ] H) (a b : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    0 ≤ sandwichAmp U a b ψ hψ φ :=
  norm_nonneg _

/-- Squared-modulus identity for the Sandwich operator `S = U^a R_ψ^φ U^b` (`main.tex:121`). -/
theorem sandwichAmp_sq_eq (U : H ≃ₗᵢ[ℂ] H) (a b : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    sandwichAmp U a b ψ hψ φ ^ 2 =
      overlapMod U ψ (a + b) ^ 2 +
        4 * overlapMod U ψ a ^ 2 * overlapMod U ψ b ^ 2 * Real.sin φ ^ 2 -
        4 * overlapMod U ψ (a + b) * overlapMod U ψ a * overlapMod U ψ b * Real.sin φ *
          Real.sin (sandwichOmega (overlapArg U ψ a) (overlapArg U ψ b)
            (overlapArg U ψ (a + b)) φ) := by
  unfold sandwichAmp
  rw [inner_sandwichPowOp, ← overlapMod_mul_exp_arg U ψ (a + b),
    ← overlapMod_mul_exp_arg U ψ a, ← overlapMod_mul_exp_arg U ψ b]
  exact norm_sq_sandwich_polar _ _ _ _ _ _ φ

/-- Square-root Sandwich amplitude identity (`main.tex:121`):
`s_{ab} = √(r_{a+b}² + 4 r_a² r_b² sin² φ - 4 r_{a+b} r_a r_b sin φ sin ω_{a+b})`. -/
theorem sandwichAmp_eq_sqrt (U : H ≃ₗᵢ[ℂ] H) (a b : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    sandwichAmp U a b ψ hψ φ =
      Real.sqrt
        (overlapMod U ψ (a + b) ^ 2 +
          4 * overlapMod U ψ a ^ 2 * overlapMod U ψ b ^ 2 * Real.sin φ ^ 2 -
          4 * overlapMod U ψ (a + b) * overlapMod U ψ a * overlapMod U ψ b * Real.sin φ *
            Real.sin (sandwichOmega (overlapArg U ψ a) (overlapArg U ψ b)
              (overlapArg U ψ (a + b)) φ)) := by
  rw [← sandwichAmp_sq_eq U a b ψ hψ φ, Real.sqrt_sq (sandwichAmp_nonneg U a b ψ hψ φ)]

/-- Exact `sin ω_{a+b}` inversion formula (`main.tex:126`, Eq. `sin_omega_ab`):
`sin ω_{a+b} = (4 r_a² r_b² sin² φ + r_{a+b}² - s_{ab}²) / (4 r_{a+b} r_a r_b sin φ)`. -/
theorem sin_sandwichOmega_eq (U : H ≃ₗᵢ[ℂ] H) (a b : ℕ) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ)
    (ha : overlapMod U ψ a ≠ 0) (hb : overlapMod U ψ b ≠ 0)
    (hab : overlapMod U ψ (a + b) ≠ 0) (hφ : Real.sin φ ≠ 0) :
    Real.sin (sandwichOmega (overlapArg U ψ a) (overlapArg U ψ b)
        (overlapArg U ψ (a + b)) φ) =
      (4 * overlapMod U ψ a ^ 2 * overlapMod U ψ b ^ 2 * Real.sin φ ^ 2 +
          overlapMod U ψ (a + b) ^ 2 - sandwichAmp U a b ψ hψ φ ^ 2) /
        (4 * overlapMod U ψ (a + b) * overlapMod U ψ a * overlapMod U ψ b * Real.sin φ) := by
  have hsq := sandwichAmp_sq_eq U a b ψ hψ φ
  have hden :
      4 * overlapMod U ψ (a + b) * overlapMod U ψ a * overlapMod U ψ b * Real.sin φ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hab) ha) hb) hφ
  field_simp [hden]
  linarith

/-- General two-unitary `sin ω` inversion (`main.tex:95, 126`) for arbitrary unitaries `V₁, V₂`. -/
theorem sin_sandwichOmega_general_eq (V₁ V₂ : H ≃ₗᵢ[ℂ] H) (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ)
    (h1 : ‖⟪ψ, V₁ ψ⟫_ℂ‖ ≠ 0) (h2 : ‖⟪ψ, V₂ ψ⟫_ℂ‖ ≠ 0)
    (h12 : ‖⟪ψ, V₁ (V₂ ψ)⟫_ℂ‖ ≠ 0) (hφ : Real.sin φ ≠ 0) :
    Real.sin (sandwichOmega (Complex.arg ⟪ψ, V₁ ψ⟫_ℂ) (Complex.arg ⟪ψ, V₂ ψ⟫_ℂ)
        (Complex.arg ⟪ψ, V₁ (V₂ ψ)⟫_ℂ) φ) =
      (4 * ‖⟪ψ, V₁ ψ⟫_ℂ‖ ^ 2 * ‖⟪ψ, V₂ ψ⟫_ℂ‖ ^ 2 * Real.sin φ ^ 2 +
          ‖⟪ψ, V₁ (V₂ ψ)⟫_ℂ‖ ^ 2 - ‖⟪ψ, sandwichOp V₁ V₂ ψ hψ φ ψ⟫_ℂ‖ ^ 2) /
        (4 * ‖⟪ψ, V₁ (V₂ ψ)⟫_ℂ‖ * ‖⟪ψ, V₁ ψ⟫_ℂ‖ * ‖⟪ψ, V₂ ψ⟫_ℂ‖ * Real.sin φ) := by
  have hsq :
      ‖⟪ψ, sandwichOp V₁ V₂ ψ hψ φ ψ⟫_ℂ‖ ^ 2 =
        ‖⟪ψ, V₁ (V₂ ψ)⟫_ℂ‖ ^ 2 +
          4 * ‖⟪ψ, V₁ ψ⟫_ℂ‖ ^ 2 * ‖⟪ψ, V₂ ψ⟫_ℂ‖ ^ 2 * Real.sin φ ^ 2 -
          4 * ‖⟪ψ, V₁ (V₂ ψ)⟫_ℂ‖ * ‖⟪ψ, V₁ ψ⟫_ℂ‖ * ‖⟪ψ, V₂ ψ⟫_ℂ‖ * Real.sin φ *
            Real.sin (sandwichOmega (Complex.arg ⟪ψ, V₁ ψ⟫_ℂ) (Complex.arg ⟪ψ, V₂ ψ⟫_ℂ)
              (Complex.arg ⟪ψ, V₁ (V₂ ψ)⟫_ℂ) φ) := by
    rw [inner_sandwichOp]
    have hp1 : (‖⟪ψ, V₁ ψ⟫_ℂ‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg ⟪ψ, V₁ ψ⟫_ℂ : ℂ)) =
        ⟪ψ, V₁ ψ⟫_ℂ := by
      simpa only [mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I ⟪ψ, V₁ ψ⟫_ℂ
    have hp2 : (‖⟪ψ, V₂ ψ⟫_ℂ‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg ⟪ψ, V₂ ψ⟫_ℂ : ℂ)) =
        ⟪ψ, V₂ ψ⟫_ℂ := by
      simpa only [mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I ⟪ψ, V₂ ψ⟫_ℂ
    have hp12 :
        (‖⟪ψ, V₁ (V₂ ψ)⟫_ℂ‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg ⟪ψ, V₁ (V₂ ψ)⟫_ℂ : ℂ)) =
        ⟪ψ, V₁ (V₂ ψ)⟫_ℂ := by
      simpa only [mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I ⟪ψ, V₁ (V₂ ψ)⟫_ℂ
    have hpol := norm_sq_sandwich_polar ‖⟪ψ, V₁ ψ⟫_ℂ‖ ‖⟪ψ, V₂ ψ⟫_ℂ‖ ‖⟪ψ, V₁ (V₂ ψ)⟫_ℂ‖
      (Complex.arg ⟪ψ, V₁ ψ⟫_ℂ) (Complex.arg ⟪ψ, V₂ ψ⟫_ℂ) (Complex.arg ⟪ψ, V₁ (V₂ ψ)⟫_ℂ) φ
    rw [hp12, hp1, hp2] at hpol
    exact hpol
  have hden : 4 * ‖⟪ψ, V₁ (V₂ ψ)⟫_ℂ‖ * ‖⟪ψ, V₁ ψ⟫_ℂ‖ * ‖⟪ψ, V₂ ψ⟫_ℂ‖ * Real.sin φ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h12) h1) h2) hφ
  field_simp [hden]
  linarith

end SandwichOperators

/-! ### Two-Angle Ambiguity Resolution (`main.tex:132`) -/

/-- Reconstructing `sin δ` and `cos δ` from `sin(δ + φ₁)` and `sin(δ + φ₂)` whenever
`sin(φ₂ - φ₁) ≠ 0` (`main.tex:132`). -/
theorem sin_cos_of_two_angles (δ φ₁ φ₂ : ℝ) (hφ : Real.sin (φ₂ - φ₁) ≠ 0) :
    Real.sin δ =
        (Real.sin (δ + φ₁) * Real.sin φ₂ - Real.sin (δ + φ₂) * Real.sin φ₁) /
          Real.sin (φ₂ - φ₁) ∧
      Real.cos δ =
        (Real.sin (δ + φ₂) * Real.cos φ₁ - Real.sin (δ + φ₁) * Real.cos φ₂) /
          Real.sin (φ₂ - φ₁) := by
  constructor
  · field_simp [hφ]
    rw [Real.sin_add, Real.sin_add, Real.sin_sub]
    ring
  · field_simp [hφ]
    rw [Real.sin_add, Real.sin_add, Real.sin_sub]
    ring

/-- Two values of `φ` with `sin(φ₂ - φ₁) ≠ 0` uniquely determine `exp(i δ)` (and hence
`δ mod 2π`), resolving the two-fold `sin ω` ambiguity (`main.tex:132`). -/
theorem exp_I_phase_diff_unique_of_two_angles {δ₁ δ₂ φ₁ φ₂ : ℝ}
    (hφ : Real.sin (φ₂ - φ₁) ≠ 0)
    (h1 : Real.sin (δ₁ + φ₁) = Real.sin (δ₂ + φ₁))
    (h2 : Real.sin (δ₁ + φ₂) = Real.sin (δ₂ + φ₂)) :
    Complex.exp (Complex.I * (δ₁ : ℂ)) = Complex.exp (Complex.I * (δ₂ : ℂ)) := by
  have hsc1 := sin_cos_of_two_angles δ₁ φ₁ φ₂ hφ
  have hsc2 := sin_cos_of_two_angles δ₂ φ₁ φ₂ hφ
  have hsin : Real.sin δ₁ = Real.sin δ₂ := by rw [hsc1.1, hsc2.1, h1, h2]
  have hcos : Real.cos δ₁ = Real.cos δ₂ := by rw [hsc1.2, hsc2.2, h1, h2]
  rw [mul_comm Complex.I (δ₁ : ℂ), mul_comm Complex.I (δ₂ : ℂ), Complex.exp_mul_I,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_sin, hcos, hsin]

/-- Canonical orthogonal probe pair `φ₁ = π / 4` and `φ₂ = 3 π / 4`:
`sin(δ + 3 π / 4) = cos(δ + π / 4)`, while `sin(π / 4) = sin(3 π / 4) = √2 / 2`. -/
theorem sin_add_three_pi_div_four (δ : ℝ) :
    Real.sin (δ + 3 * Real.pi / 4) = Real.cos (δ + Real.pi / 4) := by
  have h : δ + 3 * Real.pi / 4 = (δ + Real.pi / 4) + Real.pi / 2 := by ring
  rw [h, Real.sin_add_pi_div_two]

/-! ### Finite-Sample Empirical Estimation and `Θ(m s_min^{-6})` MSE Bound (`main.tex:134-138`) -/

/-- Minimum of the three overlap moduli `s_min = min {r_a, r_b, r_{a+b}}` (`main.tex:136`,
Eq. `smin`). -/
def sMin3 (ra rb rab : ℝ) : ℝ :=
  min ra (min rb rab)

/-- The empirical `sin ω_{a+b}` inversion formula expressed in terms of the four directly measured
squared amplitudes `(p_a, p_b, p_{ab}, p_s) ≈ (r_a², r_b², r_{a+b}², s_{ab}²)`
(`main.tex:126, 134`). -/
noncomputable def sinOmegaFormula (φ pa pb pab ps : ℝ) : ℝ :=
  (4 * pa * pb * Real.sin φ ^ 2 + pab - ps) /
    (4 * Real.sqrt (pa * pb * pab) * Real.sin φ)

/-- The `[-1, 1]`-clamped empirical estimator of `sin ω_{a+b}`. -/
noncomputable def clampedSinOmega (φ pa pb pab ps : ℝ) : ℝ :=
  max (-1) (min 1 (sinOmegaFormula φ pa pb pab ps))

/-- Clamping to `[-1, 1]` never increases distance to any target in `[-1, 1]`. -/
private theorem abs_clamp_sub_le {x y : ℝ} (hy_lo : -1 ≤ y) (hy_hi : y ≤ 1) :
    |max (-1) (min 1 x) - y| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · by_cases h1 : min 1 x ≤ -1
    · rw [max_eq_left h1]
      have hx : x ≤ -1 := by
        by_cases hx1 : 1 ≤ x
        · linarith [min_eq_left hx1]
        · linarith [min_eq_right (le_of_not_ge hx1)]
      have : -(x - y) ≤ |x - y| := neg_le_abs (x - y)
      linarith
    · rw [max_eq_right (le_of_not_ge h1)]
      by_cases hx1 : x ≤ 1
      · rw [min_eq_right hx1]
        exact neg_abs_le (x - y)
      · rw [min_eq_left (le_of_not_ge hx1)]
        have : 0 ≤ |x - y| := abs_nonneg _
        linarith
  · by_cases h1 : min 1 x ≤ -1
    · rw [max_eq_left h1]
      have : 0 ≤ |x - y| := abs_nonneg _
      linarith
    · rw [max_eq_right (le_of_not_ge h1)]
      by_cases hx1 : x ≤ 1
      · rw [min_eq_right hx1]
        exact le_abs_self (x - y)
      · rw [min_eq_left (le_of_not_ge hx1)]
        have : x - y ≤ |x - y| := le_abs_self (x - y)
        linarith

private theorem abs_one_sub_sqrt_div_sqrt_le {p phat s : ℝ} (hs : 0 < s)
    (hp : s ^ 2 ≤ p) (hphat : s ^ 2 / 2 ≤ phat) :
    |1 - Real.sqrt p / Real.sqrt phat| ≤ 2 * |phat - p| / s ^ 2 := by
  have hphat_pos : 0 < phat := lt_of_lt_of_le (by positivity) hphat
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hsq_pos : 0 < Real.sqrt phat := Real.sqrt_pos.mpr hphat_pos
  have hsum_pos : 0 < Real.sqrt phat + Real.sqrt p := by positivity
  have hdiff : Real.sqrt phat - Real.sqrt p = (phat - p) / (Real.sqrt phat + Real.sqrt p) := by
    have hmul : (Real.sqrt phat - Real.sqrt p) * (Real.sqrt phat + Real.sqrt p) = phat - p := by
      nlinarith [Real.mul_self_sqrt (le_of_lt hphat_pos), Real.mul_self_sqrt (le_of_lt hp_pos)]
    field_simp [ne_of_gt hsum_pos]
    linarith
  have hrewrite :
      1 - Real.sqrt p / Real.sqrt phat = (Real.sqrt phat - Real.sqrt p) / Real.sqrt phat := by
    field_simp [ne_of_gt hsq_pos]
  rw [hrewrite, hdiff, div_div, abs_div, abs_of_pos (mul_pos hsum_pos hsq_pos)]
  have hden : s ^ 2 / 2 ≤ (Real.sqrt phat + Real.sqrt p) * Real.sqrt phat := by
    have h1 : Real.sqrt phat * Real.sqrt phat = phat := Real.mul_self_sqrt (le_of_lt hphat_pos)
    have h2 : 0 ≤ Real.sqrt p * Real.sqrt phat := by positivity
    nlinarith
  rw [div_le_div_iff₀ (mul_pos hsum_pos hsq_pos) (sq_pos_of_pos hs)]
  have h3 :
      |phat - p| * (s ^ 2 / 2) ≤
        |phat - p| * ((Real.sqrt phat + Real.sqrt p) * Real.sqrt phat) :=
    mul_le_mul_of_nonneg_left hden (abs_nonneg _)
  linarith

private theorem clampedSinOmega_good_err {φ ra rb rab sab smin paHat pbHat pabHat psHat y : ℝ}
    (hs_pos : 0 < smin) (hs_le : smin ≤ 1)
    (hra_lo : smin ≤ ra) (hra_hi : ra ≤ 1)
    (hrb_lo : smin ≤ rb) (hrb_hi : rb ≤ 1)
    (hrab_lo : smin ≤ rab)
    (hφ : Real.sin φ ≠ 0) (hy_lo : -1 ≤ y) (hy_hi : y ≤ 1)
    (hy_eq : y = sinOmegaFormula φ (ra ^ 2) (rb ^ 2) (rab ^ 2) (sab ^ 2))
    (hΔa : |paHat - ra ^ 2| ≤ smin ^ 2 / 2)
    (hΔb : |pbHat - rb ^ 2| ≤ smin ^ 2 / 2)
    (hΔab : |pabHat - rab ^ 2| ≤ smin ^ 2 / 2) :
    |clampedSinOmega φ paHat pbHat pabHat psHat - y| ≤
      14 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) /
        (smin ^ 3 * |Real.sin φ|) := by
  have hs2_pos : 0 < smin ^ 2 := sq_pos_of_pos hs_pos
  have hs6_pos : 0 < smin ^ 6 := pow_pos hs_pos 6
  have hpa_lo : smin ^ 2 ≤ ra ^ 2 := by nlinarith
  have hpb_lo : smin ^ 2 ≤ rb ^ 2 := by nlinarith
  have hpab_lo : smin ^ 2 ≤ rab ^ 2 := by nlinarith
  have hpa_hi : ra ^ 2 ≤ 1 := by nlinarith
  have hpb_hi : rb ^ 2 ≤ 1 := by nlinarith
  have hpaHat_lo : smin ^ 2 / 2 ≤ paHat := by linarith [(abs_le.mp hΔa).1]
  have hpbHat_lo : smin ^ 2 / 2 ≤ pbHat := by linarith [(abs_le.mp hΔb).1]
  have hpabHat_lo : smin ^ 2 / 2 ≤ pabHat := by linarith [(abs_le.mp hΔab).1]
  have hpbHat_hi : pbHat ≤ 3 / 2 := by
    have : smin ^ 2 ≤ 1 := by nlinarith
    linarith [(abs_le.mp hΔb).2]
  have hpaHat_pos : 0 < paHat := lt_of_lt_of_le (by positivity) hpaHat_lo
  have hpbHat_pos : 0 < pbHat := lt_of_lt_of_le (by positivity) hpbHat_lo
  have hpabHat_pos : 0 < pabHat := lt_of_lt_of_le (by positivity) hpabHat_lo
  have hra_pos : 0 < ra := lt_of_lt_of_le hs_pos hra_lo
  have hrb_pos : 0 < rb := lt_of_lt_of_le hs_pos hrb_lo
  have hrab_pos : 0 < rab := lt_of_lt_of_le hs_pos hrab_lo
  have hD_ne : 4 * Real.sqrt (ra ^ 2 * rb ^ 2 * rab ^ 2) * Real.sin φ ≠ 0 := by
    have hsq : 0 < Real.sqrt (ra ^ 2 * rb ^ 2 * rab ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hsq)) hφ
  have hDHat_ne : 4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ ≠ 0 := by
    have hsq : 0 < Real.sqrt (paHat * pbHat * pabHat) := Real.sqrt_pos.mpr (by positivity)
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hsq)) hφ
  have hdiff_eq :
      sinOmegaFormula φ paHat pbHat pabHat psHat - y =
        ((4 * paHat * pbHat * Real.sin φ ^ 2 + pabHat - psHat) -
          (4 * ra ^ 2 * rb ^ 2 * Real.sin φ ^ 2 + rab ^ 2 - sab ^ 2)) /
          (4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ) -
        y * (1 - (4 * Real.sqrt (ra ^ 2 * rb ^ 2 * rab ^ 2) * Real.sin φ) /
          (4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ)) := by
    have hND : 4 * ra ^ 2 * rb ^ 2 * Real.sin φ ^ 2 + rab ^ 2 - sab ^ 2 =
        y * (4 * Real.sqrt (ra ^ 2 * rb ^ 2 * rab ^ 2) * Real.sin φ) := by
      rw [hy_eq, sinOmegaFormula, div_mul_cancel₀ _ hD_ne]
    simp only [sinOmegaFormula]
    field_simp [hDHat_ne]
    linarith [hND]
  have hDHat_lb :
      smin ^ 3 * |Real.sin φ| ≤ |4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hprod : smin ^ 6 / 8 ≤ paHat * pbHat * pabHat := by
      have h1 : (smin ^ 2 / 2) * (smin ^ 2 / 2) ≤ paHat * pbHat :=
        mul_le_mul hpaHat_lo hpbHat_lo (by positivity) (le_of_lt hpaHat_pos)
      have h2 : (smin ^ 2 / 2) * (smin ^ 2 / 2) * (smin ^ 2 / 2) ≤ paHat * pbHat * pabHat :=
        mul_le_mul h1 hpabHat_lo (by positivity) (by positivity)
      linarith only [h2]
    have hsqrt_lb : smin ^ 3 / 4 ≤ Real.sqrt (paHat * pbHat * pabHat) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ smin ^ 3 / 4)]
      apply Real.sqrt_le_sqrt
      have hsq16 : (smin ^ 3 / 4) ^ 2 = smin ^ 6 / 16 := by ring
      rw [hsq16]
      linarith only [hprod, hs6_pos]
    have hmul4 : smin ^ 3 ≤ 4 * Real.sqrt (paHat * pbHat * pabHat) := by linarith only [hsqrt_lb]
    exact mul_le_mul_of_nonneg_right hmul4 (abs_nonneg (Real.sin φ))
  have hN_bound :
      |(4 * paHat * pbHat * Real.sin φ ^ 2 + pabHat - psHat) -
        (4 * ra ^ 2 * rb ^ 2 * Real.sin φ ^ 2 + rab ^ 2 - sab ^ 2)| ≤
        6 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) := by
    have hNdiff :
        (4 * paHat * pbHat * Real.sin φ ^ 2 + pabHat - psHat) -
          (4 * ra ^ 2 * rb ^ 2 * Real.sin φ ^ 2 + rab ^ 2 - sab ^ 2) =
        (4 * Real.sin φ ^ 2 * ((paHat - ra ^ 2) * pbHat + ra ^ 2 * (pbHat - rb ^ 2)) +
          (pabHat - rab ^ 2)) + (-(psHat - sab ^ 2)) := by ring
    rw [hNdiff]
    have hsin_le : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
    have h1 : |4 * Real.sin φ ^ 2 * ((paHat - ra ^ 2) * pbHat + ra ^ 2 * (pbHat - rb ^ 2))| ≤
        6 * |paHat - ra ^ 2| + 4 * |pbHat - rb ^ 2| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.sin φ ^ 2)]
      have htri : |(paHat - ra ^ 2) * pbHat + ra ^ 2 * (pbHat - rb ^ 2)| ≤
          |paHat - ra ^ 2| * (3 / 2) + 1 * |pbHat - rb ^ 2| := by
        calc
          |(paHat - ra ^ 2) * pbHat + ra ^ 2 * (pbHat - rb ^ 2)|
            ≤ |(paHat - ra ^ 2) * pbHat| + |ra ^ 2 * (pbHat - rb ^ 2)| := abs_add_le _ _
          _ = |paHat - ra ^ 2| * pbHat + ra ^ 2 * |pbHat - rb ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_pos hpbHat_pos, abs_of_nonneg (sq_nonneg ra)]
          _ ≤ |paHat - ra ^ 2| * (3 / 2) + 1 * |pbHat - rb ^ 2| :=
            add_le_add
              (mul_le_mul_of_nonneg_left hpbHat_hi (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hpa_hi (abs_nonneg _))
      have h4sin : 4 * Real.sin φ ^ 2 ≤ 4 := by linarith only [hsin_le]
      have hprod := mul_le_mul h4sin htri (abs_nonneg _) (by norm_num)
      linarith only [hprod]
    have h2 := abs_add_le
      (4 * Real.sin φ ^ 2 * ((paHat - ra ^ 2) * pbHat + ra ^ 2 * (pbHat - rb ^ 2)) +
        (pabHat - rab ^ 2)) (-(psHat - sab ^ 2))
    have h3 := abs_add_le
      (4 * Real.sin φ ^ 2 * ((paHat - ra ^ 2) * pbHat + ra ^ 2 * (pbHat - rb ^ 2)))
      (pabHat - rab ^ 2)
    rw [abs_neg] at h2
    linarith only [h1, h2, h3, abs_nonneg (paHat - ra ^ 2), abs_nonneg (pbHat - rb ^ 2),
      abs_nonneg (pabHat - rab ^ 2), abs_nonneg (psHat - sab ^ 2)]
  have hratio_bound :
      |1 - (4 * Real.sqrt (ra ^ 2 * rb ^ 2 * rab ^ 2) * Real.sin φ) /
        (4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ)| ≤
        8 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) /
          smin ^ 2 := by
    have hDD :
        (4 * Real.sqrt (ra ^ 2 * rb ^ 2 * rab ^ 2) * Real.sin φ) /
          (4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ) =
        (Real.sqrt (ra ^ 2) / Real.sqrt paHat) *
          (Real.sqrt (rb ^ 2) / Real.sqrt pbHat) *
          (Real.sqrt (rab ^ 2) / Real.sqrt pabHat) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ ra ^ 2 * rb ^ 2), Real.sqrt_mul (sq_nonneg ra),
        Real.sqrt_mul (by positivity : 0 ≤ paHat * pbHat), Real.sqrt_mul (le_of_lt hpaHat_pos)]
      have h1 : Real.sqrt paHat ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpaHat_pos)
      have h2 : Real.sqrt pbHat ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpbHat_pos)
      have h3 : Real.sqrt pabHat ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpabHat_pos)
      field_simp [h1, h2, h3, hφ]
    set u := Real.sqrt (ra ^ 2) / Real.sqrt paHat
    set v := Real.sqrt (rb ^ 2) / Real.sqrt pbHat
    set w := Real.sqrt (rab ^ 2) / Real.sqrt pabHat
    have hu_err : |1 - u| ≤ 2 * |paHat - ra ^ 2| / smin ^ 2 :=
      abs_one_sub_sqrt_div_sqrt_le hs_pos hpa_lo hpaHat_lo
    have hv_err : |1 - v| ≤ 2 * |pbHat - rb ^ 2| / smin ^ 2 :=
      abs_one_sub_sqrt_div_sqrt_le hs_pos hpb_lo hpbHat_lo
    have hw_err : |1 - w| ≤ 2 * |pabHat - rab ^ 2| / smin ^ 2 :=
      abs_one_sub_sqrt_div_sqrt_le hs_pos hpab_lo hpabHat_lo
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hu_le : u ≤ 2 := by
      have h1 : Real.sqrt (ra ^ 2) ≤ 2 * Real.sqrt paHat := by
        have h4 : ra ^ 2 ≤ 4 * paHat := by linarith [(abs_le.mp hΔa).1]
        calc
          Real.sqrt (ra ^ 2) ≤ Real.sqrt (4 * paHat) := Real.sqrt_le_sqrt h4
          _ = 2 * Real.sqrt paHat := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hpaHat_pos)).mpr h1
    have hv_le : v ≤ 2 := by
      have h1 : Real.sqrt (rb ^ 2) ≤ 2 * Real.sqrt pbHat := by
        have h4 : rb ^ 2 ≤ 4 * pbHat := by linarith [(abs_le.mp hΔb).1]
        calc
          Real.sqrt (rb ^ 2) ≤ Real.sqrt (4 * pbHat) := Real.sqrt_le_sqrt h4
          _ = 2 * Real.sqrt pbHat := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hpbHat_pos)).mpr h1
    have htel : 1 - u * v * w = (1 - u) + u * (1 - v) + u * v * (1 - w) := by ring
    rw [hDD, htel]
    have hu_nn : 0 ≤ u := by positivity
    have hv_nn : 0 ≤ v := by positivity
    calc
      |(1 - u) + u * (1 - v) + u * v * (1 - w)|
        ≤ |(1 - u) + u * (1 - v)| + |u * v * (1 - w)| := abs_add_le _ _
      _ ≤ |1 - u| + |u * (1 - v)| + |u * v * (1 - w)| := by
        linarith [abs_add_le (1 - u) (u * (1 - v))]
      _ = |1 - u| + u * |1 - v| + u * v * |1 - w| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hu_nn, abs_of_nonneg hv_nn]
      _ ≤ 2 * |paHat - ra ^ 2| / smin ^ 2 + 2 * (2 * |pbHat - rb ^ 2| / smin ^ 2) +
            4 * (2 * |pabHat - rab ^ 2| / smin ^ 2) := by
        have h2v : u * |1 - v| ≤ 2 * (2 * |pbHat - rb ^ 2| / smin ^ 2) :=
          mul_le_mul hu_le hv_err (abs_nonneg _) (by norm_num)
        have huv : u * v ≤ 4 := by
          have := mul_le_mul hu_le hv_le hv_nn (by norm_num)
          linarith only [this]
        have h4w : u * v * |1 - w| ≤ 4 * (2 * |pabHat - rab ^ 2| / smin ^ 2) :=
          mul_le_mul huv hw_err (abs_nonneg _) (by norm_num)
        linarith only [hu_err, h2v, h4w]
      _ ≤ 8 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) /
            smin ^ 2 := by
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div,
          div_le_div_iff_of_pos_right hs2_pos]
        linarith only [abs_nonneg (paHat - ra ^ 2), abs_nonneg (pbHat - rb ^ 2),
          abs_nonneg (pabHat - rab ^ 2), abs_nonneg (psHat - sab ^ 2)]
  have hden_pos : 0 < smin ^ 3 * |Real.sin φ| := by positivity
  have hterm1 :
      |((4 * paHat * pbHat * Real.sin φ ^ 2 + pabHat - psHat) -
          (4 * ra ^ 2 * rb ^ 2 * Real.sin φ ^ 2 + rab ^ 2 - sab ^ 2)) /
        (4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ)| ≤
      6 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) /
        (smin ^ 3 * |Real.sin φ|) := by
    rw [abs_div]
    calc
      _ ≤ |(4 * paHat * pbHat * Real.sin φ ^ 2 + pabHat - psHat) -
            (4 * ra ^ 2 * rb ^ 2 * Real.sin φ ^ 2 + rab ^ 2 - sab ^ 2)| /
          (smin ^ 3 * |Real.sin φ|) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hDHat_lb
      _ ≤ _ := div_le_div_of_nonneg_right hN_bound (le_of_lt hden_pos)
  have hterm2 :
      |y * (1 - (4 * Real.sqrt (ra ^ 2 * rb ^ 2 * rab ^ 2) * Real.sin φ) /
        (4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ))| ≤
      8 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) /
        (smin ^ 3 * |Real.sin φ|) := by
    have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨hy_lo, hy_hi⟩
    have hden_le : smin ^ 3 * |Real.sin φ| ≤ smin ^ 2 := by
      have h1 : smin ^ 3 ≤ smin ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hs_le (sq_nonneg smin)
        linarith only [hmul, show smin ^ 3 = smin ^ 2 * smin by ring]
      have hsin_abs : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
      have hmul2 := mul_le_mul_of_nonneg_left hsin_abs (pow_nonneg (le_of_lt hs_pos) 3)
      linarith only [h1, hmul2]
    calc
      _ = |y| * |1 - (4 * Real.sqrt (ra ^ 2 * rb ^ 2 * rab ^ 2) * Real.sin φ) /
            (4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ)| := abs_mul _ _
      _ ≤ 1 * |1 - (4 * Real.sqrt (ra ^ 2 * rb ^ 2 * rab ^ 2) * Real.sin φ) /
            (4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ)| :=
        mul_le_mul_of_nonneg_right hy_abs (abs_nonneg _)
      _ = |1 - (4 * Real.sqrt (ra ^ 2 * rb ^ 2 * rab ^ 2) * Real.sin φ) /
            (4 * Real.sqrt (paHat * pbHat * pabHat) * Real.sin φ)| := one_mul _
      _ ≤ 8 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) /
            smin ^ 2 := hratio_bound
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  calc
    |clampedSinOmega φ paHat pbHat pabHat psHat - y|
      ≤ |sinOmegaFormula φ paHat pbHat pabHat psHat - y| := abs_clamp_sub_le hy_lo hy_hi
    _ = _ := by rw [hdiff_eq]
    _ ≤ _ + _ := abs_sub _ _
    _ ≤ 6 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) /
          (smin ^ 3 * |Real.sin φ|) +
        8 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) /
          (smin ^ 3 * |Real.sin φ|) := add_le_add hterm1 hterm2
    _ = 14 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) /
          (smin ^ 3 * |Real.sin φ|) := by ring

/-- Pointwise deterministic quadratic perturbation bound for `clampedSinOmega`
(`main.tex:126, 136-138`): for any true amplitudes `r_a, r_b, r_{ab} ∈ [s_min, 1]` with
`0 < s_min ≤ 1`, `sin φ ≠ 0`, and ANY empirical estimates `(p̂_a, p̂_b, p̂_{ab}, p̂_s) ∈ ℝ⁴`,
the squared estimation error is bounded by
`(784 / (sin² φ · s_min⁶)) * ∑ (p̂_j - p_j)²`. -/
theorem clampedSinOmega_sq_error_le {φ ra rb rab sab smin paHat pbHat pabHat psHat y : ℝ}
    (hs_pos : 0 < smin) (hs_le : smin ≤ 1)
    (hra_lo : smin ≤ ra) (hra_hi : ra ≤ 1)
    (hrb_lo : smin ≤ rb) (hrb_hi : rb ≤ 1)
    (hrab_lo : smin ≤ rab)
    (hφ : Real.sin φ ≠ 0)
    (hy_lo : -1 ≤ y) (hy_hi : y ≤ 1)
    (hy_eq : y = sinOmegaFormula φ (ra ^ 2) (rb ^ 2) (rab ^ 2) (sab ^ 2)) :
    (clampedSinOmega φ paHat pbHat pabHat psHat - y) ^ 2 ≤
      (784 / (Real.sin φ ^ 2 * smin ^ 6)) *
        ((paHat - ra ^ 2) ^ 2 + (pbHat - rb ^ 2) ^ 2 +
          (pabHat - rab ^ 2) ^ 2 + (psHat - sab ^ 2) ^ 2) := by
  have hsin_sq_pos : 0 < Real.sin φ ^ 2 := sq_pos_of_ne_zero hφ
  have hsin_sq_le : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
  have hs6_pos : 0 < smin ^ 6 := pow_pos hs_pos 6
  have hs_pow_le : smin ^ 6 ≤ smin ^ 4 := by
    have h2 : smin ^ 2 ≤ 1 := by nlinarith
    have h4 : 0 ≤ smin ^ 4 := by positivity
    nlinarith [show smin ^ 6 = smin ^ 4 * smin ^ 2 by ring]
  by_cases hgood :
      |paHat - ra ^ 2| ≤ smin ^ 2 / 2 ∧
        |pbHat - rb ^ 2| ≤ smin ^ 2 / 2 ∧ |pabHat - rab ^ 2| ≤ smin ^ 2 / 2
  · rcases hgood with ⟨hΔa, hΔb, hΔab⟩
    have htotal := clampedSinOmega_good_err (psHat := psHat) hs_pos hs_le hra_lo hra_hi hrb_lo
      hrb_hi hrab_lo hφ hy_lo hy_hi hy_eq hΔa hΔb hΔab
    have hsq1 : (clampedSinOmega φ paHat pbHat pabHat psHat - y) ^ 2 ≤
        (14 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) /
          (smin ^ 3 * |Real.sin φ|)) ^ 2 := by
      rw [← sq_abs (clampedSinOmega φ paHat pbHat pabHat psHat - y)]
      exact pow_le_pow_left₀ (abs_nonneg _) htotal 2
    have hcs :
        (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) ^ 2 ≤
          4 * ((paHat - ra ^ 2) ^ 2 + (pbHat - rb ^ 2) ^ 2 +
            (pabHat - rab ^ 2) ^ 2 + (psHat - sab ^ 2) ^ 2) := by
      have ha2 : |paHat - ra ^ 2| ^ 2 = (paHat - ra ^ 2) ^ 2 := sq_abs _
      have hb2 : |pbHat - rb ^ 2| ^ 2 = (pbHat - rb ^ 2) ^ 2 := sq_abs _
      have hab2 : |pabHat - rab ^ 2| ^ 2 = (pabHat - rab ^ 2) ^ 2 := sq_abs _
      have hs2 : |psHat - sab ^ 2| ^ 2 = (psHat - sab ^ 2) ^ 2 := sq_abs _
      nlinarith only [ha2, hb2, hab2, hs2,
        sq_nonneg (|paHat - ra ^ 2| - |pbHat - rb ^ 2|),
        sq_nonneg (|paHat - ra ^ 2| - |pabHat - rab ^ 2|),
        sq_nonneg (|paHat - ra ^ 2| - |psHat - sab ^ 2|),
        sq_nonneg (|pbHat - rb ^ 2| - |pabHat - rab ^ 2|),
        sq_nonneg (|pbHat - rb ^ 2| - |psHat - sab ^ 2|),
        sq_nonneg (|pabHat - rab ^ 2| - |psHat - sab ^ 2|)]
    calc
      (clampedSinOmega φ paHat pbHat pabHat psHat - y) ^ 2 ≤ _ := hsq1
      _ = 196 * (|paHat - ra ^ 2| + |pbHat - rb ^ 2| + |pabHat - rab ^ 2| + |psHat - sab ^ 2|) ^ 2 /
            (Real.sin φ ^ 2 * smin ^ 6) := by
        rw [div_pow, mul_pow, mul_pow, sq_abs]
        ring
      _ ≤ 196 * (4 * ((paHat - ra ^ 2) ^ 2 + (pbHat - rb ^ 2) ^ 2 +
            (pabHat - rab ^ 2) ^ 2 + (psHat - sab ^ 2) ^ 2)) / (Real.sin φ ^ 2 * smin ^ 6) :=
        div_le_div_of_nonneg_right (by linarith only [hcs]) (by positivity)
      _ = (784 / (Real.sin φ ^ 2 * smin ^ 6)) *
            ((paHat - ra ^ 2) ^ 2 + (pbHat - rb ^ 2) ^ 2 +
              (pabHat - rab ^ 2) ^ 2 + (psHat - sab ^ 2) ^ 2) := by ring
  · push Not at hgood
    have hclamp_lo : -1 ≤ clampedSinOmega φ paHat pbHat pabHat psHat := le_max_left _ _
    have hclamp_hi : clampedSinOmega φ paHat pbHat pabHat psHat ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    have hdiff_le : (clampedSinOmega φ paHat pbHat pabHat psHat - y) ^ 2 ≤ 4 := by
      nlinarith only [hclamp_lo, hclamp_hi, hy_lo, hy_hi]
    have hs2_nn : 0 ≤ smin ^ 2 / 2 := by positivity
    have hbig : smin ^ 4 / 4 ≤
        (paHat - ra ^ 2) ^ 2 + (pbHat - rb ^ 2) ^ 2 +
          (pabHat - rab ^ 2) ^ 2 + (psHat - sab ^ 2) ^ 2 := by
      by_cases ha : smin ^ 2 / 2 < |paHat - ra ^ 2|
      · have hsq : (smin ^ 2 / 2) ^ 2 ≤ |paHat - ra ^ 2| ^ 2 :=
          pow_le_pow_left₀ hs2_nn (le_of_lt ha) 2
        rw [sq_abs] at hsq
        nlinarith only [hsq, sq_nonneg (pbHat - rb ^ 2), sq_nonneg (pabHat - rab ^ 2),
          sq_nonneg (psHat - sab ^ 2)]
      · by_cases hb : smin ^ 2 / 2 < |pbHat - rb ^ 2|
        · have hsq : (smin ^ 2 / 2) ^ 2 ≤ |pbHat - rb ^ 2| ^ 2 :=
            pow_le_pow_left₀ hs2_nn (le_of_lt hb) 2
          rw [sq_abs] at hsq
          nlinarith only [hsq, sq_nonneg (paHat - ra ^ 2), sq_nonneg (pabHat - rab ^ 2),
            sq_nonneg (psHat - sab ^ 2)]
        · have hab : smin ^ 2 / 2 < |pabHat - rab ^ 2| := hgood (le_of_not_gt ha) (le_of_not_gt hb)
          have hsq : (smin ^ 2 / 2) ^ 2 ≤ |pabHat - rab ^ 2| ^ 2 :=
            pow_le_pow_left₀ hs2_nn (le_of_lt hab) 2
          rw [sq_abs] at hsq
          nlinarith only [hsq, sq_nonneg (paHat - ra ^ 2), sq_nonneg (pbHat - rb ^ 2),
            sq_nonneg (psHat - sab ^ 2)]
    have h16 : 4 ≤ 16 / smin ^ 6 *
        ((paHat - ra ^ 2) ^ 2 + (pbHat - rb ^ 2) ^ 2 +
          (pabHat - rab ^ 2) ^ 2 + (psHat - sab ^ 2) ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs6_pos]
      linarith only [hbig, hs_pow_le]
    have h784 : 16 / smin ^ 6 ≤ 784 / (Real.sin φ ^ 2 * smin ^ 6) := by
      rw [div_le_div_iff₀ hs6_pos (mul_pos hsin_sq_pos hs6_pos)]
      have := mul_le_mul_of_nonneg_right hsin_sq_le (le_of_lt hs6_pos)
      linarith only [this, hs6_pos]
    have hsum : 0 ≤ (paHat - ra ^ 2) ^ 2 + (pbHat - rb ^ 2) ^ 2 +
        (pabHat - rab ^ 2) ^ 2 + (psHat - sab ^ 2) ^ 2 := by positivity
    calc
      (clampedSinOmega φ paHat pbHat pabHat psHat - y) ^ 2 ≤ 4 := hdiff_le
      _ ≤ 16 / smin ^ 6 * _ := h16
      _ ≤ 784 / (Real.sin φ ^ 2 * smin ^ 6) * _ := mul_le_mul_of_nonneg_right h784 hsum

/-- Empirical frequency of a measurable event `E` across `N` i.i.d. projective measurements. -/
noncomputable def empiricalFreq {α : Type*} (E : Set α) (N : ℕ) (ω : Fin N → α) : ℝ :=
  (∑ i : Fin N, E.indicator (fun _ ↦ (1 : ℝ)) (ω i)) / (N : ℝ)

/-- Mean squared error of `N` i.i.d. projective measurement samples of a measurable event `E`
under product probability measure `Measure.pi (fun _ : Fin N ↦ μ)`:
`E[(freq - μ(E))²] ≤ 1 / (4 N)` (`main.tex:134, 138`). -/
theorem bernoulli_sampleMean_mse_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {E : Set α} (hE : MeasurableSet E) {N : ℕ} (hN : 0 < N) :
    ∫ ω : Fin N → α, (empiricalFreq E N ω - (μ E).toReal) ^ 2 ∂(Measure.pi fun _ ↦ μ) ≤
      1 / (4 * (N : ℝ)) := by
  let ν : Measure (Fin N → α) := Measure.pi (fun _ : Fin N ↦ μ)
  let X : α → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hX_meas : Measurable X := measurable_const.indicator hE
  have hX_memLp : MemLp X 2 μ :=
    MemLp.of_bound hX_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a ↦ by
      by_cases ha : a ∈ E <;> simp [X, ha])
  have hX_int : ∫ a, X a ∂μ = (μ E).toReal := by
    simp [X, integral_indicator_const _ hE, Measure.real_def]
  have hcoord_meas (i : Fin N) : Measurable (fun ω : Fin N → α ↦ X (ω i)) :=
    hX_meas.comp (measurable_pi_apply i)
  have hcoord_int (i : Fin N) : Integrable (fun ω : Fin N → α ↦ X (ω i)) ν := by
    refine Integrable.of_bound (hcoord_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : ω i ∈ E <;> simp [X, h]
  have hsum_meas : Measurable (fun ω : Fin N → α ↦ ∑ i : Fin N, X (ω i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hcoord_meas i
  have hfreq_meas : Measurable (empiricalFreq E N) := hsum_meas.div_const (N : ℝ)
  have hmean_coord (i : Fin N) : ∫ ω, X (ω i) ∂ν = (μ E).toReal := by
    have hmp : MeasurePreserving (fun ω : Fin N → α ↦ ω i) ν μ :=
      measurePreserving_eval (fun _ : Fin N ↦ μ) i
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (by rw [hmp.map_eq]; exact hX_meas.aestronglyMeasurable), hmp.map_eq, hX_int]
  have hmean : ∫ ω, empiricalFreq E N ω ∂ν = (μ E).toReal := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hsum_int :
        ∀ s : Finset (Fin N),
          Integrable (fun ω : Fin N → α ↦ ∑ i ∈ s, X (ω i)) ν ∧
            ∫ ω, (∑ i ∈ s, X (ω i)) ∂ν = ∑ i ∈ s, ∫ ω, X (ω i) ∂ν := by
      intro s
      classical
      refine Finset.induction_on s ⟨by simp, by simp⟩ fun i s hi ⟨hs_int, ih⟩ ↦ ?_
      simp only [Finset.sum_insert hi]
      exact ⟨(hcoord_int i).add hs_int, by rw [integral_add (hcoord_int i) hs_int, ih]⟩
    simp only [empiricalFreq, integral_div]
    rw [(hsum_int Finset.univ).2]
    simp_rw [hmean_coord]
    simp [hN_ne]
  have hvar_eq : ∫ ω, (empiricalFreq E N ω - (μ E).toReal) ^ 2 ∂ν =
      Var[empiricalFreq E N; ν] := by
    rw [variance_eq_integral hfreq_meas.aemeasurable, hmean]
  have hvar_X : Var[X; μ] ≤ 1 / 4 := by
    have hbound : ∀ᵐ a ∂μ, X a ∈ Set.Icc (0 : ℝ) 1 := Filter.Eventually.of_forall fun a ↦ by
      by_cases ha : a ∈ E <;> simp [X, ha]
    have hle := variance_le_sq_of_bounded hbound hX_meas.aemeasurable
    norm_num at hle
    exact hle
  have hvar_sum : Var[fun ω : Fin N → α ↦ ∑ i : Fin N, X (ω i); ν] =
      ∑ _i : Fin N, Var[X; μ] := by
    have hfun : (fun ω : Fin N → α ↦ ∑ i : Fin N, X (ω i)) =
        ∑ i : Fin N, fun ω ↦ X (ω i) := by
      ext ω; simp [Finset.sum_apply]
    rw [hfun]
    exact variance_sum_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ ↦ X) (fun _ ↦ hX_memLp)
  rw [hvar_eq]
  have hfreq_eq : empiricalFreq E N = fun ω ↦ (∑ i : Fin N, X (ω i)) * (N : ℝ)⁻¹ := by
    ext ω; simp [empiricalFreq, X, div_eq_mul_inv]
  rw [hfreq_eq, variance_mul_const, hvar_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  calc
    (N : ℝ) * Var[X; μ] * ((N : ℝ)⁻¹) ^ 2 ≤ (N : ℝ) * (1 / 4) * ((N : ℝ)⁻¹) ^ 2 := by
      gcongr
    _ = 1 / (4 * (N : ℝ)) := by
      field_simp [hN_ne]

/-- Two-angle circular phase estimator `arg(x̂ + i ŷ)` using `φ₁ = π / 4` (which recovers
`sin(δ + π / 4)`) and `φ₂ = 3 π / 4` (which recovers `cos(δ + π / 4)`) (`main.tex:132, 138`). -/
noncomputable def twoAnglePhaseEst (xHat yHat : ℝ) : ℝ :=
  Complex.arg ((xHat : ℂ) + (yHat : ℂ) * Complex.I)

/-- Geodesic circular distance `|(α - β : Real.Angle).toReal| ∈ [0, π]` is bounded by
`π / 2` times chordal distance `‖exp(i α) - exp(i β)‖`. -/
private theorem abs_angle_toReal_le_chord (α β : ℝ) :
    |((α - β : ℝ) : Real.Angle).toReal| ≤
      (Real.pi / 2) * ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ := by
  set θ : ℝ := ((α - β : ℝ) : Real.Angle).toReal
  have hθ_abs : |θ| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have hhalf_le : |θ| / 2 ≤ Real.pi / 2 := by linarith
  have hhalf_nonneg : 0 ≤ |θ| / 2 := by positivity
  have hjordan : 2 / Real.pi * (|θ| / 2) ≤ Real.sin (|θ| / 2) :=
    Real.mul_le_sin hhalf_nonneg hhalf_le
  have hsin_abs : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
    have hθ_bounds := abs_le.mp hθ_abs
    have hpi_pos := Real.pi_pos
    by_cases hθ : 0 ≤ θ
    · rw [abs_of_nonneg hθ, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith))]
    · have hlt : θ < 0 := lt_of_not_ge hθ
      rw [abs_of_neg hlt, neg_div, Real.sin_neg, abs_of_nonpos
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))]
  have hexp_eq :
      Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) := by
    have hcoe : (θ : Real.Angle) = ((α - β : ℝ) : Real.Angle) := Real.Angle.coe_toReal _
    have hcirc := congrArg (fun a : Real.Angle ↦ (a.toCircle : ℂ)) hcoe
    simpa only [Real.Angle.toCircle_coe, Circle.coe_exp, mul_comm Complex.I] using hcirc
  have hnorm_eq :
      ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ =
        2 * |Real.sin (θ / 2)| := by
    have hfac :
        Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
          Complex.exp (Complex.I * (β : ℂ)) *
            (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← hexp_eq]
    have h2 : Complex.exp (Complex.I * (θ : ℂ)) - 1 = sprotisPhase (θ / 2) := by
      rw [sprotisPhase_eq_exp_sub_one]
      congr 2
      push_cast
      ring
    rw [h2, norm_sprotisPhase]
  rw [hnorm_eq, ← hsin_abs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hjordan (le_of_lt (by positivity : 0 < Real.pi))
  have hsimp : Real.pi * (2 / Real.pi * (|θ| / 2)) = |θ| := by
    field_simp [ne_of_gt hpi]
  linarith

/-- Pointwise quadratic circular error bound for `twoAnglePhaseEst xHat yHat`:
for any true angle `θ` and ANY estimates `(xHat, yHat) ∈ ℝ²`,
`((arg(x̂ + i ŷ) - θ : Real.Angle).toReal)² ≤ 4 π² ((x̂ - cos θ)² + (ŷ - sin θ)²)`. -/
theorem twoAnglePhaseEst_sq_error_le (θ xHat yHat : ℝ) :
    (((twoAnglePhaseEst xHat yHat - θ : ℝ) : Real.Angle).toReal) ^ 2 ≤
      4 * Real.pi ^ 2 * ((xHat - Real.cos θ) ^ 2 + (yHat - Real.sin θ) ^ 2) := by
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  set zHat : ℂ := (xHat : ℂ) + (yHat : ℂ) * Complex.I
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have hz_re : z.re = Real.cos θ := by
    simpa only [z, mul_comm Complex.I] using Complex.exp_ofReal_mul_I_re θ
  have hz_im : z.im = Real.sin θ := by
    simpa only [z, mul_comm Complex.I] using Complex.exp_ofReal_mul_I_im θ
  have hdiff_sq : ‖zHat - z‖ ^ 2 = (xHat - Real.cos θ) ^ 2 + (yHat - Real.sin θ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [zHat, hz_re, hz_im, sq]
  rw [← hdiff_sq]
  by_cases hclose : ‖zHat - z‖ < 1 / 2
  · have hzHat_lb : 1 / 2 < ‖zHat‖ := by
      have htri := norm_sub_norm_le z zHat
      rw [hz_norm, norm_sub_rev] at htri
      linarith
    have hzHat_pos : 0 < ‖zHat‖ := by linarith
    have hzHat_ne : zHat ≠ 0 := norm_pos_iff.mp hzHat_pos
    have hunit :
        Complex.exp (Complex.I * (twoAnglePhaseEst xHat yHat : ℂ)) =
          ((‖zHat‖⁻¹ : ℝ) : ℂ) * zHat := by
      have hpolar := Complex.norm_mul_exp_arg_mul_I zHat
      have hnorm_ne : (‖zHat‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzHat_pos)
      calc
        Complex.exp (Complex.I * (twoAnglePhaseEst xHat yHat : ℂ))
          = Complex.exp ((Complex.arg zHat : ℂ) * Complex.I) := by
            simp [twoAnglePhaseEst, zHat, mul_comm]
        _ = ((‖zHat‖⁻¹ : ℝ) : ℂ) *
              ((‖zHat‖ : ℂ) * Complex.exp ((Complex.arg zHat : ℂ) * Complex.I)) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hzHat_pos),
              Complex.ofReal_one, one_mul]
        _ = ((‖zHat‖⁻¹ : ℝ) : ℂ) * zHat := by rw [hpolar]
    have hproj :
        ‖Complex.exp (Complex.I * (twoAnglePhaseEst xHat yHat : ℂ)) - z‖ ≤
          4 * ‖zHat - z‖ := by
      rw [hunit]
      have hsplit : ((‖zHat‖⁻¹ : ℝ) : ℂ) * zHat - z =
          ((‖zHat‖⁻¹ : ℝ) : ℂ) * ((zHat - z) + ((1 - ‖zHat‖ : ℝ) : ℂ) * z) := by
        push_cast
        have hne : (‖zHat‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzHat_pos)
        field_simp [hne]
        ring
      rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzHat_pos)]
      have h1 : ‖(zHat - z) + ((1 - ‖zHat‖ : ℝ) : ℂ) * z‖ ≤ 2 * ‖zHat - z‖ := by
        calc
          ‖(zHat - z) + ((1 - ‖zHat‖ : ℝ) : ℂ) * z‖
            ≤ ‖zHat - z‖ + ‖((1 - ‖zHat‖ : ℝ) : ℂ) * z‖ := norm_add_le _ _
          _ = ‖zHat - z‖ + |1 - ‖zHat‖| := by
            rw [norm_mul, hz_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖zHat - z‖ + ‖zHat - z‖ := by
            have hrev : |1 - ‖zHat‖| = |‖z‖ - ‖zHat‖| := by rw [hz_norm]
            rw [hrev]
            have hle := abs_norm_sub_norm_le z zHat
            rw [norm_sub_rev] at hle
            linarith
          _ = 2 * ‖zHat - z‖ := by ring
      have hinv : ‖zHat‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hzHat_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc
        ‖zHat‖⁻¹ * ‖(zHat - z) + ((1 - ‖zHat‖ : ℝ) : ℂ) * z‖
          ≤ ‖zHat‖⁻¹ * (2 * ‖zHat - z‖) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hzHat_pos))
        _ ≤ 2 * (2 * ‖zHat - z‖) := by nlinarith [norm_nonneg (zHat - z)]
        _ = 4 * ‖zHat - z‖ := by ring
    have hchord := abs_angle_toReal_le_chord (twoAnglePhaseEst xHat yHat) θ
    have hle : |((twoAnglePhaseEst xHat yHat - θ : ℝ) : Real.Angle).toReal| ≤
        2 * Real.pi * ‖zHat - z‖ := by
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs] at hsq
    nlinarith
  · have hge : 1 / 2 ≤ ‖zHat - z‖ := le_of_not_gt hclose
    have hsq : 1 / 4 ≤ ‖zHat - z‖ ^ 2 := by nlinarith
    have hpi_le : |((twoAnglePhaseEst xHat yHat - θ : ℝ) : Real.Angle).toReal| ≤ Real.pi :=
      Real.Angle.abs_toReal_le_pi _
    have hangle_sq : (((twoAnglePhaseEst xHat yHat - θ : ℝ) : Real.Angle).toReal) ^ 2 ≤
        Real.pi ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hpi_le 2
    nlinarith [sq_nonneg Real.pi]

/-- Mean squared error bound for `clampedSinOmega` (`main.tex:136-138`):
if each of the four squared-amplitude estimators has MSE at most `1 / (4 N)` (as achieved by `N`
i.i.d. projective measurements via `bernoulli_sampleMean_mse_le`), then `clampedSinOmega` has MSE
at most `784 / (N * sin² φ * s_min⁶)`. -/
theorem clampedSinOmega_mse_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν]
    {φ ra rb rab sab smin y : ℝ} {N : ℕ}
    (hs_pos : 0 < smin) (hs_le : smin ≤ 1)
    (hra_lo : smin ≤ ra) (hra_hi : ra ≤ 1)
    (hrb_lo : smin ≤ rb) (hrb_hi : rb ≤ 1)
    (hrab_lo : smin ≤ rab)
    (hφ : Real.sin φ ≠ 0) (hN : 0 < N)
    (hy_lo : -1 ≤ y) (hy_hi : y ≤ 1)
    (hy_eq : y = sinOmegaFormula φ (ra ^ 2) (rb ^ 2) (rab ^ 2) (sab ^ 2))
    (Pa Pb Pab Ps : Ω → ℝ)
    (hPa_int : Integrable (fun ω ↦ (Pa ω - ra ^ 2) ^ 2) ν)
    (hPb_int : Integrable (fun ω ↦ (Pb ω - rb ^ 2) ^ 2) ν)
    (hPab_int : Integrable (fun ω ↦ (Pab ω - rab ^ 2) ^ 2) ν)
    (hPs_int : Integrable (fun ω ↦ (Ps ω - sab ^ 2) ^ 2) ν)
    (hEst_meas : AEStronglyMeasurable (fun ω ↦ clampedSinOmega φ (Pa ω) (Pb ω) (Pab ω) (Ps ω)) ν)
    (hPa_mse : ∫ ω, (Pa ω - ra ^ 2) ^ 2 ∂ν ≤ 1 / (4 * (N : ℝ)))
    (hPb_mse : ∫ ω, (Pb ω - rb ^ 2) ^ 2 ∂ν ≤ 1 / (4 * (N : ℝ)))
    (hPab_mse : ∫ ω, (Pab ω - rab ^ 2) ^ 2 ∂ν ≤ 1 / (4 * (N : ℝ)))
    (hPs_mse : ∫ ω, (Ps ω - sab ^ 2) ^ 2 ∂ν ≤ 1 / (4 * (N : ℝ))) :
    ∫ ω, (clampedSinOmega φ (Pa ω) (Pb ω) (Pab ω) (Ps ω) - y) ^ 2 ∂ν ≤
      784 / ((N : ℝ) * Real.sin φ ^ 2 * smin ^ 6) := by
  have hC_nonneg : 0 ≤ 784 / (Real.sin φ ^ 2 * smin ^ 6) := by positivity
  have hEst_int :
      Integrable (fun ω ↦ (clampedSinOmega φ (Pa ω) (Pb ω) (Pab ω) (Ps ω) - y) ^ 2) ν := by
    refine Integrable.of_bound ((hEst_meas.sub aestronglyMeasurable_const).pow 2) 4
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hlo : -1 ≤ clampedSinOmega φ (Pa ω) (Pb ω) (Pab ω) (Ps ω) := le_max_left _ _
    have hhi : clampedSinOmega φ (Pa ω) (Pb ω) (Pab ω) (Ps ω) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have h12 : Integrable (fun ω ↦ (Pa ω - ra ^ 2) ^ 2 + (Pb ω - rb ^ 2) ^ 2) ν :=
    hPa_int.add hPb_int
  have h123 : Integrable
      (fun ω ↦ (Pa ω - ra ^ 2) ^ 2 + (Pb ω - rb ^ 2) ^ 2 + (Pab ω - rab ^ 2) ^ 2) ν :=
    h12.add hPab_int
  have hrhs_int :
      Integrable (fun ω ↦ (784 / (Real.sin φ ^ 2 * smin ^ 6)) *
        ((Pa ω - ra ^ 2) ^ 2 + (Pb ω - rb ^ 2) ^ 2 +
          (Pab ω - rab ^ 2) ^ 2 + (Ps ω - sab ^ 2) ^ 2)) ν :=
    (h123.add hPs_int).const_mul _
  calc
    ∫ ω, (clampedSinOmega φ (Pa ω) (Pb ω) (Pab ω) (Ps ω) - y) ^ 2 ∂ν
      ≤ ∫ ω, (784 / (Real.sin φ ^ 2 * smin ^ 6)) *
          ((Pa ω - ra ^ 2) ^ 2 + (Pb ω - rb ^ 2) ^ 2 +
            (Pab ω - rab ^ 2) ^ 2 + (Ps ω - sab ^ 2) ^ 2) ∂ν := by
        refine integral_mono hEst_int hrhs_int fun ω ↦ ?_
        exact clampedSinOmega_sq_error_le hs_pos hs_le hra_lo hra_hi hrb_lo hrb_hi
          hrab_lo hφ hy_lo hy_hi hy_eq
    _ = (784 / (Real.sin φ ^ 2 * smin ^ 6)) *
          ((∫ ω, (Pa ω - ra ^ 2) ^ 2 ∂ν) + (∫ ω, (Pb ω - rb ^ 2) ^ 2 ∂ν) +
            (∫ ω, (Pab ω - rab ^ 2) ^ 2 ∂ν) + (∫ ω, (Ps ω - sab ^ 2) ^ 2 ∂ν)) := by
        rw [integral_const_mul, integral_add h123 hPs_int, integral_add h12 hPab_int,
          integral_add hPa_int hPb_int]
    _ ≤ (784 / (Real.sin φ ^ 2 * smin ^ 6)) * (1 / (N : ℝ)) := by
        have hsum :
            (∫ ω, (Pa ω - ra ^ 2) ^ 2 ∂ν) + (∫ ω, (Pb ω - rb ^ 2) ^ 2 ∂ν) +
              (∫ ω, (Pab ω - rab ^ 2) ^ 2 ∂ν) + (∫ ω, (Ps ω - sab ^ 2) ^ 2 ∂ν) ≤
            1 / (N : ℝ) := by
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
          have h4 : 1 / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) +
              1 / (4 * (N : ℝ)) = 1 / (N : ℝ) := by
            field_simp [hN_ne]; ring
          linarith
        exact mul_le_mul_of_nonneg_left hsum hC_nonneg
    _ = 784 / ((N : ℝ) * Real.sin φ ^ 2 * smin ^ 6) := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
        have hs_ne : smin ^ 6 ≠ 0 := pow_ne_zero 6 (ne_of_gt hs_pos)
        have hsin_ne : Real.sin φ ^ 2 ≠ 0 := pow_ne_zero 2 hφ
        field_simp [hN_ne, hs_ne, hsin_ne]

/-- Two-angle Sandwich phase estimation MSE bound (`main.tex:132, 136-138`):
combining `φ₁ = π / 4` and `φ₂ = 3 π / 4` (with `sin² φ₁ = sin² φ₂ = 1 / 2`) using `N` projective
measurements per observable yields circular phase MSE at most `12544 π² / (N s_min⁶)`. In
particular, `Θ(m s_min^{-6})` projective measurements suffice for MSE at most `1 / m`. -/
theorem twoAnglePhaseEst_mse_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν]
    {δ smin : ℝ} {N : ℕ}
    (hs_pos : 0 < smin) (hN : 0 < N)
    (XHat YHat : Ω → ℝ)
    (hX_int : Integrable (fun ω ↦ (XHat ω - Real.cos (δ + Real.pi / 4)) ^ 2) ν)
    (hY_int : Integrable (fun ω ↦ (YHat ω - Real.sin (δ + Real.pi / 4)) ^ 2) ν)
    (hEst_meas : AEStronglyMeasurable (fun ω ↦ twoAnglePhaseEst (XHat ω) (YHat ω)) ν)
    (hX_mse : ∫ ω, (XHat ω - Real.cos (δ + Real.pi / 4)) ^ 2 ∂ν ≤
      1568 / ((N : ℝ) * smin ^ 6))
    (hY_mse : ∫ ω, (YHat ω - Real.sin (δ + Real.pi / 4)) ^ 2 ∂ν ≤
      1568 / ((N : ℝ) * smin ^ 6)) :
    ∫ ω, (((twoAnglePhaseEst (XHat ω) (YHat ω) - (δ + Real.pi / 4) : ℝ) : Real.Angle).toReal) ^ 2
        ∂ν ≤ 12544 * Real.pi ^ 2 / ((N : ℝ) * smin ^ 6) := by
  have htoReal_eq (t : ℝ) :
      ((t : Real.Angle).toReal) = Complex.arg (Complex.exp ((t : ℂ) * Complex.I)) := by
    have h := Real.Angle.arg_toCircle (t : Real.Angle)
    rw [Real.Angle.toCircle_coe, Circle.coe_exp] at h
    exact (Complex.arg_coe_angle_eq_iff_eq_toReal.mp h).symm
  have htoReal_meas : Measurable (fun t : ℝ ↦ ((t : Real.Angle).toReal) ^ 2) := by
    simp_rw [htoReal_eq]
    exact (Complex.measurable_arg.comp
      (Complex.continuous_exp.measurable.comp
        (Complex.continuous_ofReal.measurable.mul measurable_const))).pow_const 2
  have hEst_int :
      Integrable (fun ω ↦
        (((twoAnglePhaseEst (XHat ω) (YHat ω) - (δ + Real.pi / 4) : ℝ) : Real.Angle).toReal) ^ 2)
        ν := by
    refine Integrable.of_bound
      ((htoReal_meas.comp_aemeasurable
        (hEst_meas.sub aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable)
      (Real.pi ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle := Real.Angle.abs_toReal_le_pi
      ((twoAnglePhaseEst (XHat ω) (YHat ω) - (δ + Real.pi / 4) : ℝ) : Real.Angle)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hrhs_int :
      Integrable (fun ω ↦ 4 * Real.pi ^ 2 *
        ((XHat ω - Real.cos (δ + Real.pi / 4)) ^ 2 +
          (YHat ω - Real.sin (δ + Real.pi / 4)) ^ 2)) ν :=
    (hX_int.add hY_int).const_mul _
  calc
    ∫ ω, (((twoAnglePhaseEst (XHat ω) (YHat ω) - (δ + Real.pi / 4) : ℝ) : Real.Angle).toReal) ^ 2 ∂ν
      ≤ ∫ ω, 4 * Real.pi ^ 2 *
          ((XHat ω - Real.cos (δ + Real.pi / 4)) ^ 2 +
            (YHat ω - Real.sin (δ + Real.pi / 4)) ^ 2) ∂ν := by
        refine integral_mono hEst_int hrhs_int fun ω ↦ ?_
        exact twoAnglePhaseEst_sq_error_le (δ + Real.pi / 4) (XHat ω) (YHat ω)
    _ = 4 * Real.pi ^ 2 *
          ((∫ ω, (XHat ω - Real.cos (δ + Real.pi / 4)) ^ 2 ∂ν) +
            (∫ ω, (YHat ω - Real.sin (δ + Real.pi / 4)) ^ 2 ∂ν)) := by
        rw [integral_const_mul, integral_add hX_int hY_int]
    _ ≤ 4 * Real.pi ^ 2 * (1568 / ((N : ℝ) * smin ^ 6) + 1568 / ((N : ℝ) * smin ^ 6)) := by
        have hpi2 : 0 ≤ 4 * Real.pi ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add hX_mse hY_mse) hpi2
    _ = 12544 * Real.pi ^ 2 / ((N : ℝ) * smin ^ 6) := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
        have hs_ne : smin ^ 6 ≠ 0 := pow_ne_zero 6 (ne_of_gt hs_pos)
        field_simp [hN_ne, hs_ne]
        ring

end Papers.arxiv_2507_23716

end

