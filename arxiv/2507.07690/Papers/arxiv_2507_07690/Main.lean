module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harpreet Singh, Malay K. Nandy, "Trapped
   string states in AdS$_5$ black hole geometry: A path toward Hawking radiation",
   arXiv:2507.07690 (v1), https://arxiv.org/abs/2507.07690. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07690.AngularSector
public import Papers.arxiv_2507_07690.Geometry
public import Papers.arxiv_2507_07690.Hamiltonian
public import Papers.arxiv_2507_07690.QuantumDynamics
public import Papers.arxiv_2507_07690.StretchedHorizon

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Synthesis: Closed Bosonic Strings in AdS$_5$--Schwarzschild Spacetime

End-to-end synthesis of Sections 2--7 of Harpreet Singh and Malay K. Nandy,
*Trapped string states in AdS$_5$ black hole geometry: A path toward Hawking radiation*
(`arXiv:2507.07690v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Bridge between `QuantumDynamics.angularODE` (Eq. (33)) and
  `AngularSector.IsAngularComplexODESolOn` (Eq. (65)), showing that `angThetaSol` solves
  Eq. (33) on `(0, π / 2)`;
- Combined 4D separated trapped-string wavefunction `trappedWavefunction` uniting the sinusoidal
  time/azimuthal modes (`timeSol`, `phiSol`), shifted radial Hermite modes (`radialEigenfn`),
  and confluent Heun angular modes (`angThetaSol`);
- Unconditional quantized eigenmode existence across all three stretched-horizon regimes
  (`caseI_trapped_string_full_existence`, `caseII_trapped_string_full_existence`,
  `caseIII_trapped_string_full_existence`);
- Combined probability density properties matching Figures 5--10 and summary
  of all four verified local source discrepancies (`all_errata_verified`).

Formalization notes: four local discrepancies in `Singh-Nandy-10july2025.tex` (lines 385,
546--563, 603--632, and 711) are refuted by standard-Lean-axioms counterexamples and repaired
sharply; see `Papers/arxiv_2507_07690/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Papers.arxiv_2507_07690

/-! ### 1. Bridge Between `angularODE` (Eq. (33)) and
`IsAngularComplexODESolOn` (Eq. (65)) -/

/-- Exact equivalence between solving `angularODE` (Eq. (33)) and solving
`IsAngularComplexODESolOn` (Eq. (65)) with parameters `(angK1, angK2, angK3)` when
`α' ≠ 0`, `ħ ≠ 0`, and `cos θ ≠ 0` on `S`. -/
theorem angularODE_eq_zero_iff_isAngularComplexODESolOn {α' ħ : ℝ} (hα : α' ≠ 0) (hħ : ħ ≠ 0)
    (r₀ k K κ : ℝ) (Θ : ℝ → ℂ) (S : Set ℝ) (hcos : ∀ θ ∈ S, Real.cos θ ≠ 0) :
    (∀ θ ∈ S, DifferentiableAt ℝ Θ θ ∧ DifferentiableAt ℝ (deriv Θ) θ ∧
      angularODE α' ħ k K r₀ κ Θ θ = 0) ↔
      IsAngularComplexODESolOn ((angK1 α' ħ r₀ k : ℝ) : ℂ) ((angK2 α' ħ K : ℝ) : ℂ)
        ((angK3 α' ħ κ : ℝ) : ℂ) Θ S := by
  have hc : ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hα) (pow_ne_zero 2 hħ))
  have hmul (θ : ℝ) (hθc : Real.cos θ ≠ 0) :
      ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
          (-(((angK1 α' ħ r₀ k : ℝ) : ℂ) * (Real.sin θ : ℂ) ^ 2) -
            ((angK2 α' ħ K : ℝ) : ℂ) / (Real.cos θ : ℂ) ^ 2 +
            ((angK3 α' ħ κ : ℝ) : ℂ)) =
        ((-k ^ 2 * r₀ ^ 4 / (4 * Real.pi * α') * Real.sin θ ^ 2 -
          K ^ 2 / Real.cos θ ^ 2 + κ : ℝ) : ℂ) := by
    rw [angK1_apply, angK2_apply, angK3_apply]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hα,
      Complex.ofReal_ne_zero.mpr hħ, Complex.ofReal_ne_zero.mpr hθc]
  rw [isAngularComplexODESolOn_iff]
  refine forall₂_congr fun θ hθ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [angularODE_apply, ← hmul θ (hcos θ hθ)]
  have hid : ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * deriv (deriv Θ) θ +
      ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) *
        (-(((angK1 α' ħ r₀ k : ℝ) : ℂ) * (Real.sin θ : ℂ) ^ 2) -
          ((angK2 α' ħ K : ℝ) : ℂ) / (Real.cos θ : ℂ) ^ 2 +
          ((angK3 α' ħ κ : ℝ) : ℂ)) * Θ θ =
      ((Real.pi * α' * ħ ^ 2 : ℝ) : ℂ) * (deriv (deriv Θ) θ +
        (-(((angK1 α' ħ r₀ k : ℝ) : ℂ) * (Real.sin θ : ℂ) ^ 2) -
          ((angK2 α' ħ K : ℝ) : ℂ) / (Real.cos θ : ℂ) ^ 2 +
          ((angK3 α' ħ κ : ℝ) : ℂ)) * Θ θ) := by ring
  rw [hid, mul_eq_zero, or_iff_right hc]

/-- Confluent Heun angular solution Eq. (71) expressed directly in terms of physical
parameters `(α', ħ, r₀, k, K, κ)` and integration constants `(c₁, c₂)`. -/
def trappedAngularSol (α' ħ r₀ k K κ : ℝ) (c₁ c₂ : ℂ) (θ : ℝ) : ℂ :=
  let k₁ : ℂ := ((angK1 α' ħ r₀ k : ℝ) : ℂ)
  let k₂ : ℂ := ((angK2 α' ħ K : ℝ) : ℂ)
  let k₃ : ℂ := ((angK3 α' ħ κ : ℝ) : ℂ)
  angThetaSol (heunAlpha (angA k₂ k₃)) (heunBeta (angB k₁ k₂ k₃)) (heunDelta (angC k₂)) c₁ c₂
    ((Real.sin θ : ℂ) ^ 2)

theorem trappedAngularSol_def (α' ħ r₀ k K κ : ℝ) (c₁ c₂ : ℂ) :
    trappedAngularSol α' ħ r₀ k K κ c₁ c₂ = fun θ ↦
      angThetaSol (heunAlpha (angA (angK2 α' ħ K) (angK3 α' ħ κ)))
        (heunBeta (angB (angK1 α' ħ r₀ k) (angK2 α' ħ K) (angK3 α' ħ κ)))
        (heunDelta (angC (angK2 α' ħ K))) c₁ c₂ ((Real.sin θ : ℂ) ^ 2) := by rfl

@[simp] theorem trappedAngularSol_apply (α' ħ r₀ k K κ : ℝ) (c₁ c₂ : ℂ) (θ : ℝ) :
    trappedAngularSol α' ħ r₀ k K κ c₁ c₂ θ =
      angThetaSol (heunAlpha (angA (angK2 α' ħ K) (angK3 α' ħ κ)))
        (heunBeta (angB (angK1 α' ħ r₀ k) (angK2 α' ħ K) (angK3 α' ħ κ)))
        (heunDelta (angC (angK2 α' ħ K))) c₁ c₂ ((Real.sin θ : ℂ) ^ 2) := by rfl

/-- `trappedAngularSol` solves the separated angular ODE Eq. (33) everywhere on `(0, π / 2)`
whenever `α' ≠ 0` and `ħ ≠ 0`. -/
theorem angularODE_trappedAngularSol {α' ħ : ℝ} (hα : α' ≠ 0) (hħ : ħ ≠ 0)
    (r₀ k K κ : ℝ) (c₁ c₂ : ℂ) :
    ∀ θ ∈ Ioo 0 (Real.pi / 2),
      DifferentiableAt ℝ (trappedAngularSol α' ħ r₀ k K κ c₁ c₂) θ ∧
      DifferentiableAt ℝ (deriv (trappedAngularSol α' ħ r₀ k K κ c₁ c₂)) θ ∧
      angularODE α' ħ k K r₀ κ (trappedAngularSol α' ħ r₀ k K κ c₁ c₂) θ = 0 := by
  have hcos : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), Real.cos θ ≠ 0 := fun θ hθ ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
  refine (angularODE_eq_zero_iff_isAngularComplexODESolOn hα hħ r₀ k K κ _ _ hcos).mpr ?_
  simpa only [trappedAngularSol_def] using
    isAngularComplexODESolOn_angThetaSol_params (angK1 α' ħ r₀ k) (angK2 α' ħ K) (angK3 α' ħ κ)
      c₁ c₂

/-! ### 2. Full 4D Trapped-String Wavefunction and Quantized Mode Synthesis -/

/-- Full separated 4D trapped-string wavefunction
`Ψₙ(r, θ, φ, t) = Rₙ(r - r_trap) Θ(θ) Φ(φ) T(t)` combining Sections 4--7. -/
def trappedWavefunction (α' ħ r₀ k K κ α₂ ω ε : ℝ) (n : ℕ) (c₁ c₂ C₁ C₂ C₃ C₄ : ℂ)
    (r θ φ t : ℝ) : ℂ :=
  ((radialEigenfn (hermiteScale (shoMass α') ω ħ) n (r - trappingRadius r₀ α₂ (ω ^ 2)) : ℝ) : ℂ) *
    trappedAngularSol α' ħ r₀ k K κ c₁ c₂ θ *
    phiSol α' ħ K C₃ C₄ φ *
    timeSol α' ħ ε C₁ C₂ t

theorem trappedWavefunction_def (α' ħ r₀ k K κ α₂ ω ε : ℝ) (n : ℕ) (c₁ c₂ C₁ C₂ C₃ C₄ : ℂ) :
    trappedWavefunction α' ħ r₀ k K κ α₂ ω ε n c₁ c₂ C₁ C₂ C₃ C₄ = fun r θ φ t ↦
      ((radialEigenfn (hermiteScale (shoMass α') ω ħ) n
        (r - trappingRadius r₀ α₂ (ω ^ 2)) : ℝ) : ℂ) *
        trappedAngularSol α' ħ r₀ k K κ c₁ c₂ θ *
        phiSol α' ħ K C₃ C₄ φ *
        timeSol α' ħ ε C₁ C₂ t := by rfl

@[simp] theorem trappedWavefunction_apply (α' ħ r₀ k K κ α₂ ω ε : ℝ) (n : ℕ)
    (c₁ c₂ C₁ C₂ C₃ C₄ : ℂ) (r θ φ t : ℝ) :
    trappedWavefunction α' ħ r₀ k K κ α₂ ω ε n c₁ c₂ C₁ C₂ C₃ C₄ r θ φ t =
      ((radialEigenfn (hermiteScale (shoMass α') ω ħ) n
        (r - trappingRadius r₀ α₂ (ω ^ 2)) : ℝ) : ℂ) *
        trappedAngularSol α' ħ r₀ k K κ c₁ c₂ θ *
        phiSol α' ħ K C₃ C₄ φ *
        timeSol α' ħ ε C₁ C₂ t := by rfl

/-- End-to-end mode verification: whenever `(α', ħ, ω, α₁, α₂)` satisfies the harmonic oscillator
quantization condition `shoEnergy α' α₁ α₂ (ω ^ 2) = oscEigenEnergy n ħ ω`, every factor of
`trappedWavefunction` satisfies its corresponding separated ODE (`timeODE = 0`, `phiODE = 0`,
`wfApproxODE = 0`, `shoODE = 0`, `angularODE = 0`, and `IsHeunNormalFormSolOn`) with unit radial
`L²` norm. -/
theorem trappedWavefunction_satisfies_separated_equations {α' ħ ω : ℝ} (hα : 0 < α')
    (hħ : 0 < ħ) (hω : 0 < ω) (r₀ k K κ α₁ α₂ ε : ℝ) (n : ℕ)
    (hE : shoEnergy α' α₁ α₂ (ω ^ 2) = oscEigenEnergy n ħ ω) (c₁ c₂ C₁ C₂ C₃ C₄ : ℂ) :
    let a := hermiteScale (shoMass α') ω ħ
    let R := fun x : ℝ ↦ radialEigenfn a n (x + α₂ / (2 * ω ^ 2))
    let Θ := trappedAngularSol α' ħ r₀ k K κ c₁ c₂
    let Φ := phiSol α' ħ K C₃ C₄
    let T := timeSol α' ħ ε C₁ C₂
    (∀ r θ φ t : ℝ,
      trappedWavefunction α' ħ r₀ k K κ α₂ ω ε n c₁ c₂ C₁ C₂ C₃ C₄ r θ φ t =
        ((R (r - r₀) : ℝ) : ℂ) * Θ θ * Φ φ * T t) ∧
    (∀ t : ℝ, timeODE α' ħ ε T t = 0) ∧
    (∀ φ : ℝ, phiODE α' ħ K Φ φ = 0) ∧
    (∀ x : ℝ, wfApproxODE α' ħ α₁ α₂ (ω ^ 2) R x = 0) ∧
    (∀ ξ : ℝ, shoODE (shoMass α') ħ ω (oscEigenEnergy n ħ ω) (radialEigenfn a n) ξ = 0) ∧
    (∫ ξ : ℝ, radialEigenfn a n ξ ^ 2 = 1) ∧
    (∀ θ ∈ Ioo 0 (Real.pi / 2), angularODE α' ħ k K r₀ κ Θ θ = 0) ∧
    SpecialFunctions.IsHeunNormalFormSolOn
      (heunAlpha (angA (angK2 α' ħ K) (angK3 α' ħ κ)))
      (heunBeta (angB (angK1 α' ħ r₀ k) (angK2 α' ħ K) (angK3 α' ħ κ)))
      heunGamma
      (heunDelta (angC (angK2 α' ħ K)))
      (angYSol (heunAlpha (angA (angK2 α' ħ K) (angK3 α' ħ κ)))
        (heunBeta (angB (angK1 α' ħ r₀ k) (angK2 α' ħ K) (angK3 α' ħ κ)))
        (heunDelta (angC (angK2 α' ħ K))) c₁ c₂)
      angPhysicalDomain := by
  intro a R Θ Φ T
  have hm : 0 < shoMass α' := by rw [shoMass_apply]; positivity
  have ha : 0 < a := by dsimp [a]; rw [hermiteScale_apply]; positivity
  have hshift : ∀ r : ℝ, r - trappingRadius r₀ α₂ (ω ^ 2) = r - r₀ + α₂ / (2 * ω ^ 2) := by
    intro r; rw [trappingRadius_apply]; ring
  refine ⟨fun r θ φ t ↦ by simp only [trappedWavefunction_apply, hshift]; rfl,
    fun t ↦ timeSol_solves_timeODE hα hħ.ne' ε C₁ C₂ t,
    fun φ ↦ phiSol_solves_phiODE hα hħ.ne' K C₃ C₄ φ,
    fun x ↦ radialEigenfn_solves_wfApproxODE hα hω hħ n hE x,
    fun ξ ↦ radialEigenfn_solves_sho hm hω hħ n ξ,
    radialEigenfn_norm_sq ha n,
    fun θ hθ ↦ (angularODE_trappedAngularSol hα.ne' hħ.ne' r₀ k K κ c₁ c₂ θ hθ).2.2,
    isHeunNormalFormSolOn_angYSol _ _ _ c₁ c₂⟩

/-- Given `α₃ > 0`, `α₂² > 4 α₁ α₃`, `ħ > 0`, and `n : ℕ`, there exists a unique positive Regge
slope `α'` tuning `shoEnergy` exactly to `oscEigenEnergy n ħ (√α₃)`. -/
theorem tunedReggeSlope_shoEnergy_eq_oscEigenEnergy {α₁ α₂ α₃ ħ : ℝ} (hα₃ : 0 < α₃)
    (hdisc : 4 * α₁ * α₃ < α₂ ^ 2) (hħ : 0 < ħ) (n : ℕ) :
    let ω := Real.sqrt α₃
    let Δ := α₂ ^ 2 / (4 * α₃) - α₁
    let α' := (Δ / (2 * ((n : ℝ) + 1 / 2) * ħ * ω)) ^ 2 / Real.pi
    0 < α' ∧ 0 < ω ∧ ω ^ 2 = α₃ ∧
      shoEnergy α' α₁ α₂ α₃ = oscEigenEnergy n ħ ω ∧
      0 < shoEnergy α' α₁ α₂ α₃ := by
  intro ω Δ α'
  have hω : 0 < ω := Real.sqrt_pos.mpr hα₃
  have hω2 : ω ^ 2 = α₃ := Real.sq_sqrt hα₃.le
  have hΔ : 0 < Δ := by
    dsimp [Δ]; rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
  have hn_pos : 0 < (n : ℝ) + 1 / 2 := by positivity
  have hden : 0 < 2 * ((n : ℝ) + 1 / 2) * ħ * ω := by positivity
  have hα' : 0 < α' := by
    dsimp [α']
    exact div_pos (sq_pos_of_pos (div_pos hΔ hden)) Real.pi_pos
  have hsqrt_pa : Real.sqrt (Real.pi * α') = Δ / (2 * ((n : ℝ) + 1 / 2) * ħ * ω) := by
    dsimp [α']
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sqrt_sq (div_pos hΔ hden).le]
  have hE : shoEnergy α' α₁ α₂ α₃ = oscEigenEnergy n ħ ω := by
    rw [shoEnergy_apply, oscEigenEnergy_apply, hsqrt_pa]
    change Δ / (2 * (Δ / (2 * ((n : ℝ) + 1 / 2) * ħ * ω))) = ((n : ℝ) + 1 / 2) * ħ * ω
    field_simp [hΔ.ne', hden.ne']
  refine ⟨hα', hω, hω2, hE, ?_⟩
  rw [hE, oscEigenEnergy_apply]
  positivity

private theorem trapped_mode_of_horizon {μ ε ħ r₀ κ : ℝ} (hħ : 0 < ħ) (k K : ℝ) (n : ℕ)
    (c₁ c₂ C₁ C₂ C₃ C₄ : ℂ) (hr₀_gt : Real.sqrt μ < r₀)
    (htrap : r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε))
    (h3 : 0 < alpha3 μ 0 r₀ κ ε)
    (hdisc : 4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε < alpha2 μ 0 r₀ κ ε ^ 2) :
    ∃ α' ω E : ℝ,
      0 < α' ∧ 0 < ω ∧ ω ^ 2 = alpha3 μ 0 r₀ κ ε ∧
      E = shoEnergy α' (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      E = oscEigenEnergy n ħ ω ∧ 0 < E ∧
      Real.sqrt μ < r₀ ∧ r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      (∀ t, timeODE α' ħ ε (timeSol α' ħ ε C₁ C₂) t = 0) ∧
      (∀ φ, phiODE α' ħ K (phiSol α' ħ K C₃ C₄) φ = 0) ∧
      (∀ x, wfApproxODE α' ħ (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε)
        (fun y ↦ radialEigenfn (hermiteScale (shoMass α') ω ħ) n
          (y + alpha2 μ 0 r₀ κ ε / (2 * ω ^ 2))) x = 0) ∧
      (∫ ξ : ℝ, radialEigenfn (hermiteScale (shoMass α') ω ħ) n ξ ^ 2 = 1) ∧
      (∀ θ ∈ Ioo 0 (Real.pi / 2),
        angularODE α' ħ k K r₀ κ (trappedAngularSol α' ħ r₀ k K κ c₁ c₂) θ = 0) := by
  obtain ⟨hα', hω, hω2, hE, hE_pos⟩ :=
    tunedReggeSlope_shoEnergy_eq_oscEigenEnergy h3 hdisc hħ n
  let α' := (alpha2 μ 0 r₀ κ ε ^ 2 / (4 * alpha3 μ 0 r₀ κ ε) - alpha1 μ 0 r₀ κ ε) ^ 2 /
    (2 * ((n : ℝ) + 1 / 2) * ħ * Real.sqrt (alpha3 μ 0 r₀ κ ε)) ^ 2 / Real.pi
  let ω := Real.sqrt (alpha3 μ 0 r₀ κ ε)
  have hα'_eq :
      ((alpha2 μ 0 r₀ κ ε ^ 2 / (4 * alpha3 μ 0 r₀ κ ε) - alpha1 μ 0 r₀ κ ε) /
        (2 * ((n : ℝ) + 1 / 2) * ħ * ω)) ^ 2 / Real.pi = α' := by
    dsimp [α', ω]; rw [div_pow]
  rw [hα'_eq] at hα' hE hE_pos
  have ha : 0 < hermiteScale (shoMass α') ω ħ := by
    rw [hermiteScale_apply, shoMass_apply]; positivity
  refine ⟨α', ω, oscEigenEnergy n ħ ω, hα', hω, hω2, hE.symm, rfl,
    by rw [← hE]; exact hE_pos, hr₀_gt, htrap,
    fun t ↦ timeSol_solves_timeODE hα' hħ.ne' ε C₁ C₂ t,
    fun φ ↦ phiSol_solves_phiODE hα' hħ.ne' K C₃ C₄ φ,
    fun x ↦ ?_,
    radialEigenfn_norm_sq ha n,
    fun θ hθ ↦ (angularODE_trappedAngularSol hα'.ne' hħ.ne' r₀ k K κ c₁ c₂ θ hθ).2.2⟩
  rw [← hω2]
  exact radialEigenfn_solves_wfApproxODE hα' hω hħ n (hω2.symm ▸ hE) x

/-- Full end-to-end **Case I (`α₁ = 0`)** existence of a trapped quantum string eigenstate:
for any `μ, ε, ħ > 0`, `s > thresholdRatio`, `k, K : ℝ`, `n : ℕ`, and `c₁, c₂, C₁, C₂, C₃, C₄ : ℂ`,
there exist `α' > 0`, `κ > 0`, `r₀ > √μ`, `r_trap > r₀`, `ω > 0`, and `E > 0` realizing a normalized
`n`-th trapped harmonic-oscillator mode with confluent Heun angular part. -/
theorem caseI_trapped_string_full_existence {μ ε ħ s : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hħ : 0 < ħ)
    (hs : thresholdRatio < s) (k K : ℝ) (n : ℕ) (c₁ c₂ C₁ C₂ C₃ C₄ : ℂ) :
    let κ := 4 * s * ε ^ 2 * μ
    let r₀ := Real.sqrt (caseUpperRootSq μ s)
    ∃ α' ω E : ℝ,
      0 < α' ∧ 0 < ω ∧ ω ^ 2 = alpha3 μ 0 r₀ κ ε ∧
      E = shoEnergy α' (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      E = oscEigenEnergy n ħ ω ∧ 0 < E ∧
      Real.sqrt μ < r₀ ∧ r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      (∀ t, timeODE α' ħ ε (timeSol α' ħ ε C₁ C₂) t = 0) ∧
      (∀ φ, phiODE α' ħ K (phiSol α' ħ K C₃ C₄) φ = 0) ∧
      (∀ x, wfApproxODE α' ħ (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε)
        (fun y ↦ radialEigenfn (hermiteScale (shoMass α') ω ħ) n
          (y + alpha2 μ 0 r₀ κ ε / (2 * ω ^ 2))) x = 0) ∧
      (∫ ξ : ℝ, radialEigenfn (hermiteScale (shoMass α') ω ħ) n ξ ^ 2 = 1) ∧
      (∀ θ ∈ Ioo 0 (Real.pi / 2),
        angularODE α' ħ k K r₀ κ (trappedAngularSol α' ħ r₀ k K κ c₁ c₂) θ = 0) := by
  intro κ r₀
  obtain ⟨_, _, _, _, _, hr₀_gt, _, htrap, h1, h3, _, _⟩ :=
    caseI_stretched_horizon_exists hμ hε one_pos hħ hs
  have hdisc : 4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε < alpha2 μ 0 r₀ κ ε ^ 2 := by
    have h2 := alpha2_ne_zero_of_alpha1_eq_zero_of_alpha3_pos hμ le_rfl hr₀_gt hε.ne' h1 h3
    rw [h1, mul_zero, zero_mul]
    exact sq_pos_of_ne_zero h2
  exact trapped_mode_of_horizon hħ k K n c₁ c₂ C₁ C₂ C₃ C₄ hr₀_gt htrap h3 hdisc

/-- Full end-to-end **Case II (`α₁ < 0`)** existence of a trapped quantum string eigenstate:
for any `μ, ε, ħ > 0`, `q > thresholdRatio`, `k, K : ℝ`, `n : ℕ`, and `c₁, c₂, C₁, C₂, C₃, C₄ : ℂ`,
there exist `p > 1`, `κ > 0`, `α' > 0`, `r₀ > √μ`, `r_trap > r₀`, `ω > 0`, and `E > 0` realizing
a normalized `n`-th trapped harmonic-oscillator mode with confluent Heun angular part. -/
theorem caseII_trapped_string_full_existence {μ ε ħ q : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hħ : 0 < ħ)
    (hq : thresholdRatio < q) (k K : ℝ) (n : ℕ) (c₁ c₂ C₁ C₂ C₃ C₄ : ℂ) :
    let r₀ := Real.sqrt (caseUpperRootSq μ q)
    ∃ p κ α' ω E : ℝ,
      1 < p ∧ 0 < κ ∧ p * κ = 4 * q * ε ^ 2 * μ ∧
      0 < α' ∧ 0 < ω ∧ ω ^ 2 = alpha3 μ 0 r₀ κ ε ∧
      E = shoEnergy α' (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      E = oscEigenEnergy n ħ ω ∧ 0 < E ∧
      Real.sqrt μ < r₀ ∧ r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      alpha1 μ 0 r₀ κ ε < 0 ∧
      (∀ t, timeODE α' ħ ε (timeSol α' ħ ε C₁ C₂) t = 0) ∧
      (∀ φ, phiODE α' ħ K (phiSol α' ħ K C₃ C₄) φ = 0) ∧
      (∀ x, wfApproxODE α' ħ (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε)
        (fun y ↦ radialEigenfn (hermiteScale (shoMass α') ω ħ) n
          (y + alpha2 μ 0 r₀ κ ε / (2 * ω ^ 2))) x = 0) ∧
      (∫ ξ : ℝ, radialEigenfn (hermiteScale (shoMass α') ω ħ) n ξ ^ 2 = 1) ∧
      (∀ θ ∈ Ioo 0 (Real.pi / 2),
        angularODE α' ħ k K r₀ κ (trappedAngularSol α' ħ r₀ k K κ c₁ c₂) θ = 0) := by
  intro r₀
  obtain ⟨p, κ, _, _, hp, hκ, hpκ, htrap, _, _, _, hr₀_gt, _, h1, h3, _, _⟩ :=
    caseII_stretched_horizon_exists hμ hε one_pos hħ hq
  have hdisc : 4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε < alpha2 μ 0 r₀ κ ε ^ 2 := by
    have hneg : 4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε < 0 := by nlinarith
    linarith [sq_nonneg (alpha2 μ 0 r₀ κ ε)]
  obtain ⟨α', ω, E, hα', hω, hω2, hE, hEn, hEp, hr₀', htrap', ht, hφ, hwf, hnorm, hang⟩ :=
    trapped_mode_of_horizon hħ k K n c₁ c₂ C₁ C₂ C₃ C₄ hr₀_gt htrap h3 hdisc
  exact ⟨p, κ, α', ω, E, hp, hκ, hpκ, hα', hω, hω2, hE, hEn, hEp, hr₀', htrap', h1, ht, hφ, hwf,
    hnorm, hang⟩

/-- Full end-to-end **Case III (`α₁ > 0, α₂² > 4 α₁ α₃`)** existence of a trapped quantum string
eigenstate: for any `μ, ε, ħ > 0`, `ρ ∈ (2 / 3, 1)`, `k, K : ℝ`, `n : ℕ`, and `c₁..C₄ : ℂ`, there
exist `σ > thresholdRatio`, `κ > 0`, `r₀ > √μ`, `r_trap > r₀`, `α' > 0`, `ω > 0`, and `E > 0`
realizing a normalized `n`-th trapped harmonic-oscillator mode with confluent Heun angular part. -/
theorem caseIII_trapped_string_full_existence {μ ε ħ ρ : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hħ : 0 < ħ) (hρ : ρ ∈ Set.Ioo (2 / 3) 1) (k K : ℝ) (n : ℕ) (c₁ c₂ C₁ C₂ C₃ C₄ : ℂ) :
    ∃ σ κ r₀ α' ω E : ℝ,
      thresholdRatio < σ ∧ 0 < κ ∧ r₀ = Real.sqrt (caseUpperRootSq μ σ) ∧
      0 < α' ∧ 0 < ω ∧ ω ^ 2 = alpha3 μ 0 r₀ κ ε ∧
      E = shoEnergy α' (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      E = oscEigenEnergy n ħ ω ∧ 0 < E ∧
      Real.sqrt μ < r₀ ∧ r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      0 < alpha1 μ 0 r₀ κ ε ∧ 0 < alpha3 μ 0 r₀ κ ε ∧
      4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε < alpha2 μ 0 r₀ κ ε ^ 2 ∧
      (∀ t, timeODE α' ħ ε (timeSol α' ħ ε C₁ C₂) t = 0) ∧
      (∀ φ, phiODE α' ħ K (phiSol α' ħ K C₃ C₄) φ = 0) ∧
      (∀ x, wfApproxODE α' ħ (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε)
        (fun y ↦ radialEigenfn (hermiteScale (shoMass α') ω ħ) n
          (y + alpha2 μ 0 r₀ κ ε / (2 * ω ^ 2))) x = 0) ∧
      (∫ ξ : ℝ, radialEigenfn (hermiteScale (shoMass α') ω ħ) n ξ ^ 2 = 1) ∧
      (∀ θ ∈ Ioo 0 (Real.pi / 2),
        angularODE α' ħ k K r₀ κ (trappedAngularSol α' ħ r₀ k K κ c₁ c₂) θ = 0) := by
  obtain ⟨σ, κ, r₀, _, _, hσ, hκ, hr₀_def, hr₀_gt, _, htrap, _, _, _, h1, h3, hdisc, _, _⟩ :=
    caseIII_stretched_horizon_exists hμ hε one_pos hħ hρ
  obtain ⟨α', ω, E, hα', hω, hω2, hE, hEn, hEp, hr₀', htrap', ht, hφ, hwf, hnorm, hang⟩ :=
    trapped_mode_of_horizon hħ k K n c₁ c₂ C₁ C₂ C₃ C₄ hr₀_gt htrap h3 hdisc
  exact ⟨σ, κ, r₀, α', ω, E, hσ, hκ, hr₀_def, hα', hω, hω2, hE, hEn, hEp, hr₀', htrap', h1, h3,
    hdisc, ht, hφ, hwf, hnorm, hang⟩

/-! ### 3. Combined Probability Density Figures (Figures 5--10) and Summary -/

/-- Verification for the combined probability densities `|Rₙ(ξ) Θ(η)|²` plotted in Figures
5--10 (`n ∈ {0, 1, 2}`, `a = 1`, `α = 1`, `β = 1`, `γ = 3/16`, `δ = 1`,
and `(c₁, c₂) = (1, 0)` or `(0, 1)`): unit radial normalization, nonnegative joint density,
and exact `η → 0⁺` limits `0` (when `c₂ = 0`) and `|Rₙ(ξ)|²` (when `c₁ = 0`). -/
theorem combined_probability_density_figs_witness :
    (∀ n : ℕ, ∫ ξ : ℝ, radialEigenfn 1 n ξ ^ 2 = 1) ∧
    (∀ n : ℕ, ∀ c₁ c₂ : ℂ, ∀ ξ η : ℝ,
      0 ≤ ‖(radialEigenfn 1 n ξ : ℂ) * angThetaSol 1 1 1 c₁ c₂ (η : ℂ)‖ ^ 2) ∧
    (∀ n : ℕ, ∀ ξ : ℝ,
      Tendsto (fun η : ℝ ↦ ‖(radialEigenfn 1 n ξ : ℂ) * angThetaSol 1 1 1 1 0 (η : ℂ)‖ ^ 2)
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ n : ℕ, ∀ ξ : ℝ,
      Tendsto (fun η : ℝ ↦ ‖(radialEigenfn 1 n ξ : ℂ) * angThetaSol 1 1 1 0 1 (η : ℂ)‖ ^ 2)
        (𝓝[>] 0) (𝓝 (radialEigenfn 1 n ξ ^ 2))) ∧
    (0 < radialEigenfn 1 0 0 ^ 2) := by
  have hc1 := figAngParam_witness.2.2.2.2.2.2.2.1
  have hc2 := figAngParam_witness.2.2.2.2.2.2.2.2
  have hnorm_sq (n : ℕ) (c₁ c₂ : ℂ) (ξ η : ℝ) :
      ‖(radialEigenfn 1 n ξ : ℂ) * angThetaSol 1 1 1 c₁ c₂ (η : ℂ)‖ ^ 2 =
        radialEigenfn 1 n ξ ^ 2 * ‖angThetaSol 1 1 1 c₁ c₂ (η : ℂ)‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨fun n ↦ radialEigenfn_norm_sq one_pos n, fun n c₁ c₂ ξ η ↦ sq_nonneg _,
    fun n ξ ↦ ?_, fun n ξ ↦ ?_, ?_⟩
  · simpa only [hnorm_sq, mul_zero] using
      (tendsto_const_nhds (x := radialEigenfn 1 n ξ ^ 2)).mul hc1
  · simpa only [hnorm_sq, mul_one] using
      (tendsto_const_nhds (x := radialEigenfn 1 n ξ ^ 2)).mul hc2
  · rw [radialEigenfn_apply, one_mul, Real.sqrt_one, one_mul, TauCeti.hermiteFunction_zero]
    positivity

/-- End-to-end summary of the four local source discrepancies in `Singh-Nandy-10july2025.tex`
(lines 385, 546--563, 603--632, and 711) and their verified counterexamples and sharp repairs. -/
theorem all_errata_verified :
    (alpha3Literal 1 0 2 0 1 ≠
      (1 / 2 : ℝ) * deriv (deriv (radialEffPot 0 1 (ads5MetricFn 1 0))) 2) ∧
    (alpha1 1 0 (Real.sqrt (caseUpperRootSq 1 2)) (4 * 2 * 1 ^ 2 * 1 / 10) 1 < 0 ∧
      thresholdRatio < 2 ∧
      alpha3 1 0 (Real.sqrt (caseUpperRootSq 1 2)) (4 * 2 * 1 ^ 2 * 1 / 10) 1 < 0) ∧
    (0 < alpha1 1 0 (Real.sqrt (caseUpperRootSq 1 (101 / 100)))
        (4 * (101 / 100) * 1 ^ 2 * 1 / (4 / 5)) 1 ∧
      (101 / 100 : ℝ) < thresholdRatio ∧
      0 < alpha3 1 0 (Real.sqrt (caseUpperRootSq 1 (101 / 100)))
        (4 * (101 / 100) * 1 ^ 2 * 1 / (4 / 5)) 1) ∧
    (IsEtaODESolOn 0 2 4 (fun η : ℂ ↦ 1 - η) Set.univ ∧
      IsPartialFractionAngularODESolOn (angA 2 4) (angB 0 2 4) (angC 2)
        (fun η : ℂ ↦ 1 - η) Set.univ ∧
      ¬ IsPartialFractionAngularODESolOn (angA 2 4) (angBLiteral 0 2 4) (angC 2)
        (fun η : ℂ ↦ 1 - η) Set.univ) :=
  ⟨alpha3Literal_ne_half_second_deriv.2.2,
    ⟨caseII_sufficiency_counterexample.2.2.2.2.2.2.2.2.1,
      caseII_sufficiency_counterexample.2.2.2.2.2.1,
      caseII_sufficiency_counterexample.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨caseIII_necessity_counterexample.2.2.2.2.2.2.2.2.2.1,
      caseIII_necessity_counterexample.2.2.2.1,
      caseIII_necessity_counterexample.2.2.2.2.2.2.2.2.2.2.1⟩,
    partialFraction_literal_ode_counterexample⟩

end Papers.arxiv_2507_07690

end
