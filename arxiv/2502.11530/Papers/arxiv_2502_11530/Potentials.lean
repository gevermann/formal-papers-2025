module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. S. Glavatskiy, "Non-equilibrium
   distribution function in ultra-fast processes", arXiv:2502.11530 (v1),
   https://arxiv.org/abs/2502.11530. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11530.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Equilibrium Thermodynamic Potentials, Canonical Ensemble, and Euler Extensivity

This module formalizes the suite of transient non-equilibrium thermodynamic potentials, their
canonical and grand canonical statistical-mechanical derivations, measure-theoretic subsystem
additivity on product phase spaces, and Euler extensivity relations (Eq. (11),
`submit-arxiv.tex:192-206`):

1. **Canonical ensemble free energy**: modeling the non-equilibrium canonical state via
   `MeasureTheory.gibbsMeasure` with effective energy $E(\gamma) + \tau_E \dot{E}(\gamma)$ yields
   the normalizing Helmholtz free energy
   $F_{\mathrm{can}} = -TS + \langle E \rangle + \tau_E \langle \dot{E} \rangle$.
2. **Legendre potentials** (Eq. (11)): Helmholtz free energy $F$, Gibbs free energy
   $G \equiv F - \Omega = \mu(\langle N \rangle + \tau_N \langle \dot{N} \rangle)$, enthalpy
   $H \equiv G + TS = TS + \mu(\langle N \rangle + \tau_N \langle \dot{N} \rangle)$, and internal
   energy $E_{\mathrm{tot}} = \langle E \rangle + \tau_E \langle \dot{E} \rangle = G + \Omega + TS$,
   proved directly on `nonEqGrandCanonicalMeasure`.
3. **Subsystem additivity and Euler extensivity**: additivity of the effective Hamiltonian,
   partition function (`MeasureTheory.integral_prod_mul`), grand potential $\Omega$, and canonical
   free energy $F$ across independent subsystems on product phase spaces $X_1 \times X_2$, Euler's
   identity $\Omega = -PV - p\tau_E\dot{V}$ for degree-1 homogeneous extensive potentials in
   $(V, \dot{V})$, and a witness showing $\Omega$ is not homogeneous in $\dot{V}$ alone.

## Main declarations

- `Papers.«arxiv-2502.11530».nonEqCanonicalEffectiveEnergy`,
  `Papers.«arxiv-2502.11530».nonEqCanonicalFreeEnergy`,
  `Papers.«arxiv-2502.11530».nonEqCanonicalMeasure`,
  `Papers.«arxiv-2502.11530».nonEqCanonicalFreeEnergy_eq_thermo`: canonical-ensemble derivation of
  $F = -TS + \langle E \rangle + \tau_E \langle \dot{E} \rangle$ via `MeasureTheory.gibbsMeasure`.
- `Papers.«arxiv-2502.11530».nonEqHelmholtzFreeEnergy`,
  `Papers.«arxiv-2502.11530».nonEqGibbsFreeEnergy`,
  `Papers.«arxiv-2502.11530».nonEqEnthalpy`,
  `Papers.«arxiv-2502.11530».nonEqGibbsFreeEnergy_grandCanonical`,
  `Papers.«arxiv-2502.11530».nonEqEnthalpy_grandCanonical`: Legendre thermodynamic potentials on
  the non-equilibrium grand canonical ensemble.
- `Papers.«arxiv-2502.11530».nonEqMeanEnergy_grandCanonical_eq`,
  `Papers.«arxiv-2502.11530».counterexample_eq12_meanEnergy_omits_transient`,
  `Papers.«arxiv-2502.11530».nonEqTotalEnergy_eq_euler`,
  `Papers.«arxiv-2502.11530».nonEqGrandPotential_eq_euler_extensive`,
  `Papers.«arxiv-2502.11530».nonEqHelmholtzFreeEnergy_eq_gibbs_add_grand`: Euler extensivity
  identities and transient energy relation (Eq. (11)).
- `Papers.«arxiv-2502.11530».nonEqEffectiveHamiltonian_prod`,
  `Papers.«arxiv-2502.11530».nonEqGrandPotential_prod_add`,
  `Papers.«arxiv-2502.11530».nonEqCanonicalFreeEnergy_prod_add`: measure-theoretic subsystem
  additivity on product phase spaces (`submit-arxiv.tex:192`).
- `Papers.«arxiv-2502.11530».exists_not_homog_in_dV_alone`,
  `Papers.«arxiv-2502.11530».exists_nonEqCanonical_twoState`: non-homogeneity in $\dot{V}$ alone and
  canonical two-state non-vacuity witness.

## Source correspondence

- Canonical free energy (`submit-arxiv.tex:192`): `nonEqCanonicalEffectiveEnergy`,
  `nonEqCanonicalFreeEnergy`, `nonEqCanonicalMeasure`, `nonEqCanonicalFreeEnergy_eq_thermo`.
- Subsystem additivity (`submit-arxiv.tex:192`): `nonEqEffectiveHamiltonian_prod`,
  `gibbsPartition_prod_add`, `nonEqGrandPotential_prod_add`, `nonEqCanonicalFreeEnergy_prod_add`.
- Legendre potentials and Euler extensivity (Eq. (11), `submit-arxiv.tex:192-206`):
  `nonEqHelmholtzFreeEnergy`, `nonEqGibbsFreeEnergy`, `nonEqEnthalpy`,
  `nonEqGibbsFreeEnergy_eq_euler`, `nonEqGibbsFreeEnergy_grandCanonical`,
  `nonEqEnthalpy_eq_euler`, `nonEqEnthalpy_grandCanonical`,
  `nonEqGrandPotential_eq_euler_extensive`, `nonEqHelmholtzFreeEnergy_eq_gibbs_add_grand`,
  `nonEqMeanEnergy_grandCanonical_eq`, `counterexample_eq12_meanEnergy_omits_transient`,
  `nonEqTotalEnergy_eq_euler`, `exists_not_homog_in_dV_alone`.

## Formalization notes

- In Eq. (11) (`submit-arxiv.tex:202`), $E = G + \Omega + TS$ equals the Legendre-transformed
  transient energy $E_{\mathrm{tot}} = \langle E \rangle + \tau_E \langle \dot{E} \rangle$, whereas
  the bare mean energy satisfies
  $\langle E \rangle = G + \Omega + TS - \tau_E \langle \dot{E} \rangle$ (see
  `counterexample_eq12_meanEnergy_omits_transient` and `Papers/arxiv-2502.11530/README.md`).
-/

@[expose] public section

open MeasureTheory
open scoped Topology

namespace Papers.arxiv_2502_11530

/-! ### Canonical Non-Equilibrium Ensemble (`submit-arxiv.tex:192`) -/

section CanonicalEnsemble

/-- Effective energy $E(\gamma) + \tau_E \dot{E}(\gamma)$ in the transient canonical ensemble
(grand canonical specialization with $\mu = 0$). -/
def nonEqCanonicalEffectiveEnergy {X : Type*} (E dE : X → ℝ) (τE : ℝ) (γ : X) : ℝ :=
  E γ + τE * dE γ

theorem nonEqCanonicalEffectiveEnergy_def {X : Type*} (E dE : X → ℝ) (τE : ℝ) (γ : X) :
    nonEqCanonicalEffectiveEnergy E dE τE γ = E γ + τE * dE γ :=
  rfl

theorem nonEqCanonicalEffectiveEnergy_eq_grand {X : Type*} (E N dE dN : X → ℝ)
    (τE τN : ℝ) :
    nonEqEffectiveHamiltonian E N dE dN 0 τE τN =
      nonEqCanonicalEffectiveEnergy E dE τE := by
  ext γ
  simp [nonEqEffectiveHamiltonian_def, nonEqCanonicalEffectiveEnergy_def]

variable {X : Type*} [MeasurableSpace X]

/-- Canonical non-equilibrium Helmholtz free energy $F = -T \ln \int \exp(-(E + \tau_E\dot{E})/T)
\,\mathrm{d}\nu$ (`submit-arxiv.tex:192`). -/
noncomputable def nonEqCanonicalFreeEnergy (ν : Measure X) (T τE : ℝ) (E dE : X → ℝ) : ℝ :=
  helmholtzFreeEnergy ν (1 / T) (nonEqCanonicalEffectiveEnergy E dE τE)

theorem nonEqCanonicalFreeEnergy_def (ν : Measure X) (T τE : ℝ) (E dE : X → ℝ) :
    nonEqCanonicalFreeEnergy ν T τE E dE =
      helmholtzFreeEnergy ν (1 / T) (nonEqCanonicalEffectiveEnergy E dE τE) :=
  rfl

/-- Normalized canonical transient non-equilibrium probability measure built via
`MeasureTheory.gibbsMeasure`. -/
noncomputable def nonEqCanonicalMeasure (ν : Measure X) (T τE : ℝ) (E dE : X → ℝ) : Measure X :=
  gibbsMeasure ν (1 / T) (nonEqCanonicalEffectiveEnergy E dE τE)

theorem nonEqCanonicalMeasure_def (ν : Measure X) (T τE : ℝ) (E dE : X → ℝ) :
    nonEqCanonicalMeasure ν T τE E dE =
      gibbsMeasure ν (1 / T) (nonEqCanonicalEffectiveEnergy E dE τE) :=
  rfl

/-- **Canonical free-energy identity** (`submit-arxiv.tex:192`): repeating the grand-canonical
derivation for the canonical ensemble ($\mu = 0$) gives
$F = -TS + \langle E \rangle + \tau_E \langle \dot{E} \rangle$. -/
theorem nonEqCanonicalFreeEnergy_eq_thermo {ν : Measure X} [NeZero ν] {T τE : ℝ}
    (hT : 0 < T) {E dE : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqCanonicalEffectiveEnergy E dE τE γ))) ν)
    (hE : Integrable E (nonEqCanonicalMeasure ν T τE E dE))
    (hdE : Integrable dE (nonEqCanonicalMeasure ν T τE E dE)) :
    let μcan := nonEqCanonicalMeasure ν T τE E dE
    nonEqCanonicalFreeEnergy ν T τE E dE =
      -T * nonEqShannonEntropy ν μcan + ∫ γ, E γ ∂μcan + τE * ∫ γ, dE γ ∂μcan := by
  intro μcan
  let zeroFn : X → ℝ := fun _ ↦ 0
  have hEff : nonEqEffectiveHamiltonian E zeroFn dE zeroFn 0 τE 0 =
      nonEqCanonicalEffectiveEnergy E dE τE :=
    nonEqCanonicalEffectiveEnergy_eq_grand E zeroFn dE zeroFn τE 0
  have hμ_eq : nonEqGrandCanonicalMeasure ν T 0 τE 0 E zeroFn dE zeroFn = μcan := by
    change gibbsMeasure ν (1 / T) (nonEqEffectiveHamiltonian E zeroFn dE zeroFn 0 τE 0) =
      gibbsMeasure ν (1 / T) (nonEqCanonicalEffectiveEnergy E dE τE)
    rw [hEff]
  have hF_eq : nonEqGrandPotential ν T 0 τE 0 E zeroFn dE zeroFn =
      nonEqCanonicalFreeEnergy ν T τE E dE := by
    rw [nonEqGrandPotential_def, nonEqCanonicalFreeEnergy_def, hEff]
  have hZ' : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E zeroFn dE zeroFn 0 τE 0 γ))) ν := by
    simpa only [hEff] using hZ
  have h0_int : Integrable zeroFn (nonEqGrandCanonicalMeasure ν T 0 τE 0 E zeroFn dE zeroFn) :=
    integrable_zero _ _ _
  have hgrand := nonEqGrandPotential_eq_thermo (ν := ν) hT hZ'
    (hμ_eq ▸ hE) h0_int (hμ_eq ▸ hdE) h0_int
  dsimp only at hgrand
  rw [hF_eq, hμ_eq] at hgrand
  simpa [zeroFn] using hgrand

end CanonicalEnsemble

/-! ### Measure-Theoretic Subsystem Additivity on Product Phase Spaces (`submit-arxiv.tex:192`) -/

section SubsystemAdditivity

/-- Additivity of the effective non-equilibrium Hamiltonian across two decoupled subsystems on
$X_1 \times X_2$ (`submit-arxiv.tex:192`). -/
theorem nonEqEffectiveHamiltonian_prod {X₁ X₂ : Type*}
    (E₁ N₁ dE₁ dN₁ : X₁ → ℝ) (E₂ N₂ dE₂ dN₂ : X₂ → ℝ) (μ τE τN : ℝ) (z : X₁ × X₂) :
    nonEqEffectiveHamiltonian
      (fun p : X₁ × X₂ ↦ E₁ p.1 + E₂ p.2)
      (fun p : X₁ × X₂ ↦ N₁ p.1 + N₂ p.2)
      (fun p : X₁ × X₂ ↦ dE₁ p.1 + dE₂ p.2)
      (fun p : X₁ × X₂ ↦ dN₁ p.1 + dN₂ p.2) μ τE τN z =
      nonEqEffectiveHamiltonian E₁ N₁ dE₁ dN₁ μ τE τN z.1 +
        nonEqEffectiveHamiltonian E₂ N₂ dE₂ dN₂ μ τE τN z.2 := by
  simp only [nonEqEffectiveHamiltonian_def]
  ring

/-- Factorization of the Gibbs partition function on a product measure space
$Z_{\nu_1 \otimes \nu_2}(\beta, H_1 \oplus H_2) = Z_{\nu_1}(\beta, H_1)\,Z_{\nu_2}(\beta, H_2)$. -/
theorem gibbsPartition_prod_add {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (ν₁ : Measure X₁) (ν₂ : Measure X₂) [SFinite ν₁] [SFinite ν₂]
    (β : ℝ) (H₁ : X₁ → ℝ) (H₂ : X₂ → ℝ) :
    gibbsPartition (ν₁.prod ν₂) β (fun z : X₁ × X₂ ↦ H₁ z.1 + H₂ z.2) =
      gibbsPartition ν₁ β H₁ * gibbsPartition ν₂ β H₂ := by
  simp only [gibbsPartition_def]
  have hfun : (fun z : X₁ × X₂ ↦ Real.exp (-(β * (H₁ z.1 + H₂ z.2)))) =
      fun z : X₁ × X₂ ↦ Real.exp (-(β * H₁ z.1)) * Real.exp (-(β * H₂ z.2)) := by
    ext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun]
  exact integral_prod_mul (fun x ↦ Real.exp (-(β * H₁ x))) (fun y ↦ Real.exp (-(β * H₂ y)))

/-- **Subsystem additivity of the non-equilibrium grand potential** (`submit-arxiv.tex:192`):
for two independent subsystems on $(X_1, \nu_1)$ and $(X_2, \nu_2)$ with additive observables
$E, N, \dot{E}, \dot{N}$ at temperature $T > 0$,
$\Omega_{\nu_1 \otimes \nu_2} = \Omega_{\nu_1} + \Omega_{\nu_2}$. -/
theorem nonEqGrandPotential_prod_add {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {ν₁ : Measure X₁} {ν₂ : Measure X₂} [NeZero ν₁] [NeZero ν₂] [SFinite ν₁] [SFinite ν₂]
    {T μ τE τN : ℝ} (hT : 0 < T)
    {E₁ N₁ dE₁ dN₁ : X₁ → ℝ} {E₂ N₂ dE₂ dN₂ : X₂ → ℝ}
    (hZ₁ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E₁ N₁ dE₁ dN₁ μ τE τN γ))) ν₁)
    (hZ₂ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E₂ N₂ dE₂ dN₂ μ τE τN γ))) ν₂) :
    nonEqGrandPotential (ν₁.prod ν₂) T μ τE τN
      (fun p : X₁ × X₂ ↦ E₁ p.1 + E₂ p.2)
      (fun p : X₁ × X₂ ↦ N₁ p.1 + N₂ p.2)
      (fun p : X₁ × X₂ ↦ dE₁ p.1 + dE₂ p.2)
      (fun p : X₁ × X₂ ↦ dN₁ p.1 + dN₂ p.2) =
      nonEqGrandPotential ν₁ T μ τE τN E₁ N₁ dE₁ dN₁ +
        nonEqGrandPotential ν₂ T μ τE τN E₂ N₂ dE₂ dN₂ := by
  have hH_eq :
      nonEqEffectiveHamiltonian
        (fun p : X₁ × X₂ ↦ E₁ p.1 + E₂ p.2)
        (fun p : X₁ × X₂ ↦ N₁ p.1 + N₂ p.2)
        (fun p : X₁ × X₂ ↦ dE₁ p.1 + dE₂ p.2)
        (fun p : X₁ × X₂ ↦ dN₁ p.1 + dN₂ p.2) μ τE τN =
      fun z : X₁ × X₂ ↦
        nonEqEffectiveHamiltonian E₁ N₁ dE₁ dN₁ μ τE τN z.1 +
          nonEqEffectiveHamiltonian E₂ N₂ dE₂ dN₂ μ τE τN z.2 :=
    funext (nonEqEffectiveHamiltonian_prod E₁ N₁ dE₁ dN₁ E₂ N₂ dE₂ dN₂ μ τE τN)
  have hZ1_pos := gibbsPartition_pos hZ₁
  have hZ2_pos := gibbsPartition_pos hZ₂
  simp only [nonEqGrandPotential_def, helmholtzFreeEnergy_def, logPartition_def, hH_eq,
    gibbsPartition_prod_add]
  rw [Real.log_mul hZ1_pos.ne' hZ2_pos.ne']
  have hTne : T ≠ 0 := hT.ne'
  field_simp
  ring

/-- **Subsystem additivity of the canonical non-equilibrium free energy** (`submit-arxiv.tex:192`):
$F_{\nu_1 \otimes \nu_2} = F_{\nu_1} + F_{\nu_2}$ for additive $(E, \dot{E})$. -/
theorem nonEqCanonicalFreeEnergy_prod_add {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {ν₁ : Measure X₁} {ν₂ : Measure X₂} [NeZero ν₁] [NeZero ν₂] [SFinite ν₁] [SFinite ν₂]
    {T τE : ℝ} (hT : 0 < T) {E₁ dE₁ : X₁ → ℝ} {E₂ dE₂ : X₂ → ℝ}
    (hZ₁ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqCanonicalEffectiveEnergy E₁ dE₁ τE γ))) ν₁)
    (hZ₂ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqCanonicalEffectiveEnergy E₂ dE₂ τE γ))) ν₂) :
    nonEqCanonicalFreeEnergy (ν₁.prod ν₂) T τE
      (fun p : X₁ × X₂ ↦ E₁ p.1 + E₂ p.2)
      (fun p : X₁ × X₂ ↦ dE₁ p.1 + dE₂ p.2) =
      nonEqCanonicalFreeEnergy ν₁ T τE E₁ dE₁ +
        nonEqCanonicalFreeEnergy ν₂ T τE E₂ dE₂ := by
  have h1 : nonEqCanonicalEffectiveEnergy (fun p : X₁ × X₂ ↦ E₁ p.1 + E₂ p.2)
      (fun p : X₁ × X₂ ↦ dE₁ p.1 + dE₂ p.2) τE =
      fun z : X₁ × X₂ ↦ nonEqCanonicalEffectiveEnergy E₁ dE₁ τE z.1 +
        nonEqCanonicalEffectiveEnergy E₂ dE₂ τE z.2 := by
    ext z
    simp only [nonEqCanonicalEffectiveEnergy_def]
    ring
  have hZ1_pos := gibbsPartition_pos hZ₁
  have hZ2_pos := gibbsPartition_pos hZ₂
  simp only [nonEqCanonicalFreeEnergy_def, helmholtzFreeEnergy_def, logPartition_def, h1,
    gibbsPartition_prod_add]
  rw [Real.log_mul hZ1_pos.ne' hZ2_pos.ne']
  have hTne : T ≠ 0 := hT.ne'
  field_simp
  ring

end SubsystemAdditivity

/-! ### Legendre Potentials, Grand-Canonical Identities, and Euler Extensivity (Eq. (11)) -/

section PotentialsAndEuler

/-- Non-equilibrium Helmholtz free energy (`submit-arxiv.tex:192`):
$F = -TS + \langle E \rangle + \tau_E \langle \dot{E} \rangle$. -/
def nonEqHelmholtzFreeEnergy (T S meanE τE meanDE : ℝ) : ℝ :=
  -T * S + meanE + τE * meanDE

theorem nonEqHelmholtzFreeEnergy_def (T S meanE τE meanDE : ℝ) :
    nonEqHelmholtzFreeEnergy T S meanE τE meanDE = -T * S + meanE + τE * meanDE :=
  rfl

/-- Non-equilibrium Gibbs free energy (Eq. (11), `submit-arxiv.tex:192`):
$G \equiv F - \Omega$. -/
def nonEqGibbsFreeEnergy (F Ω : ℝ) : ℝ :=
  F - Ω

theorem nonEqGibbsFreeEnergy_def (F Ω : ℝ) :
    nonEqGibbsFreeEnergy F Ω = F - Ω :=
  rfl

/-- Non-equilibrium enthalpy (Eq. (11), `submit-arxiv.tex:192`):
$H \equiv G + TS$. -/
def nonEqEnthalpy (G T S : ℝ) : ℝ :=
  G + T * S

theorem nonEqEnthalpy_def (G T S : ℝ) :
    nonEqEnthalpy G T S = G + T * S :=
  rfl

/-- **Gibbs free energy representation** (`submit-arxiv.tex:192`, Eq. (11)):
from $\Omega = -TS + \langle E \rangle - \mu\langle N \rangle + \tau_E\langle \dot{E} \rangle -
\mu\tau_N\langle \dot{N} \rangle$ and $F = -TS + \langle E \rangle + \tau_E\langle \dot{E} \rangle$,
$G = F - \Omega = \mu(\langle N \rangle + \tau_N \langle \dot{N} \rangle)$. -/
theorem nonEqGibbsFreeEnergy_eq_euler {T S μ τE τN meanE meanN meanDE meanDN Ω : ℝ}
    (hΩ : Ω = -T * S + meanE - μ * meanN + τE * meanDE - μ * τN * meanDN) :
    nonEqGibbsFreeEnergy (nonEqHelmholtzFreeEnergy T S meanE τE meanDE) Ω =
      μ * meanN + μ * τN * meanDN := by
  rw [nonEqGibbsFreeEnergy_def, nonEqHelmholtzFreeEnergy_def, hΩ]
  ring

/-- **Grand-canonical Gibbs free energy identity** (Eq. (11), `submit-arxiv.tex:192, 198`):
evaluated directly on $\mu^* = \mathrm{nonEqGrandCanonicalMeasure}\;\nu\;T\;\mu\;\tau_E\;\tau_N\;
E\;N\;\dot{E}\;\dot{N}$, $G = F - \Omega = \mu(\langle N \rangle_{\mu^*} +
\tau_N \langle \dot{N} \rangle_{\mu^*})$. -/
theorem nonEqGibbsFreeEnergy_grandCanonical {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [NeZero ν] {T μ τE τN : ℝ} (hT : 0 < T) {E N dE dN : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    (hE : Integrable E (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hN : Integrable N (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdE : Integrable dE (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdN : Integrable dN (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)) :
    let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
    let F := nonEqHelmholtzFreeEnergy T (nonEqShannonEntropy ν μstar)
      (∫ γ, E γ ∂μstar) τE (∫ γ, dE γ ∂μstar)
    nonEqGibbsFreeEnergy F (nonEqGrandPotential ν T μ τE τN E N dE dN) =
      μ * ∫ γ, N γ ∂μstar + μ * τN * ∫ γ, dN γ ∂μstar := by
  intro μstar F
  have hΩ := nonEqGrandPotential_eq_thermo (ν := ν) hT hZ hE hN hdE hdN
  dsimp only at hΩ
  exact nonEqGibbsFreeEnergy_eq_euler hΩ

/-- **Enthalpy representation** (`submit-arxiv.tex:192`, Eq. (11)):
$H = G + TS = TS + \mu(\langle N \rangle + \tau_N \langle \dot{N} \rangle)$. -/
theorem nonEqEnthalpy_eq_euler {T S μ τE τN meanE meanN meanDE meanDN Ω : ℝ}
    (hΩ : Ω = -T * S + meanE - μ * meanN + τE * meanDE - μ * τN * meanDN) :
    nonEqEnthalpy (nonEqGibbsFreeEnergy (nonEqHelmholtzFreeEnergy T S meanE τE meanDE) Ω) T S =
      T * S + μ * (meanN + τN * meanDN) := by
  rw [nonEqEnthalpy_def, nonEqGibbsFreeEnergy_eq_euler hΩ]
  ring

/-- **Grand-canonical enthalpy identity** (Eq. (11), `submit-arxiv.tex:192, 204`):
evaluated directly on $\mu^*$,
$H = G + TS = TS + \mu(\langle N \rangle_{\mu^*} + \tau_N \langle \dot{N} \rangle_{\mu^*})$. -/
theorem nonEqEnthalpy_grandCanonical {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [NeZero ν] {T μ τE τN : ℝ} (hT : 0 < T) {E N dE dN : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    (hE : Integrable E (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hN : Integrable N (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdE : Integrable dE (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdN : Integrable dN (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)) :
    let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
    let F := nonEqHelmholtzFreeEnergy T (nonEqShannonEntropy ν μstar)
      (∫ γ, E γ ∂μstar) τE (∫ γ, dE γ ∂μstar)
    let G := nonEqGibbsFreeEnergy F (nonEqGrandPotential ν T μ τE τN E N dE dN)
    nonEqEnthalpy G T (nonEqShannonEntropy ν μstar) =
      T * nonEqShannonEntropy ν μstar +
        μ * (∫ γ, N γ ∂μstar + τN * ∫ γ, dN γ ∂μstar) := by
  intro μstar F G
  have hG := nonEqGibbsFreeEnergy_grandCanonical (ν := ν) hT hZ hE hN hdE hdN
  dsimp only at hG
  dsimp only [G, F, μstar]
  rw [nonEqEnthalpy_def, hG]
  ring

/-- **Euler extensivity identity for the grand potential** (Eq. (11)): if
$\Omega(T, V, \mu, \tau_E, \dot{V}, \tau_N\mu)$ is first-degree positively homogeneous in the
extensive state variables $(V, \dot{V})$ and differentiable at $(V, \dot{V})$ with partial
derivatives $\partial\Omega/\partial V = -P$ and $\partial\Omega/\partial \dot{V} = -p\tau_E$,
then $\Omega = -P V - p\tau_E \dot{V}$. -/
theorem nonEqGrandPotential_eq_euler_extensive {ΩV : ℝ × ℝ → ℝ} {V dV P p τE : ℝ}
    (hhomog : ∀ c : ℝ, 0 < c → ΩV (c * V, c * dV) = c * ΩV (V, dV))
    (hdiff : HasFDerivAt ΩV
      ((-P) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-p * τE) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (V, dV)) :
    ΩV (V, dV) = -P * V - p * τE * dV := by
  have hcurve : HasDerivAt (fun c : ℝ ↦ ΩV (c * V, c * dV)) (-P * V - p * τE * dV) 1 := by
    have hmap : HasDerivAt (fun c : ℝ ↦ (c * V, c * dV)) (V, dV) 1 := by
      have h1 : HasDerivAt (fun c : ℝ ↦ c * V) V 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const V
      have h2 : HasDerivAt (fun c : ℝ ↦ c * dV) dV 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const dV
      exact h1.prodMk h2
    have hdiff1 : HasFDerivAt ΩV
        ((-P) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-p * τE) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ) * V, (1 : ℝ) * dV) := by
      simpa using hdiff
    have hcomp := hdiff1.comp_hasDerivAt (1 : ℝ) hmap
    have hd : (((-P) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-p * τE) • ContinuousLinearMap.snd ℝ ℝ ℝ) (V, dV)) = -P * V - p * τE * dV := by
      simp only [add_apply, smul_apply, smul_eq_mul]
      change (-P) * V + (-p * τE) * dV = _
      ring
    rw [← hd]
    exact hcomp
  have hlin : HasDerivAt (fun c : ℝ ↦ c * ΩV (V, dV)) (ΩV (V, dV)) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (ΩV (V, dV))
  have hevent : (fun c : ℝ ↦ ΩV (c * V, c * dV)) =ᶠ[𝓝 (1 : ℝ)] fun c ↦ c * ΩV (V, dV) := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with c hc
    exact hhomog c hc
  have hd_eq : -P * V - p * τE * dV = ΩV (V, dV) :=
    hcurve.unique (hlin.congr_of_eventuallyEq hevent)
  exact hd_eq.symm

/-- Helmholtz free energy relation $F = G + \Omega$ (Eq. (11)). -/
theorem nonEqHelmholtzFreeEnergy_eq_gibbs_add_grand (F Ω : ℝ) :
    F = nonEqGibbsFreeEnergy F Ω + Ω := by
  rw [nonEqGibbsFreeEnergy_def]
  ring

/-- **Grand-canonical mean energy relation** (Eq. (11), `submit-arxiv.tex:202`):
for the non-equilibrium grand canonical measure $\mu^*$, the mean microscopic energy satisfies
$\langle E \rangle_{\mu^*} = G + \Omega + TS - \tau_E \langle \dot{E} \rangle_{\mu^*}$. -/
theorem nonEqMeanEnergy_grandCanonical_eq {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [NeZero ν] {T μ τE τN : ℝ} (hT : 0 < T) {E N dE dN : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    (hE : Integrable E (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hN : Integrable N (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdE : Integrable dE (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdN : Integrable dN (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)) :
    let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
    let Ω := nonEqGrandPotential ν T μ τE τN E N dE dN
    let F := nonEqHelmholtzFreeEnergy T (nonEqShannonEntropy ν μstar)
      (∫ γ, E γ ∂μstar) τE (∫ γ, dE γ ∂μstar)
    let G := nonEqGibbsFreeEnergy F Ω
    ∫ γ, E γ ∂μstar =
      G + Ω + T * nonEqShannonEntropy ν μstar - τE * ∫ γ, dE γ ∂μstar := by
  intro μstar Ω F G
  have hΩ := nonEqGrandPotential_eq_thermo (ν := ν) hT hZ hE hN hdE hdN
  dsimp only at hΩ
  dsimp only [G, F, Ω]
  rw [nonEqGibbsFreeEnergy_def, nonEqHelmholtzFreeEnergy_def, hΩ]
  ring

/-- Counterexample showing that in Eq. (11) (`submit-arxiv.tex:202`), the bare mean energy
$\langle E \rangle_{\mu^*}$ does NOT equal $G + \Omega + TS$ whenever $\tau_E \neq 0$ and
$\langle \dot{E} \rangle_{\mu^*} \neq 0$; rather, $G + \Omega + TS = \langle E \rangle_{\mu^*} +
\tau_E \langle \dot{E} \rangle_{\mu^*}$. -/
theorem counterexample_eq12_meanEnergy_omits_transient :
    ∃ (ν : Measure Bool) (T μ τE τN : ℝ) (E N dE dN : Bool → ℝ),
      NeZero ν ∧ 0 < T ∧ τE ≠ 0 ∧
      let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
      let Ω := nonEqGrandPotential ν T μ τE τN E N dE dN
      let F := nonEqHelmholtzFreeEnergy T (nonEqShannonEntropy ν μstar)
        (∫ γ, E γ ∂μstar) τE (∫ γ, dE γ ∂μstar)
      let G := nonEqGibbsFreeEnergy F Ω
      ∫ γ, E γ ∂μstar ≠ G + Ω + T * nonEqShannonEntropy ν μstar := by
  let ν : Measure Bool := Measure.count
  let E : Bool → ℝ := fun _ ↦ 0
  let N : Bool → ℝ := fun _ ↦ 0
  let dE : Bool → ℝ := fun b ↦ if b then 1 else -1
  let dN : Bool → ℝ := fun _ ↦ 0
  refine ⟨ν, 1, 0, 1, 0, E, N, dE, dN, ⟨by simp [ν]⟩, zero_lt_one, one_ne_zero, ?_⟩
  dsimp only
  let μstar := nonEqGrandCanonicalMeasure ν 1 0 1 0 E N dE dN
  have hZ : Integrable (fun γ ↦
      Real.exp (-((1 / 1) * nonEqEffectiveHamiltonian E N dE dN 0 1 0 γ))) ν :=
    Integrable.of_finite
  have hE_int : Integrable E μstar := by
    rw [show μstar = gibbsMeasure ν (1 / 1) _ from nonEqGrandCanonicalMeasure_def _ _ _ _ _ _ _ _ _]
    exact Integrable.of_finite
  have hN_int : Integrable N μstar := by
    rw [show μstar = gibbsMeasure ν (1 / 1) _ from nonEqGrandCanonicalMeasure_def _ _ _ _ _ _ _ _ _]
    exact Integrable.of_finite
  have hdE_int : Integrable dE μstar := by
    rw [show μstar = gibbsMeasure ν (1 / 1) _ from nonEqGrandCanonicalMeasure_def _ _ _ _ _ _ _ _ _]
    exact Integrable.of_finite
  have hdN_int : Integrable dN μstar := by
    rw [show μstar = gibbsMeasure ν (1 / 1) _ from nonEqGrandCanonicalMeasure_def _ _ _ _ _ _ _ _ _]
    exact Integrable.of_finite
  have hmean :=
    nonEqMeanEnergy_grandCanonical_eq (ν := ν) zero_lt_one hZ hE_int hN_int hdE_int hdN_int
  dsimp only at hmean
  intro heq
  have hzero : (1 : ℝ) * ∫ γ, dE γ ∂μstar = 0 := by linarith
  rw [one_mul] at hzero
  have hHeff : nonEqEffectiveHamiltonian E N dE dN 0 1 0 = dE := by
    ext b; simp [nonEqEffectiveHamiltonian_def, E, N, dN]
  have hint_expand : ∫ γ, dE γ ∂μstar =
      (∫ γ, Real.exp (-(1 * dE γ)) * dE γ ∂ν) /
        gibbsPartition ν 1 dE := by
    change ∫ γ, dE γ ∂gibbsMeasure ν (1 / 1) (nonEqEffectiveHamiltonian E N dE dN 0 1 0) = _
    rw [one_div_one, hHeff, integral_gibbsMeasure]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  have hZ_pos : 0 < gibbsPartition ν 1 dE := by
    refine gibbsPartition_pos ?_
    exact Integrable.of_finite
  rw [hint_expand, div_eq_zero_iff] at hzero
  rcases hzero with hnum | hden
  · have hsum : ∫ γ, Real.exp (-(1 * dE γ)) * dE γ ∂ν =
        Real.exp (-1) - Real.exp 1 := by
      rw [integral_fintype (μ := ν) Integrable.of_finite]
      simp [ν, dE]
      ring
    rw [hsum, sub_eq_zero] at hnum
    have : (-1 : ℝ) = 1 := Real.exp_injective hnum
    norm_num at this
  · exact hZ_pos.ne' hden

/-- **Total transient energy Euler identity** (Eq. (11), `submit-arxiv.tex:202`):
for the Legendre-transformed transient energy $E_{\mathrm{tot}} = \langle E \rangle +
\tau_E \langle \dot{E} \rangle$, $E_{\mathrm{tot}} = G + \Omega + TS$. -/
theorem nonEqTotalEnergy_eq_euler (T S meanE τE meanDE Ω : ℝ) :
    meanE + τE * meanDE =
      nonEqGibbsFreeEnergy (nonEqHelmholtzFreeEnergy T S meanE τE meanDE) Ω + Ω + T * S := by
  rw [nonEqGibbsFreeEnergy_def, nonEqHelmholtzFreeEnergy_def]
  ring

/-- Negative non-scaling check (`submit-arxiv.tex:192`): $\Omega = -P V - p \tau_E \dot{V}$ does not
scale by $2$ when only $\dot{V}$ is doubled at fixed non-zero $P V \neq 0$. -/
theorem exists_not_homog_in_dV_alone :
    ∃ (P V p τE dV : ℝ),
      P * V ≠ 0 ∧ -P * V - p * τE * (2 * dV) ≠ 2 * (-P * V - p * τE * dV) := by
  refine ⟨1, 1, 1, 1, 1, by norm_num, by norm_num⟩

/-- Non-vacuity witness on a two-state (`Bool`) phase space with counting measure for the
canonical transient ensemble identity `nonEqCanonicalFreeEnergy_eq_thermo`. -/
theorem exists_nonEqCanonical_twoState :
    ∃ (ν : Measure Bool) (T τE : ℝ) (E dE : Bool → ℝ),
      NeZero ν ∧ 0 < T ∧ τE ≠ 0 ∧
      Integrable (fun γ ↦
        Real.exp (-((1 / T) * nonEqCanonicalEffectiveEnergy E dE τE γ))) ν ∧
      Integrable E (nonEqCanonicalMeasure ν T τE E dE) ∧
      Integrable dE (nonEqCanonicalMeasure ν T τE E dE) := by
  refine ⟨Measure.count, 1, 0.2, (fun b ↦ if b then 1 else 0),
    (fun b ↦ if b then 0.5 else -0.5), ⟨by simp⟩, zero_lt_one, by norm_num,
    Integrable.of_finite, ?_, ?_⟩
  all_goals
    rw [nonEqCanonicalMeasure_def]
    exact Integrable.of_finite

end PotentialsAndEuler

end Papers.arxiv_2502_11530

end
