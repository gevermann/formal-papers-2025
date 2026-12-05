module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Oswald Knoth, Peter
   Spichtinger, Hendrik Ranocha, "Structure-Preserving High-Order Methods for the Compressible
   Euler Equations in Potential Temperature Formulation for Atmospheric Flows",
   arXiv:2509.10311, https://arxiv.org/abs/2509.10311, DOI:
   https://doi.org/10.1016/j.jcp.2026.115221. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10311.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 1: Total Energy and Entropy-Conservative Fluxes

Formalization of Section 1 of Artiano, Knoth, Spichtinger, and Ranocha:
entropy-variable and flux-potential identities for the 1D compressible Euler equations in
potential-temperature variables `(ρ, m, ρθ)`, Fréchet derivatives identifying the entropy variables
and Hessians of `U_{ρE}` and `-U_{ρs}`, positive semidefiniteness and eigenvalues of both Hessians,
equivalence of the TEC and EC conditions with Tadmor's
entropy-conservation framework (`IsEntropyConservativeFlux`), discrete jump decompositions,
Theorem 1.2 (`tecFlux1D` is TEC), the EC flux (`ecFlux1D`), the combined ETEC flux
(`etecFlux1D`), the 2D `x`-direction TEC flux (`tecFlux2D`), and a non-vacuity witness for
standard dry-air atmospheric parameters (`γ = 7 / 5`, `R = 287`, `p₀ = 100000`).

## Main declarations

- **Flux potentials & Tadmor equivalence**: `totalEnergyFluxTheta1D`,
  `thermoEntropyFluxTheta1D`, `dotProduct_entropyVarEnergyTheta1D_eulerFluxTheta1D`,
  `dotProduct_entropyVarThermoTheta1D_eulerFluxTheta1D`, `isTECFlux_iff_tadmor_jump_totalEnergy`,
  `isTECFlux_iff_tadmor_totalEnergy`, `isECFlux_iff_tadmor_jump_thermoEntropy`,
  `isECFlux_iff_tadmor_thermoEntropy`.
- **Entropy Hessians, Fréchet derivatives, & eigenvalues**: `hessianTotalEnergyTheta1D`,
  `quadForm_hessianTotalEnergyTheta1D_nonneg`, `trace_hessianTotalEnergyTheta1D`,
  `hessianNegThermoEntropyTheta1D`, `quadForm_hessianNegThermoEntropyTheta1D_nonneg`,
  `trace_hessianNegThermoEntropyTheta1D`, `dotProductCLM1D`, `mulVecCLM1D`,
  `hasFDerivAt_totalEnergyTheta1D`, `hasFDerivAt_thermoEntropyTheta1D`,
  `hasFDerivAt_entropyVarEnergyTheta1D`, `hasFDerivAt_neg_entropyVarThermoTheta1D`,
  `entropyVarEnergyTheta1D_not_injOn`, `entropyVarThermoTheta1D_not_injOn`.
- **Jump decompositions & numerical fluxes**: `jump_velocity1D`,
  `jump_fluxPotentialEnergyTheta1D`, `jump_entropyVarEnergyTheta1D_zero`,
  `jump_entropyVarEnergyTheta1D_one`, `jump_entropyVarEnergyTheta1D_two`, `isTECFlux_tecFlux1D`,
  `isECFlux_ecFlux1D`, `isTECFlux_etecFlux1D`, `isECFlux_etecFlux1D`, `etecFlux1D_consistent`,
  `etecFlux1D_symmetric`, `isTECFlux2D_tecFlux2D`, `dryAir_section1_fluxes_witness`.

## Source correspondence

- `section1.tex` (`\label{sec:fluxes}`, Theorem 1.2).

## Formalization notes

In `section1.tex` (`section1.tex:101-106`), the positive-semidefinite
matrix displayed as `U_{ρs}''` is the Hessian `(-U_{ρs})''` of the convex mathematical entropy
`-U_{ρs}` (whereas the physical thermodynamic entropy `U_{ρs}` is concave, matching
`ω_{ρs} = U_{ρs}'` and `-ω_{ρs}' = (-U_{ρs})''` proved in `hasFDerivAt_thermoEntropyTheta1D` and
`hasFDerivAt_neg_entropyVarThermoTheta1D`). The nonzero eigenvalue at `section1.tex:115` is
`γ / ρ + γ ρ / (ρθ)²`, matching `hessianNegThermoEntropyTheta1D_mulVec_eig2`.
-/

@[expose] public section

open NumericalAnalysis.SummationByParts
open scoped Matrix Topology

namespace Papers.arxiv_2509_10311

/-! ### 1. Entropy Fluxes, Flux Potentials, and Tadmor EC Equivalence -/

section EntropyPotentials

/-- Total-energy flux `F_{ρE}(u) = (U_{ρE}(u) + p(u)) v(u)` in 1D potential-temperature
variables `(ρ, m, ρθ)`. -/
noncomputable def totalEnergyFluxTheta1D (K γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (totalEnergyTheta1D K γ u + pressureTheta1D K γ u) * velocity1D u

theorem totalEnergyFluxTheta1D_def (K γ : ℝ) (u : Fin 3 → ℝ) :
    totalEnergyFluxTheta1D K γ u =
      (totalEnergyTheta1D K γ u + pressureTheta1D K γ u) * velocity1D u := rfl

@[simp, grind =]
theorem totalEnergyFluxTheta1D_apply (K γ : ℝ) (u : Fin 3 → ℝ) :
    totalEnergyFluxTheta1D K γ u =
      (totalEnergyTheta1D K γ u + pressureTheta1D K γ u) * velocity1D u := rfl

/-- Thermodynamic-entropy flux `F_{ρs}(u) = U_{ρs}(u) v(u)` in 1D potential-temperature
variables `(ρ, m, ρθ)`. -/
noncomputable def thermoEntropyFluxTheta1D (K γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  thermoEntropyTheta1D K γ u * velocity1D u

theorem thermoEntropyFluxTheta1D_def (K γ : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropyFluxTheta1D K γ u = thermoEntropyTheta1D K γ u * velocity1D u := rfl

@[simp, grind =]
theorem thermoEntropyFluxTheta1D_apply (K γ : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropyFluxTheta1D K γ u = thermoEntropyTheta1D K γ u * velocity1D u := rfl

/-- Flux-potential identity for the total energy `U_{ρE}` on `admissibleSet1D`:
`ω_{ρE}(u) · f(u) - ψ_{ρE}(u) = (U_{ρE}(u) + p(u)) v(u)`. -/
theorem dotProduct_entropyVarEnergyTheta1D_eulerFluxTheta1D
    {K γ : ℝ} (hγ : γ ≠ 1) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    entropyVarEnergyTheta1D K γ u ⬝ᵥ eulerFluxTheta1D K γ u -
        fluxPotentialEnergyTheta1D K γ u =
      (totalEnergyTheta1D K γ u + pressureTheta1D K γ u) * velocity1D u := by
  rw [mem_admissibleSet1D_iff] at hu
  have h0 : u 0 ≠ 0 := hu.1.ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hrpow : (u 2) ^ (γ - 1) * u 2 = (u 2) ^ γ := by
    rw [← Real.rpow_add_one hu.2.ne', sub_add_cancel]
  simp only [dotProduct, Fin.sum_univ_three, entropyVarEnergyTheta1D_zero,
    entropyVarEnergyTheta1D_one, entropyVarEnergyTheta1D_two, eulerFluxTheta1D_zero,
    eulerFluxTheta1D_one, eulerFluxTheta1D_two, fluxPotentialEnergyTheta1D_apply,
    totalEnergyTheta1D_apply, pressureTheta1D_apply, velocity1D_apply]
  calc
    -(1 / 2 : ℝ) * ((u 1) ^ 2 / (u 0) ^ 2) * u 1 +
          u 1 / u 0 * ((u 1) ^ 2 / u 0 + K * (u 2) ^ γ) +
          γ / (γ - 1) * K * (u 2) ^ (γ - 1) * (u 2 * (u 1 / u 0)) -
        K * (u 2) ^ γ * (u 1 / u 0)
      = -(1 / 2 : ℝ) * ((u 1) ^ 2 / (u 0) ^ 2) * u 1 +
          u 1 / u 0 * ((u 1) ^ 2 / u 0 + K * (u 2) ^ γ) +
          γ / (γ - 1) * K * ((u 2) ^ (γ - 1) * u 2) * (u 1 / u 0) -
        K * (u 2) ^ γ * (u 1 / u 0) := by ring
    _ = (K * (u 2) ^ γ / (γ - 1) + (u 1) ^ 2 / (2 * u 0) + K * (u 2) ^ γ) * (u 1 / u 0) := by
          rw [hrpow]
          field_simp
          ring

/-- Identification of `fluxPotential` for `(eulerFluxTheta1D, totalEnergyFluxTheta1D,
entropyVarEnergyTheta1D)` with `fluxPotentialEnergyTheta1D` on `admissibleSet1D`. -/
theorem fluxPotential_totalEnergyFluxTheta1D
    {K γ : ℝ} (hγ : γ ≠ 1) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    fluxPotential (eulerFluxTheta1D K γ) (totalEnergyFluxTheta1D K γ)
        (entropyVarEnergyTheta1D K γ) u =
      fluxPotentialEnergyTheta1D K γ u := by
  rw [fluxPotential_apply, totalEnergyFluxTheta1D_apply]
  linarith [dotProduct_entropyVarEnergyTheta1D_eulerFluxTheta1D (K := K) hγ hu]

/-- Flux-potential identity for the thermodynamic entropy `U_{ρs}` on `admissibleSet1D`:
`ω_{ρs}(u) · f(u) - ψ_{ρs}(u) = U_{ρs}(u) v(u)`. -/
theorem dotProduct_entropyVarThermoTheta1D_eulerFluxTheta1D
    (K γ : ℝ) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    entropyVarThermoTheta1D K γ u ⬝ᵥ eulerFluxTheta1D K γ u -
        fluxPotentialThermoTheta1D u =
      thermoEntropyTheta1D K γ u * velocity1D u := by
  rw [mem_admissibleSet1D_iff] at hu
  have h0 : u 0 ≠ 0 := hu.1.ne'
  have h2 : u 2 ≠ 0 := hu.2.ne'
  simp only [dotProduct, Fin.sum_univ_three, entropyVarThermoTheta1D_zero,
    entropyVarThermoTheta1D_one, entropyVarThermoTheta1D_two, eulerFluxTheta1D_zero,
    eulerFluxTheta1D_one, eulerFluxTheta1D_two, fluxPotentialThermoTheta1D_apply,
    thermoEntropyTheta1D_apply, velocity1D_apply]
  field_simp
  ring

/-- Identification of `fluxPotential` for `(eulerFluxTheta1D, thermoEntropyFluxTheta1D,
entropyVarThermoTheta1D)` with `fluxPotentialThermoTheta1D` on `admissibleSet1D`. -/
theorem fluxPotential_thermoEntropyFluxTheta1D
    (K γ : ℝ) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    fluxPotential (eulerFluxTheta1D K γ) (thermoEntropyFluxTheta1D K γ)
        (entropyVarThermoTheta1D K γ) u =
      fluxPotentialThermoTheta1D u := by
  rw [fluxPotential_apply, thermoEntropyFluxTheta1D_apply]
  linarith [dotProduct_entropyVarThermoTheta1D_eulerFluxTheta1D K γ hu]

private lemma dotProduct_entropyVarEnergyTheta1D_sub
    (K γ : ℝ) (uL uR : Fin 3 → ℝ) (f : Fin 3 → ℝ) :
    (entropyVarEnergyTheta1D K γ uR - entropyVarEnergyTheta1D K γ uL) ⬝ᵥ f -
        (fluxPotentialEnergyTheta1D K γ uR - fluxPotentialEnergyTheta1D K γ uL) =
      -(1 / 2 : ℝ) * jump ((uL 1) ^ 2 / (uL 0) ^ 2) ((uR 1) ^ 2 / (uR 0) ^ 2) * f 0 +
        jump (velocity1D uL) (velocity1D uR) * f 1 +
        γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) * f 2 -
        K * jump ((uL 2) ^ γ * velocity1D uL) ((uR 2) ^ γ * velocity1D uR) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    entropyVarEnergyTheta1D_zero, entropyVarEnergyTheta1D_one, entropyVarEnergyTheta1D_two,
    fluxPotentialEnergyTheta1D_apply, pressureTheta1D_apply, jump_apply]
  ring

/-- Equivalence of `IsTECFlux` with Tadmor's jump condition for `U_{ρE}`. -/
theorem isTECFlux_iff_tadmor_jump_totalEnergy
    (K γ : ℝ) (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsTECFlux K γ fNum ↔
      ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
        (entropyVarEnergyTheta1D K γ uR - entropyVarEnergyTheta1D K γ uL) ⬝ᵥ fNum uL uR =
          fluxPotentialEnergyTheta1D K γ uR - fluxPotentialEnergyTheta1D K γ uL := by
  rw [isTECFlux_iff]
  refine ⟨fun h uL huL uR huR ↦ ?_, fun h uL huL uR huR ↦ ?_⟩
  · have h0 := h uL huL uR huR
    linarith [dotProduct_entropyVarEnergyTheta1D_sub K γ uL uR (fNum uL uR)]
  · have h0 := h uL huL uR huR
    linarith [dotProduct_entropyVarEnergyTheta1D_sub K γ uL uR (fNum uL uR)]

/-- Equivalence of `IsTECFlux` with `IsEntropyConservativeFlux` for `(eulerFluxTheta1D,
totalEnergyFluxTheta1D, entropyVarEnergyTheta1D)` when `fNum` is consistent and symmetric. -/
theorem isTECFlux_iff_tadmor_totalEnergy
    {K γ : ℝ} (hγ : γ ≠ 1) {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hcons : IsConsistentFlux admissibleSet1D (eulerFluxTheta1D K γ) fNum)
    (hsym : IsSymmetricFlux admissibleSet1D fNum) :
    IsTECFlux K γ fNum ↔
      IsEntropyConservativeFlux admissibleSet1D (eulerFluxTheta1D K γ)
        (totalEnergyFluxTheta1D K γ) (entropyVarEnergyTheta1D K γ) fNum := by
  rw [isTECFlux_iff_tadmor_jump_totalEnergy, isEntropyConservativeFlux_iff]
  refine ⟨fun h ↦ ⟨hcons, hsym, fun u hu v hv ↦ ?_⟩, fun ⟨_, _, h⟩ uL huL uR huR ↦ ?_⟩
  · have h1 := h v hv u hu
    rw [hsym.apply hu hv, h1, fluxPotential_totalEnergyFluxTheta1D hγ hu,
      fluxPotential_totalEnergyFluxTheta1D hγ hv]
  · have h1 := h uR huR uL huL
    rw [hsym.apply huL huR, h1, fluxPotential_totalEnergyFluxTheta1D hγ huL,
      fluxPotential_totalEnergyFluxTheta1D hγ huR]

private lemma log_thermo_ratio_eq
    {K γ : ℝ} (hK : 0 < K) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    Real.log (K * (u 2) ^ γ / (u 0) ^ γ) = Real.log K - γ * Real.log (u 0 / u 2) := by
  rw [mem_admissibleSet1D_iff] at hu
  have h2γ : (u 2) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hu.2 γ).ne'
  have h0γ : (u 0) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hu.1 γ).ne'
  rw [Real.log_div (mul_ne_zero hK.ne' h2γ) h0γ, Real.log_mul hK.ne' h2γ,
    Real.log_rpow hu.2, Real.log_rpow hu.1, Real.log_div hu.1.ne' hu.2.ne']
  ring

private lemma dotProduct_entropyVarThermoTheta1D_sub
    {K γ : ℝ} (hK : 0 < K) {uL uR : Fin 3 → ℝ}
    (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D) (f : Fin 3 → ℝ) :
    (entropyVarThermoTheta1D K γ uR - entropyVarThermoTheta1D K γ uL) ⬝ᵥ f -
        (fluxPotentialThermoTheta1D uR - fluxPotentialThermoTheta1D uL) =
      (-γ) * (jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) * f 0 -
        jump (uL 0 / uL 2) (uR 0 / uR 2) * f 2) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    entropyVarThermoTheta1D_zero, entropyVarThermoTheta1D_one, entropyVarThermoTheta1D_two,
    fluxPotentialThermoTheta1D_apply, jump_apply]
  rw [log_thermo_ratio_eq hK huR, log_thermo_ratio_eq hK huL]
  ring

/-- Equivalence of `IsECFlux` with Tadmor's jump condition for `U_{ρs}`.
-/
theorem isECFlux_iff_tadmor_jump_thermoEntropy
    {K γ : ℝ} (hK : 0 < K) (hγ : γ ≠ 0)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsECFlux fNum ↔
      ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
        (entropyVarThermoTheta1D K γ uR - entropyVarThermoTheta1D K γ uL) ⬝ᵥ fNum uL uR =
          fluxPotentialThermoTheta1D uR - fluxPotentialThermoTheta1D uL := by
  rw [isECFlux_iff]
  have hnegγ : -γ ≠ 0 := neg_ne_zero.mpr hγ
  refine ⟨fun h uL huL uR huR ↦ ?_, fun h uL huL uR huR ↦ ?_⟩
  · have h0 := h uL huL uR huR
    have hd := dotProduct_entropyVarThermoTheta1D_sub (γ := γ) hK huL huR (fNum uL uR)
    rw [h0, mul_zero] at hd
    linarith
  · have h0 := h uL huL uR huR
    have hd := dotProduct_entropyVarThermoTheta1D_sub (γ := γ) hK huL huR (fNum uL uR)
    rw [h0, sub_self] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left hnegγ

/-- Equivalence of `IsECFlux` with `IsEntropyConservativeFlux` for `(eulerFluxTheta1D,
thermoEntropyFluxTheta1D, entropyVarThermoTheta1D)` when `fNum` is consistent and symmetric. -/
theorem isECFlux_iff_tadmor_thermoEntropy
    {K γ : ℝ} (hK : 0 < K) (hγ : γ ≠ 0)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hcons : IsConsistentFlux admissibleSet1D (eulerFluxTheta1D K γ) fNum)
    (hsym : IsSymmetricFlux admissibleSet1D fNum) :
    IsECFlux fNum ↔
      IsEntropyConservativeFlux admissibleSet1D (eulerFluxTheta1D K γ)
        (thermoEntropyFluxTheta1D K γ) (entropyVarThermoTheta1D K γ) fNum := by
  rw [isECFlux_iff_tadmor_jump_thermoEntropy hK hγ, isEntropyConservativeFlux_iff]
  refine ⟨fun h ↦ ⟨hcons, hsym, fun u hu v hv ↦ ?_⟩, fun ⟨_, _, h⟩ uL huL uR huR ↦ ?_⟩
  · have h1 := h v hv u hu
    have hpu := fluxPotential_thermoEntropyFluxTheta1D K γ hu
    have hpv := fluxPotential_thermoEntropyFluxTheta1D K γ hv
    rw [hsym.apply hu hv, h1, hpu, hpv]
  · have h1 := h uR huR uL huL
    have hpL := fluxPotential_thermoEntropyFluxTheta1D K γ huL
    have hpR := fluxPotential_thermoEntropyFluxTheta1D K γ huR
    rw [hsym.apply huL huR, h1, hpL, hpR]

end EntropyPotentials

/-! ### 2. Entropy Hessians, Positive Semidefiniteness, and Eigenvalues -/

section EntropyHessians

/-- Hessian matrix `U_{ρE}''(u)` of total energy with respect to `(ρ, m, ρθ)`. -/
noncomputable def hessianTotalEnergyTheta1D (K γ : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![(u 1) ^ 2 / (u 0) ^ 3, -(u 1 / (u 0) ^ 2), 0;
     -(u 1 / (u 0) ^ 2), 1 / u 0, 0;
     0, 0, K * γ * (u 2) ^ (γ - 2)]

theorem hessianTotalEnergyTheta1D_def (K γ : ℝ) (u : Fin 3 → ℝ) :
    hessianTotalEnergyTheta1D K γ u =
      !![(u 1) ^ 2 / (u 0) ^ 3, -(u 1 / (u 0) ^ 2), 0;
         -(u 1 / (u 0) ^ 2), 1 / u 0, 0;
         0, 0, K * γ * (u 2) ^ (γ - 2)] := rfl

/-- Symmetry of `hessianTotalEnergyTheta1D`. -/
theorem hessianTotalEnergyTheta1D_isSymm (K γ : ℝ) (u : Fin 3 → ℝ) :
    (hessianTotalEnergyTheta1D K γ u).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Sum-of-squares expansion of the quadratic form `vᵀ U_{ρE}''(u) v`. -/
theorem quadForm_hessianTotalEnergyTheta1D_eq
    (K γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (hessianTotalEnergyTheta1D K γ u *ᵥ v) =
      (1 / u 0) * (v 1 - (u 1 / u 0) * v 0) ^ 2 +
        K * γ * (u 2) ^ (γ - 2) * (v 2) ^ 2 := by
  simp only [hessianTotalEnergyTheta1D_def, dotProduct, Fin.sum_univ_three,
    Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  field_simp
  ring

/-- Positive semidefiniteness of `hessianTotalEnergyTheta1D` on `admissibleSet1D`
for `K ≥ 0` and `γ ≥ 0`. -/
theorem quadForm_hessianTotalEnergyTheta1D_nonneg
    {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D)
    (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ (hessianTotalEnergyTheta1D K γ u *ᵥ v) := by
  rw [mem_admissibleSet1D_iff] at hu
  rw [quadForm_hessianTotalEnergyTheta1D_eq K γ hu.1.ne']
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (one_div_nonneg.mpr hu.1.le) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (mul_nonneg hK hγ) (Real.rpow_nonneg hu.2.le _)) (sq_nonneg _)

/-- Zero eigenvector `![u 0, u 1, 0]` of `hessianTotalEnergyTheta1D`. -/
theorem hessianTotalEnergyTheta1D_mulVec_eig0
    (K γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) :
    hessianTotalEnergyTheta1D K γ u *ᵥ ![u 0, u 1, 0] = (0 : ℝ) • ![u 0, u 1, 0] := by
  ext i
  fin_cases i <;>
    simp only [hessianTotalEnergyTheta1D_def, Matrix.mulVec, Fin.sum_univ_three, dotProduct,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Pi.smul_apply, smul_eq_mul, zero_mul] <;>
    field_simp <;> ring

/-- Nonzero acoustic/shear eigenvector `![-u 1, u 0, 0]` of `hessianTotalEnergyTheta1D`
with eigenvalue `((u 1)^2 + (u 0)^2) / (u 0)^3`. -/
theorem hessianTotalEnergyTheta1D_mulVec_eig1
    (K γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) :
    hessianTotalEnergyTheta1D K γ u *ᵥ ![-u 1, u 0, 0] =
      (((u 1) ^ 2 + (u 0) ^ 2) / (u 0) ^ 3) • ![-u 1, u 0, 0] := by
  ext i
  fin_cases i <;>
    simp only [hessianTotalEnergyTheta1D_def, Matrix.mulVec, Fin.sum_univ_three, dotProduct,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

/-- Potential-temperature eigenvector `![0, 0, 1]` of `hessianTotalEnergyTheta1D`
with eigenvalue `K * γ * (u 2) ^ (γ - 2)`. -/
theorem hessianTotalEnergyTheta1D_mulVec_eig2 (K γ : ℝ) (u : Fin 3 → ℝ) :
    hessianTotalEnergyTheta1D K γ u *ᵥ ![0, 0, 1] =
      (K * γ * (u 2) ^ (γ - 2)) • ![0, 0, 1] := by
  ext i
  fin_cases i <;>
    simp [hessianTotalEnergyTheta1D_def, Matrix.mulVec, Fin.sum_univ_three, dotProduct]

/-- Trace identity for `hessianTotalEnergyTheta1D` matching the sum of its three eigenvalues. -/
theorem trace_hessianTotalEnergyTheta1D
    (K γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) :
    Matrix.trace (hessianTotalEnergyTheta1D K γ u) =
      0 + ((u 1) ^ 2 + (u 0) ^ 2) / (u 0) ^ 3 + K * γ * (u 2) ^ (γ - 2) := by
  simp only [hessianTotalEnergyTheta1D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  field_simp
  ring

/-- Hessian matrix `(-U_{ρs})''(u)` of the convex negative thermodynamic entropy `-U_{ρs}`
with respect to `(ρ, m, ρθ)`. -/
noncomputable def hessianNegThermoEntropyTheta1D (γ : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![γ / u 0, 0, -(γ / u 2);
     0, 0, 0;
     -(γ / u 2), 0, γ * u 0 / (u 2) ^ 2]

theorem hessianNegThermoEntropyTheta1D_def (γ : ℝ) (u : Fin 3 → ℝ) :
    hessianNegThermoEntropyTheta1D γ u =
      !![γ / u 0, 0, -(γ / u 2);
         0, 0, 0;
         -(γ / u 2), 0, γ * u 0 / (u 2) ^ 2] := rfl

/-- Symmetry of `hessianNegThermoEntropyTheta1D`. -/
theorem hessianNegThermoEntropyTheta1D_isSymm (γ : ℝ) (u : Fin 3 → ℝ) :
    (hessianNegThermoEntropyTheta1D γ u).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Sum-of-squares expansion of the quadratic form `vᵀ (-U_{ρs})''(u) v`. -/
theorem quadForm_hessianNegThermoEntropyTheta1D_eq
    (γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) (hu2 : u 2 ≠ 0) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (hessianNegThermoEntropyTheta1D γ u *ᵥ v) =
      (γ / u 0) * (v 0 - (u 0 / u 2) * v 2) ^ 2 := by
  simp only [hessianNegThermoEntropyTheta1D_def, dotProduct, Fin.sum_univ_three,
    Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  field_simp
  ring

/-- Positive semidefiniteness of `hessianNegThermoEntropyTheta1D` on `admissibleSet1D`
for `γ ≥ 0`. -/
theorem quadForm_hessianNegThermoEntropyTheta1D_nonneg
    {γ : ℝ} (hγ : 0 ≤ γ) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ (hessianNegThermoEntropyTheta1D γ u *ᵥ v) := by
  rw [mem_admissibleSet1D_iff] at hu
  rw [quadForm_hessianNegThermoEntropyTheta1D_eq γ hu.1.ne' hu.2.ne']
  exact mul_nonneg (div_nonneg hγ hu.1.le) (sq_nonneg _)

/-- First zero eigenvector `![0, 1, 0]` of `hessianNegThermoEntropyTheta1D`. -/
theorem hessianNegThermoEntropyTheta1D_mulVec_eig0 (γ : ℝ) (u : Fin 3 → ℝ) :
    hessianNegThermoEntropyTheta1D γ u *ᵥ ![0, 1, 0] = (0 : ℝ) • ![0, 1, 0] := by
  ext i
  fin_cases i <;>
    simp [hessianNegThermoEntropyTheta1D_def, Matrix.mulVec, Fin.sum_univ_three, dotProduct]

/-- Second zero eigenvector `![u 0, 0, u 2]` of `hessianNegThermoEntropyTheta1D`. -/
theorem hessianNegThermoEntropyTheta1D_mulVec_eig1
    (γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) (hu2 : u 2 ≠ 0) :
    hessianNegThermoEntropyTheta1D γ u *ᵥ ![u 0, 0, u 2] = (0 : ℝ) • ![u 0, 0, u 2] := by
  ext i
  fin_cases i <;>
    simp only [hessianNegThermoEntropyTheta1D_def, Matrix.mulVec, Fin.sum_univ_three, dotProduct,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Pi.smul_apply, smul_eq_mul, zero_mul] <;>
    field_simp <;> ring

/-- Nonzero eigenvector `![u 2, 0, -u 0]` of `hessianNegThermoEntropyTheta1D`
with eigenvalue `γ / u 0 + γ * u 0 / (u 2) ^ 2`. -/
theorem hessianNegThermoEntropyTheta1D_mulVec_eig2
    (γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) (hu2 : u 2 ≠ 0) :
    hessianNegThermoEntropyTheta1D γ u *ᵥ ![u 2, 0, -u 0] =
      (γ / u 0 + γ * u 0 / (u 2) ^ 2) • ![u 2, 0, -u 0] := by
  ext i
  fin_cases i <;>
    simp only [hessianNegThermoEntropyTheta1D_def, Matrix.mulVec, Fin.sum_univ_three, dotProduct,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

/-- Trace identity for `hessianNegThermoEntropyTheta1D` matching the sum of its eigenvalues
`0 + 0 + (γ / ρ + γ ρ / (ρθ)²)`. -/
theorem trace_hessianNegThermoEntropyTheta1D (γ : ℝ) (u : Fin 3 → ℝ) :
    Matrix.trace (hessianNegThermoEntropyTheta1D γ u) =
      0 + 0 + (γ / u 0 + γ * u 0 / (u 2) ^ 2) := by
  simp only [hessianNegThermoEntropyTheta1D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  ring

/-- Continuous linear functional `v ↦ w ⬝ᵥ v` on `Fin 3 → ℝ`. -/
def dotProductCLM1D (w : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  w 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) +
    w 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
    w 2 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)

theorem dotProductCLM1D_def (w : Fin 3 → ℝ) :
    dotProductCLM1D w =
      w 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) +
        w 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
        w 2 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) := rfl

@[simp, grind =]
theorem dotProductCLM1D_apply (w v : Fin 3 → ℝ) :
    dotProductCLM1D w v = w ⬝ᵥ v := by
  simp only [dotProductCLM1D_def, dotProduct, Fin.sum_univ_three, add_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Continuous linear map `v ↦ A *ᵥ v` on `Fin 3 → ℝ`. -/
def mulVecCLM1D (A : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dotProductCLM1D (A i)

theorem mulVecCLM1D_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    mulVecCLM1D A = ContinuousLinearMap.pi fun i ↦ dotProductCLM1D (A i) := rfl

@[simp, grind =]
theorem mulVecCLM1D_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    mulVecCLM1D A v = A *ᵥ v := by
  ext i
  simp only [mulVecCLM1D_def, ContinuousLinearMap.pi_apply, dotProductCLM1D_apply, Matrix.mulVec]

private lemma admissibleSet1D_mem_nhds {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    admissibleSet1D ∈ 𝓝 u := by
  have hopen : IsOpen admissibleSet1D :=
    (isOpen_lt continuous_const (continuous_apply (0 : Fin 3))).inter
      (isOpen_lt continuous_const (continuous_apply (2 : Fin 3)))
  exact hopen.mem_nhds hu

private lemma hasFDerivAt_coord (i : Fin 3) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_coord_inv {i : Fin 3} {u : Fin 3 → ℝ} (hi : u i ≠ 0) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x i)⁻¹)
      ((-(u i ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u :=
  (hasDerivAt_inv hi).comp_hasFDerivAt u (hasFDerivAt_coord i u)

private lemma hasFDerivAt_coord_log {i : Fin 3} {u : Fin 3 → ℝ} (hi : u i ≠ 0) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ Real.log (x i))
      ((u i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u := by
  have h : HasFDerivAt (Real.log ∘ fun x : Fin 3 → ℝ ↦ x i)
      ((u i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u :=
    (Real.hasDerivAt_log hi).comp_hasFDerivAt u (hasFDerivAt_coord i u)
  exact h

private lemma hasFDerivAt_coord_rpow {i : Fin 3} (p : ℝ) {u : Fin 3 → ℝ} (hi : u i ≠ 0) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x i) ^ p)
      ((p * (u i) ^ (p - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u := by
  have h : HasFDerivAt ((fun t : ℝ ↦ t ^ p) ∘ fun x : Fin 3 → ℝ ↦ x i)
      ((p * (u i) ^ (p - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u :=
    (Real.hasDerivAt_rpow_const (Or.inl hi)).comp_hasFDerivAt u (hasFDerivAt_coord i u)
  exact h

private lemma hasFDerivAt_coord_sq (i : Fin 3) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x i) ^ 2)
      ((2 * u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u := by
  have h := (hasFDerivAt_coord i u).mul (hasFDerivAt_coord i u)
  have hcongr : (fun x : Fin 3 → ℝ ↦ (x i) ^ 2) = fun x ↦ x i * x i := by
    ext x; exact sq (x i)
  rw [hcongr]
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Fréchet derivative of total energy `U_{ρE}` (`totalEnergyTheta1D`) on `admissibleSet1D`,
identifying its gradient with the mathematical entropy variables `entropyVarEnergyTheta1D`
(`section1.tex:125-134`). -/
theorem hasFDerivAt_totalEnergyTheta1D
    {K γ : ℝ} (hγ : γ ≠ 1) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    HasFDerivAt (totalEnergyTheta1D K γ)
      (dotProductCLM1D (entropyVarEnergyTheta1D K γ u)) u := by
  rw [mem_admissibleSet1D_iff] at hu
  have h0 : u 0 ≠ 0 := hu.1.ne'
  have h2 : u 2 ≠ 0 := hu.2.ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hterm1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ K * (x 2) ^ γ / (γ - 1))
      (((K / (γ - 1)) * (γ * (u 2) ^ (γ - 1))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)) u := by
    have h := (hasFDerivAt_coord_rpow (i := 2) γ h2).const_mul (K / (γ - 1))
    have hfn : (fun x : Fin 3 → ℝ ↦ K * (x 2) ^ γ / (γ - 1)) =
        fun x ↦ (K / (γ - 1)) * (x 2) ^ γ := by
      ext x; ring
    rw [hfn]
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hterm2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x 1) ^ 2 / (2 * x 0))
      ((1 / 2 : ℝ) •
        ((u 1) ^ 2 • ((-(u 0 ^ 2)⁻¹) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)) +
          (u 0)⁻¹ • ((2 * u 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)))) u := by
    have h := ((hasFDerivAt_coord_sq 1 u).mul (hasFDerivAt_coord_inv h0)).const_mul (1 / 2 : ℝ)
    have hfn : (fun x : Fin 3 → ℝ ↦ (x 1) ^ 2 / (2 * x 0)) =
        fun x ↦ (1 / 2 : ℝ) * ((x 1) ^ 2 * (x 0)⁻¹) := by
      ext x; ring
    rw [hfn]
    exact h
  have hsum := hterm1.add hterm2
  have hfn : totalEnergyTheta1D K γ =
      fun x ↦ K * (x 2) ^ γ / (γ - 1) + (x 1) ^ 2 / (2 * x 0) := by
    ext x; rfl
  rw [hfn]
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, dotProductCLM1D_apply,
    dotProduct, Fin.sum_univ_three, entropyVarEnergyTheta1D_zero, entropyVarEnergyTheta1D_one,
    entropyVarEnergyTheta1D_two, velocity1D_apply, smul_eq_mul]
  field_simp
  ring

/-- Fréchet derivative of thermodynamic entropy `U_{ρs}` (`thermoEntropyTheta1D`) on
`admissibleSet1D` for `0 < K`, identifying its gradient with `entropyVarThermoTheta1D`
(`section1.tex:157-166`). -/
theorem hasFDerivAt_thermoEntropyTheta1D
    {K γ : ℝ} (hK : 0 < K) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    HasFDerivAt (thermoEntropyTheta1D K γ)
      (dotProductCLM1D (entropyVarThermoTheta1D K γ u)) u := by
  have hu' := (mem_admissibleSet1D_iff u).mp hu
  have h0 : u 0 ≠ 0 := hu'.1.ne'
  have h2 : u 2 ≠ 0 := hu'.2.ne'
  let g : (Fin 3 → ℝ) → ℝ := fun x ↦ Real.log K + γ * Real.log (x 2) - γ * Real.log (x 0)
  have hg : HasFDerivAt g
      ((γ * (u 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3) -
        (γ * (u 0)⁻¹) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)) u := by
    have h1 := ((hasFDerivAt_const (Real.log K) u).add
      ((hasFDerivAt_coord_log h2).const_mul γ)).sub
      ((hasFDerivAt_coord_log h0).const_mul γ)
    refine h1.congr_fderiv ?_
    ext v
    simp only [sub_apply, add_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    ring
  have hmul := (hasFDerivAt_coord 0 u).mul hg
  have heq : thermoEntropyTheta1D K γ =ᶠ[𝓝 u] fun x ↦ x 0 * g x := by
    filter_upwards [admissibleSet1D_mem_nhds hu] with x hx
    simp only [thermoEntropyTheta1D_apply, g, log_thermo_ratio_eq hK hx]
    rw [Real.log_div hx.1.ne' hx.2.ne']
    ring
  refine (hmul.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
    dotProductCLM1D_apply, dotProduct, Fin.sum_univ_three, entropyVarThermoTheta1D_zero,
    entropyVarThermoTheta1D_one, entropyVarThermoTheta1D_two, smul_eq_mul, g]
  rw [log_thermo_ratio_eq hK hu, Real.log_div h0 h2]
  field_simp
  ring

/-- Fréchet derivative of the total-energy entropy variables `ω_{ρE}` (`entropyVarEnergyTheta1D`)
on `admissibleSet1D` for `γ ≠ 1`, proving that its Jacobian matrix is `hessianTotalEnergyTheta1D`
(`section1.tex:83-87`). -/
theorem hasFDerivAt_entropyVarEnergyTheta1D
    {K γ : ℝ} (hγ : γ ≠ 1) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    HasFDerivAt (entropyVarEnergyTheta1D K γ)
      (mulVecCLM1D (hessianTotalEnergyTheta1D K γ u)) u := by
  rw [mem_admissibleSet1D_iff] at hu
  have h0 : u 0 ≠ 0 := hu.1.ne'
  have h2 : u 2 ≠ 0 := hu.2.ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [hasFDerivAt_pi']
  intro i
  have hproj : (ContinuousLinearMap.proj (R := ℝ) i).comp
      (mulVecCLM1D (hessianTotalEnergyTheta1D K γ u)) =
      dotProductCLM1D (hessianTotalEnergyTheta1D K γ u i) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      mulVecCLM1D_apply, dotProductCLM1D_apply, Matrix.mulVec]
  rw [hproj]
  fin_cases i
  · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ entropyVarEnergyTheta1D K γ x 0)
      (dotProductCLM1D (hessianTotalEnergyTheta1D K γ u 0)) u
    have hinv2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ ((x 0) ^ 2)⁻¹)
        ((-(((u 0) ^ 2) ^ 2)⁻¹) • ((2 * u 0) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3))) u :=
      (hasDerivAt_inv (pow_ne_zero 2 h0)).comp_hasFDerivAt u (hasFDerivAt_coord_sq 0 u)
    have hprod := ((hasFDerivAt_coord_sq 1 u).mul hinv2).const_mul (-(1 / 2 : ℝ))
    have hfn : (fun x : Fin 3 → ℝ ↦ entropyVarEnergyTheta1D K γ x 0) =
        fun x ↦ -(1 / 2 : ℝ) * ((x 1) ^ 2 * ((x 0) ^ 2)⁻¹) := by
      ext x
      simp only [entropyVarEnergyTheta1D_zero, div_eq_mul_inv]
    rw [hfn]
    refine hprod.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, dotProductCLM1D_apply,
      dotProduct, Fin.sum_univ_three, hessianTotalEnergyTheta1D_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, smul_eq_mul]
    field_simp
    ring
  · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ entropyVarEnergyTheta1D K γ x 1)
      (dotProductCLM1D (hessianTotalEnergyTheta1D K γ u 1)) u
    have hprod := (hasFDerivAt_coord 1 u).mul (hasFDerivAt_coord_inv h0)
    have hfn : (fun x : Fin 3 → ℝ ↦ entropyVarEnergyTheta1D K γ x 1) =
        fun x ↦ x 1 * (x 0)⁻¹ := by
      ext x
      simp only [entropyVarEnergyTheta1D_one, velocity1D_apply, div_eq_mul_inv]
    rw [hfn]
    refine hprod.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, dotProductCLM1D_apply,
      dotProduct, Fin.sum_univ_three, hessianTotalEnergyTheta1D_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, smul_eq_mul]
    field_simp
    ring
  · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ entropyVarEnergyTheta1D K γ x 2)
      (dotProductCLM1D (hessianTotalEnergyTheta1D K γ u 2)) u
    have hpow := (hasFDerivAt_coord_rpow (i := 2) (γ - 1) h2).const_mul (γ / (γ - 1) * K)
    have hfn : (fun x : Fin 3 → ℝ ↦ entropyVarEnergyTheta1D K γ x 2) =
        fun x ↦ (γ / (γ - 1) * K) * (x 2) ^ (γ - 1) := by
      ext x
      simp only [entropyVarEnergyTheta1D_two]
    rw [hfn]
    refine hpow.congr_fderiv ?_
    ext v
    have hexp : γ - 1 - 1 = γ - 2 := by ring
    simp only [smul_apply, ContinuousLinearMap.proj_apply, dotProductCLM1D_apply, dotProduct,
      Fin.sum_univ_three, hessianTotalEnergyTheta1D_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, smul_eq_mul, hexp]
    field_simp
    ring

/-- Fréchet derivative of the negative thermodynamic entropy variables `-ω_{ρs}`
(`fun x ↦ -entropyVarThermoTheta1D K γ x`) on `admissibleSet1D` for `0 < K`, proving that its
Jacobian matrix is `hessianNegThermoEntropyTheta1D` (`section1.tex:87-91`). -/
theorem hasFDerivAt_neg_entropyVarThermoTheta1D
    {K γ : ℝ} (hK : 0 < K) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    HasFDerivAt (fun x ↦ -entropyVarThermoTheta1D K γ x)
      (mulVecCLM1D (hessianNegThermoEntropyTheta1D γ u)) u := by
  have hu' := (mem_admissibleSet1D_iff u).mp hu
  have h0 : u 0 ≠ 0 := hu'.1.ne'
  have h2 : u 2 ≠ 0 := hu'.2.ne'
  rw [hasFDerivAt_pi']
  intro i
  have hproj : (ContinuousLinearMap.proj (R := ℝ) i).comp
      (mulVecCLM1D (hessianNegThermoEntropyTheta1D γ u)) =
      dotProductCLM1D (hessianNegThermoEntropyTheta1D γ u i) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      mulVecCLM1D_apply, dotProductCLM1D_apply, Matrix.mulVec]
  rw [hproj]
  fin_cases i
  · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ (-entropyVarThermoTheta1D K γ x) 0)
      (dotProductCLM1D (hessianNegThermoEntropyTheta1D γ u 0)) u
    have hlin := ((hasFDerivAt_const (γ - Real.log K) u).add
      ((hasFDerivAt_coord_log h0).const_mul γ)).sub
      ((hasFDerivAt_coord_log h2).const_mul γ)
    have heq : (fun x : Fin 3 → ℝ ↦ (-entropyVarThermoTheta1D K γ x) 0) =ᶠ[𝓝 u]
        fun x ↦ (γ - Real.log K) + γ * Real.log (x 0) - γ * Real.log (x 2) := by
      filter_upwards [admissibleSet1D_mem_nhds hu] with x hx
      simp only [Pi.neg_apply, entropyVarThermoTheta1D_zero, log_thermo_ratio_eq hK hx]
      rw [Real.log_div hx.1.ne' hx.2.ne']
      ring
    refine (hlin.congr_of_eventuallyEq heq).congr_fderiv ?_
    ext v
    simp only [sub_apply, add_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply,
      dotProductCLM1D_apply, dotProduct, Fin.sum_univ_three, hessianNegThermoEntropyTheta1D_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, smul_eq_mul]
    field_simp
    ring
  · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ (-entropyVarThermoTheta1D K γ x) 1)
      (dotProductCLM1D (hessianNegThermoEntropyTheta1D γ u 1)) u
    have hzero : (fun x : Fin 3 → ℝ ↦ (-entropyVarThermoTheta1D K γ x) 1) = fun _ ↦ 0 := by
      ext x
      simp only [Pi.neg_apply, entropyVarThermoTheta1D_one, neg_zero]
    rw [hzero]
    refine (hasFDerivAt_const (0 : ℝ) u).congr_fderiv ?_
    ext v
    simp only [zero_apply, dotProductCLM1D_apply, dotProduct, Fin.sum_univ_three,
      hessianNegThermoEntropyTheta1D_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    ring
  · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ (-entropyVarThermoTheta1D K γ x) 2)
      (dotProductCLM1D (hessianNegThermoEntropyTheta1D γ u 2)) u
    have hprod := ((hasFDerivAt_coord 0 u).mul (hasFDerivAt_coord_inv h2)).const_mul (-γ)
    have hfn : (fun x : Fin 3 → ℝ ↦ (-entropyVarThermoTheta1D K γ x) 2) =
        fun x ↦ (-γ) * (x 0 * (x 2)⁻¹) := by
      ext x
      simp only [Pi.neg_apply, entropyVarThermoTheta1D_two, div_eq_mul_inv]
      ring
    rw [hfn]
    refine hprod.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, dotProductCLM1D_apply,
      dotProduct, Fin.sum_univ_three, hessianNegThermoEntropyTheta1D_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, smul_eq_mul]
    field_simp
    ring

/-- The mapping `u ↦ ω_{ρE}(u)` between conserved variables `(ρ, m, ρθ)` and total-energy
entropy variables is not injective on `admissibleSet1D` (`section1.tex:101`), because `ω_{ρE}`
depends only on `(m / ρ, ρθ)` (for example, `(1, 0, 1)` and `(2, 0, 1)` share the same image). -/
theorem entropyVarEnergyTheta1D_not_injOn (K γ : ℝ) :
    ¬ Set.InjOn (entropyVarEnergyTheta1D K γ) admissibleSet1D := by
  intro hinj
  have h1 : (![1, 0, 1] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have h2 : (![2, 0, 1] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have heq : entropyVarEnergyTheta1D K γ ![1, 0, 1] =
      entropyVarEnergyTheta1D K γ ![2, 0, 1] := by
    ext i; fin_cases i <;>
      simp [entropyVarEnergyTheta1D_zero, entropyVarEnergyTheta1D_one,
        entropyVarEnergyTheta1D_two, velocity1D_apply]
  have hmem := hinj h1 h2 heq
  have h0 := congr_fun hmem 0
  norm_num at h0

/-- The mapping `u ↦ ω_{ρs}(u)` between conserved variables `(ρ, m, ρθ)` and thermodynamic
entropy variables is not injective on `admissibleSet1D` (`section1.tex:101`), because `ω_{ρs}`
depends only on `(m, ρ / (ρθ))` (for example, `(1, 0, 1)` and `(1, 1, 1)` share the same image).
-/
theorem entropyVarThermoTheta1D_not_injOn (K γ : ℝ) :
    ¬ Set.InjOn (entropyVarThermoTheta1D K γ) admissibleSet1D := by
  intro hinj
  have h1 : (![1, 0, 1] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have h2 : (![1, 1, 1] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have heq : entropyVarThermoTheta1D K γ ![1, 0, 1] =
      entropyVarThermoTheta1D K γ ![1, 1, 1] := by
    ext i; fin_cases i <;>
      simp [entropyVarThermoTheta1D_zero, entropyVarThermoTheta1D_one,
        entropyVarThermoTheta1D_two]
  have hmem := hinj h1 h2 heq
  have h1' := congr_fun hmem 1
  norm_num at h1'

end EntropyHessians

/-! ### 3. Jump Decompositions and 1D TEC, EC, and ETEC Numerical Fluxes -/

section Fluxes1D

/-- Discrete jump expansion of velocity `⟦m / ρ⟧ = ⟦m⟧ ⦃1 / ρ⦄ - ⦃m⦄ ⟦ρ⟧ / ⦃ρ⦄_geo²`. -/
theorem jump_velocity1D {uL uR : Fin 3 → ℝ}
    (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D) :
    jump (velocity1D uL) (velocity1D uR) =
      jump (uL 1) (uR 1) * arithMean (uL 0)⁻¹ (uR 0)⁻¹ -
        arithMean (uL 1) (uR 1) * jump (uL 0) (uR 0) / (geomMean (uL 0) (uR 0)) ^ 2 := by
  rw [mem_admissibleSet1D_iff] at huL huR
  have hmul := jump_mul (uL 1) (uR 1) (uL 0)⁻¹ (uR 0)⁻¹
  have hinv := jump_inv huL.1 huR.1
  rw [velocity1D_apply, velocity1D_apply, div_eq_mul_inv, div_eq_mul_inv, hmul, hinv]
  ring

/-- Discrete jump expansion of the total-energy flux potential `ψ_{ρE}` (`section1.tex:129`). -/
theorem jump_fluxPotentialEnergyTheta1D (K γ : ℝ) {uL uR : Fin 3 → ℝ}
    (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D) :
    jump (fluxPotentialEnergyTheta1D K γ uL) (fluxPotentialEnergyTheta1D K γ uR) =
      K * jump ((uL 2) ^ γ) ((uR 2) ^ γ) * arithMean (velocity1D uL) (velocity1D uR) +
        K * arithMean ((uL 2) ^ γ) ((uR 2) ^ γ) *
          (jump (uL 1) (uR 1) * arithMean (uL 0)⁻¹ (uR 0)⁻¹ -
            arithMean (uL 1) (uR 1) * jump (uL 0) (uR 0) / (geomMean (uL 0) (uR 0)) ^ 2) := by
  have hmul := jump_mul (K * (uL 2) ^ γ) (K * (uR 2) ^ γ) (velocity1D uL) (velocity1D uR)
  rw [fluxPotentialEnergyTheta1D_apply, fluxPotentialEnergyTheta1D_apply,
    pressureTheta1D_apply, pressureTheta1D_apply, hmul, jump_velocity1D huL huR]
  simp only [jump_apply, arithMean_apply]
  ring

/-- Discrete jump expansion of `ω_{ρE, 0} = -m² / (2 ρ²)` (`section1.tex:132`). -/
theorem jump_entropyVarEnergyTheta1D_zero (K γ : ℝ) {uL uR : Fin 3 → ℝ}
    (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D) :
    jump (entropyVarEnergyTheta1D K γ uL 0) (entropyVarEnergyTheta1D K γ uR 0) =
      -arithMean (velocity1D uL) (velocity1D uR) *
        (jump (uL 1) (uR 1) * arithMean (uL 0)⁻¹ (uR 0)⁻¹ -
          arithMean (uL 1) (uR 1) * jump (uL 0) (uR 0) / (geomMean (uL 0) (uR 0)) ^ 2) := by
  have hsq := jump_sq (velocity1D uL) (velocity1D uR)
  rw [← jump_velocity1D huL huR]
  simp only [entropyVarEnergyTheta1D_zero, velocity1D_apply, jump_apply, arithMean_apply,
    div_pow] at hsq ⊢
  linarith

/-- Discrete jump expansion of `ω_{ρE, 1} = m / ρ` (`section1.tex:133`). -/
theorem jump_entropyVarEnergyTheta1D_one (K γ : ℝ) {uL uR : Fin 3 → ℝ}
    (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D) :
    jump (entropyVarEnergyTheta1D K γ uL 1) (entropyVarEnergyTheta1D K γ uR 1) =
      jump (uL 1) (uR 1) * arithMean (uL 0)⁻¹ (uR 0)⁻¹ -
        arithMean (uL 1) (uR 1) * jump (uL 0) (uR 0) / (geomMean (uL 0) (uR 0)) ^ 2 := by
  rw [entropyVarEnergyTheta1D_one, entropyVarEnergyTheta1D_one, jump_velocity1D huL huR]

/-- Discrete jump expansion of `ω_{ρE, 2} = γ / (γ - 1) K (ρθ)^{γ - 1}` (`section1.tex:134`). -/
theorem jump_entropyVarEnergyTheta1D_two (K γ : ℝ) (uL uR : Fin 3 → ℝ) :
    jump (entropyVarEnergyTheta1D K γ uL 2) (entropyVarEnergyTheta1D K γ uR 2) =
      γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) := by
  simp only [entropyVarEnergyTheta1D_two, jump_apply]
  ring

/-- **Theorem 1.2** (`section1.tex:146-154`): for `γ > 1` and any density flux `fRho`, the
two-point numerical flux `tecFlux1D K γ fRho` satisfies the total energy-conservative (`TEC`)
condition on `admissibleSet1D`. -/
theorem isTECFlux_tecFlux1D
    {K γ : ℝ} (hγ : 1 < γ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsTECFlux K γ (tecFlux1D K γ fRho) := by
  rw [isTECFlux_iff]
  intro uL huL uR huR
  rw [mem_admissibleSet1D_iff] at huL huR
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hsq : jump ((uL 1) ^ 2 / (uL 0) ^ 2) ((uR 1) ^ 2 / (uR 0) ^ 2) =
      2 * jump (velocity1D uL) (velocity1D uR) * arithMean (velocity1D uL) (velocity1D uR) := by
    have h := jump_sq (velocity1D uL) (velocity1D uR)
    simp only [velocity1D_apply, div_pow] at h
    exact h
  have hpot : jump ((uL 2) ^ γ * velocity1D uL) ((uR 2) ^ γ * velocity1D uR) =
      arithMean ((uL 2) ^ γ) ((uR 2) ^ γ) * jump (velocity1D uL) (velocity1D uR) +
        arithMean (velocity1D uL) (velocity1D uR) * jump ((uL 2) ^ γ) ((uR 2) ^ γ) :=
    jump_mul ((uL 2) ^ γ) ((uR 2) ^ γ) (velocity1D uL) (velocity1D uR)
  have hstol := Real.stolarskyDiffMean_mul_sub_rpow hγ huL.2.le huR.2.le
  have hstol_jump : Real.stolarskyDiffMean γ (uL 2) (uR 2) *
      jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) =
      ((γ - 1) / γ) * jump ((uL 2) ^ γ) ((uR 2) ^ γ) := by
    simp only [jump_apply]
    linear_combination -hstol
  have hp_mean : arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) =
      K * arithMean ((uL 2) ^ γ) ((uR 2) ^ γ) := by
    simp only [arithMean_apply, pressureTheta1D_apply]
    ring
  rw [tecFlux1D_zero, tecFlux1D_one, tecFlux1D_two, hsq, hpot, hp_mean]
  have hterm : γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) *
      (Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR)) =
      K * arithMean (velocity1D uL) (velocity1D uR) *
        jump ((uL 2) ^ γ) ((uR 2) ^ γ) := by
    calc
      γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) *
          (Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR))
        = γ / (γ - 1) * K * arithMean (velocity1D uL) (velocity1D uR) *
            (Real.stolarskyDiffMean γ (uL 2) (uR 2) *
              jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1))) := by ring
      _ = γ / (γ - 1) * K * arithMean (velocity1D uL) (velocity1D uR) *
            (((γ - 1) / γ) * jump ((uL 2) ^ γ) ((uR 2) ^ γ)) := by rw [hstol_jump]
      _ = K * arithMean (velocity1D uL) (velocity1D uR) *
            jump ((uL 2) ^ γ) ((uR 2) ^ γ) := by field_simp
  rw [hterm]
  ring

/-- Consistency of `tecFlux1D K γ fRho` when `fRho` is consistent with `u 1` and `γ > 1`. -/
theorem tecFlux1D_consistent
    {K γ : ℝ} (hγ : 1 < γ) {fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hcons : ∀ u ∈ admissibleSet1D, fRho u u = u 1) :
    IsConsistentFlux admissibleSet1D (eulerFluxTheta1D K γ) (tecFlux1D K γ fRho) := by
  intro u hu
  have hu2 : 0 < u 2 := (mem_admissibleSet1D_iff u).mp hu |>.2
  ext i
  fin_cases i
  · simp [hcons u hu]
  · simp [hcons u hu, sq]; ring
  · simp [Real.stolarskyDiffMean_self hγ hu2.le]

/-- Symmetry of `tecFlux1D K γ fRho` when `fRho` is symmetric on `admissibleSet1D`. -/
theorem tecFlux1D_symmetric
    (K γ : ℝ) {fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hsym : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D, fRho uL uR = fRho uR uL) :
    IsSymmetricFlux admissibleSet1D (tecFlux1D K γ fRho) := by
  intro uL huL uR huR
  ext i
  fin_cases i
  · simp [hsym uL huL uR huR]
  · simp [hsym uL huL uR huR]; ring
  · simp only [Fin.reduceFinMk, tecFlux1D_two, Real.stolarskyDiffMean_comm, arithMean_comm]

/-- Full `IsEntropyConservativeFlux` certificate for `tecFlux1D` when `fRho` is consistent
and symmetric. -/
theorem isEntropyConservativeFlux_tecFlux1D
    {K γ : ℝ} (hγ : 1 < γ) {fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hcons : ∀ u ∈ admissibleSet1D, fRho u u = u 1)
    (hsym : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D, fRho uL uR = fRho uR uL) :
    IsEntropyConservativeFlux admissibleSet1D (eulerFluxTheta1D K γ)
      (totalEnergyFluxTheta1D K γ) (entropyVarEnergyTheta1D K γ) (tecFlux1D K γ fRho) :=
  (isTECFlux_iff_tadmor_totalEnergy (by linarith)
    (tecFlux1D_consistent hγ hcons) (tecFlux1D_symmetric K γ hsym)).mp
    (isTECFlux_tecFlux1D hγ fRho)

/-- **EC Flux** (`\label{ECflux}`, `section1.tex:185-191`): for any density flux `fRho`,
`ecFlux1D K γ fRho` satisfies the thermodynamic entropy-conservative (`EC`) condition
on `admissibleSet1D`. -/
theorem isECFlux_ecFlux1D
    (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsECFlux (ecFlux1D K γ fRho) := by
  rw [isECFlux_iff]
  intro uL huL uR huR
  rw [mem_admissibleSet1D_iff] at huL huR
  have ha : 0 < uL 0 / uL 2 := div_pos huL.1 huL.2
  have hb : 0 < uR 0 / uR 2 := div_pos huR.1 huR.2
  have hpos := Real.logarithmicMean_pos ha hb
  have hlog := Real.logarithmicMean_mul_sub_log ha hb
  have hlog_jump : Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) *
      jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) =
      jump (uL 0 / uL 2) (uR 0 / uR 2) := by
    simp only [jump_apply]
    linear_combination -hlog
  rw [ecFlux1D_zero, ecFlux1D_two]
  field_simp [hpos.ne']
  linear_combination fRho uL uR * hlog_jump

/-- Consistency of `ecFlux1D K γ fRho` when `fRho` is consistent with `u 1`. -/
theorem ecFlux1D_consistent
    (K γ : ℝ) {fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hcons : ∀ u ∈ admissibleSet1D, fRho u u = u 1) :
    IsConsistentFlux admissibleSet1D (eulerFluxTheta1D K γ) (ecFlux1D K γ fRho) := by
  intro u hu
  have hu1 := (mem_admissibleSet1D_iff u).mp hu
  have hpos : 0 < u 0 / u 2 := div_pos hu1.1 hu1.2
  ext i
  fin_cases i
  · simp [hcons u hu]
  · simp [hcons u hu, sq]; ring
  · simp only [Fin.reduceFinMk, ecFlux1D_two, eulerFluxTheta1D_two, hcons u hu,
      Real.logarithmicMean_self hpos.le, velocity1D_apply]
    field_simp [hu1.1.ne', hu1.2.ne']

/-- Symmetry of `ecFlux1D K γ fRho` when `fRho` is symmetric on `admissibleSet1D`. -/
theorem ecFlux1D_symmetric
    (K γ : ℝ) {fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hsym : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D, fRho uL uR = fRho uR uL) :
    IsSymmetricFlux admissibleSet1D (ecFlux1D K γ fRho) := by
  intro uL huL uR huR
  ext i
  fin_cases i
  · simp [hsym uL huL uR huR]
  · simp [hsym uL huL uR huR]; ring
  · simp [hsym uL huL uR huR, Real.logarithmicMean_comm]

/-- Full `IsEntropyConservativeFlux` certificate for `ecFlux1D` when `fRho` is consistent
and symmetric. -/
theorem isEntropyConservativeFlux_ecFlux1D
    {K γ : ℝ} (hK : 0 < K) (hγ : γ ≠ 0)
    {fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hcons : ∀ u ∈ admissibleSet1D, fRho u u = u 1)
    (hsym : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D, fRho uL uR = fRho uR uL) :
    IsEntropyConservativeFlux admissibleSet1D (eulerFluxTheta1D K γ)
      (thermoEntropyFluxTheta1D K γ) (entropyVarThermoTheta1D K γ) (ecFlux1D K γ fRho) :=
  (isECFlux_iff_tadmor_thermoEntropy hK hγ
    (ecFlux1D_consistent K γ hcons) (ecFlux1D_symmetric K γ hsym)).mp
    (isECFlux_ecFlux1D K γ fRho)

/-- **ETEC Flux total-energy conservation** (`\label{ETECflux}`, `section1.tex:212-222`):
`etecFlux1D K γ` is TEC for `γ > 1`. -/
theorem isTECFlux_etecFlux1D (K : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    IsTECFlux K γ (etecFlux1D K γ) := by
  have heq : etecFlux1D K γ =
      tecFlux1D K γ (fun uL uR ↦
        Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR) *
          Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)) := by
    ext uL uR i
    fin_cases i <;> rfl
  rw [heq]
  exact isTECFlux_tecFlux1D hγ _

/-- **ETEC Flux thermodynamic-entropy conservation** (`\label{ETECflux}`, `section1.tex:212-222`):
`etecFlux1D K γ` is EC on `admissibleSet1D`. -/
theorem isECFlux_etecFlux1D (K γ : ℝ) :
    IsECFlux (etecFlux1D K γ) := by
  rw [isECFlux_iff]
  intro uL huL uR huR
  rw [mem_admissibleSet1D_iff] at huL huR
  have ha : 0 < uL 0 / uL 2 := div_pos huL.1 huL.2
  have hb : 0 < uR 0 / uR 2 := div_pos huR.1 huR.2
  have hlog := Real.logarithmicMean_mul_sub_log ha hb
  have hlog_jump : Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) *
      jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) =
      jump (uL 0 / uL 2) (uR 0 / uR 2) := by
    simp only [jump_apply]
    linear_combination -hlog
  rw [etecFlux1D_zero, etecFlux1D_two]
  linear_combination
    (Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR)) * hlog_jump

/-- Consistency of `etecFlux1D K γ` with `eulerFluxTheta1D K γ` on `admissibleSet1D` for `γ > 1`. -/
theorem etecFlux1D_consistent (K : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    IsConsistentFlux admissibleSet1D (eulerFluxTheta1D K γ) (etecFlux1D K γ) := by
  intro u hu
  have hu1 := (mem_admissibleSet1D_iff u).mp hu
  have hpos : 0 < u 0 / u 2 := div_pos hu1.1 hu1.2
  have h0_eq : etecFlux1D K γ u u 0 = u 1 := by
    simp only [etecFlux1D_zero, Real.stolarskyDiffMean_self hγ hu1.2.le, arithMean_self,
      Real.logarithmicMean_self hpos.le, velocity1D_apply]
    field_simp [hu1.1.ne', hu1.2.ne']
  ext i
  fin_cases i
  · simpa using h0_eq
  · simp [h0_eq, sq]; ring
  · simp [Real.stolarskyDiffMean_self hγ hu1.2.le]

/-- Symmetry of `etecFlux1D K γ` on `admissibleSet1D`. -/
theorem etecFlux1D_symmetric (K γ : ℝ) :
    IsSymmetricFlux admissibleSet1D (etecFlux1D K γ) := by
  intro uL _ uR _
  have h0_sym : etecFlux1D K γ uL uR 0 = etecFlux1D K γ uR uL 0 := by
    simp only [etecFlux1D_zero, Real.stolarskyDiffMean_comm, arithMean_comm,
      Real.logarithmicMean_comm]
  ext i
  fin_cases i
  · exact h0_sym
  · simp [h0_sym]; ring
  · simp only [Fin.reduceFinMk, etecFlux1D_two, Real.stolarskyDiffMean_comm, arithMean_comm]

/-- Full `IsEntropyConservativeFlux` certificate for `etecFlux1D` with respect to total energy
`U_{ρE}` (`1 < γ`). -/
theorem isEntropyConservativeFlux_etecFlux1D_totalEnergy (K : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    IsEntropyConservativeFlux admissibleSet1D (eulerFluxTheta1D K γ)
      (totalEnergyFluxTheta1D K γ) (entropyVarEnergyTheta1D K γ) (etecFlux1D K γ) :=
  (isTECFlux_iff_tadmor_totalEnergy (by linarith)
    (etecFlux1D_consistent K hγ) (etecFlux1D_symmetric K γ)).mp
    (isTECFlux_etecFlux1D K hγ)

/-- Full `IsEntropyConservativeFlux` certificate for `etecFlux1D` with respect to thermodynamic
entropy `U_{ρs}` (`0 < K`, `1 < γ`). -/
theorem isEntropyConservativeFlux_etecFlux1D_thermoEntropy
    {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ) :
    IsEntropyConservativeFlux admissibleSet1D (eulerFluxTheta1D K γ)
      (thermoEntropyFluxTheta1D K γ) (entropyVarThermoTheta1D K γ) (etecFlux1D K γ) :=
  (isECFlux_iff_tadmor_thermoEntropy hK (by linarith)
    (etecFlux1D_consistent K hγ) (etecFlux1D_symmetric K γ)).mp
    (isECFlux_etecFlux1D K γ)

end Fluxes1D

/-! ### 4. Two-Dimensional `x`-Direction TEC Flux -/

section Fluxes2D

/-- Admissible state set `{ (ρ, ρu, ρv, ρθ) | ρ > 0 ∧ ρθ > 0 }` for 2D potential-temperature
Euler equations. -/
def admissibleSet2D : Set (Fin 4 → ℝ) := { u | 0 < u 0 ∧ 0 < u 3 }

theorem admissibleSet2D_def : admissibleSet2D = { u : Fin 4 → ℝ | 0 < u 0 ∧ 0 < u 3 } := rfl

@[simp, grind =]
theorem mem_admissibleSet2D_iff (u : Fin 4 → ℝ) :
    u ∈ admissibleSet2D ↔ 0 < u 0 ∧ 0 < u 3 := Iff.rfl

/-- Total energy `U_{ρE} = K (ρθ)^γ / (γ - 1) + ((ρu)² + (ρv)²) / (2 ρ)` in 2D variables
`(ρ, ρu, ρv, ρθ)`. -/
noncomputable def totalEnergyTheta2D (K γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  K * (u 3) ^ γ / (γ - 1) + ((u 1) ^ 2 + (u 2) ^ 2) / (2 * u 0)

theorem totalEnergyTheta2D_def (K γ : ℝ) (u : Fin 4 → ℝ) :
    totalEnergyTheta2D K γ u =
      K * (u 3) ^ γ / (γ - 1) + ((u 1) ^ 2 + (u 2) ^ 2) / (2 * u 0) := rfl

@[simp, grind =]
theorem totalEnergyTheta2D_apply (K γ : ℝ) (u : Fin 4 → ℝ) :
    totalEnergyTheta2D K γ u =
      K * (u 3) ^ γ / (γ - 1) + ((u 1) ^ 2 + (u 2) ^ 2) / (2 * u 0) := rfl

/-- Continuous 2D `x`-direction Euler flux in potential-temperature variables `(ρ, ρu, ρv, ρθ)`.
-/
noncomputable def eulerFluxXTheta2D (K γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 1, (u 1) ^ 2 / u 0 + K * (u 3) ^ γ, u 1 * u 2 / u 0, u 3 * (u 1 / u 0)]

theorem eulerFluxXTheta2D_def (K γ : ℝ) (u : Fin 4 → ℝ) :
    eulerFluxXTheta2D K γ u =
      ![u 1, (u 1) ^ 2 / u 0 + K * (u 3) ^ γ, u 1 * u 2 / u 0, u 3 * (u 1 / u 0)] := rfl

@[simp, grind =]
theorem eulerFluxXTheta2D_zero (K γ : ℝ) (u : Fin 4 → ℝ) :
    eulerFluxXTheta2D K γ u 0 = u 1 := rfl

@[simp, grind =]
theorem eulerFluxXTheta2D_one (K γ : ℝ) (u : Fin 4 → ℝ) :
    eulerFluxXTheta2D K γ u 1 = (u 1) ^ 2 / u 0 + K * (u 3) ^ γ := rfl

@[simp, grind =]
theorem eulerFluxXTheta2D_two (K γ : ℝ) (u : Fin 4 → ℝ) :
    eulerFluxXTheta2D K γ u 2 = u 1 * u 2 / u 0 := rfl

@[simp, grind =]
theorem eulerFluxXTheta2D_three (K γ : ℝ) (u : Fin 4 → ℝ) :
    eulerFluxXTheta2D K γ u 3 = u 3 * (u 1 / u 0) := rfl

/-- Total-energy mathematical entropy variables in 2D `(ρ, ρu, ρv, ρθ)`. -/
noncomputable def entropyVarEnergyTheta2D (K γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(1 / 2 : ℝ) * (((u 1) ^ 2 + (u 2) ^ 2) / (u 0) ^ 2), u 1 / u 0, u 2 / u 0,
    γ / (γ - 1) * K * (u 3) ^ (γ - 1)]

theorem entropyVarEnergyTheta2D_def (K γ : ℝ) (u : Fin 4 → ℝ) :
    entropyVarEnergyTheta2D K γ u =
      ![-(1 / 2 : ℝ) * (((u 1) ^ 2 + (u 2) ^ 2) / (u 0) ^ 2), u 1 / u 0, u 2 / u 0,
        γ / (γ - 1) * K * (u 3) ^ (γ - 1)] := rfl

@[simp, grind =]
theorem entropyVarEnergyTheta2D_zero (K γ : ℝ) (u : Fin 4 → ℝ) :
    entropyVarEnergyTheta2D K γ u 0 =
      -(1 / 2 : ℝ) * (((u 1) ^ 2 + (u 2) ^ 2) / (u 0) ^ 2) := rfl

@[simp, grind =]
theorem entropyVarEnergyTheta2D_one (K γ : ℝ) (u : Fin 4 → ℝ) :
    entropyVarEnergyTheta2D K γ u 1 = u 1 / u 0 := rfl

@[simp, grind =]
theorem entropyVarEnergyTheta2D_two (K γ : ℝ) (u : Fin 4 → ℝ) :
    entropyVarEnergyTheta2D K γ u 2 = u 2 / u 0 := rfl

@[simp, grind =]
theorem entropyVarEnergyTheta2D_three (K γ : ℝ) (u : Fin 4 → ℝ) :
    entropyVarEnergyTheta2D K γ u 3 = γ / (γ - 1) * K * (u 3) ^ (γ - 1) := rfl

/-- Total-energy `x`-direction flux potential `ψ_{ρE}^x = K (ρθ)^γ (ρu / ρ)` in 2D. -/
noncomputable def fluxPotentialEnergyXTheta2D (K γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  K * (u 3) ^ γ * (u 1 / u 0)

theorem fluxPotentialEnergyXTheta2D_def (K γ : ℝ) (u : Fin 4 → ℝ) :
    fluxPotentialEnergyXTheta2D K γ u = K * (u 3) ^ γ * (u 1 / u 0) := rfl

@[simp, grind =]
theorem fluxPotentialEnergyXTheta2D_apply (K γ : ℝ) (u : Fin 4 → ℝ) :
    fluxPotentialEnergyXTheta2D K γ u = K * (u 3) ^ γ * (u 1 / u 0) := rfl

/-- Two-dimensional `x`-direction TEC condition for a two-point numerical flux `fNum` on
`admissibleSet2D`. -/
def IsTECFlux2D (K γ : ℝ) (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop :=
  ∀ uL ∈ admissibleSet2D, ∀ uR ∈ admissibleSet2D,
    (entropyVarEnergyTheta2D K γ uR - entropyVarEnergyTheta2D K γ uL) ⬝ᵥ fNum uL uR =
      fluxPotentialEnergyXTheta2D K γ uR - fluxPotentialEnergyXTheta2D K γ uL

theorem isTECFlux2D_def (K γ : ℝ) (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    IsTECFlux2D K γ fNum =
      (∀ uL ∈ admissibleSet2D, ∀ uR ∈ admissibleSet2D,
        (entropyVarEnergyTheta2D K γ uR - entropyVarEnergyTheta2D K γ uL) ⬝ᵥ fNum uL uR =
          fluxPotentialEnergyXTheta2D K γ uR - fluxPotentialEnergyXTheta2D K γ uL) := rfl

@[simp, grind =]
theorem isTECFlux2D_iff (K γ : ℝ) (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    IsTECFlux2D K γ fNum ↔
      ∀ uL ∈ admissibleSet2D, ∀ uR ∈ admissibleSet2D,
        (entropyVarEnergyTheta2D K γ uR - entropyVarEnergyTheta2D K γ uL) ⬝ᵥ fNum uL uR =
          fluxPotentialEnergyXTheta2D K γ uR - fluxPotentialEnergyXTheta2D K γ uL := Iff.rfl

/-- **2D TEC Flux** (`\label{TECflux2D}`, `section1.tex:224-233`): for `γ > 1` and any density
flux `fRho`, `tecFlux2D K γ fRho` satisfies Tadmor's `x`-direction total-energy conservation
identity on `admissibleSet2D`. -/
theorem isTECFlux2D_tecFlux2D
    {K γ : ℝ} (hγ : 1 < γ) (fRho : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    IsTECFlux2D K γ (tecFlux2D K γ fRho) := by
  rw [isTECFlux2D_iff]
  intro uL huL uR huR
  rw [mem_admissibleSet2D_iff] at huL huR
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hsq :
      -(1 / 2 : ℝ) * (((uR 1) ^ 2 + (uR 2) ^ 2) / (uR 0) ^ 2) -
          -(1 / 2 : ℝ) * (((uL 1) ^ 2 + (uL 2) ^ 2) / (uL 0) ^ 2) =
        -(uR 1 / uR 0 - uL 1 / uL 0) * arithMean (uL 1 / uL 0) (uR 1 / uR 0) -
          (uR 2 / uR 0 - uL 2 / uL 0) * arithMean (uL 2 / uL 0) (uR 2 / uR 0) := by
    simp only [arithMean_apply]
    ring
  have hpot :
      K * (uR 3) ^ γ * (uR 1 / uR 0) - K * (uL 3) ^ γ * (uL 1 / uL 0) =
        arithMean (K * (uL 3) ^ γ) (K * (uR 3) ^ γ) * (uR 1 / uR 0 - uL 1 / uL 0) +
          K * arithMean (uL 1 / uL 0) (uR 1 / uR 0) * ((uR 3) ^ γ - (uL 3) ^ γ) := by
    simp only [arithMean_apply]
    ring
  have hstol := Real.stolarskyDiffMean_mul_sub_rpow hγ huL.2.le huR.2.le
  have hstol_sub : Real.stolarskyDiffMean γ (uL 3) (uR 3) *
      ((uR 3) ^ (γ - 1) - (uL 3) ^ (γ - 1)) =
      ((γ - 1) / γ) * ((uR 3) ^ γ - (uL 3) ^ γ) := by
    linear_combination -hstol
  simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply,
    entropyVarEnergyTheta2D_zero, entropyVarEnergyTheta2D_one, entropyVarEnergyTheta2D_two,
    entropyVarEnergyTheta2D_three, fluxPotentialEnergyXTheta2D_apply,
    tecFlux2D_zero, tecFlux2D_one, tecFlux2D_two, tecFlux2D_three]
  rw [hsq, hpot]
  have hterm : (γ / (γ - 1) * K * (uR 3) ^ (γ - 1) - γ / (γ - 1) * K * (uL 3) ^ (γ - 1)) *
      (Real.stolarskyDiffMean γ (uL 3) (uR 3) * arithMean (uL 1 / uL 0) (uR 1 / uR 0)) =
      γ / (γ - 1) * K * arithMean (uL 1 / uL 0) (uR 1 / uR 0) *
        (Real.stolarskyDiffMean γ (uL 3) (uR 3) * ((uR 3) ^ (γ - 1) - (uL 3) ^ (γ - 1))) := by
    ring
  rw [hterm, hstol_sub]
  field_simp
  ring

/-- Consistency of `tecFlux2D K γ fRho` with `eulerFluxXTheta2D K γ` when `fRho` is consistent
with `u 1` and `γ > 1`. -/
theorem tecFlux2D_consistent
    {K γ : ℝ} (hγ : 1 < γ) {fRho : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hcons : ∀ u ∈ admissibleSet2D, fRho u u = u 1) :
    IsConsistentFlux admissibleSet2D (eulerFluxXTheta2D K γ) (tecFlux2D K γ fRho) := by
  intro u hu
  have hu3 : 0 < u 3 := (mem_admissibleSet2D_iff u).mp hu |>.2
  ext i
  fin_cases i
  · simp [hcons u hu]
  · simp [hcons u hu, sq]; ring
  · simp [hcons u hu]; ring
  · simp [Real.stolarskyDiffMean_self hγ hu3.le]

/-- Symmetry of `tecFlux2D K γ fRho` when `fRho` is symmetric on `admissibleSet2D`. -/
theorem tecFlux2D_symmetric
    (K γ : ℝ) {fRho : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hsym : ∀ uL ∈ admissibleSet2D, ∀ uR ∈ admissibleSet2D, fRho uL uR = fRho uR uL) :
    IsSymmetricFlux admissibleSet2D (tecFlux2D K γ fRho) := by
  intro uL huL uR huR
  ext i
  fin_cases i
  · simp [hsym uL huL uR huR]
  · simp [hsym uL huL uR huR]; ring
  · simp only [Fin.reduceFinMk, tecFlux2D_two, hsym uL huL uR huR, arithMean_comm]
  · simp only [Fin.reduceFinMk, tecFlux2D_three, Real.stolarskyDiffMean_comm, arithMean_comm]

end Fluxes2D

/-! ### 5. Atmospheric Dry-Air Non-Vacuity Witness -/

section Witnesses

/-- Positivity of the ideal-gas pressure constant `K = p₀ (R / p₀)^γ` for standard dry-air
parameters `γ = 7 / 5`, `R = 287`, and `p₀ = 100000` (`section1.tex:23`). -/
theorem dryAirEOSConst_pos : 0 < eosConst 100000 287 (7 / 5) :=
  eosConst_pos (by norm_num) (by norm_num)

/-- Non-vacuity witness on standard dry-air atmospheric parameters (`γ = 7 / 5`, `R = 287`,
`p₀ = 100000`) and distinct admissible states `uL = (1, 10, 300)` and `uR = (6/5, 18, 372)`,
verifying positivity of `K`, TEC/EC conservation of `tecFlux1D`, `ecFlux1D`, and `etecFlux1D`,
and positive semidefiniteness of both entropy Hessians. -/
theorem dryAir_section1_fluxes_witness :
    let K := eosConst 100000 287 (7 / 5)
    let γ : ℝ := 7 / 5
    let uL : Fin 3 → ℝ := ![1, 10, 300]
    let uR : Fin 3 → ℝ := ![6 / 5, 18, 372]
    let fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ arithMean (a 1) (b 1)
    0 < K ∧
      uL ∈ admissibleSet1D ∧
      uR ∈ admissibleSet1D ∧
      IsTECFlux K γ (tecFlux1D K γ fRho) ∧
      IsECFlux (ecFlux1D K γ fRho) ∧
      IsTECFlux K γ (etecFlux1D K γ) ∧
      IsECFlux (etecFlux1D K γ) ∧
      (∀ v : Fin 3 → ℝ, 0 ≤ v ⬝ᵥ (hessianTotalEnergyTheta1D K γ uL *ᵥ v)) ∧
      (∀ v : Fin 3 → ℝ, 0 ≤ v ⬝ᵥ (hessianNegThermoEntropyTheta1D γ uL *ᵥ v)) := by
  dsimp only
  have huL : (![1, 10, 300] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have huR : (![6 / 5, 18, 372] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  exact ⟨dryAirEOSConst_pos, huL, huR,
    isTECFlux_tecFlux1D (by norm_num) _,
    isECFlux_ecFlux1D _ _ _,
    isTECFlux_etecFlux1D _ (by norm_num),
    isECFlux_etecFlux1D _ _,
    fun v ↦ quadForm_hessianTotalEnergyTheta1D_nonneg dryAirEOSConst_pos.le (by norm_num) huL v,
    fun v ↦ quadForm_hessianNegThermoEntropyTheta1D_nonneg (by norm_num) huL v⟩

end Witnesses

end Papers.arxiv_2509_10311
