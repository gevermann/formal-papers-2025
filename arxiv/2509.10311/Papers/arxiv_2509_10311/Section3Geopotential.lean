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

/-!
# Geopotential Conservation and Well-Balancing in 1D Finite Volume Schemes

Formalization of Section 3 of
*Structure-Preserving High-Order Methods for the Compressible Euler Equations in Potential
Temperature Formulation for Atmospheric Flows* (`arXiv:2509.10311`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Semi-discrete FV operators with geopotential source**: `fvSourceRHSTheta1D`,
  `fvSourceRHSEnergy1D`, `tecTotalEnergyNumFlux1D`, `energyVarTotalEnergyNumFlux1D`,
  `kpepNumFlux1D`.
- **Total energy conservation with gravity (Lemma 3.1 & Lemma 3.2)**:
  `fv_tec_with_geopotential_theta`, `fv_tec_with_geopotential_theta_of_isTECFlux`,
  `fv_tec_with_geopotential_theta_periodic`, `fv_tec_with_geopotential_etec`,
  `fv_tec_with_geopotential_etec_periodic`, `fv_tec_with_geopotential_energy`,
  `fv_tec_with_geopotential_energy_periodic`.
- **Kinetic and potential energy preservation with gravity (Lemma 3.3)**:
  `fv_kpep_with_geopotential`, `fv_kpep_with_geopotential_periodic`,
  `fv_kpep_with_geopotential_energy`, `fv_kpep_with_geopotential_theta_of_isKEPFlux`.
- **Well-balanced hydrostatic schemes (Lemma 3.4 & Lemma 3.5) and witnesses**: moved to
  `Papers/arxiv_2509_10311/Section3WellBalanced.lean`.

## Source correspondence

- `section3.tex`:
  - Semi-discrete FV scheme with non-conservative geopotential source: `\label{FVmethod1Dsource}`,
    `\label{conditionsource}`.
  - Lemma 3.1:
    `fv_tec_with_geopotential_theta`.
  - Lemma 3.2 (`section3.tex:133-172`): `fv_tec_with_geopotential_energy`.
  - Lemma 3.3 (`section3.tex:175-195`): `fv_kpep_with_geopotential`.
  - Hydrostatic well-balancedness (Lemmas 3.4–3.5) and Table 2–3 separation witnesses are
    formalized in `Papers/arxiv_2509_10311/Section3WellBalanced.lean`.
-/

public section

open Matrix

namespace Papers.arxiv_2509_10311

/-! ### 1. Semi-Discrete 1D FV Operators with Non-Conservative Geopotential Source -/

section SemiDiscreteOperators

/-- Semi-discrete 1D finite-volume right-hand side `∂_t u_C` on cell `C` for the
potential-temperature system `(ρ, ρv, ρθ)` with conservative numerical flux `fNum` and
two-point non-conservative momentum source fluctuation `sMom(u_L, u_R, φ_L, φ_R)`. -/
@[expose] noncomputable def fvSourceRHSTheta1D
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sMom : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) : Fin 3 → ℝ :=
  ![-(fNum uC uR 0 - fNum uL uC 0) / dx,
    -(fNum uC uR 1 - fNum uL uC 1) / dx +
      (sMom uC uR phiC phiR + sMom uL uC phiL phiC) / (2 * dx),
    -(fNum uC uR 2 - fNum uL uC 2) / dx]

theorem fvSourceRHSTheta1D_def
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sMom : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) :
    fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR =
      ![-(fNum uC uR 0 - fNum uL uC 0) / dx,
        -(fNum uC uR 1 - fNum uL uC 1) / dx +
          (sMom uC uR phiC phiR + sMom uL uC phiL phiC) / (2 * dx),
        -(fNum uC uR 2 - fNum uL uC 2) / dx] := rfl

@[simp, grind =]
theorem fvSourceRHSTheta1D_zero
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sMom : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) :
    fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR 0 =
      -(fNum uC uR 0 - fNum uL uC 0) / dx := rfl

@[simp, grind =]
theorem fvSourceRHSTheta1D_one
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sMom : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) :
    fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR 1 =
      -(fNum uC uR 1 - fNum uL uC 1) / dx +
        (sMom uC uR phiC phiR + sMom uL uC phiL phiC) / (2 * dx) := rfl

@[simp, grind =]
theorem fvSourceRHSTheta1D_two
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sMom : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) :
    fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR 2 =
      -(fNum uC uR 2 - fNum uL uC 2) / dx := rfl

/-- Semi-discrete 1D finite-volume right-hand side `∂_t u_C` on cell `C` for the total-energy
system `(ρ, ρv, ρE)` with conservative numerical flux `fNum` and two-point non-conservative
momentum and energy source fluctuations `sMom` and `sErg`. -/
@[expose] noncomputable def fvSourceRHSEnergy1D
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sMom sErg : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) : Fin 3 → ℝ :=
  ![-(fNum uC uR 0 - fNum uL uC 0) / dx,
    -(fNum uC uR 1 - fNum uL uC 1) / dx +
      (sMom uC uR phiC phiR + sMom uL uC phiL phiC) / (2 * dx),
    -(fNum uC uR 2 - fNum uL uC 2) / dx +
      (sErg uC uR phiC phiR + sErg uL uC phiL phiC) / (2 * dx)]

theorem fvSourceRHSEnergy1D_def
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sMom sErg : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) :
    fvSourceRHSEnergy1D fNum sMom sErg dx uL uC uR phiL phiC phiR =
      ![-(fNum uC uR 0 - fNum uL uC 0) / dx,
        -(fNum uC uR 1 - fNum uL uC 1) / dx +
          (sMom uC uR phiC phiR + sMom uL uC phiL phiC) / (2 * dx),
        -(fNum uC uR 2 - fNum uL uC 2) / dx +
          (sErg uC uR phiC phiR + sErg uL uC phiL phiC) / (2 * dx)] := rfl

@[simp, grind =]
theorem fvSourceRHSEnergy1D_zero
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sMom sErg : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) :
    fvSourceRHSEnergy1D fNum sMom sErg dx uL uC uR phiL phiC phiR 0 =
      -(fNum uC uR 0 - fNum uL uC 0) / dx := rfl

@[simp, grind =]
theorem fvSourceRHSEnergy1D_one
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sMom sErg : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) :
    fvSourceRHSEnergy1D fNum sMom sErg dx uL uC uR phiL phiC phiR 1 =
      -(fNum uC uR 1 - fNum uL uC 1) / dx +
        (sMom uC uR phiC phiR + sMom uL uC phiL phiC) / (2 * dx) := rfl

@[simp, grind =]
theorem fvSourceRHSEnergy1D_two
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sMom sErg : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) :
    fvSourceRHSEnergy1D fNum sMom sErg dx uL uC uR phiL phiC phiR 2 =
      -(fNum uC uR 2 - fNum uL uC 2) / dx +
        (sErg uC uR phiC phiR + sErg uL uC phiL phiC) / (2 * dx) := rfl

/-- Two-point conservative numerical total-energy flux `H_{ab}` for the `(ρ, ρv, ρθ)`
formulation with geopotential `φ`, combining Tadmor's entropy flux
`F_E(a, b) = ((ω_{ρE}(a) + ω_{ρE}(b)) ⬝ᵥ fNum(a, b)) / 2 - ⦃ψ_{ρE}⦄` with the
potential-energy transport terms. -/
@[expose] noncomputable def tecTotalEnergyNumFlux1D
    (K γ : ℝ) (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (a b : Fin 3 → ℝ) (phiA phiB : ℝ) : ℝ :=
  ((entropyVarEnergyTheta1D K γ a + entropyVarEnergyTheta1D K γ b) ⬝ᵥ fNum a b) / 2 -
    arithMean (fluxPotentialEnergyTheta1D K γ a) (fluxPotentialEnergyTheta1D K γ b) +
    fNum a b 0 * arithMean phiA phiB -
    (rhoMean a b / 4) * jump phiA phiB * jump (velocity1D a) (velocity1D b)

theorem tecTotalEnergyNumFlux1D_def
    (K γ : ℝ) (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (a b : Fin 3 → ℝ) (phiA phiB : ℝ) :
    tecTotalEnergyNumFlux1D K γ fNum rhoMean a b phiA phiB =
      ((entropyVarEnergyTheta1D K γ a + entropyVarEnergyTheta1D K γ b) ⬝ᵥ fNum a b) / 2 -
        arithMean (fluxPotentialEnergyTheta1D K γ a) (fluxPotentialEnergyTheta1D K γ b) +
        fNum a b 0 * arithMean phiA phiB -
        (rhoMean a b / 4) * jump phiA phiB * jump (velocity1D a) (velocity1D b) := rfl

@[simp, grind =]
theorem tecTotalEnergyNumFlux1D_apply
    (K γ : ℝ) (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (a b : Fin 3 → ℝ) (phiA phiB : ℝ) :
    tecTotalEnergyNumFlux1D K γ fNum rhoMean a b phiA phiB =
      ((entropyVarEnergyTheta1D K γ a + entropyVarEnergyTheta1D K γ b) ⬝ᵥ fNum a b) / 2 -
        arithMean (fluxPotentialEnergyTheta1D K γ a) (fluxPotentialEnergyTheta1D K γ b) +
        fNum a b 0 * arithMean phiA phiB -
        (rhoMean a b / 4) * jump phiA phiB * jump (velocity1D a) (velocity1D b) := rfl

/-- Two-point conservative numerical total-energy flux `H_{ab} = f^{num}_{ρE} + f^{num}_ρ ⦃φ⦄`
for the `(ρ, ρv, ρE)` formulation with geopotential `φ`. -/
@[expose] noncomputable def energyVarTotalEnergyNumFlux1D
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (a b : Fin 3 → ℝ) (phiA phiB : ℝ) : ℝ :=
  fNum a b 2 + fNum a b 0 * arithMean phiA phiB

theorem energyVarTotalEnergyNumFlux1D_def
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (a b : Fin 3 → ℝ) (phiA phiB : ℝ) :
    energyVarTotalEnergyNumFlux1D fNum a b phiA phiB =
      fNum a b 2 + fNum a b 0 * arithMean phiA phiB := rfl

@[simp, grind =]
theorem energyVarTotalEnergyNumFlux1D_apply
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (a b : Fin 3 → ℝ) (phiA phiB : ℝ) :
    energyVarTotalEnergyNumFlux1D fNum a b phiA phiB =
      fNum a b 2 + fNum a b 0 * arithMean phiA phiB := rfl

/-- Two-point kinetic-and-potential-energy flux
`H^{kp}_{ab} = (1 / 2) v_a v_b f^{num}_ρ + (v_a p_b + v_b p_a) / 2 + f^{num}_ρ ⦃φ⦄ -
(ρMean / 4) ⟦φ⟧ ⟦v⟧`. -/
@[expose] noncomputable def kpepNumFlux1D
    (p : (Fin 3 → ℝ) → ℝ) (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (a b : Fin 3 → ℝ) (phiA phiB : ℝ) : ℝ :=
  (1 / 2 : ℝ) * velocity1D a * velocity1D b * fNum a b 0 +
    (velocity1D a * p b + velocity1D b * p a) / 2 +
    fNum a b 0 * arithMean phiA phiB -
    (rhoMean a b / 4) * jump phiA phiB * jump (velocity1D a) (velocity1D b)

theorem kpepNumFlux1D_def
    (p : (Fin 3 → ℝ) → ℝ) (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (a b : Fin 3 → ℝ) (phiA phiB : ℝ) :
    kpepNumFlux1D p fNum rhoMean a b phiA phiB =
      (1 / 2 : ℝ) * velocity1D a * velocity1D b * fNum a b 0 +
        (velocity1D a * p b + velocity1D b * p a) / 2 +
        fNum a b 0 * arithMean phiA phiB -
        (rhoMean a b / 4) * jump phiA phiB * jump (velocity1D a) (velocity1D b) := rfl

@[simp, grind =]
theorem kpepNumFlux1D_apply
    (p : (Fin 3 → ℝ) → ℝ) (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (a b : Fin 3 → ℝ) (phiA phiB : ℝ) :
    kpepNumFlux1D p fNum rhoMean a b phiA phiB =
      (1 / 2 : ℝ) * velocity1D a * velocity1D b * fNum a b 0 +
        (velocity1D a * p b + velocity1D b * p a) / 2 +
        fNum a b 0 * arithMean phiA phiB -
        (rhoMean a b / 4) * jump phiA phiB * jump (velocity1D a) (velocity1D b) := rfl

end SemiDiscreteOperators

/-! ### 2. Total Energy and Kinetic+Potential Energy Conservation (Lemmas 3.1, 3.2, 3.3) -/

section EnergyConservation

private theorem tecFlux1D_satisfies_isTECFlux
    {K γ : ℝ} (hγ : 1 < γ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsTECFlux K γ (tecFlux1D K γ fRho) := by
  rw [isTECFlux_iff]
  intro uL huL uR huR
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hStol :
      Real.stolarskyDiffMean γ (uL 2) (uR 2) * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) =
        ((γ - 1) / γ) * jump ((uL 2) ^ γ) ((uR 2) ^ γ) := by
    have hRaw := Real.stolarskyDiffMean_mul_sub_rpow hγ huL.2.le huR.2.le
    simp only [jump_apply]
    linarith
  have hSq :
      jump ((uL 1) ^ 2 / (uL 0) ^ 2) ((uR 1) ^ 2 / (uR 0) ^ 2) =
        2 * jump (velocity1D uL) (velocity1D uR) * arithMean (velocity1D uL) (velocity1D uR) := by
    have hL : (uL 1) ^ 2 / (uL 0) ^ 2 = (velocity1D uL) ^ 2 := by
      rw [velocity1D_apply]; ring
    have hR : (uR 1) ^ 2 / (uR 0) ^ 2 = (velocity1D uR) ^ 2 := by
      rw [velocity1D_apply]; ring
    rw [hL, hR, jump_sq]
  have hProd :
      jump ((uL 2) ^ γ * velocity1D uL) ((uR 2) ^ γ * velocity1D uR) =
        arithMean ((uL 2) ^ γ) ((uR 2) ^ γ) * jump (velocity1D uL) (velocity1D uR) +
          arithMean (velocity1D uL) (velocity1D uR) * jump ((uL 2) ^ γ) ((uR 2) ^ γ) :=
    jump_mul _ _ _ _
  rw [tecFlux1D_zero, tecFlux1D_one, tecFlux1D_two, hSq, hProd]
  calc
    -(1 / 2 : ℝ) *
          (2 * jump (velocity1D uL) (velocity1D uR) * arithMean (velocity1D uL) (velocity1D uR)) *
          fRho uL uR +
        jump (velocity1D uL) (velocity1D uR) *
          (fRho uL uR * arithMean (velocity1D uL) (velocity1D uR) +
            arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR)) +
        γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) *
          (Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR)) -
        K *
          (arithMean ((uL 2) ^ γ) ((uR 2) ^ γ) * jump (velocity1D uL) (velocity1D uR) +
            arithMean (velocity1D uL) (velocity1D uR) * jump ((uL 2) ^ γ) ((uR 2) ^ γ))
      = jump (velocity1D uL) (velocity1D uR) *
          (arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) -
            K * arithMean ((uL 2) ^ γ) ((uR 2) ^ γ)) +
        K * arithMean (velocity1D uL) (velocity1D uR) *
          (γ / (γ - 1) *
              (Real.stolarskyDiffMean γ (uL 2) (uR 2) *
                jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1))) -
            jump ((uL 2) ^ γ) ((uR 2) ^ γ)) := by ring
    _ = jump (velocity1D uL) (velocity1D uR) *
          (arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) -
            K * arithMean ((uL 2) ^ γ) ((uR 2) ^ γ)) +
        K * arithMean (velocity1D uL) (velocity1D uR) *
          (γ / (γ - 1) * (((γ - 1) / γ) * jump ((uL 2) ^ γ) ((uR 2) ^ γ)) -
            jump ((uL 2) ^ γ) ((uR 2) ^ γ)) := by rw [hStol]
    _ = 0 := by
        simp only [pressureTheta1D_apply, arithMean_apply, jump_apply]
        field_simp
        ring

private theorem entropyVar_jump_dot_of_isTECFlux
    {K γ : ℝ} {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hTEC : IsTECFlux K γ fNum) {a b : Fin 3 → ℝ}
    (ha : a ∈ admissibleSet1D) (hb : b ∈ admissibleSet1D) :
    (entropyVarEnergyTheta1D K γ b - entropyVarEnergyTheta1D K γ a) ⬝ᵥ fNum a b =
      fluxPotentialEnergyTheta1D K γ b - fluxPotentialEnergyTheta1D K γ a := by
  have h := (isTECFlux_iff K γ fNum).mp hTEC a ha b hb
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    entropyVarEnergyTheta1D_zero, entropyVarEnergyTheta1D_one, entropyVarEnergyTheta1D_two,
    fluxPotentialEnergyTheta1D_apply, pressureTheta1D_apply, jump_apply] at h ⊢
  linarith

private theorem entropyVar_dot_flux_diff_of_isTECFlux
    {K γ : ℝ} {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hTEC : IsTECFlux K γ fNum) {uL uC uR : Fin 3 → ℝ}
    (huL : uL ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D) :
    entropyVarEnergyTheta1D K γ uC ⬝ᵥ (fNum uC uR - fNum uL uC) =
      (((entropyVarEnergyTheta1D K γ uC + entropyVarEnergyTheta1D K γ uR) ⬝ᵥ fNum uC uR) / 2 -
          arithMean (fluxPotentialEnergyTheta1D K γ uC) (fluxPotentialEnergyTheta1D K γ uR)) -
        (((entropyVarEnergyTheta1D K γ uL + entropyVarEnergyTheta1D K γ uC) ⬝ᵥ fNum uL uC) / 2 -
          arithMean (fluxPotentialEnergyTheta1D K γ uL) (fluxPotentialEnergyTheta1D K γ uC)) := by
  have hCR := entropyVar_jump_dot_of_isTECFlux hTEC huC huR
  have hLC := entropyVar_jump_dot_of_isTECFlux hTEC huL huC
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply,
    arithMean_apply] at hCR hLC ⊢
  linarith

/-- **Lemma 3.1**: for the potential-temperature Euler system
`(ρ, ρv, ρθ)` with geopotential `φ`, the TEC numerical flux with density flux
`f^{num}_ρ = rhoMean * ⦃v⦄` and momentum source `S^{ρv} = -rhoMean * ⟦φ⟧` yields a
conservative semi-discrete rate of change of total energy `U = ρE + ρφ`. -/
theorem fv_tec_with_geopotential_theta
    (K γ dx : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ)
    (huL : uL ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hγ : 1 < γ) (hdx : 0 < dx) :
    let fNum := tecFlux1D K γ (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let rhsC := fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR
    let H := tecTotalEnergyNumFlux1D K γ fNum rhoMean
    entropyVarEnergyTheta1D K γ uC ⬝ᵥ rhsC + phiC * rhsC 0 =
      -(H uC uR phiC phiR - H uL uC phiL phiC) / dx := by
  intro fNum sMom rhsC H
  have hdx0 : dx ≠ 0 := hdx.ne'
  have hTEC : IsTECFlux K γ fNum := tecFlux1D_satisfies_isTECFlux hγ _
  have hCons := entropyVar_dot_flux_diff_of_isTECFlux hTEC huL huC huR
  have hSplit :
      entropyVarEnergyTheta1D K γ uC ⬝ᵥ rhsC =
        -(entropyVarEnergyTheta1D K γ uC ⬝ᵥ (fNum uC uR - fNum uL uC)) / dx +
          velocity1D uC * (sMom uC uR phiC phiR + sMom uL uC phiL phiC) / (2 * dx) := by
    simp only [rhsC, fvSourceRHSTheta1D_zero, fvSourceRHSTheta1D_one, fvSourceRHSTheta1D_two,
      dotProduct, Fin.sum_univ_three, Pi.sub_apply, entropyVarEnergyTheta1D_one]
    field_simp
    ring
  rw [hSplit, hCons]
  simp only [H, fNum, sMom, rhsC, tecTotalEnergyNumFlux1D_apply, fvSourceRHSTheta1D_zero,
    tecFlux1D_zero, arithMean_apply, jump_apply]
  field_simp
  ring

/-- **Lemma 3.1**: general formulation for any `IsTECFlux K γ fNum`
with density flux `f^{num}_ρ = rhoMean * ⦃v⦄` and momentum source `S^{ρv} = -rhoMean * ⟦φ⟧`. -/
theorem fv_tec_with_geopotential_theta_of_isTECFlux
    (K γ dx : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ)
    (huL : uL ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hdx : 0 < dx) (hTEC : IsTECFlux K γ fNum)
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b)) :
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let rhsC := fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR
    let H := tecTotalEnergyNumFlux1D K γ fNum rhoMean
    entropyVarEnergyTheta1D K γ uC ⬝ᵥ rhsC + phiC * rhsC 0 =
      -(H uC uR phiC phiR - H uL uC phiL phiC) / dx := by
  intro sMom rhsC H
  have hdx0 : dx ≠ 0 := hdx.ne'
  have hCons := entropyVar_dot_flux_diff_of_isTECFlux hTEC huL huC huR
  have hSplit :
      entropyVarEnergyTheta1D K γ uC ⬝ᵥ rhsC =
        -(entropyVarEnergyTheta1D K γ uC ⬝ᵥ (fNum uC uR - fNum uL uC)) / dx +
          velocity1D uC * (sMom uC uR phiC phiR + sMom uL uC phiL phiC) / (2 * dx) := by
    simp only [rhsC, fvSourceRHSTheta1D_zero, fvSourceRHSTheta1D_one, fvSourceRHSTheta1D_two,
      dotProduct, Fin.sum_univ_three, Pi.sub_apply, entropyVarEnergyTheta1D_one]
    field_simp
    ring
  rw [hSplit, hCons]
  simp only [H, sMom, rhsC, tecTotalEnergyNumFlux1D_apply, fvSourceRHSTheta1D_zero]
  rw [hfRho uC uR, hfRho uL uC]
  simp only [arithMean_apply, jump_apply]
  field_simp
  ring

private lemma sum_periodic_flux_diff {N : ℕ} [NeZero N]
    (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (u : Fin N → Fin 3 → ℝ) (phi : Fin N → ℝ) :
    ∑ i : Fin N,
      (H (u (i - 1)) (u i) (phi (i - 1)) (phi i) -
        H (u i) (u (i + 1)) (phi i) (phi (i + 1))) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hShift :
      (∑ i : Fin N, H (u (i - 1)) (u i) (phi (i - 1)) (phi i)) =
        ∑ i : Fin N, H (u i) (u (i + 1)) (phi i) (phi (i + 1)) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin N)) _ _ fun i ↦ ?_
    simp [sub_add_cancel]
  rw [hShift, sub_self]

private lemma sum_periodic_conservative_rate {N : ℕ} [NeZero N] (dx : ℝ) (hdx : 0 < dx)
    (rate : Fin N → ℝ) (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (u : Fin N → Fin 3 → ℝ) (phi : Fin N → ℝ)
    (hCell : ∀ i : Fin N,
      rate i =
        -(H (u i) (u (i + 1)) (phi i) (phi (i + 1)) -
          H (u (i - 1)) (u i) (phi (i - 1)) (phi i)) / dx) :
    ∑ i : Fin N, dx * rate i = 0 := by
  have hdx0 : dx ≠ 0 := hdx.ne'
  have hMul :
      ∀ i : Fin N,
        dx * rate i =
          H (u (i - 1)) (u i) (phi (i - 1)) (phi i) -
            H (u i) (u (i + 1)) (phi i) (phi (i + 1)) := fun i ↦ by
    rw [hCell i]
    field_simp
    ring
  simp_rw [hMul]
  exact sum_periodic_flux_diff H u phi

/-- Periodic `N`-cell discrete total-energy conservation corollary of **Lemma 3.1**: on a
periodic grid of `N ≥ 1` cells, the total energy
`∑ i, Δx (U_{ρE}(u_i) + ρ_i φ_i)` is conserved exactly in time. -/
theorem fv_tec_with_geopotential_theta_periodic
    {N : ℕ} [NeZero N] (K γ dx : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (u : Fin N → Fin 3 → ℝ) (phi : Fin N → ℝ)
    (hu : ∀ i, u i ∈ admissibleSet1D) (hγ : 1 < γ) (hdx : 0 < dx) :
    let fNum := tecFlux1D K γ (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let rhs := fun i ↦
      fvSourceRHSTheta1D fNum sMom dx (u (i - 1)) (u i) (u (i + 1))
        (phi (i - 1)) (phi i) (phi (i + 1))
    ∑ i : Fin N, dx * (entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0) = 0 := by
  intro fNum sMom rhs
  exact sum_periodic_conservative_rate dx hdx _ _ u phi fun i ↦
    fv_tec_with_geopotential_theta K γ dx rhoMean (u (i - 1)) (u i) (u (i + 1))
      (phi (i - 1)) (phi i) (phi (i + 1)) (hu (i - 1)) (hu i) (hu (i + 1)) hγ hdx

/-- Specialization of **Lemma 3.1** to the 1D entropy- and
total-energy-conservative flux `etecFlux1D K γ` with state-dependent density mean
`⦃ρθ⦄_γ ⦃1 / θ⦄_{log}`. -/
theorem fv_tec_with_geopotential_etec
    (K γ dx : ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ)
    (huL : uL ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hγ : 1 < γ) (hdx : 0 < dx) :
    let rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦
      Real.stolarskyDiffMean γ (a 2) (b 2) * Real.logarithmicMean (a 0 / a 2) (b 0 / b 2)
    let fNum := etecFlux1D K γ
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let rhsC := fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR
    let H := tecTotalEnergyNumFlux1D K γ fNum rhoMean
    entropyVarEnergyTheta1D K γ uC ⬝ᵥ rhsC + phiC * rhsC 0 =
      -(H uC uR phiC phiR - H uL uC phiL phiC) / dx := by
  intro rhoMean fNum sMom rhsC H
  have hfEq :
      fNum =
        tecFlux1D K γ (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b)) := by
    ext a b i
    fin_cases i
    · simp only [Fin.zero_eta, fNum, rhoMean, etecFlux1D_zero, tecFlux1D_zero]
      ring
    · simp only [Fin.mk_one, fNum, rhoMean, etecFlux1D_one, etecFlux1D_zero, tecFlux1D_one]
      ring
    · simp only [Fin.reduceFinMk, fNum, etecFlux1D_two, tecFlux1D_two]
  have hTEC : IsTECFlux K γ fNum := by
    rw [hfEq]
    exact tecFlux1D_satisfies_isTECFlux hγ _
  refine fv_tec_with_geopotential_theta_of_isTECFlux K γ dx rhoMean fNum uL uC uR phiL phiC phiR
    huL huC huR hdx hTEC (fun a b ↦ ?_)
  simp only [fNum, rhoMean, etecFlux1D_zero]
  ring

/-- Periodic `N`-cell discrete total-energy conservation corollary of **Lemma 3.1** for
`etecFlux1D K γ`. -/
theorem fv_tec_with_geopotential_etec_periodic
    {N : ℕ} [NeZero N] (K γ dx : ℝ)
    (u : Fin N → Fin 3 → ℝ) (phi : Fin N → ℝ)
    (hu : ∀ i, u i ∈ admissibleSet1D) (hγ : 1 < γ) (hdx : 0 < dx) :
    let rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦
      Real.stolarskyDiffMean γ (a 2) (b 2) * Real.logarithmicMean (a 0 / a 2) (b 0 / b 2)
    let fNum := etecFlux1D K γ
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let rhs := fun i ↦
      fvSourceRHSTheta1D fNum sMom dx (u (i - 1)) (u i) (u (i + 1))
        (phi (i - 1)) (phi i) (phi (i + 1))
    ∑ i : Fin N, dx * (entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0) = 0 := by
  intro rhoMean fNum sMom rhs
  exact sum_periodic_conservative_rate dx hdx _ _ u phi fun i ↦
    fv_tec_with_geopotential_etec K γ dx (u (i - 1)) (u i) (u (i + 1))
      (phi (i - 1)) (phi i) (phi (i + 1)) (hu (i - 1)) (hu i) (hu (i + 1)) hγ hdx

/-- **Lemma 3.2** (`section3.tex:133-172`): for the total-energy Euler system `(ρ, ρv, ρE)` with
geopotential `φ`, any conservative numerical flux `fNum` with `f^{num}_ρ = rhoMean * ⦃v⦄` and
source terms `S^{ρv} = -rhoMean * ⟦φ⟧`, `S^{ρE} = -(rhoMean * ⦃v⦄) * ⟦φ⟧` yields conservative
total-energy evolution `∂_t (ρ_C E_C + φ_C ρ_C) = -(H_R - H_L) / Δx` with
`H_{ab} = f^{num}_{ρE} + f^{num}_ρ ⦃φ⦄`. -/
theorem fv_tec_with_geopotential_energy
    (dx : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) (hdx : 0 < dx)
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b)) :
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let sErg :=
      fun a b phiA phiB ↦ -(rhoMean a b * arithMean (velocity1D a) (velocity1D b)) * jump phiA phiB
    let rhsC := fvSourceRHSEnergy1D fNum sMom sErg dx uL uC uR phiL phiC phiR
    let H := energyVarTotalEnergyNumFlux1D fNum
    rhsC 2 + phiC * rhsC 0 = -(H uC uR phiC phiR - H uL uC phiL phiC) / dx := by
  intro sMom sErg rhsC H
  have hdx0 : dx ≠ 0 := hdx.ne'
  simp only [rhsC, sMom, sErg, H, fvSourceRHSEnergy1D_zero, fvSourceRHSEnergy1D_two,
    energyVarTotalEnergyNumFlux1D_apply]
  rw [← hfRho uC uR, ← hfRho uL uC]
  simp only [arithMean_apply, jump_apply]
  field_simp
  ring

/-- Periodic `N`-cell discrete total-energy conservation corollary of **Lemma 3.2**
(`section3.tex:133-172`). -/
theorem fv_tec_with_geopotential_energy_periodic
    {N : ℕ} [NeZero N] (dx : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (u : Fin N → Fin 3 → ℝ) (phi : Fin N → ℝ) (hdx : 0 < dx)
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b)) :
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let sErg :=
      fun a b phiA phiB ↦ -(rhoMean a b * arithMean (velocity1D a) (velocity1D b)) * jump phiA phiB
    let rhs := fun i ↦
      fvSourceRHSEnergy1D fNum sMom sErg dx (u (i - 1)) (u i) (u (i + 1))
        (phi (i - 1)) (phi i) (phi (i + 1))
    ∑ i : Fin N, dx * (rhs i 2 + phi i * rhs i 0) = 0 := by
  intro sMom sErg rhs
  exact sum_periodic_conservative_rate dx hdx _ _ u phi fun i ↦
    fv_tec_with_geopotential_energy dx rhoMean fNum (u (i - 1)) (u i) (u (i + 1))
      (phi (i - 1)) (phi i) (phi (i + 1)) hdx hfRho

/-- **Lemma 3.3** (`section3.tex:175-195`): kinetic and potential energy preservation (KPEP) in
the presence of geopotential `φ` for any KEP momentum flux `f^{num}_{ρv} = ⦃v⦄ f^{num}_ρ + ⦃p⦄`
with `f^{num}_ρ = rhoMean * ⦃v⦄` and `S^{ρv} = -rhoMean * ⟦φ⟧`. -/
theorem fv_kpep_with_geopotential
    (p : (Fin 3 → ℝ) → ℝ) (dx : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) (hdx : 0 < dx)
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    (hfMom : ∀ a b,
      fNum a b 1 =
        arithMean (velocity1D a) (velocity1D b) * fNum a b 0 + arithMean (p a) (p b)) :
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let rhsC := fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR
    let Hkp := kpepNumFlux1D p fNum rhoMean
    velocity1D uC * rhsC 1 - (1 / 2 : ℝ) * (velocity1D uC) ^ 2 * rhsC 0 + phiC * rhsC 0 =
      -(Hkp uC uR phiC phiR - Hkp uL uC phiL phiC) / dx +
        p uC * (arithMean (velocity1D uC) (velocity1D uR) -
          arithMean (velocity1D uL) (velocity1D uC)) / dx := by
  intro sMom rhsC Hkp
  have hdx0 : dx ≠ 0 := hdx.ne'
  simp only [rhsC, sMom, Hkp, fvSourceRHSTheta1D_zero, fvSourceRHSTheta1D_one, kpepNumFlux1D_apply]
  rw [hfMom uC uR, hfMom uL uC, hfRho uC uR, hfRho uL uC]
  simp only [arithMean_apply, jump_apply]
  field_simp
  ring

/-- Periodic `N`-cell discrete kinetic-and-potential energy evolution identity for **Lemma 3.3**
(`section3.tex:175-195`): on a periodic grid of `N ≥ 1` cells, the conservative fluxes `H^{kp}`
telescope, leaving only the discrete pressure-work sum `∑ i, p(u_i) (⦃v⦄_{i+1/2} - ⦃v⦄_{i-1/2})`.
-/
theorem fv_kpep_with_geopotential_periodic
    {N : ℕ} [NeZero N] (p : (Fin 3 → ℝ) → ℝ) (dx : ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (u : Fin N → Fin 3 → ℝ) (phi : Fin N → ℝ) (hdx : 0 < dx)
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    (hfMom : ∀ a b,
      fNum a b 1 =
        arithMean (velocity1D a) (velocity1D b) * fNum a b 0 + arithMean (p a) (p b)) :
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let rhs := fun i ↦
      fvSourceRHSTheta1D fNum sMom dx (u (i - 1)) (u i) (u (i + 1))
        (phi (i - 1)) (phi i) (phi (i + 1))
    ∑ i : Fin N,
        dx *
          (velocity1D (u i) * rhs i 1 - (1 / 2 : ℝ) * (velocity1D (u i)) ^ 2 * rhs i 0 +
            phi i * rhs i 0) =
      ∑ i : Fin N,
        p (u i) *
          (arithMean (velocity1D (u i)) (velocity1D (u (i + 1))) -
            arithMean (velocity1D (u (i - 1))) (velocity1D (u i))) := by
  intro sMom rhs
  have hdx0 : dx ≠ 0 := hdx.ne'
  let Hkp := kpepNumFlux1D p fNum rhoMean
  have hCell :
      ∀ i : Fin N,
        dx *
            (velocity1D (u i) * rhs i 1 - (1 / 2 : ℝ) * (velocity1D (u i)) ^ 2 * rhs i 0 +
              phi i * rhs i 0) =
          (Hkp (u (i - 1)) (u i) (phi (i - 1)) (phi i) -
              Hkp (u i) (u (i + 1)) (phi i) (phi (i + 1))) +
            p (u i) *
              (arithMean (velocity1D (u i)) (velocity1D (u (i + 1))) -
                arithMean (velocity1D (u (i - 1))) (velocity1D (u i))) := by
    intro i
    have hi :=
      fv_kpep_with_geopotential p dx rhoMean fNum (u (i - 1)) (u i) (u (i + 1))
        (phi (i - 1)) (phi i) (phi (i + 1)) hdx hfRho hfMom
    dsimp only at hi
    rw [hi]
    field_simp
    ring
  simp_rw [hCell, Finset.sum_add_distrib]
  rw [sum_periodic_flux_diff Hkp u phi, zero_add]

/-- **Lemma 3.3** (`section3.tex:175-195`) for the total-energy system `(ρ, ρv, ρE)`: the mass and
momentum equations coincide with `fvSourceRHSTheta1D`, so the same discrete kinetic+potential
energy evolution identity holds. -/
theorem fv_kpep_with_geopotential_energy
    (p : (Fin 3 → ℝ) → ℝ) (dx : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (sErg : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ)
    (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ) (hdx : 0 < dx)
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    (hfMom : ∀ a b,
      fNum a b 1 =
        arithMean (velocity1D a) (velocity1D b) * fNum a b 0 + arithMean (p a) (p b)) :
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let rhsC := fvSourceRHSEnergy1D fNum sMom sErg dx uL uC uR phiL phiC phiR
    let Hkp := kpepNumFlux1D p fNum rhoMean
    velocity1D uC * rhsC 1 - (1 / 2 : ℝ) * (velocity1D uC) ^ 2 * rhsC 0 + phiC * rhsC 0 =
      -(Hkp uC uR phiC phiR - Hkp uL uC phiL phiC) / dx +
        p uC * (arithMean (velocity1D uC) (velocity1D uR) -
          arithMean (velocity1D uL) (velocity1D uC)) / dx :=
  fv_kpep_with_geopotential p dx rhoMean fNum uL uC uR phiL phiC phiR hdx hfRho hfMom

/-- Specialization of **Lemma 3.3** (`section3.tex:175-195`) to admissible potential-temperature
states and any `IsKEPFlux K γ fNum`. -/
theorem fv_kpep_with_geopotential_theta_of_isKEPFlux
    (K γ dx : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ)
    (huL : uL ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hdx : 0 < dx) (hKEP : IsKEPFlux K γ fNum)
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b)) :
    let sMom := fun a b phiA phiB ↦ -rhoMean a b * jump phiA phiB
    let rhsC := fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR
    let Hkp := kpepNumFlux1D (pressureTheta1D K γ) fNum rhoMean
    velocity1D uC * rhsC 1 - (1 / 2 : ℝ) * (velocity1D uC) ^ 2 * rhsC 0 + phiC * rhsC 0 =
      -(Hkp uC uR phiC phiR - Hkp uL uC phiL phiC) / dx +
        pressureTheta1D K γ uC * (arithMean (velocity1D uC) (velocity1D uR) -
          arithMean (velocity1D uL) (velocity1D uC)) / dx := by
  intro sMom rhsC Hkp
  have hdx0 : dx ≠ 0 := hdx.ne'
  have hCR := (isKEPFlux_iff K γ fNum).mp hKEP uC huC uR huR
  have hLC := (isKEPFlux_iff K γ fNum).mp hKEP uL huL uC huC
  simp only [rhsC, sMom, Hkp, fvSourceRHSTheta1D_zero, fvSourceRHSTheta1D_one, kpepNumFlux1D_apply]
  rw [hCR, hLC, hfRho uC uR, hfRho uL uC]
  simp only [arithMean_apply, jump_apply]
  field_simp
  ring

end EnergyConservation

end Papers.arxiv_2509_10311
