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

public import Papers.arxiv_2509_10311.Section3Geopotential

/-!
# Hydrostatic Well-Balancedness and Separation Witnesses for 1D Finite Volume Schemes

Formalization of Section 3.2 (`\label{sec:additional_conservation_properties}`, hydrostatic
well-balancedness, Lemmas 3.4–3.5) and Tables 2–3 separation witnesses of
*Structure-Preserving High-Order Methods for the Compressible Euler Equations in Potential
Temperature Formulation for Atmospheric Flows* (`arXiv:2509.10311`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Well-balanced hydrostatic schemes (Lemma 3.4 & Lemma 3.5)**:
  `fv_well_balanced_isothermal`, `fv_well_balanced_isothermal_momentum_rhs`,
  `fv_well_balanced_isothermal_full`, `fv_well_balanced_isothermal_energy_full`,
  `fv_well_balanced_isentropic`, `fv_well_balanced_isentropic_momentum_rhs`,
  `fv_well_balanced_isentropic_full`, `fv_well_balanced_isentropic_energy_full`.
- **Atmospheric dry-air non-vacuity and Table 2/3 separation witnesses**:
  `dryAir_section3_geopotential_witness`, `table2_log_source_not_wb_isentropic`,
  `table3_stolarsky_source_not_wb_isothermal`, `etec_not_kpep_with_geopotential_witness`,
  `ec_not_tec_with_geopotential_witness`, `section3_remark_ec_energy_vs_rhotheta`.

## Source correspondence

- `section3.tex`:
  - Lemma 3.4:
    `fv_well_balanced_isothermal`.
  - Lemma 3.5:
    `fv_well_balanced_isentropic`.
  - Full 3-component `(ρ, ρv, ρE)` well-balancedness (`section3.tex:205`):
    `fv_well_balanced_isothermal_energy_full`, `fv_well_balanced_isentropic_energy_full`.
  - Tables 2–3 & remark
    (`section3.tex:277-316`): `table2_log_source_not_wb_isentropic`,
    `table3_stolarsky_source_not_wb_isothermal`, `etec_not_kpep_with_geopotential_witness`,
    `ec_not_tec_with_geopotential_witness`, `section3_remark_ec_energy_vs_rhotheta`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2509_10311

/-! ### 1. Well-Balanced Schemes for Isothermal and Isentropic Hydrostatic States -/

section WellBalanced

private theorem isothermal_logMean_jump_phi_eq_neg_jump_pressure
    {p₀ R T : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) (phiA phiB : ℝ) :
    let p := fun phi ↦ p₀ * Real.exp (-phi / (R * T))
    let ρ := fun phi ↦ (p₀ / (R * T)) * Real.exp (-phi / (R * T))
    Real.logarithmicMean (ρ phiA) (ρ phiB) * jump phiA phiB = -jump (p phiA) (p phiB) := by
  intro p ρ
  have hRT : 0 < R * T := mul_pos hR hT
  have hRT0 : R * T ≠ 0 := hRT.ne'
  have hc : 0 < p₀ / (R * T) := div_pos hp₀ hRT
  have hρA : 0 < ρ phiA := mul_pos hc (Real.exp_pos _)
  have hρB : 0 < ρ phiB := mul_pos hc (Real.exp_pos _)
  have hLogSub : Real.log (ρ phiA) - Real.log (ρ phiB) = jump phiA phiB / (R * T) := by
    simp only [ρ, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, jump_apply]
    field_simp
    ring
  have hJumpPhi : jump phiA phiB = (R * T) * (Real.log (ρ phiA) - Real.log (ρ phiB)) := by
    rw [hLogSub]
    field_simp
  rw [hJumpPhi, ← mul_assoc, mul_comm (Real.logarithmicMean _ _) (R * T), mul_assoc,
    Real.logarithmicMean_mul_sub_log hρA hρB]
  simp only [ρ, p, jump_apply]
  field_simp
  ring

/-- **Lemma 3.4**: for an isothermal hydrostatic state
`p(φ) = p₀ exp(-φ / (R T))`, `ρ(φ) = (p₀ / (R T)) exp(-φ / (R T))`, the discrete pressure
gradient using `⦃p⦄` balances the non-conservative geopotential source using the logarithmic
mean `⦃ρ⦄_{log} ⟦φ⟧` identically. -/
theorem fv_well_balanced_isothermal
    (p₀ R T dx phiL phiC phiR : ℝ)
    (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) (hdx : 0 < dx) :
    let p := fun phi ↦ p₀ * Real.exp (-phi / (R * T))
    let ρ := fun phi ↦ (p₀ / (R * T)) * Real.exp (-phi / (R * T))
    (arithMean (p phiC) (p phiR) - arithMean (p phiL) (p phiC)) / dx +
      (Real.logarithmicMean (ρ phiC) (ρ phiR) * jump phiC phiR +
        Real.logarithmicMean (ρ phiL) (ρ phiC) * jump phiL phiC) / (2 * dx) = 0 := by
  intro p ρ
  have hdx0 : dx ≠ 0 := hdx.ne'
  have hCR := isothermal_logMean_jump_phi_eq_neg_jump_pressure hp₀ hR hT phiC phiR
  have hLC := isothermal_logMean_jump_phi_eq_neg_jump_pressure hp₀ hR hT phiL phiC
  dsimp only at hCR hLC
  rw [hCR, hLC]
  simp only [p, arithMean_apply, jump_apply]
  field_simp
  ring

/-- Full finite-volume momentum residual corollary of **Lemma 3.4**:
at rest (`v = 0`) in isothermal hydrostatic equilibrium, any KEP momentum flux (`f^{num}_{ρv} =
⦃v⦄ f^{num}_ρ + ⦃p⦄`) with `S^{ρv} = -⦃ρ⦄_{log} ⟦φ⟧` produces zero tendency `∂_t (ρv)_C = 0`. -/
theorem fv_well_balanced_isothermal_momentum_rhs
    (p₀ R T dx phiL phiC phiR : ℝ)
    (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) (hdx : 0 < dx)
    (pState : (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (uL uC uR : Fin 3 → ℝ)
    (huL0 : uL 0 = (p₀ / (R * T)) * Real.exp (-phiL / (R * T)))
    (huC0 : uC 0 = (p₀ / (R * T)) * Real.exp (-phiC / (R * T)))
    (huR0 : uR 0 = (p₀ / (R * T)) * Real.exp (-phiR / (R * T)))
    (huL1 : uL 1 = 0) (huC1 : uC 1 = 0) (huR1 : uR 1 = 0)
    (hpL : pState uL = p₀ * Real.exp (-phiL / (R * T)))
    (hpC : pState uC = p₀ * Real.exp (-phiC / (R * T)))
    (hpR : pState uR = p₀ * Real.exp (-phiR / (R * T)))
    (hfMom : ∀ a b,
      fNum a b 1 =
        arithMean (velocity1D a) (velocity1D b) * fNum a b 0 +
          arithMean (pState a) (pState b)) :
    let sMom := fun a b phiA phiB ↦ -Real.logarithmicMean (a 0) (b 0) * jump phiA phiB
    fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR 1 = 0 := by
  intro sMom
  have hvL : velocity1D uL = 0 := by simp [velocity1D_apply, huL1]
  have hvC : velocity1D uC = 0 := by simp [velocity1D_apply, huC1]
  have hvR : velocity1D uR = 0 := by simp [velocity1D_apply, huR1]
  have hWB := fv_well_balanced_isothermal p₀ R T dx phiL phiC phiR hp₀ hR hT hdx
  dsimp only at hWB
  simp only [fvSourceRHSTheta1D_one, sMom]
  rw [hfMom uC uR, hfMom uL uC, hvL, hvC, hvR,
    huL0, huC0, huR0, hpL, hpC, hpR]
  simp only [arithMean_apply] at hWB ⊢
  calc
    -((0 + 0) / 2 * fNum uC uR 0 +
          (p₀ * Real.exp (-phiC / (R * T)) + p₀ * Real.exp (-phiR / (R * T))) / 2 -
        ((0 + 0) / 2 * fNum uL uC 0 +
          (p₀ * Real.exp (-phiL / (R * T)) + p₀ * Real.exp (-phiC / (R * T))) / 2)) / dx +
      (-(p₀ / (R * T) * Real.exp (-phiC / (R * T))).logarithmicMean
            (p₀ / (R * T) * Real.exp (-phiR / (R * T))) * jump phiC phiR +
        -(p₀ / (R * T) * Real.exp (-phiL / (R * T))).logarithmicMean
            (p₀ / (R * T) * Real.exp (-phiC / (R * T))) * jump phiL phiC) / (2 * dx)
      = -(((p₀ * Real.exp (-phiC / (R * T)) + p₀ * Real.exp (-phiR / (R * T))) / 2 -
            (p₀ * Real.exp (-phiL / (R * T)) + p₀ * Real.exp (-phiC / (R * T))) / 2) / dx +
          ((p₀ / (R * T) * Real.exp (-phiC / (R * T))).logarithmicMean
              (p₀ / (R * T) * Real.exp (-phiR / (R * T))) * jump phiC phiR +
            (p₀ / (R * T) * Real.exp (-phiL / (R * T))).logarithmicMean
              (p₀ / (R * T) * Real.exp (-phiC / (R * T))) * jump phiL phiC) / (2 * dx)) := by
          ring
    _ = -0 := by rw [hWB]
    _ = 0 := neg_zero

/-- Full three-component finite-volume residual corollary of **Lemma 3.4**: at rest (`v = 0`) in
isothermal hydrostatic equilibrium, when
`f^{num}_ρ = rhoMean * ⦃v⦄` and `f^{num}_{ρθ} = thetaMean * ⦃v⦄` with KEP momentum flux and
`S^{ρv} = -⦃ρ⦄_{log} ⟦φ⟧`, all three components of `fvSourceRHSTheta1D` vanish (`∂_t u_C = 0`). -/
theorem fv_well_balanced_isothermal_full
    (p₀ R T dx phiL phiC phiR : ℝ)
    (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) (hdx : 0 < dx)
    (pState : (Fin 3 → ℝ) → ℝ)
    (rhoMean thetaMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (uL uC uR : Fin 3 → ℝ)
    (huL0 : uL 0 = (p₀ / (R * T)) * Real.exp (-phiL / (R * T)))
    (huC0 : uC 0 = (p₀ / (R * T)) * Real.exp (-phiC / (R * T)))
    (huR0 : uR 0 = (p₀ / (R * T)) * Real.exp (-phiR / (R * T)))
    (huL1 : uL 1 = 0) (huC1 : uC 1 = 0) (huR1 : uR 1 = 0)
    (hpL : pState uL = p₀ * Real.exp (-phiL / (R * T)))
    (hpC : pState uC = p₀ * Real.exp (-phiC / (R * T)))
    (hpR : pState uR = p₀ * Real.exp (-phiR / (R * T)))
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    (hfMom : ∀ a b,
      fNum a b 1 =
        arithMean (velocity1D a) (velocity1D b) * fNum a b 0 +
          arithMean (pState a) (pState b))
    (hfTheta : ∀ a b, fNum a b 2 = thetaMean a b * arithMean (velocity1D a) (velocity1D b)) :
    let sMom := fun a b phiA phiB ↦ -Real.logarithmicMean (a 0) (b 0) * jump phiA phiB
    fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR = 0 := by
  intro sMom
  ext c
  fin_cases c
  · simp [fvSourceRHSTheta1D_zero, hfRho, huL1, huC1, huR1]
  · exact fv_well_balanced_isothermal_momentum_rhs p₀ R T dx phiL phiC phiR hp₀ hR hT hdx
      pState fNum uL uC uR huL0 huC0 huR0 huL1 huC1 huR1 hpL hpC hpR hfMom
  · simp [fvSourceRHSTheta1D_two, hfTheta, huL1, huC1, huR1]

/-- Full three-component `(ρ, ρv, ρE)` finite-volume residual corollary of **Lemma 3.4**
(`section3.tex:205`): at rest (`v = 0`) in isothermal hydrostatic equilibrium, when
`f^{num}_ρ = rhoMean * ⦃v⦄`, `f^{num}_{ρE} = hErg * ⦃v⦄` with KEP momentum flux,
`S^{ρv} = -⦃ρ⦄_{log} ⟦φ⟧`, and `S^{ρE} = -(rhoMean * ⦃v⦄) * ⟦φ⟧`, all three components of
`fvSourceRHSEnergy1D` vanish (`∂_t u_C = 0`). -/
theorem fv_well_balanced_isothermal_energy_full
    (p₀ R T dx phiL phiC phiR : ℝ)
    (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) (hdx : 0 < dx)
    (pState : (Fin 3 → ℝ) → ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hErg : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (uL uC uR : Fin 3 → ℝ)
    (huL0 : uL 0 = (p₀ / (R * T)) * Real.exp (-phiL / (R * T)))
    (huC0 : uC 0 = (p₀ / (R * T)) * Real.exp (-phiC / (R * T)))
    (huR0 : uR 0 = (p₀ / (R * T)) * Real.exp (-phiR / (R * T)))
    (huL1 : uL 1 = 0) (huC1 : uC 1 = 0) (huR1 : uR 1 = 0)
    (hpL : pState uL = p₀ * Real.exp (-phiL / (R * T)))
    (hpC : pState uC = p₀ * Real.exp (-phiC / (R * T)))
    (hpR : pState uR = p₀ * Real.exp (-phiR / (R * T)))
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    (hfMom : ∀ a b,
      fNum a b 1 =
        arithMean (velocity1D a) (velocity1D b) * fNum a b 0 +
          arithMean (pState a) (pState b))
    (hfErg : ∀ a b, fNum a b 2 = hErg a b * arithMean (velocity1D a) (velocity1D b)) :
    let sMom := fun a b phiA phiB ↦ -Real.logarithmicMean (a 0) (b 0) * jump phiA phiB
    let sErg :=
      fun a b phiA phiB ↦ -(rhoMean a b * arithMean (velocity1D a) (velocity1D b)) * jump phiA phiB
    fvSourceRHSEnergy1D fNum sMom sErg dx uL uC uR phiL phiC phiR = 0 := by
  intro sMom sErg
  ext c
  fin_cases c
  · simp [fvSourceRHSEnergy1D_zero, hfRho, huL1, huC1, huR1]
  · simp only [Fin.mk_one, Pi.zero_apply, fvSourceRHSEnergy1D_one]
    have hm := fv_well_balanced_isothermal_momentum_rhs p₀ R T dx phiL phiC phiR hp₀ hR hT hdx
      pState fNum uL uC uR huL0 huC0 huR0 huL1 huC1 huR1 hpL hpC hpR hfMom
    dsimp only at hm
    simpa only [fvSourceRHSTheta1D_one, sMom] using hm
  · simp [fvSourceRHSEnergy1D_two, sErg, hfErg, huL1, huC1, huR1]

private theorem isentropic_stolarskyDiffMean_jump_phi_eq_neg_jump_pressure
    {K γ θ₀ ρ₀ phi₀ ρA ρB phiA phiB : ℝ}
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀) (hρA : 0 < ρA) (hρB : 0 < ρB)
    (hBalA : (ρA ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiA - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalB : (ρB ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiB - phi₀) / (K * γ * θ₀ ^ γ)) :
    let p := fun ρ ↦ K * (ρ * θ₀) ^ γ
    Real.stolarskyDiffMean γ ρA ρB * jump phiA phiB = -jump (p ρA) (p ρB) := by
  intro p
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hK0 : K ≠ 0 := hK.ne'
  have hθγ0 : θ₀ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hθ₀ γ).ne'
  have hJumpPhi : jump phiA phiB = (K * γ * θ₀ ^ γ / (γ - 1)) * (ρA ^ (γ - 1) - ρB ^ (γ - 1)) := by
    have hDiff :
        (ρA ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) - (ρB ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
          -(phiA - phi₀) / (K * γ * θ₀ ^ γ) - -(phiB - phi₀) / (K * γ * θ₀ ^ γ) := by
      rw [hBalA, hBalB]
    have hJumpDiv :
        jump phiA phiB / (K * γ * θ₀ ^ γ) = (ρA ^ (γ - 1) - ρB ^ (γ - 1)) / (γ - 1) := by
      simp only [jump_apply]
      calc
        (phiB - phiA) / (K * γ * θ₀ ^ γ)
          = -(phiA - phi₀) / (K * γ * θ₀ ^ γ) - -(phiB - phi₀) / (K * γ * θ₀ ^ γ) := by
              field_simp; ring
        _ = (ρA ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) - (ρB ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) :=
              hDiff.symm
        _ = (ρA ^ (γ - 1) - ρB ^ (γ - 1)) / (γ - 1) := by field_simp; ring
    have hMul := congrArg (· * (K * γ * θ₀ ^ γ)) hJumpDiv
    rw [div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hK0 hγ0) hθγ0)] at hMul
    rw [hMul]
    field_simp
  rw [hJumpPhi, ← mul_assoc, mul_comm (Real.stolarskyDiffMean γ ρA ρB) _, mul_assoc,
    Real.stolarskyDiffMean_mul_sub_rpow hγ hρA.le hρB.le]
  simp only [p, jump_apply, Real.mul_rpow hρA.le hθ₀.le, Real.mul_rpow hρB.le hθ₀.le]
  field_simp
  ring

/-- **Lemma 3.5**: for a constant-potential-temperature hydrostatic
state `θ = θ₀ > 0`, `p(ρ) = K (ρ θ₀)^γ` satisfying
`(ρ^{γ - 1} - ρ₀^{γ - 1}) / (γ - 1) = -(φ - φ₀) / (K γ θ₀^γ)`, the discrete pressure gradient
using `⦃p⦄` balances the non-conservative geopotential source using the Stolarsky mean
`⦃ρ⦄_γ ⟦φ⟧` identically. -/
theorem fv_well_balanced_isentropic
    (K γ θ₀ ρ₀ phi₀ ρL ρC ρR phiL phiC phiR dx : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (hρL : 0 < ρL) (hρC : 0 < ρC) (hρR : 0 < ρR) (hdx : 0 < dx)
    (hBalL : (ρL ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiL - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalC : (ρC ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiC - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalR : (ρR ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiR - phi₀) / (K * γ * θ₀ ^ γ)) :
    let p := fun ρ ↦ K * (ρ * θ₀) ^ γ
    (arithMean (p ρC) (p ρR) - arithMean (p ρL) (p ρC)) / dx +
      (Real.stolarskyDiffMean γ ρC ρR * jump phiC phiR +
        Real.stolarskyDiffMean γ ρL ρC * jump phiL phiC) / (2 * dx) = 0 := by
  intro p
  have hdx0 : dx ≠ 0 := hdx.ne'
  have hCR :=
    isentropic_stolarskyDiffMean_jump_phi_eq_neg_jump_pressure hγ hK hθ₀ hρC hρR hBalC hBalR
  have hLC :=
    isentropic_stolarskyDiffMean_jump_phi_eq_neg_jump_pressure hγ hK hθ₀ hρL hρC hBalL hBalC
  dsimp only at hCR hLC
  rw [hCR, hLC]
  simp only [p, arithMean_apply, jump_apply]
  field_simp
  ring

/-- Full finite-volume momentum residual corollary of **Lemma 3.5** (`section3.tex:252-275`): at
rest (`v = 0`) with constant potential temperature `θ = θ₀ > 0` in hydrostatic equilibrium, any
KEP numerical flux for `(ρ, ρv, ρθ)` with `S^{ρv} = -⦃ρ⦄_γ ⟦φ⟧` yields zero momentum tendency
`∂_t (ρv)_C = 0`. -/
theorem fv_well_balanced_isentropic_momentum_rhs
    (K γ θ₀ ρ₀ phi₀ ρL ρC ρR phiL phiC phiR dx : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (hρL : 0 < ρL) (hρC : 0 < ρC) (hρR : 0 < ρR) (hdx : 0 < dx)
    (hBalL : (ρL ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiL - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalC : (ρC ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiC - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalR : (ρR ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiR - phi₀) / (K * γ * θ₀ ^ γ))
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (uL uC uR : Fin 3 → ℝ)
    (huL0 : uL 0 = ρL) (huC0 : uC 0 = ρC) (huR0 : uR 0 = ρR)
    (huL1 : uL 1 = 0) (huC1 : uC 1 = 0) (huR1 : uR 1 = 0)
    (huL2 : uL 2 = ρL * θ₀) (huC2 : uC 2 = ρC * θ₀) (huR2 : uR 2 = ρR * θ₀)
    (hKEP : IsKEPFlux K γ fNum) :
    let sMom := fun a b phiA phiB ↦ -Real.stolarskyDiffMean γ (a 0) (b 0) * jump phiA phiB
    fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR 1 = 0 := by
  intro sMom
  have hadmL : uL ∈ admissibleSet1D := ⟨huL0 ▸ hρL, huL2 ▸ mul_pos hρL hθ₀⟩
  have hadmC : uC ∈ admissibleSet1D := ⟨huC0 ▸ hρC, huC2 ▸ mul_pos hρC hθ₀⟩
  have hadmR : uR ∈ admissibleSet1D := ⟨huR0 ▸ hρR, huR2 ▸ mul_pos hρR hθ₀⟩
  have hvL : velocity1D uL = 0 := by simp [velocity1D_apply, huL1]
  have hvC : velocity1D uC = 0 := by simp [velocity1D_apply, huC1]
  have hvR : velocity1D uR = 0 := by simp [velocity1D_apply, huR1]
  have hCR := (isKEPFlux_iff K γ fNum).mp hKEP uC hadmC uR hadmR
  have hLC := (isKEPFlux_iff K γ fNum).mp hKEP uL hadmL uC hadmC
  have hWB :=
    fv_well_balanced_isentropic K γ θ₀ ρ₀ phi₀ ρL ρC ρR phiL phiC phiR dx
      hγ hK hθ₀ hρL hρC hρR hdx hBalL hBalC hBalR
  dsimp only at hWB
  simp only [fvSourceRHSTheta1D_one, sMom]
  rw [hCR, hLC, hvL, hvC, hvR,
    pressureTheta1D_apply, pressureTheta1D_apply, pressureTheta1D_apply,
    huL0, huC0, huR0, huL2, huC2, huR2]
  simp only [arithMean_apply] at hWB ⊢
  calc
    -((0 + 0) / 2 * fNum uC uR 0 +
          (K * (ρC * θ₀) ^ γ + K * (ρR * θ₀) ^ γ) / 2 -
        ((0 + 0) / 2 * fNum uL uC 0 +
          (K * (ρL * θ₀) ^ γ + K * (ρC * θ₀) ^ γ) / 2)) / dx +
      (-γ.stolarskyDiffMean ρC ρR * jump phiC phiR +
        -γ.stolarskyDiffMean ρL ρC * jump phiL phiC) / (2 * dx)
      = -(((K * (ρC * θ₀) ^ γ + K * (ρR * θ₀) ^ γ) / 2 -
            (K * (ρL * θ₀) ^ γ + K * (ρC * θ₀) ^ γ) / 2) / dx +
          (γ.stolarskyDiffMean ρC ρR * jump phiC phiR +
            γ.stolarskyDiffMean ρL ρC * jump phiL phiC) / (2 * dx)) := by ring
    _ = -0 := by rw [hWB]
    _ = 0 := neg_zero

/-- Full three-component finite-volume residual corollary of **Lemma 3.5** (`section3.tex:252-275`):
at rest (`v = 0`) with constant potential temperature `θ = θ₀ > 0` in hydrostatic equilibrium,
when `f^{num}_ρ = rhoMean * ⦃v⦄` and `f^{num}_{ρθ} = thetaMean * ⦃v⦄` with KEP flux and
`S^{ρv} = -⦃ρ⦄_γ ⟦φ⟧`, all three components of `fvSourceRHSTheta1D` vanish (`∂_t u_C = 0`). -/
theorem fv_well_balanced_isentropic_full
    (K γ θ₀ ρ₀ phi₀ ρL ρC ρR phiL phiC phiR dx : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (hρL : 0 < ρL) (hρC : 0 < ρC) (hρR : 0 < ρR) (hdx : 0 < dx)
    (hBalL : (ρL ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiL - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalC : (ρC ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiC - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalR : (ρR ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiR - phi₀) / (K * γ * θ₀ ^ γ))
    (rhoMean thetaMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (uL uC uR : Fin 3 → ℝ)
    (huL0 : uL 0 = ρL) (huC0 : uC 0 = ρC) (huR0 : uR 0 = ρR)
    (huL1 : uL 1 = 0) (huC1 : uC 1 = 0) (huR1 : uR 1 = 0)
    (huL2 : uL 2 = ρL * θ₀) (huC2 : uC 2 = ρC * θ₀) (huR2 : uR 2 = ρR * θ₀)
    (hKEP : IsKEPFlux K γ fNum)
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    (hfTheta : ∀ a b, fNum a b 2 = thetaMean a b * arithMean (velocity1D a) (velocity1D b)) :
    let sMom := fun a b phiA phiB ↦ -Real.stolarskyDiffMean γ (a 0) (b 0) * jump phiA phiB
    fvSourceRHSTheta1D fNum sMom dx uL uC uR phiL phiC phiR = 0 := by
  intro sMom
  ext c
  fin_cases c
  · simp [fvSourceRHSTheta1D_zero, hfRho, huL1, huC1, huR1]
  · exact fv_well_balanced_isentropic_momentum_rhs K γ θ₀ ρ₀ phi₀ ρL ρC ρR phiL phiC phiR dx
      hγ hK hθ₀ hρL hρC hρR hdx hBalL hBalC hBalR fNum uL uC uR
      huL0 huC0 huR0 huL1 huC1 huR1 huL2 huC2 huR2 hKEP
  · simp [fvSourceRHSTheta1D_two, hfTheta, huL1, huC1, huR1]

/-- Full three-component `(ρ, ρv, ρE)` finite-volume residual corollary of **Lemma 3.5**
(`section3.tex:205`): at rest (`v = 0`) with constant potential temperature `θ = θ₀ > 0` in
hydrostatic equilibrium (`pState = K (ρ θ₀)^γ`), when `f^{num}_ρ = rhoMean * ⦃v⦄`,
`f^{num}_{ρE} = hErg * ⦃v⦄`, `f^{num}_{ρv} = ⦃v⦄ f^{num}_ρ + ⦃pState⦄`,
`S^{ρv} = -⦃ρ⦄_γ ⟦φ⟧`, and `S^{ρE} = -(rhoMean * ⦃v⦄) * ⟦φ⟧`, all three components of
`fvSourceRHSEnergy1D` vanish (`∂_t u_C = 0`). -/
theorem fv_well_balanced_isentropic_energy_full
    (K γ θ₀ ρ₀ phi₀ ρL ρC ρR phiL phiC phiR dx : ℝ)
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (hρL : 0 < ρL) (hρC : 0 < ρC) (hρR : 0 < ρR) (hdx : 0 < dx)
    (hBalL : (ρL ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiL - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalC : (ρC ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiC - phi₀) / (K * γ * θ₀ ^ γ))
    (hBalR : (ρR ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiR - phi₀) / (K * γ * θ₀ ^ γ))
    (pState : (Fin 3 → ℝ) → ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hErg : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (uL uC uR : Fin 3 → ℝ)
    (huL0 : uL 0 = ρL) (huC0 : uC 0 = ρC) (huR0 : uR 0 = ρR)
    (huL1 : uL 1 = 0) (huC1 : uC 1 = 0) (huR1 : uR 1 = 0)
    (hpL : pState uL = K * (ρL * θ₀) ^ γ)
    (hpC : pState uC = K * (ρC * θ₀) ^ γ)
    (hpR : pState uR = K * (ρR * θ₀) ^ γ)
    (hfRho : ∀ a b, fNum a b 0 = rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    (hfMom : ∀ a b,
      fNum a b 1 =
        arithMean (velocity1D a) (velocity1D b) * fNum a b 0 +
          arithMean (pState a) (pState b))
    (hfErg : ∀ a b, fNum a b 2 = hErg a b * arithMean (velocity1D a) (velocity1D b)) :
    let sMom := fun a b phiA phiB ↦ -Real.stolarskyDiffMean γ (a 0) (b 0) * jump phiA phiB
    let sErg :=
      fun a b phiA phiB ↦ -(rhoMean a b * arithMean (velocity1D a) (velocity1D b)) * jump phiA phiB
    fvSourceRHSEnergy1D fNum sMom sErg dx uL uC uR phiL phiC phiR = 0 := by
  intro sMom sErg
  ext c
  fin_cases c
  · simp [fvSourceRHSEnergy1D_zero, hfRho, huL1, huC1, huR1]
  · simp only [Fin.mk_one, Pi.zero_apply, fvSourceRHSEnergy1D_one, sMom]
    have hvL : velocity1D uL = 0 := by simp [velocity1D_apply, huL1]
    have hvC : velocity1D uC = 0 := by simp [velocity1D_apply, huC1]
    have hvR : velocity1D uR = 0 := by simp [velocity1D_apply, huR1]
    have hWB :=
      fv_well_balanced_isentropic K γ θ₀ ρ₀ phi₀ ρL ρC ρR phiL phiC phiR dx
        hγ hK hθ₀ hρL hρC hρR hdx hBalL hBalC hBalR
    dsimp only at hWB
    rw [hfMom uC uR, hfMom uL uC, hfRho uC uR, hfRho uL uC, hvL, hvC, hvR,
      huL0, huC0, huR0, hpL, hpC, hpR]
    simp only [arithMean_apply] at hWB ⊢
    calc
      -((0 + 0) / 2 * (rhoMean uC uR * ((0 + 0) / 2)) +
            (K * (ρC * θ₀) ^ γ + K * (ρR * θ₀) ^ γ) / 2 -
          ((0 + 0) / 2 * (rhoMean uL uC * ((0 + 0) / 2)) +
            (K * (ρL * θ₀) ^ γ + K * (ρC * θ₀) ^ γ) / 2)) / dx +
        (-γ.stolarskyDiffMean ρC ρR * jump phiC phiR +
          -γ.stolarskyDiffMean ρL ρC * jump phiL phiC) / (2 * dx)
        = -(((K * (ρC * θ₀) ^ γ + K * (ρR * θ₀) ^ γ) / 2 -
              (K * (ρL * θ₀) ^ γ + K * (ρC * θ₀) ^ γ) / 2) / dx +
            (γ.stolarskyDiffMean ρC ρR * jump phiC phiR +
              γ.stolarskyDiffMean ρL ρC * jump phiL phiC) / (2 * dx)) := by ring
      _ = -0 := by rw [hWB]
      _ = 0 := neg_zero
  · simp [fvSourceRHSEnergy1D_two, sErg, hfErg, huL1, huC1, huR1]

end WellBalanced

/-! ### 2. Atmospheric Dry-Air Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete dry-air atmospheric non-vacuity witness (`γ = 7 / 5`, `R = 287`, `p₀ = 100000`,
`T = 300`, `θ₀ = 300`, `dx = 1`) with strictly distinct geopotentials `φ_L = 0`, `φ_C = 1000`,
`φ_R = 2000`, non-constant admissible moving states `uL ≠ uC ≠ uR`, and genuinely non-constant
isothermal and isentropic hydrostatic profiles at rest, instantiating Lemmas 3.1–3.5
(`fv_tec_with_geopotential_theta`, `fv_tec_with_geopotential_energy`,
`fv_kpep_with_geopotential`, `fv_well_balanced_isothermal`,
`fv_well_balanced_isothermal_momentum_rhs`, `fv_well_balanced_isothermal_energy_full`,
`fv_well_balanced_isentropic`, `fv_well_balanced_isentropic_momentum_rhs`, and
`fv_well_balanced_isentropic_energy_full`). -/
theorem dryAir_section3_geopotential_witness :
    let γ : ℝ := 7 / 5
    let R : ℝ := 287
    let p₀ : ℝ := 100000
    let K : ℝ := eosConst p₀ R γ
    let T : ℝ := 300
    let θ₀ : ℝ := 300
    let dx : ℝ := 1
    let phiL : ℝ := 0
    let phiC : ℝ := 1000
    let phiR : ℝ := 2000
    let uL : Fin 3 → ℝ := ![1, 10, 300]
    let uC : Fin 3 → ℝ := ![11 / 10, 15, 330]
    let uR : Fin 3 → ℝ := ![6 / 5, 18, 372]
    let rhoLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let fNumLog :=
      tecFlux1D K γ (fun a b ↦ rhoLog a b * arithMean (velocity1D a) (velocity1D b))
    let sMomLog := fun a b phiA phiB ↦ -rhoLog a b * jump phiA phiB
    let sErgLog :=
      fun a b phiA phiB ↦ -(rhoLog a b * arithMean (velocity1D a) (velocity1D b)) * jump phiA phiB
    let rhsTheta := fvSourceRHSTheta1D fNumLog sMomLog dx uL uC uR phiL phiC phiR
    let rhsEnergy := fvSourceRHSEnergy1D fNumLog sMomLog sErgLog dx uL uC uR phiL phiC phiR
    let HTheta := tecTotalEnergyNumFlux1D K γ fNumLog rhoLog
    let HEnergy := energyVarTotalEnergyNumFlux1D fNumLog
    let Hkp := kpepNumFlux1D (pressureTheta1D K γ) fNumLog rhoLog
    let pIso := fun phi ↦ p₀ * Real.exp (-phi / (R * T))
    let ρIso := fun phi ↦ (p₀ / (R * T)) * Real.exp (-phi / (R * T))
    let uIso : ℝ → Fin 3 → ℝ := fun phi ↦ ![ρIso phi, 0, (pIso phi / K) ^ (1 / γ)]
    let uIsoErg : ℝ → Fin 3 → ℝ := fun phi ↦ ![ρIso phi, 0, pIso phi / (γ - 1)]
    let fNumLogErg := fun a b : Fin 3 → ℝ ↦
      ![rhoLog a b * arithMean (velocity1D a) (velocity1D b),
        arithMean (velocity1D a) (velocity1D b) *
          (rhoLog a b * arithMean (velocity1D a) (velocity1D b)) +
          arithMean (pressureEnergy1D γ a) (pressureEnergy1D γ b),
        arithMean (a 2 + pressureEnergy1D γ a) (b 2 + pressureEnergy1D γ b) *
          arithMean (velocity1D a) (velocity1D b)]
    let ρ₀ : ℝ := p₀ / (R * θ₀)
    let ρIsen := fun phi ↦ ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phi) ^ (1 / (γ - 1))
    let uIsen : ℝ → Fin 3 → ℝ := fun phi ↦ ![ρIsen phi, 0, ρIsen phi * θ₀]
    let uIsenErg : ℝ → Fin 3 → ℝ := fun phi ↦ ![ρIsen phi, 0, K * (ρIsen phi * θ₀) ^ γ / (γ - 1)]
    let rhoStol : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let fNumStol :=
      tecFlux1D K γ (fun a b ↦ rhoStol a b * arithMean (velocity1D a) (velocity1D b))
    let sMomStol := fun a b phiA phiB ↦ -rhoStol a b * jump phiA phiB
    let sErgStol :=
      fun a b phiA phiB ↦ -(rhoStol a b * arithMean (velocity1D a) (velocity1D b)) * jump phiA phiB
    let fNumStolErg := fun a b : Fin 3 → ℝ ↦
      ![rhoStol a b * arithMean (velocity1D a) (velocity1D b),
        arithMean (velocity1D a) (velocity1D b) *
          (rhoStol a b * arithMean (velocity1D a) (velocity1D b)) +
          arithMean (pressureEnergy1D γ a) (pressureEnergy1D γ b),
        arithMean (a 2 + pressureEnergy1D γ a) (b 2 + pressureEnergy1D γ b) *
          arithMean (velocity1D a) (velocity1D b)]
    (phiL ≠ phiC ∧ phiC ≠ phiR ∧ phiL ≠ phiR) ∧
      (uL ∈ admissibleSet1D ∧ uC ∈ admissibleSet1D ∧ uR ∈ admissibleSet1D) ∧
      (uL ≠ uC ∧ uC ≠ uR) ∧
      (entropyVarEnergyTheta1D K γ uC ⬝ᵥ rhsTheta + phiC * rhsTheta 0 =
        -(HTheta uC uR phiC phiR - HTheta uL uC phiL phiC) / dx) ∧
      (rhsEnergy 2 + phiC * rhsEnergy 0 =
        -(HEnergy uC uR phiC phiR - HEnergy uL uC phiL phiC) / dx) ∧
      (velocity1D uC * rhsTheta 1 - (1 / 2 : ℝ) * (velocity1D uC) ^ 2 * rhsTheta 0 +
          phiC * rhsTheta 0 =
        -(Hkp uC uR phiC phiR - Hkp uL uC phiL phiC) / dx +
          pressureTheta1D K γ uC *
            (arithMean (velocity1D uC) (velocity1D uR) -
              arithMean (velocity1D uL) (velocity1D uC)) / dx) ∧
      (uIso phiL ≠ uIso phiC ∧ uIso phiC ≠ uIso phiR) ∧
      ((arithMean (pIso phiC) (pIso phiR) - arithMean (pIso phiL) (pIso phiC)) / dx +
        (Real.logarithmicMean (ρIso phiC) (ρIso phiR) * jump phiC phiR +
          Real.logarithmicMean (ρIso phiL) (ρIso phiC) * jump phiL phiC) / (2 * dx) = 0) ∧
      (fvSourceRHSTheta1D fNumLog sMomLog dx
        (uIso phiL) (uIso phiC) (uIso phiR) phiL phiC phiR 1 = 0) ∧
      (fvSourceRHSEnergy1D fNumLogErg sMomLog sErgLog dx
        (uIsoErg phiL) (uIsoErg phiC) (uIsoErg phiR) phiL phiC phiR = 0) ∧
      (uIsen phiL ≠ uIsen phiC ∧ uIsen phiC ≠ uIsen phiR) ∧
      ((arithMean (K * (ρIsen phiC * θ₀) ^ γ) (K * (ρIsen phiR * θ₀) ^ γ) -
          arithMean (K * (ρIsen phiL * θ₀) ^ γ) (K * (ρIsen phiC * θ₀) ^ γ)) / dx +
        (Real.stolarskyDiffMean γ (ρIsen phiC) (ρIsen phiR) * jump phiC phiR +
          Real.stolarskyDiffMean γ (ρIsen phiL) (ρIsen phiC) * jump phiL phiC) / (2 * dx) = 0) ∧
      (fvSourceRHSTheta1D fNumStol sMomStol dx
        (uIsen phiL) (uIsen phiC) (uIsen phiR) phiL phiC phiR 1 = 0) ∧
      (fvSourceRHSEnergy1D fNumStolErg sMomStol sErgStol dx
        (uIsenErg phiL) (uIsenErg phiC) (uIsenErg phiR) phiL phiC phiR = 0) := by
  dsimp only
  set γ : ℝ := 7 / 5
  set R : ℝ := 287
  set p₀ : ℝ := 100000
  set K : ℝ := eosConst p₀ R γ
  set T : ℝ := 300
  set θ₀ : ℝ := 300
  set dx : ℝ := 1
  set phiL : ℝ := 0
  set phiC : ℝ := 1000
  set phiR : ℝ := 2000
  have hγ : 1 < γ := by norm_num [γ]
  have hR : 0 < R := by norm_num [R]
  have hp₀ : 0 < p₀ := by norm_num [p₀]
  have hK : 0 < K := eosConst_pos hp₀ hR
  have hT : 0 < T := by norm_num [T]
  have hθ₀ : 0 < θ₀ := by norm_num [θ₀]
  have hdx : 0 < dx := by norm_num [dx]
  have huL : (![1, 10, 300] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have huC : (![11 / 10, 15, 330] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have huR : (![6 / 5, 18, 372] : Fin 3 → ℝ) ∈ admissibleSet1D := by
    rw [mem_admissibleSet1D_iff]; norm_num
  have huLC : (![1, 10, 300] : Fin 3 → ℝ) ≠ ![11 / 10, 15, 330] := by
    intro h; have h0 := congr_fun h 0; norm_num at h0
  have huCR : (![11 / 10, 15, 330] : Fin 3 → ℝ) ≠ ![6 / 5, 18, 372] := by
    intro h; have h0 := congr_fun h 0; norm_num at h0
  have h31 := fv_tec_with_geopotential_theta K γ dx (fun a b ↦ Real.logarithmicMean (a 0) (b 0))
    ![1, 10, 300] ![11 / 10, 15, 330] ![6 / 5, 18, 372] phiL phiC phiR huL huC huR hγ hdx
  have h32 := fv_tec_with_geopotential_energy dx (fun a b ↦ Real.logarithmicMean (a 0) (b 0))
    (tecFlux1D K γ (fun a b ↦ Real.logarithmicMean (a 0) (b 0) *
      arithMean (velocity1D a) (velocity1D b)))
    ![1, 10, 300] ![11 / 10, 15, 330] ![6 / 5, 18, 372] phiL phiC phiR hdx (fun _ _ ↦ rfl)
  have h33 := fv_kpep_with_geopotential (pressureTheta1D K γ) dx
    (fun a b ↦ Real.logarithmicMean (a 0) (b 0))
    (tecFlux1D K γ (fun a b ↦ Real.logarithmicMean (a 0) (b 0) *
      arithMean (velocity1D a) (velocity1D b)))
    ![1, 10, 300] ![11 / 10, 15, 330] ![6 / 5, 18, 372] phiL phiC phiR hdx
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [tecFlux1D_one, tecFlux1D_zero, mul_comm])
  have h34 := fv_well_balanced_isothermal p₀ R T dx phiL phiC phiR hp₀ hR hT hdx
  have hpIsoEq : ∀ phi : ℝ,
      pressureTheta1D K γ ![p₀ / (R * T) * Real.exp (-phi / (R * T)), 0,
        (p₀ * Real.exp (-phi / (R * T)) / K) ^ (1 / γ)] = p₀ * Real.exp (-phi / (R * T)) := by
    intro phi
    have hpos : 0 < p₀ * Real.exp (-phi / (R * T)) / K :=
      div_pos (mul_pos hp₀ (Real.exp_pos _)) hK
    have h2 :
        (![p₀ / (R * T) * Real.exp (-phi / (R * T)), 0,
            (p₀ * Real.exp (-phi / (R * T)) / K) ^ (1 / γ)] : Fin 3 → ℝ) 2 =
          (p₀ * Real.exp (-phi / (R * T)) / K) ^ (1 / γ) := rfl
    rw [pressureTheta1D_apply, h2, ← Real.rpow_mul hpos.le,
      one_div_mul_cancel (by linarith : γ ≠ 0), Real.rpow_one, mul_div_cancel₀ _ hK.ne']
  have h34mom := fv_well_balanced_isothermal_momentum_rhs p₀ R T dx phiL phiC phiR
    hp₀ hR hT hdx (pressureTheta1D K γ)
    (tecFlux1D K γ (fun a b ↦ Real.logarithmicMean (a 0) (b 0) *
      arithMean (velocity1D a) (velocity1D b)))
    ![p₀ / (R * T) * Real.exp (-phiL / (R * T)), 0,
      (p₀ * Real.exp (-phiL / (R * T)) / K) ^ (1 / γ)]
    ![p₀ / (R * T) * Real.exp (-phiC / (R * T)), 0,
      (p₀ * Real.exp (-phiC / (R * T)) / K) ^ (1 / γ)]
    ![p₀ / (R * T) * Real.exp (-phiR / (R * T)), 0,
      (p₀ * Real.exp (-phiR / (R * T)) / K) ^ (1 / γ)]
    rfl rfl rfl rfl rfl rfl (hpIsoEq phiL) (hpIsoEq phiC) (hpIsoEq phiR)
    (fun _ _ ↦ by simp [tecFlux1D_one, tecFlux1D_zero, mul_comm])
  have hpIsoErgEq : ∀ phi : ℝ,
      pressureEnergy1D γ ![p₀ / (R * T) * Real.exp (-phi / (R * T)), 0,
        p₀ * Real.exp (-phi / (R * T)) / (γ - 1)] = p₀ * Real.exp (-phi / (R * T)) := fun phi ↦ by
    have hγ1 : γ - 1 ≠ 0 := by linarith
    simp only [pressureEnergy1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hγ1]; ring
  have h34erg := fv_well_balanced_isothermal_energy_full p₀ R T dx phiL phiC phiR hp₀ hR hT hdx
    (pressureEnergy1D γ) (fun a b ↦ Real.logarithmicMean (a 0) (b 0))
    (fun a b ↦ arithMean (a 2 + pressureEnergy1D γ a) (b 2 + pressureEnergy1D γ b))
    (fun a b ↦
      ![Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b),
        arithMean (velocity1D a) (velocity1D b) *
          (Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)) +
          arithMean (pressureEnergy1D γ a) (pressureEnergy1D γ b),
        arithMean (a 2 + pressureEnergy1D γ a) (b 2 + pressureEnergy1D γ b) *
          arithMean (velocity1D a) (velocity1D b)])
    _ _ _ rfl rfl rfl rfl rfl rfl (hpIsoErgEq phiL) (hpIsoErgEq phiC) (hpIsoErgEq phiR)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hIsoNe : ∀ phi1 phi2 : ℝ, phi1 < phi2 →
      (![p₀ / (R * T) * Real.exp (-phi1 / (R * T)), 0,
          (p₀ * Real.exp (-phi1 / (R * T)) / K) ^ (1 / γ)] : Fin 3 → ℝ) ≠
        ![p₀ / (R * T) * Real.exp (-phi2 / (R * T)), 0,
          (p₀ * Real.exp (-phi2 / (R * T)) / K) ^ (1 / γ)] := fun phi1 phi2 hlt h ↦ by
    have h0 := congr_fun h 0
    simp only [Matrix.cons_val_zero] at h0
    have harg := Real.exp_injective (mul_left_cancel₀ (div_pos hp₀ (mul_pos hR hT)).ne' h0)
    have hRT : (0 : ℝ) < R * T := mul_pos hR hT
    rw [div_eq_div_iff hRT.ne' hRT.ne'] at harg
    nlinarith
  set ρ₀ : ℝ := p₀ / (R * θ₀)
  have hρ₀ : 0 < ρ₀ := div_pos hp₀ (mul_pos hR hθ₀)
  have hBasePos : ∀ phi : ℝ, phi ≤ 2000 → 0 < 1 - ((γ - 1) / (γ * R * θ₀)) * phi := by
    intro phi hphi
    rw [show (γ - 1) / (γ * R * θ₀) = 2 / 602700 by norm_num [γ, R, θ₀]]
    linarith
  have hKId : K * θ₀ ^ γ * ρ₀ ^ (γ - 1) = R * θ₀ := by
    have hKρ : K * (ρ₀ * θ₀) ^ γ = p₀ := by
      have hρθ : ρ₀ * θ₀ = p₀ / R := by simp only [ρ₀]; field_simp [hR.ne', hθ₀.ne']
      rw [hρθ, show K = p₀ * (R / p₀) ^ γ from rfl, mul_assoc,
        ← Real.mul_rpow (div_pos hR hp₀).le (div_pos hp₀ hR).le,
        show R / p₀ * (p₀ / R) = 1 by field_simp [hR.ne', hp₀.ne'], Real.one_rpow, mul_one]
    have hsplit : (ρ₀ * θ₀) ^ γ = ρ₀ ^ (γ - 1) * ρ₀ * θ₀ ^ γ := by
      rw [Real.mul_rpow hρ₀.le hθ₀.le, ← Real.rpow_add_one hρ₀.ne', sub_add_cancel]
    have hdiv := congrArg (· / ρ₀) (show K * θ₀ ^ γ * ρ₀ ^ (γ - 1) * ρ₀ = p₀ by
      calc K * θ₀ ^ γ * ρ₀ ^ (γ - 1) * ρ₀
        _ = K * (ρ₀ ^ (γ - 1) * ρ₀ * θ₀ ^ γ) := by ring
        _ = K * (ρ₀ * θ₀) ^ γ := by rw [← hsplit]
        _ = p₀ := hKρ)
    rw [mul_div_cancel_right₀ _ hρ₀.ne'] at hdiv
    rw [hdiv]; simp only [ρ₀]; field_simp [hp₀.ne', hR.ne', hθ₀.ne']
  have hBalIsen : ∀ phi : ℝ, phi ≤ 2000 →
      ((ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phi) ^ (1 / (γ - 1))) ^ (γ - 1) - ρ₀ ^ (γ - 1)) /
          (γ - 1) = -(phi - 0) / (K * γ * θ₀ ^ γ) := fun phi hphi ↦ by
    have hb := hBasePos phi hphi
    have hγ1 : γ - 1 ≠ 0 := by linarith
    have hden : K * γ * θ₀ ^ γ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hK.ne' (by linarith)) (Real.rpow_pos_of_pos hθ₀ γ).ne'
    have hden2 : γ * R * θ₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by linarith) hR.ne') hθ₀.ne'
    rw [Real.mul_rpow hρ₀.le (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le,
      one_div_mul_cancel hγ1, Real.rpow_one,
      show (ρ₀ ^ (γ - 1) * (1 - (γ - 1) / (γ * R * θ₀) * phi) - ρ₀ ^ (γ - 1)) / (γ - 1) =
        -(ρ₀ ^ (γ - 1) * phi) / (γ * R * θ₀) by field_simp [hγ1, hden2]; ring,
      div_eq_div_iff hden2 hden]
    calc -(ρ₀ ^ (γ - 1) * phi) * (K * γ * θ₀ ^ γ)
      _ = -(phi * γ * (K * θ₀ ^ γ * ρ₀ ^ (γ - 1))) := by ring
      _ = -(phi * γ * (R * θ₀)) := by rw [hKId]
      _ = -(phi - 0) * (γ * R * θ₀) := by ring
  have hρIsenPos : ∀ phi : ℝ, phi ≤ 2000 →
      0 < ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phi) ^ (1 / (γ - 1)) := fun phi hphi ↦
    mul_pos hρ₀ (Real.rpow_pos_of_pos (hBasePos phi hphi) _)
  have h35 := fv_well_balanced_isentropic K γ θ₀ ρ₀ 0 _ _ _ phiL phiC phiR dx hγ hK hθ₀
    (hρIsenPos phiL (by norm_num [phiL])) (hρIsenPos phiC (by norm_num [phiC]))
    (hρIsenPos phiR (by norm_num [phiR])) hdx (hBalIsen phiL (by norm_num [phiL]))
    (hBalIsen phiC (by norm_num [phiC])) (hBalIsen phiR (by norm_num [phiR]))
  have hKEPStol : IsKEPFlux K γ (tecFlux1D K γ (fun a b ↦
      Real.stolarskyDiffMean γ (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b))) := by
    rw [isKEPFlux_iff]; intro a _ b _; simp only [tecFlux1D_one, tecFlux1D_zero, mul_comm]
  have h35mom := fv_well_balanced_isentropic_momentum_rhs K γ θ₀ ρ₀ 0 _ _ _ phiL phiC phiR dx
    hγ hK hθ₀ (hρIsenPos phiL (by norm_num [phiL])) (hρIsenPos phiC (by norm_num [phiC]))
    (hρIsenPos phiR (by norm_num [phiR])) hdx (hBalIsen phiL (by norm_num [phiL]))
    (hBalIsen phiC (by norm_num [phiC])) (hBalIsen phiR (by norm_num [phiR])) _
    ![ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phiL) ^ (1 / (γ - 1)), 0,
      ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phiL) ^ (1 / (γ - 1)) * θ₀]
    ![ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phiC) ^ (1 / (γ - 1)), 0,
      ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phiC) ^ (1 / (γ - 1)) * θ₀]
    ![ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phiR) ^ (1 / (γ - 1)), 0,
      ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phiR) ^ (1 / (γ - 1)) * θ₀]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hKEPStol
  have hpIsenErgEq : ∀ phi : ℝ,
      pressureEnergy1D γ ![ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phi) ^ (1 / (γ - 1)), 0,
        K * (ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phi) ^ (1 / (γ - 1)) * θ₀) ^ γ / (γ - 1)] =
        K * (ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phi) ^ (1 / (γ - 1)) * θ₀) ^ γ := fun phi ↦ by
    have hγ1 : γ - 1 ≠ 0 := by linarith
    simp only [pressureEnergy1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hγ1]; ring
  have h35erg := fv_well_balanced_isentropic_energy_full K γ θ₀ ρ₀ 0 _ _ _ phiL phiC phiR dx
    hγ hK hθ₀ (hρIsenPos phiL (by norm_num [phiL])) (hρIsenPos phiC (by norm_num [phiC]))
    (hρIsenPos phiR (by norm_num [phiR])) hdx (hBalIsen phiL (by norm_num [phiL]))
    (hBalIsen phiC (by norm_num [phiC])) (hBalIsen phiR (by norm_num [phiR]))
    (pressureEnergy1D γ) (fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0))
    (fun a b ↦ arithMean (a 2 + pressureEnergy1D γ a) (b 2 + pressureEnergy1D γ b))
    (fun a b ↦
      ![Real.stolarskyDiffMean γ (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b),
        arithMean (velocity1D a) (velocity1D b) *
          (Real.stolarskyDiffMean γ (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)) +
          arithMean (pressureEnergy1D γ a) (pressureEnergy1D γ b),
        arithMean (a 2 + pressureEnergy1D γ a) (b 2 + pressureEnergy1D γ b) *
          arithMean (velocity1D a) (velocity1D b)])
    _ _ _ rfl rfl rfl rfl rfl rfl
    (hpIsenErgEq phiL) (hpIsenErgEq phiC) (hpIsenErgEq phiR)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hIsenNe : ∀ phi1 phi2 : ℝ, phi1 < phi2 → phi2 ≤ 2000 →
      (![ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phi1) ^ (1 / (γ - 1)), 0,
          ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phi1) ^ (1 / (γ - 1)) * θ₀] : Fin 3 → ℝ) ≠
        ![ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phi2) ^ (1 / (γ - 1)), 0,
          ρ₀ * (1 - ((γ - 1) / (γ * R * θ₀)) * phi2) ^ (1 / (γ - 1)) * θ₀] := by
    intro phi1 phi2 hlt hle h
    have h0 := congr_fun h 0; simp only [Matrix.cons_val_zero] at h0
    have hpow := mul_left_cancel₀ hρ₀.ne' h0
    have hltBase :
        1 - ((γ - 1) / (γ * R * θ₀)) * phi2 < 1 - ((γ - 1) / (γ * R * θ₀)) * phi1 := by
      have hposc : 0 < (γ - 1) / (γ * R * θ₀) := by norm_num [γ, R, θ₀]
      nlinarith
    have hltPow := Real.rpow_lt_rpow (hBasePos phi2 hle).le hltBase
      (by norm_num [γ] : (0 : ℝ) < 1 / (γ - 1))
    linarith
  exact ⟨⟨by norm_num [phiL, phiC], by norm_num [phiC, phiR], by norm_num [phiL, phiR]⟩,
    ⟨huL, huC, huR⟩, ⟨huLC, huCR⟩, h31, h32, h33,
    ⟨hIsoNe phiL phiC (by norm_num [phiL, phiC]), hIsoNe phiC phiR (by norm_num [phiC, phiR])⟩,
    h34, h34mom, h34erg,
    ⟨hIsenNe phiL phiC (by norm_num [phiL, phiC]) (by norm_num [phiC]),
      hIsenNe phiC phiR (by norm_num [phiC, phiR]) (by norm_num [phiR])⟩,
    h35, h35mom, h35erg⟩

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hexp : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
    have hpow := pow_lt_pow_left₀ (Real.add_one_lt_exp (by norm_num : (1 / 8 : ℝ) ≠ 0))
      (by positivity) (by decide : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp

private lemma logarithmicMean_one_half_eq :
    Real.logarithmicMean 1 (1 / 2) = (1 / 2 : ℝ) * Real.logarithmicMean 1 2 := by
  have h := @Real.logarithmicMean_smul (1 / 2) 2 1 (by norm_num)
  norm_num at h; rw [Real.logarithmicMean_comm 2 1] at h; exact h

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

private lemma ecFlux1D_isECFlux (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsECFlux (ecFlux1D K γ fRho) := by
  intro a ha b hb
  by_cases h : a 0 / a 2 = b 0 / b 2
  · simp [h, jump_apply]
  · have ha0 := div_pos ha.1 ha.2; have hb0 := div_pos hb.1 hb.2
    simp only [ecFlux1D_zero, ecFlux1D_two, jump_apply]
    field_simp [(Real.logarithmicMean_pos ha0 hb0).ne']
    linear_combination -(fRho a b * Real.logarithmicMean_mul_sub_log ha0 hb0)

private lemma tecFlux1D_isTECFlux_local
    {K γ : ℝ} (hγ : 1 < γ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsTECFlux K γ (tecFlux1D K γ fRho) := by
  rw [isTECFlux_iff]; intro uL huL uR huR
  have hStol : Real.stolarskyDiffMean γ (uL 2) (uR 2) *
      jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) =
      ((γ - 1) / γ) * jump ((uL 2) ^ γ) ((uR 2) ^ γ) := by
    have hRaw := Real.stolarskyDiffMean_mul_sub_rpow hγ huL.2.le huR.2.le
    simp only [jump_apply]; linarith
  have hSq : jump ((uL 1) ^ 2 / (uL 0) ^ 2) ((uR 1) ^ 2 / (uR 0) ^ 2) =
      2 * jump (velocity1D uL) (velocity1D uR) * arithMean (velocity1D uL) (velocity1D uR) := by
    rw [show (uL 1) ^ 2 / (uL 0) ^ 2 = (velocity1D uL) ^ 2 by rw [velocity1D_apply]; ring,
      show (uR 1) ^ 2 / (uR 0) ^ 2 = (velocity1D uR) ^ 2 by rw [velocity1D_apply]; ring, jump_sq]
  rw [tecFlux1D_zero, tecFlux1D_one, tecFlux1D_two, hSq, jump_mul]
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  calc -(1 / 2 : ℝ) * (2 * jump (velocity1D uL) (velocity1D uR) *
          arithMean (velocity1D uL) (velocity1D uR)) * fRho uL uR +
        jump (velocity1D uL) (velocity1D uR) * (fRho uL uR *
          arithMean (velocity1D uL) (velocity1D uR) +
          arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR)) +
        γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) *
          (Real.stolarskyDiffMean γ (uL 2) (uR 2) * arithMean (velocity1D uL) (velocity1D uR)) -
        K * (arithMean ((uL 2) ^ γ) ((uR 2) ^ γ) * jump (velocity1D uL) (velocity1D uR) +
          arithMean (velocity1D uL) (velocity1D uR) * jump ((uL 2) ^ γ) ((uR 2) ^ γ))
      = jump (velocity1D uL) (velocity1D uR) *
          (arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) -
            K * arithMean ((uL 2) ^ γ) ((uR 2) ^ γ)) +
        K * arithMean (velocity1D uL) (velocity1D uR) * (γ / (γ - 1) *
          (Real.stolarskyDiffMean γ (uL 2) (uR 2) * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1))) -
          jump ((uL 2) ^ γ) ((uR 2) ^ γ)) := by ring
    _ = 0 := by rw [hStol]; simp only [pressureTheta1D_apply, arithMean_apply, jump_apply];
                field_simp; ring

private lemma entropyVar_jump_dot_local
    {K γ : ℝ} {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hTEC : IsTECFlux K γ fNum) {a b : Fin 3 → ℝ}
    (ha : a ∈ admissibleSet1D) (hb : b ∈ admissibleSet1D) :
    (entropyVarEnergyTheta1D K γ b - entropyVarEnergyTheta1D K γ a) ⬝ᵥ fNum a b =
      fluxPotentialEnergyTheta1D K γ b - fluxPotentialEnergyTheta1D K γ a := by
  have h := (isTECFlux_iff K γ fNum).mp hTEC a ha b hb
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, entropyVarEnergyTheta1D_zero,
    entropyVarEnergyTheta1D_one, entropyVarEnergyTheta1D_two, fluxPotentialEnergyTheta1D_apply,
    pressureTheta1D_apply, jump_apply] at h ⊢; linarith

private lemma at_rest_fluxes_rhs_ne_zero (K γ dx : ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (uL uC uR : Fin 3 → ℝ) (phiL phiC phiR : ℝ)
    (huL : uL 1 = 0) (huC : uC 1 = 0) (huR : uR 1 = 0)
    (hRes : (arithMean (pressureTheta1D K γ uC) (pressureTheta1D K γ uR) -
        arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uC)) / dx +
      (rhoMean uC uR * jump phiC phiR + rhoMean uL uC * jump phiL phiC) / (2 * dx) ≠ 0) :
    let fRho := fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b)
    ∀ f ∈ ({ecFlux1D K γ fRho, tecFlux1D K γ fRho, etecFlux1D K γ} : Set _),
      fvSourceRHSTheta1D f (fun a b x y ↦ -rhoMean a b * jump x y) dx uL uC uR phiL phiC phiR 1 ≠
        0 := by
  intro fRho f hf
  rcases hf with rfl | rfl | rfl <;>
    · simp only [fvSourceRHSTheta1D_one, ecFlux1D_one, tecFlux1D_one, etecFlux1D_one,
        velocity1D_apply, huL, huC, huR, zero_div, arithMean_self, mul_zero, zero_add]
      exact fun h ↦ hRes (by linear_combination -h)

/-- Separation witness for Table 2 (`\label{summary_log_fluxes}`, `section3.tex:294`): for all
`0 < K`, `1 < γ`, `0 < θ₀`, and `0 < dx`, the `θ = θ₀` rest profile `(ρ_L, ρ_C, ρ_R) = (3, 2, 1)`
has strictly negative (nonzero) momentum residual under `⦃ρ⦄_{log} ⟦φ⟧`. -/
theorem table2_log_source_not_wb_isentropic
    {K γ θ₀ dx : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hθ₀ : 0 < θ₀) (hdx : 0 < dx) :
    let p : ℝ → ℝ := fun ρ ↦ K * (ρ * θ₀) ^ γ
    let u : ℝ → Fin 3 → ℝ := fun ρ ↦ ![ρ, 0, ρ * θ₀]
    let phi : ℝ → ℝ := fun ρ ↦ -(K * γ * θ₀ ^ γ / (γ - 1)) * (ρ ^ (γ - 1) - (3 : ℝ) ^ (γ - 1))
    let rhoLog := fun a b : Fin 3 → ℝ ↦ Real.logarithmicMean (a 0) (b 0)
    let fRho := fun a b ↦ rhoLog a b * arithMean (velocity1D a) (velocity1D b)
    (u 3 ∈ admissibleSet1D ∧ u 2 ∈ admissibleSet1D ∧ u 1 ∈ admissibleSet1D) ∧
      (((3 : ℝ) ^ (γ - 1) - (3 : ℝ) ^ (γ - 1)) / (γ - 1) = -(phi 3 - 0) / (K * γ * θ₀ ^ γ) ∧
        ((2 : ℝ) ^ (γ - 1) - (3 : ℝ) ^ (γ - 1)) / (γ - 1) = -(phi 2 - 0) / (K * γ * θ₀ ^ γ) ∧
        ((1 : ℝ) ^ (γ - 1) - (3 : ℝ) ^ (γ - 1)) / (γ - 1) = -(phi 1 - 0) / (K * γ * θ₀ ^ γ)) ∧
      ((arithMean (p 2) (p 1) - arithMean (p 3) (p 2)) / dx +
        (Real.logarithmicMean 2 1 * jump (phi 2) (phi 1) +
          Real.logarithmicMean 3 2 * jump (phi 3) (phi 2)) / (2 * dx) ≠ 0) ∧
      (∀ f ∈ ({ecFlux1D K γ fRho, tecFlux1D K γ fRho, etecFlux1D K γ} : Set _),
        fvSourceRHSTheta1D f (fun a b x y ↦ -rhoLog a b * jump x y) dx
          (u 3) (u 2) (u 1) (phi 3) (phi 2) (phi 1) 1 ≠ 0) := by
  dsimp only
  let p : ℝ → ℝ := fun ρ ↦ K * (ρ * θ₀) ^ γ
  let u : ℝ → Fin 3 → ℝ := fun ρ ↦ ![ρ, 0, ρ * θ₀]
  let phi : ℝ → ℝ := fun ρ ↦ -(K * γ * θ₀ ^ γ / (γ - 1)) * (ρ ^ (γ - 1) - (3 : ℝ) ^ (γ - 1))
  change (u 3 ∈ admissibleSet1D ∧ u 2 ∈ admissibleSet1D ∧ u 1 ∈ admissibleSet1D) ∧ _
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hθγ0 : θ₀ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hθ₀ γ).ne'
  have hK0 : K ≠ 0 := hK.ne'
  have hBal : ∀ ρ : ℝ,
      (ρ ^ (γ - 1) - (3 : ℝ) ^ (γ - 1)) / (γ - 1) = -(phi ρ - 0) / (K * γ * θ₀ ^ γ) :=
    fun ρ ↦ by dsimp [phi]; field_simp; ring
  have h21 := isentropic_stolarskyDiffMean_jump_phi_eq_neg_jump_pressure (ρ₀ := 3) (phi₀ := 0)
    hγ hK hθ₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) (hBal 2) (hBal 1)
  have h32 := isentropic_stolarskyDiffMean_jump_phi_eq_neg_jump_pressure (ρ₀ := 3) (phi₀ := 0)
    hγ hK hθ₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2) (hBal 3) (hBal 2)
  dsimp only at h21 h32
  change Real.stolarskyDiffMean γ 2 1 * jump (phi 2) (phi 1) = -jump (p 2) (p 1) at h21
  change Real.stolarskyDiffMean γ 3 2 * jump (phi 3) (phi 2) = -jump (p 3) (p 2) at h32
  have hJumpPos : ∀ a b : ℝ, 0 ≤ b → b < a → 0 < jump (phi a) (phi b) := fun a b hb hab ↦ by
    have hpow : b ^ (γ - 1) < a ^ (γ - 1) := Real.rpow_lt_rpow hb hab (by linarith)
    have hcoef : 0 < K * γ * θ₀ ^ γ / (γ - 1) := by positivity
    simp only [phi, jump_apply]; nlinarith
  have hj21 := hJumpPos 2 1 (by norm_num) (by norm_num)
  have hj32 := hJumpPos 3 2 (by norm_num) (by norm_num)
  have hm21 : Real.logarithmicMean 2 1 < Real.stolarskyDiffMean γ 2 1 :=
    Real.logarithmicMean_lt_stolarskyDiffMean hγ (by norm_num) (by norm_num) (by norm_num)
  have hm32 : Real.logarithmicMean 3 2 < Real.stolarskyDiffMean γ 3 2 :=
    Real.logarithmicMean_lt_stolarskyDiffMean hγ (by norm_num) (by norm_num) (by norm_num)
  have hResLt : (arithMean (p 2) (p 1) - arithMean (p 3) (p 2)) / dx +
      (Real.logarithmicMean 2 1 * jump (phi 2) (phi 1) +
        Real.logarithmicMean 3 2 * jump (phi 3) (phi 2)) / (2 * dx) < 0 := by
    have hEq : (arithMean (p 2) (p 1) - arithMean (p 3) (p 2)) / dx +
        (Real.logarithmicMean 2 1 * jump (phi 2) (phi 1) +
          Real.logarithmicMean 3 2 * jump (phi 3) (phi 2)) / (2 * dx) =
        ((Real.logarithmicMean 2 1 - Real.stolarskyDiffMean γ 2 1) * jump (phi 2) (phi 1) +
          (Real.logarithmicMean 3 2 - Real.stolarskyDiffMean γ 3 2) * jump (phi 3) (phi 2)) /
          (2 * dx) := by
      have hArith : arithMean (p 2) (p 1) - arithMean (p 3) (p 2) =
          (jump (p 2) (p 1) + jump (p 3) (p 2)) / 2 := by
        simp only [arithMean_apply, jump_apply]; ring
      rw [hArith, show jump (p 2) (p 1) = -(Real.stolarskyDiffMean γ 2 1 * jump (phi 2) (phi 1))
          by linarith [h21],
        show jump (p 3) (p 2) = -(Real.stolarskyDiffMean γ 3 2 * jump (phi 3) (phi 2))
          by linarith [h32]]
      have hdx0 : dx ≠ 0 := hdx.ne'
      field_simp; ring
    rw [hEq, div_neg_iff]
    refine Or.inr ⟨?_, by positivity⟩
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hm21) hj21,
      mul_neg_of_neg_of_pos (sub_neg.mpr hm32) hj32]
  have huAdm : ∀ ρ : ℝ, 0 < ρ → u ρ ∈ admissibleSet1D := fun ρ hρ ↦
    ⟨by simpa [u] using hρ, by simpa [u] using mul_pos hρ hθ₀⟩
  have hRes : (arithMean (pressureTheta1D K γ (u 2)) (pressureTheta1D K γ (u 1)) -
        arithMean (pressureTheta1D K γ (u 3)) (pressureTheta1D K γ (u 2))) / dx +
      (Real.logarithmicMean ((u 2) 0) ((u 1) 0) * jump (phi 2) (phi 1) +
        Real.logarithmicMean ((u 3) 0) ((u 2) 0) * jump (phi 3) (phi 2)) / (2 * dx) ≠ 0 := by
    simpa only [u, pressureTheta1D_apply, Matrix.cons_val_zero, Matrix.cons_val] using hResLt.ne
  exact ⟨⟨huAdm 3 (by norm_num), huAdm 2 (by norm_num), huAdm 1 (by norm_num)⟩,
    ⟨hBal 3, hBal 2, hBal 1⟩, hResLt.ne,
    at_rest_fluxes_rhs_ne_zero K γ dx _ (u 3) (u 2) (u 1) (phi 3) (phi 2) (phi 1)
      rfl rfl rfl hRes⟩

/-- Separation witness for Table 3 (`\label{summary_stolarsky_fluxes}`, `section3.tex:312`): for all
`0 < p₀`, `0 < R`, `0 < T`, `0 < K`, `1 < γ`, and `0 < dx`, the isothermal rest profile
`(φ_L, φ_C, φ_R) = (-R T log 4, -R T log 2, 0)` has strictly positive (nonzero) momentum residual
under `⦃ρ⦄_γ ⟦φ⟧`. -/
theorem table3_stolarsky_source_not_wb_isothermal
    {p₀ R T K γ dx : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T)
    (hK : 0 < K) (hγ : 1 < γ) (hdx : 0 < dx) :
    let phiL : ℝ := -(R * T) * Real.log 4
    let phiC : ℝ := -(R * T) * Real.log 2
    let phiR : ℝ := 0
    let p : ℝ → ℝ := fun phi ↦ p₀ * Real.exp (-phi / (R * T))
    let ρ : ℝ → ℝ := fun phi ↦ (p₀ / (R * T)) * Real.exp (-phi / (R * T))
    let u : ℝ → Fin 3 → ℝ := fun phi ↦ ![ρ phi, 0, (p phi / K) ^ (1 / γ)]
    let rhoStol := fun a b : Fin 3 → ℝ ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let fRho := fun a b ↦ rhoStol a b * arithMean (velocity1D a) (velocity1D b)
    (u phiL ∈ admissibleSet1D ∧ u phiC ∈ admissibleSet1D ∧ u phiR ∈ admissibleSet1D) ∧
      (pressureTheta1D K γ (u phiL) = p phiL ∧
        pressureTheta1D K γ (u phiC) = p phiC ∧ pressureTheta1D K γ (u phiR) = p phiR) ∧
      ((arithMean (p phiC) (p phiR) - arithMean (p phiL) (p phiC)) / dx +
        (Real.stolarskyDiffMean γ (ρ phiC) (ρ phiR) * jump phiC phiR +
          Real.stolarskyDiffMean γ (ρ phiL) (ρ phiC) * jump phiL phiC) / (2 * dx) ≠ 0) ∧
      (∀ f ∈ ({ecFlux1D K γ fRho, tecFlux1D K γ fRho, etecFlux1D K γ} : Set _),
        fvSourceRHSTheta1D f (fun a b x y ↦ -rhoStol a b * jump x y)
          dx (u phiL) (u phiC) (u phiR) phiL phiC phiR 1 ≠ 0) := by
  dsimp only
  let phiL : ℝ := -(R * T) * Real.log 4
  let phiC : ℝ := -(R * T) * Real.log 2
  let phiR : ℝ := 0
  let p : ℝ → ℝ := fun phi ↦ p₀ * Real.exp (-phi / (R * T))
  let ρ : ℝ → ℝ := fun phi ↦ (p₀ / (R * T)) * Real.exp (-phi / (R * T))
  let u : ℝ → Fin 3 → ℝ := fun phi ↦ ![ρ phi, 0, (p phi / K) ^ (1 / γ)]
  change (u phiL ∈ admissibleSet1D ∧ u phiC ∈ admissibleSet1D ∧ u phiR ∈ admissibleSet1D) ∧ _
  have hRT : 0 < R * T := mul_pos hR hT
  have hc : 0 < p₀ / (R * T) := div_pos hp₀ hRT
  have hρPos : ∀ phi : ℝ, 0 < ρ phi := fun phi ↦ mul_pos hc (Real.exp_pos _)
  have huAdm : ∀ phi : ℝ, u phi ∈ admissibleSet1D := fun phi ↦
    ⟨hρPos phi, Real.rpow_pos_of_pos (div_pos (mul_pos hp₀ (Real.exp_pos _)) hK) _⟩
  have hpEq : ∀ phi : ℝ, pressureTheta1D K γ (u phi) = p phi := fun phi ↦ by
    have hpos : 0 < p phi / K := div_pos (mul_pos hp₀ (Real.exp_pos _)) hK
    rw [pressureTheta1D_apply, show (u phi) 2 = (p phi / K) ^ (1 / γ) from rfl,
      ← Real.rpow_mul hpos.le, one_div_mul_cancel (by linarith : γ ≠ 0), Real.rpow_one,
      mul_div_cancel₀ _ hK.ne']
  have hexpL : Real.exp (-phiL / (R * T)) = 4 := by
    rw [show -phiL / (R * T) = Real.log 4 by dsimp [phiL]; field_simp [hR.ne', hT.ne'],
      Real.exp_log (by norm_num)]
  have hexpC : Real.exp (-phiC / (R * T)) = 2 := by
    rw [show -phiC / (R * T) = Real.log 2 by dsimp [phiC]; field_simp [hR.ne', hT.ne'],
      Real.exp_log (by norm_num)]
  have hρL : ρ phiL = 4 * (p₀ / (R * T)) := by dsimp [ρ]; rw [hexpL]; ring
  have hρC : ρ phiC = 2 * (p₀ / (R * T)) := by dsimp [ρ]; rw [hexpC]; ring
  have hρR : ρ phiR = p₀ / (R * T) := by simp [ρ, phiR]
  have hjCR : 0 < jump phiC phiR := by
    simp only [jump_apply, phiC, phiR]
    nlinarith [Real.log_pos one_lt_two]
  have hjLC : 0 < jump phiL phiC := by
    simp only [jump_apply, phiL, phiC]
    nlinarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4)]
  have hmCR := Real.logarithmicMean_lt_stolarskyDiffMean hγ (hρPos phiC).le (hρPos phiR).le
    (by rw [hρC, hρR]; linarith)
  have hmLC := Real.logarithmicMean_lt_stolarskyDiffMean hγ (hρPos phiL).le (hρPos phiC).le
    (by rw [hρL, hρC]; linarith)
  have hIsoCR := isothermal_logMean_jump_phi_eq_neg_jump_pressure hp₀ hR hT phiC phiR
  have hIsoLC := isothermal_logMean_jump_phi_eq_neg_jump_pressure hp₀ hR hT phiL phiC
  dsimp only at hIsoCR hIsoLC
  change Real.logarithmicMean (ρ phiC) (ρ phiR) * jump phiC phiR = -jump (p phiC) (p phiR) at hIsoCR
  change Real.logarithmicMean (ρ phiL) (ρ phiC) * jump phiL phiC = -jump (p phiL) (p phiC) at hIsoLC
  have hResPos : 0 < (arithMean (p phiC) (p phiR) - arithMean (p phiL) (p phiC)) / dx +
      (Real.stolarskyDiffMean γ (ρ phiC) (ρ phiR) * jump phiC phiR +
        Real.stolarskyDiffMean γ (ρ phiL) (ρ phiC) * jump phiL phiC) / (2 * dx) := by
    have hEq : (arithMean (p phiC) (p phiR) - arithMean (p phiL) (p phiC)) / dx +
        (Real.stolarskyDiffMean γ (ρ phiC) (ρ phiR) * jump phiC phiR +
          Real.stolarskyDiffMean γ (ρ phiL) (ρ phiC) * jump phiL phiC) / (2 * dx) =
        ((Real.stolarskyDiffMean γ (ρ phiC) (ρ phiR) - Real.logarithmicMean (ρ phiC) (ρ phiR)) *
            jump phiC phiR +
          (Real.stolarskyDiffMean γ (ρ phiL) (ρ phiC) - Real.logarithmicMean (ρ phiL) (ρ phiC)) *
            jump phiL phiC) / (2 * dx) := by
      have hArith : arithMean (p phiC) (p phiR) - arithMean (p phiL) (p phiC) =
          (jump (p phiC) (p phiR) + jump (p phiL) (p phiC)) / 2 := by
        simp only [arithMean_apply, jump_apply]; ring
      rw [hArith, show jump (p phiC) (p phiR) =
          -(Real.logarithmicMean (ρ phiC) (ρ phiR) * jump phiC phiR) by linarith [hIsoCR],
        show jump (p phiL) (p phiC) =
          -(Real.logarithmicMean (ρ phiL) (ρ phiC) * jump phiL phiC) by linarith [hIsoLC]]
      have hdx0 : dx ≠ 0 := hdx.ne'
      field_simp; ring
    rw [hEq]
    exact div_pos (add_pos (mul_pos (sub_pos.mpr hmCR) hjCR) (mul_pos (sub_pos.mpr hmLC) hjLC))
      (by positivity)
  have hRes :
      (arithMean (pressureTheta1D K γ (u phiC)) (pressureTheta1D K γ (u phiR)) -
          arithMean (pressureTheta1D K γ (u phiL)) (pressureTheta1D K γ (u phiC))) / dx +
        (Real.stolarskyDiffMean γ ((u phiC) 0) ((u phiR) 0) * jump phiC phiR +
          Real.stolarskyDiffMean γ ((u phiL) 0) ((u phiC) 0) * jump phiL phiC) / (2 * dx) ≠ 0 := by
    rw [hpEq phiL, hpEq phiC, hpEq phiR]; exact hResPos.ne'
  refine ⟨⟨huAdm phiL, huAdm phiC, huAdm phiR⟩, ⟨hpEq phiL, hpEq phiC, hpEq phiR⟩,
    hResPos.ne', at_rest_fluxes_rhs_ne_zero K γ dx _ (u phiL) (u phiC) (u phiR)
      phiL phiC phiR rfl rfl rfl hRes⟩

/-- Separation witness for ETEC in Tables 2 & 3 (`section3.tex:291-292, 310-311`): for all
`0 < K`, `1 < γ`, and `0 < dx`, `etecFlux1D K γ` violates `f^{num}_ρ = ⦃ρ⦄_{log} ⦃v⦄` and
`⦃ρ⦄_γ ⦃v⦄`, and on a 3-cell periodic grid with constant velocity (`v_i = 1`, zero pressure work)
it produces strictly nonzero periodic KPEP and TEC total-energy rates, ruling out any conservative
KPEP numerical flux `H^{kp}` or conservative total-energy numerical flux `H^{tec}`. -/
theorem etec_not_kpep_with_geopotential_witness
    {K γ dx : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hdx : 0 < dx) :
    let fETEC := etecFlux1D K γ
    let u : Fin 3 → Fin 3 → ℝ := ![![1, 1, 1], ![2, 2, 32], ![2, 2, 32]]
    let phi : Fin 3 → ℝ := ![0, 1, 2]
    let rhoLog := fun a b : Fin 3 → ℝ ↦ Real.logarithmicMean (a 0) (b 0)
    let rhoStol := fun a b : Fin 3 → ℝ ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    (∀ i : Fin 3, u i ∈ admissibleSet1D) ∧
      (fETEC (u 0) (u 1) 0 ≠
          rhoLog (u 0) (u 1) * arithMean (velocity1D (u 0)) (velocity1D (u 1)) ∧
        fETEC (u 0) (u 1) 0 ≠
          rhoStol (u 0) (u 1) * arithMean (velocity1D (u 0)) (velocity1D (u 1))) ∧
      (∀ rhoMean ∈ ({rhoLog, rhoStol} : Set _),
        let rhs : Fin 3 → Fin 3 → ℝ := fun i ↦
          fvSourceRHSTheta1D fETEC (fun a b x y ↦ -rhoMean a b * jump x y) dx
            (u (i - 1)) (u i) (u (i + 1)) (phi (i - 1)) (phi i) (phi (i + 1))
        (∑ i : Fin 3,
          pressureTheta1D K γ (u i) *
            (arithMean (velocity1D (u i)) (velocity1D (u (i + 1))) -
              arithMean (velocity1D (u (i - 1))) (velocity1D (u i))) = 0) ∧
        (∑ i : Fin 3,
          dx *
            (velocity1D (u i) * rhs i 1 - (1 / 2 : ℝ) * (velocity1D (u i)) ^ 2 * rhs i 0 +
              phi i * rhs i 0)) ≠ 0 ∧
        (¬ ∃ Hkp : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ, ∀ i : Fin 3,
          velocity1D (u i) * rhs i 1 - (1 / 2 : ℝ) * (velocity1D (u i)) ^ 2 * rhs i 0 +
              phi i * rhs i 0 =
            -(Hkp (u i) (u (i + 1)) (phi i) (phi (i + 1)) -
                Hkp (u (i - 1)) (u i) (phi (i - 1)) (phi i)) / dx +
              pressureTheta1D K γ (u i) *
                (arithMean (velocity1D (u i)) (velocity1D (u (i + 1))) -
                  arithMean (velocity1D (u (i - 1))) (velocity1D (u i))) / dx) ∧
        (∑ i : Fin 3, dx * (entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0)) ≠ 0 ∧
        (¬ ∃ Htec : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ, ∀ i : Fin 3,
          entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0 =
            -(Htec (u i) (u (i + 1)) (phi i) (phi (i + 1)) -
                Htec (u (i - 1)) (u i) (phi (i - 1)) (phi i)) / dx)) := by
  dsimp only
  let _ := hK
  let fETEC := etecFlux1D K γ
  let u : Fin 3 → Fin 3 → ℝ := ![![1, 1, 1], ![2, 2, 32], ![2, 2, 32]]
  let phi : Fin 3 → ℝ := ![0, 1, 2]
  have huAdm : ∀ i : Fin 3, u i ∈ admissibleSet1D := fun i ↦ by
    fin_cases i <;> exact ⟨by norm_num [u], by norm_num [u]⟩
  have hv : ∀ i : Fin 3, velocity1D (u i) = 1 := fun i ↦ by
    fin_cases i <;> simp [velocity1D_apply, u]
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog132 : Real.logarithmicMean 1 32 = 31 / (5 * Real.log 2) := by
    rw [Real.logarithmicMean_of_pos_ne zero_lt_one (by norm_num) (by norm_num),
      Real.log_one, show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog116 : Real.logarithmicMean 1 (1 / 16) = 15 / (64 * Real.log 2) := by
    rw [Real.logarithmicMean_of_pos_ne zero_lt_one (by norm_num) (by norm_num),
      Real.log_one, one_div, Real.log_inv,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num; ring
  have hf01Eq : fETEC (u 0) (u 1) 0 =
      Real.stolarskyDiffMean γ 1 32 * (15 / (64 * Real.log 2)) := by
    simp only [fETEC, etecFlux1D_zero, u, Matrix.cons_val_zero, Matrix.cons_val]
    rw [show velocity1D ![1, 1, 1] = 1 from hv 0,
      show velocity1D ![2, 2, 32] = 1 from hv 1, arithMean_self, mul_one]
    norm_num [hlog116]
  have hTwoLt : (2 : ℝ) < fETEC (u 0) (u 1) 0 := by
    have hstol32 : 31 / (5 * Real.log 2) < Real.stolarskyDiffMean γ 1 32 := by
      rw [← hlog132]
      exact Real.logarithmicMean_lt_stolarskyDiffMean hγ zero_le_one (by norm_num) (by norm_num)
    have hMul : (31 / (5 * Real.log 2)) * (15 / (64 * Real.log 2)) < fETEC (u 0) (u 1) 0 := by
      rw [hf01Eq]; exact mul_lt_mul_of_pos_right hstol32 (by positivity)
    have hsq : (Real.log 2) ^ 2 < 9 / 16 := by nlinarith [log_two_lt_three_fourths]
    have hBound : (2 : ℝ) < (31 / (5 * Real.log 2)) * (15 / (64 * Real.log 2)) := by
      rw [show (31 / (5 * Real.log 2)) * (15 / (64 * Real.log 2)) =
          93 / (64 * (Real.log 2) ^ 2) by ring, lt_div_iff₀ (by positivity)]
      nlinarith
    exact hBound.trans hMul
  have hStolLtTwo : Real.stolarskyDiffMean γ ((u 0) 0) ((u 1) 0) < 2 := by
    change Real.stolarskyDiffMean γ 1 2 < 2
    exact (Real.stolarskyDiffMean_lt_max hγ zero_le_one (by norm_num) (by norm_num)).trans_eq
      (by norm_num)
  have hLogLtTwo : Real.logarithmicMean ((u 0) 0) ((u 1) 0) < 2 := by
    change Real.logarithmicMean 1 2 < 2
    exact (Real.logarithmicMean_lt_stolarskyDiffMean hγ zero_le_one (by norm_num)
      (by norm_num)).trans hStolLtTwo
  have hf12Eq : fETEC (u 1) (u 2) 0 = 2 := by
    simp only [fETEC, etecFlux1D_zero, u, Matrix.cons_val_zero, Matrix.cons_val]
    rw [show velocity1D ![2, 2, 32] = 1 from hv 1, arithMean_self, mul_one,
      Real.stolarskyDiffMean_self hγ (by norm_num), Real.logarithmicMean_self (by norm_num)]
    norm_num
  have hf20Eq : fETEC (u 2) (u 0) 0 = fETEC (u 0) (u 1) 0 := by
    simp only [fETEC, etecFlux1D_zero, u, Matrix.cons_val_zero, Matrix.cons_val]
    rw [Real.stolarskyDiffMean_comm γ 32 1, arithMean_comm (velocity1D ![2, 2, 32]),
      Real.logarithmicMean_comm (2 / 32) (1 / 1)]
  have hf20Two : fETEC (u 2) (u 0) 2 = fETEC (u 0) (u 1) 2 := by
    simp only [fETEC, etecFlux1D_two, u, Matrix.cons_val]
    rw [Real.stolarskyDiffMean_comm γ 32 1, arithMean_comm (velocity1D ![2, 2, 32])]
  have hv01 : arithMean (velocity1D (u 0)) (velocity1D (u 1)) = 1 := by
    rw [hv 0, hv 1, arithMean_self]
  refine ⟨huAdm, ⟨by rw [hv01, mul_one]; exact (hLogLtTwo.trans hTwoLt).ne',
    by rw [hv01, mul_one]; exact (hStolLtTwo.trans hTwoLt).ne'⟩, fun rhoMean hmem ↦ ?_⟩
  let rhs : Fin 3 → Fin 3 → ℝ := fun i ↦
    fvSourceRHSTheta1D fETEC (fun a b x y ↦ -rhoMean a b * jump x y) dx
      (u (i - 1)) (u i) (u (i + 1)) (phi (i - 1)) (phi i) (phi (i + 1))
  have hr12 : rhoMean (u 1) (u 2) = 2 := by
    rcases hmem with rfl | rfl
    · simp [u]
    · simp [u, Real.stolarskyDiffMean_self hγ (by norm_num : (0 : ℝ) ≤ 2)]
  have hr20 : rhoMean (u 2) (u 0) = rhoMean (u 0) (u 1) := by
    rcases hmem with rfl | rfl
    · simp [u, Real.logarithmicMean_comm]
    · simp [u, Real.stolarskyDiffMean_comm]
  have hrLt : rhoMean (u 0) (u 1) < fETEC (u 0) (u 1) 0 :=
    hmem.elim (fun h ↦ h ▸ hLogLtTwo.trans hTwoLt) (fun h ↦ h ▸ hStolLtTwo.trans hTwoLt)
  have hPW : ∑ i : Fin 3, pressureTheta1D K γ (u i) *
      (arithMean (velocity1D (u i)) (velocity1D (u (i + 1))) -
        arithMean (velocity1D (u (i - 1))) (velocity1D (u i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hv i, hv (i + 1), hv (i - 1), arithMean_self, sub_self, mul_zero]
  have hdx0 : dx ≠ 0 := hdx.ne'
  have hKpepSum : ∑ i : Fin 3, dx * (velocity1D (u i) * rhs i 1 -
      (1 / 2 : ℝ) * (velocity1D (u i)) ^ 2 * rhs i 0 + phi i * rhs i 0) =
      -(fETEC (u 0) (u 1) 0 - rhoMean (u 0) (u 1)) := by
    rw [Fin.sum_univ_three]
    simp only [rhs, hv 0, hv 1, hv 2, fvSourceRHSTheta1D_zero, fvSourceRHSTheta1D_one,
      show (0 - 1 : Fin 3) = 2 by decide, show (0 + 1 : Fin 3) = 1 by decide,
      show (1 - 1 : Fin 3) = 0 by decide, show (1 + 1 : Fin 3) = 2 by decide,
      show (2 - 1 : Fin 3) = 1 by decide, show (2 + 1 : Fin 3) = 0 by decide,
      jump_apply, hf12Eq, hf20Eq, hr12, hr20, phi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp; ring
  have hKpepNe : ∑ i : Fin 3, dx * (velocity1D (u i) * rhs i 1 -
      (1 / 2 : ℝ) * (velocity1D (u i)) ^ 2 * rhs i 0 + phi i * rhs i 0) ≠ 0 := by
    rw [hKpepSum]; linarith
  have hNoHkp : ¬ ∃ Hkp : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ, ∀ i : Fin 3,
      velocity1D (u i) * rhs i 1 - (1 / 2 : ℝ) * (velocity1D (u i)) ^ 2 * rhs i 0 +
          phi i * rhs i 0 =
        -(Hkp (u i) (u (i + 1)) (phi i) (phi (i + 1)) -
            Hkp (u (i - 1)) (u i) (phi (i - 1)) (phi i)) / dx +
          pressureTheta1D K γ (u i) * (arithMean (velocity1D (u i)) (velocity1D (u (i + 1))) -
            arithMean (velocity1D (u (i - 1))) (velocity1D (u i))) / dx := by
    rintro ⟨Hkp, hHkp⟩
    refine hKpepNe (sum_periodic_conservative_rate dx hdx _ Hkp u phi fun i ↦ ?_)
    have hi := hHkp i
    rw [hv i, hv (i + 1), hv (i - 1), arithMean_self, sub_self, mul_zero, zero_div, add_zero] at hi
    simpa only [hv i] using hi
  have hTecSum :
      ∑ i : Fin 3, dx * (entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0) =
        -(fETEC (u 0) (u 1) 0 - rhoMean (u 0) (u 1)) := by
    rw [Fin.sum_univ_three]
    simp only [rhs, dotProduct, Fin.sum_univ_three, entropyVarEnergyTheta1D_zero,
      entropyVarEnergyTheta1D_one, entropyVarEnergyTheta1D_two, fvSourceRHSTheta1D_zero,
      fvSourceRHSTheta1D_one, fvSourceRHSTheta1D_two,
      show (0 - 1 : Fin 3) = 2 by decide, show (0 + 1 : Fin 3) = 1 by decide,
      show (1 - 1 : Fin 3) = 0 by decide, show (1 + 1 : Fin 3) = 2 by decide,
      show (2 - 1 : Fin 3) = 1 by decide, show (2 + 1 : Fin 3) = 0 by decide,
      jump_apply, hf12Eq, hf20Eq, hf20Two, hr12, hr20]
    rw [show (u 0 1) ^ 2 / (u 0 0) ^ 2 = 1 by simp [u],
      show (u 1 1) ^ 2 / (u 1 0) ^ 2 = 1 by simp [u],
      show (u 2 1) ^ 2 / (u 2 0) ^ 2 = 1 by simp [u],
      hv 0, hv 1, hv 2, show (u 2 2) ^ (γ - 1) = (u 1 2) ^ (γ - 1) by simp [u]]
    simp only [phi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; ring
  have hTecNe :
      ∑ i : Fin 3, dx * (entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0) ≠ 0 := by
    rw [hTecSum]; linarith
  have hNoHtec :
      ¬ ∃ Htec : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ, ∀ i : Fin 3,
        entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0 =
          -(Htec (u i) (u (i + 1)) (phi i) (phi (i + 1)) -
              Htec (u (i - 1)) (u i) (phi (i - 1)) (phi i)) / dx := by
    rintro ⟨Htec, hHtec⟩
    exact hTecNe (sum_periodic_conservative_rate dx hdx _ Htec u phi hHtec)
  exact ⟨hPW, hKpepNe, hNoHkp, hTecNe, hNoHtec⟩

/-- Separation witness for EC in Tables 2 & 3 (`section3.tex:292, 311`): for all `0 < K`,
`1 < γ`, and `0 < dx`, `ecFlux1D K γ` with `⦃ρ⦄_{log} ⦃v⦄` or `⦃ρ⦄_γ ⦃v⦄` satisfies `IsECFlux`,
yet violates `IsTECFlux K γ` and produces a strictly positive (nonzero) periodic total-energy rate
on a 3-cell periodic grid, ruling out any conservative total-energy numerical flux `H^{tec}`. -/
theorem ec_not_tec_with_geopotential_witness
    {K γ dx : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hdx : 0 < dx) :
    let u : Fin 3 → Fin 3 → ℝ := ![![1, 1, 1], ![2, 2, 4], ![1, 1, 4]]
    let phi : Fin 3 → ℝ := ![0, 1, 2]
    let rhoLog := fun a b : Fin 3 → ℝ ↦ Real.logarithmicMean (a 0) (b 0)
    let rhoStol := fun a b : Fin 3 → ℝ ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    (∀ i : Fin 3, u i ∈ admissibleSet1D) ∧
      (∀ rhoMean ∈ ({rhoLog, rhoStol} : Set _),
        let fEC := ecFlux1D K γ (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b))
        let rhs : Fin 3 → Fin 3 → ℝ := fun i ↦
          fvSourceRHSTheta1D fEC (fun a b x y ↦ -rhoMean a b * jump x y) dx
            (u (i - 1)) (u i) (u (i + 1)) (phi (i - 1)) (phi i) (phi (i + 1))
        IsECFlux fEC ∧
          ((entropyVarEnergyTheta1D K γ (u 1) - entropyVarEnergyTheta1D K γ (u 0)) ⬝ᵥ
              fEC (u 0) (u 1) ≠
            fluxPotentialEnergyTheta1D K γ (u 1) - fluxPotentialEnergyTheta1D K γ (u 0) ∧
            ¬ IsTECFlux K γ fEC) ∧
          (∑ i : Fin 3, dx * (entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0)) ≠ 0 ∧
          (¬ ∃ Htec : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ, ∀ i : Fin 3,
            entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0 =
              -(Htec (u i) (u (i + 1)) (phi i) (phi (i + 1)) -
                  Htec (u (i - 1)) (u i) (phi (i - 1)) (phi i)) / dx)) := by
  dsimp only
  let u : Fin 3 → Fin 3 → ℝ := ![![1, 1, 1], ![2, 2, 4], ![1, 1, 4]]
  let phi : Fin 3 → ℝ := ![0, 1, 2]
  have huAdm : ∀ i : Fin 3, u i ∈ admissibleSet1D := fun i ↦ by
    fin_cases i <;> exact ⟨by norm_num [u], by norm_num [u]⟩
  have hv : ∀ i : Fin 3, velocity1D (u i) = 1 := fun i ↦ by
    fin_cases i <;> simp [velocity1D_apply, u]
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog12 : Real.logarithmicMean 1 2 = 1 / Real.log 2 := by
    rw [Real.logarithmicMean_of_pos_ne zero_lt_one zero_lt_two (by norm_num), Real.log_one]; ring
  have hlog14 : Real.logarithmicMean (1 / 4) 1 = 3 / (8 * Real.log 2) := by
    rw [Real.logarithmicMean_of_pos_ne (by norm_num) zero_lt_one (by norm_num),
      Real.log_one, one_div, Real.log_inv,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num; ring
  have hWeightPos : 0 < γ / (γ - 1) * K * ((4 : ℝ) ^ (γ - 1) - 1) := by
    have hpow : (1 : ℝ) < (4 : ℝ) ^ (γ - 1) := by
      simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 4)
        (by linarith : 0 < γ - 1)
    exact mul_pos (mul_pos (div_pos (by linarith) (by linarith)) hK) (sub_pos.mpr hpow)
  have hStol14Eq :
      Real.stolarskyDiffMean γ 1 4 * ((4 : ℝ) ^ (γ - 1) - 1) =
        ((γ - 1) / γ) * ((4 : ℝ) ^ γ - 1) := by
    have hRaw := Real.stolarskyDiffMean_mul_sub_rpow hγ zero_le_one (by norm_num : (0 : ℝ) ≤ 4)
    rw [Real.one_rpow, Real.one_rpow] at hRaw; linarith
  have hStol12Lt14 :
      Real.stolarskyDiffMean γ 1 2 * (2 * Real.log 2) < Real.stolarskyDiffMean γ 1 4 := by
    let x : ℝ := (2 : ℝ) ^ (γ - 1)
    have hxGt : 1 < x := by simpa [x] using Real.one_lt_rpow one_lt_two (by linarith : 0 < γ - 1)
    have h2γ1 : (2 : ℝ) ^ (γ - 1) = x := rfl
    have h2γ : (2 : ℝ) ^ γ = 2 * x := by
      simpa [x, sub_add_cancel, mul_comm] using
        Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) (γ - 1)
    have h4γ1 : (4 : ℝ) ^ (γ - 1) = x ^ 2 := by
      rw [show (4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have h4γ : (4 : ℝ) ^ γ = (2 * x) ^ 2 := by
      calc (4 : ℝ) ^ γ = (4 : ℝ) ^ ((γ - 1) + 1) := by rw [sub_add_cancel]
        _ = (4 : ℝ) ^ (γ - 1) * 4 := Real.rpow_add_one (by norm_num) (γ - 1)
        _ = (2 * x) ^ 2 := by rw [h4γ1]; ring
    have hx1 : 1 - x ≠ 0 := by linarith
    have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hxp : x + 1 ≠ 0 := by linarith
    have hs12 : Real.stolarskyDiffMean γ 1 2 = ((γ - 1) / γ) * ((2 * x - 1) / (x - 1)) := by
      rw [Real.stolarskyDiffMean_of_ne hγ zero_le_one (by norm_num) (by norm_num),
        Real.one_rpow, Real.one_rpow, h2γ, h2γ1]
      field_simp; ring
    have hs14 : Real.stolarskyDiffMean γ 1 4 =
        Real.stolarskyDiffMean γ 1 2 * ((2 * x + 1) / (x + 1)) := by
      rw [Real.stolarskyDiffMean_of_ne hγ zero_le_one (by norm_num) (by norm_num),
        Real.one_rpow, Real.one_rpow, h4γ, h4γ1, hs12]
      have hxm : x - 1 ≠ 0 := by linarith
      field_simp; ring
    have hRatio : 2 * Real.log 2 < (2 * x + 1) / (x + 1) := by
      have h32 : (3 : ℝ) / 2 < (2 * x + 1) / (x + 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
      linarith [log_two_lt_three_fourths]
    rw [hs14]
    exact mul_lt_mul_of_pos_left hRatio (Real.stolarskyDiffMean_pos hγ zero_lt_one zero_lt_two)
  refine ⟨huAdm, fun rhoMean hmem ↦ ?_⟩
  let fEC := ecFlux1D K γ (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b))
  let rhs : Fin 3 → Fin 3 → ℝ := fun i ↦
    fvSourceRHSTheta1D fEC (fun a b x y ↦ -rhoMean a b * jump x y) dx
      (u (i - 1)) (u i) (u (i + 1)) (phi (i - 1)) (phi i) (phi (i + 1))
  have hf01_2 : fEC (u 0) (u 1) 2 = rhoMean (u 0) (u 1) * (2 * Real.log 2) := by
    dsimp only [fEC]; rw [ecFlux1D_two]
    rw [hv 0, hv 1, arithMean_self, mul_one,
      show u 0 0 / u 0 2 = 1 by norm_num [u], show u 1 0 / u 1 2 = 1 / 2 by norm_num [u],
      logarithmicMean_one_half_eq, hlog12]
    field_simp
  have hf20_2 : fEC (u 2) (u 0) 2 = (8 / 3 : ℝ) * Real.log 2 := by
    have hr20 : rhoMean (u 2) (u 0) = 1 := by
      rcases hmem with rfl | rfl
      · simp [u]
      · simp [u, Real.stolarskyDiffMean_self hγ zero_le_one]
    dsimp only [fEC]; rw [ecFlux1D_two]
    rw [hr20, hv 2, hv 0, arithMean_self, mul_one,
      show u 2 0 / u 2 2 = 1 / 4 by norm_num [u], show u 0 0 / u 0 2 = 1 by norm_num [u], hlog14]
    field_simp
  have hf01LtStol : fEC (u 0) (u 1) 2 < Real.stolarskyDiffMean γ 1 4 := by
    rw [hf01_2]
    have hrLe : rhoMean (u 0) (u 1) ≤ Real.stolarskyDiffMean γ 1 2 := by
      rcases hmem with rfl | rfl
      · change Real.logarithmicMean 1 2 ≤ Real.stolarskyDiffMean γ 1 2
        exact Real.logarithmicMean_le_stolarskyDiffMean hγ zero_le_one (by norm_num)
      · simp [u]
    exact (mul_le_mul_of_nonneg_right hrLe (by positivity)).trans_lt hStol12Lt14
  have h20Lt01 : fEC (u 2) (u 0) 2 < fEC (u 0) (u 1) 2 := by
    have hrGe : 1 / Real.log 2 ≤ rhoMean (u 0) (u 1) := by
      rw [← hlog12]
      rcases hmem with rfl | rfl
      · simp [u]
      · change Real.logarithmicMean 1 2 ≤ Real.stolarskyDiffMean γ 1 2
        exact Real.logarithmicMean_le_stolarskyDiffMean hγ zero_le_one (by norm_num)
    have hTwoLe01 : (2 : ℝ) ≤ fEC (u 0) (u 1) 2 := by
      rw [hf01_2]
      calc (2 : ℝ) = (1 / Real.log 2) * (2 * Real.log 2) := by field_simp
        _ ≤ rhoMean (u 0) (u 1) * (2 * Real.log 2) :=
          mul_le_mul_of_nonneg_right hrGe (by positivity)
    exact (by rw [hf20_2]; linarith [log_two_lt_three_fourths] : fEC (u 2) (u 0) 2 < 2).trans_le
      hTwoLe01
  have hJumpDiff :
      (entropyVarEnergyTheta1D K γ (u 1) - entropyVarEnergyTheta1D K γ (u 0)) ⬝ᵥ fEC (u 0) (u 1) -
          (fluxPotentialEnergyTheta1D K γ (u 1) - fluxPotentialEnergyTheta1D K γ (u 0)) =
        (γ / (γ - 1) * K * ((4 : ℝ) ^ (γ - 1) - 1)) *
          (fEC (u 0) (u 1) 2 - Real.stolarskyDiffMean γ 1 4) := by
    have hγ0 : γ ≠ 0 := by linarith
    have hγ1 : γ - 1 ≠ 0 := by linarith
    have hPot : K * ((4 : ℝ) ^ γ - 1) =
        (γ / (γ - 1) * K * ((4 : ℝ) ^ (γ - 1) - 1)) * Real.stolarskyDiffMean γ 1 4 := by
      calc K * ((4 : ℝ) ^ γ - 1) =
            (γ / (γ - 1)) * K * (((γ - 1) / γ) * ((4 : ℝ) ^ γ - 1)) := by field_simp
        _ = (γ / (γ - 1)) * K * (Real.stolarskyDiffMean γ 1 4 * ((4 : ℝ) ^ (γ - 1) - 1)) := by
            rw [hStol14Eq]
        _ = (γ / (γ - 1) * K * ((4 : ℝ) ^ (γ - 1) - 1)) * Real.stolarskyDiffMean γ 1 4 := by ring
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, entropyVarEnergyTheta1D_zero,
      entropyVarEnergyTheta1D_one, entropyVarEnergyTheta1D_two, fluxPotentialEnergyTheta1D_apply,
      pressureTheta1D_apply]
    rw [show (u 0 1) ^ 2 / (u 0 0) ^ 2 = 1 by simp [u],
      show (u 1 1) ^ 2 / (u 1 0) ^ 2 = 1 by simp [u],
      hv 0, hv 1, show u 0 2 = 1 by rfl, show u 1 2 = 4 by rfl, Real.one_rpow, Real.one_rpow]
    linear_combination -hPot
  have hJumpNe :
      (entropyVarEnergyTheta1D K γ (u 1) - entropyVarEnergyTheta1D K γ (u 0)) ⬝ᵥ fEC (u 0) (u 1) ≠
        fluxPotentialEnergyTheta1D K γ (u 1) - fluxPotentialEnergyTheta1D K γ (u 0) := by
    rw [← sub_ne_zero, hJumpDiff]
    exact (mul_neg_of_pos_of_neg hWeightPos (sub_neg.mpr hf01LtStol)).ne
  have hNotTEC : ¬ IsTECFlux K γ fEC :=
    fun hT ↦ hJumpNe (entropyVar_jump_dot_local hT (huAdm 0) (huAdm 1))
  have hdx0 : dx ≠ 0 := hdx.ne'
  have hf0 : ∀ i j : Fin 3, fEC (u i) (u j) 0 = rhoMean (u i) (u j) := fun i j ↦ by
    dsimp only [fEC]; rw [ecFlux1D_zero, hv i, hv j, arithMean_self, mul_one]
  have huSq : ∀ i : Fin 3, (u i 1) ^ 2 / (u i 0) ^ 2 = 1 := fun i ↦ by fin_cases i <;> simp [u]
  have hPerSum :
      ∑ i : Fin 3, dx * (entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0) =
        (γ / (γ - 1) * K * ((4 : ℝ) ^ (γ - 1) - 1)) *
          (fEC (u 0) (u 1) 2 - fEC (u 2) (u 0) 2) := by
    rw [Fin.sum_univ_three]
    simp only [rhs, dotProduct, Fin.sum_univ_three, entropyVarEnergyTheta1D_zero,
      entropyVarEnergyTheta1D_one, entropyVarEnergyTheta1D_two, fvSourceRHSTheta1D_zero,
      fvSourceRHSTheta1D_one, fvSourceRHSTheta1D_two,
      show (0 - 1 : Fin 3) = 2 by decide, show (0 + 1 : Fin 3) = 1 by decide,
      show (1 - 1 : Fin 3) = 0 by decide, show (1 + 1 : Fin 3) = 2 by decide,
      show (2 - 1 : Fin 3) = 1 by decide, show (2 + 1 : Fin 3) = 0 by decide, jump_apply]
    rw [hf0 0 1, hf0 1 2, hf0 2 0, huSq 0, huSq 1, huSq 2, hv 0, hv 1, hv 2,
      show u 0 2 = 1 by rfl, show u 1 2 = 4 by rfl, show u 2 2 = 4 by rfl, Real.one_rpow]
    simp only [phi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; ring
  have hPerNe :
      ∑ i : Fin 3, dx * (entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0) ≠ 0 := by
    rw [hPerSum]; exact (mul_pos hWeightPos (sub_pos.mpr h20Lt01)).ne'
  have hNoHtec :
      ¬ ∃ Htec : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ, ∀ i : Fin 3,
        entropyVarEnergyTheta1D K γ (u i) ⬝ᵥ rhs i + phi i * rhs i 0 =
          -(Htec (u i) (u (i + 1)) (phi i) (phi (i + 1)) -
              Htec (u (i - 1)) (u i) (phi (i - 1)) (phi i)) / dx := by
    rintro ⟨Htec, hHtec⟩
    exact hPerNe (sum_periodic_conservative_rate dx hdx _ Htec u phi hHtec)
  exact ⟨ecFlux1D_isECFlux K γ _, ⟨hJumpNe, hNotTEC⟩, hPerNe, hNoHtec⟩

/-- Remark on Tables 2 & 3 (`section3.tex:277-278`): for all `0 < K`, `1 < γ`, `0 < θ₀`, and
`0 < dx`, in `(ρ, ρv, ρE)` with `pressureEnergy1D γ` on admissible states at rest for `(3, 2, 1)`
with constant potential temperature `θ = θ₀`, a KEP flux with `⦃ρ⦄_{log} ⦃v⦄` satisfies exact
`ρE + φρ` conservation yet fails `θ = θ₀` hydrostatic balance, whereas in `(ρ, ρv, ρθ)`
`tecFlux1D K γ` and `ecFlux1D K γ` satisfy `IsTECFlux` / `IsKEPFlux`. -/
theorem section3_remark_ec_energy_vs_rhotheta
    {K γ θ₀ dx : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hθ₀ : 0 < θ₀) (hdx : 0 < dx) :
    let u : ℝ → Fin 3 → ℝ := fun ρ ↦ ![ρ, 0, K * (ρ * θ₀) ^ γ / (γ - 1)]
    let phi : ℝ → ℝ := fun ρ ↦ -(K * γ * θ₀ ^ γ / (γ - 1)) * (ρ ^ (γ - 1) - (3 : ℝ) ^ (γ - 1))
    (u 3 ∈ admissibleSetEnergy1D γ ∧
      u 2 ∈ admissibleSetEnergy1D γ ∧
      u 1 ∈ admissibleSetEnergy1D γ ∧
      pressureEnergy1D γ (u 3) = K * (3 * θ₀) ^ γ ∧
      pressureEnergy1D γ (u 2) = K * (2 * θ₀) ^ γ ∧
      pressureEnergy1D γ (u 1) = K * (1 * θ₀) ^ γ ∧
      ((3 : ℝ) ^ (γ - 1) - (3 : ℝ) ^ (γ - 1)) / (γ - 1) = -(phi 3 - 0) / (K * γ * θ₀ ^ γ) ∧
      ((2 : ℝ) ^ (γ - 1) - (3 : ℝ) ^ (γ - 1)) / (γ - 1) = -(phi 2 - 0) / (K * γ * θ₀ ^ γ) ∧
      ((1 : ℝ) ^ (γ - 1) - (3 : ℝ) ^ (γ - 1)) / (γ - 1) = -(phi 1 - 0) / (K * γ * θ₀ ^ γ) ∧
      ∀ (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
        (∀ a b, fNum a b 0 =
          Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)) →
        (∀ a b, fNum a b 1 = arithMean (velocity1D a) (velocity1D b) * fNum a b 0 +
          arithMean (pressureEnergy1D γ a) (pressureEnergy1D γ b)) →
        let sMomLog := fun a b phiA phiB ↦ -Real.logarithmicMean (a 0) (b 0) * jump phiA phiB
        let sErgLog := fun a b phiA phiB ↦
          -(Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a)
            (velocity1D b)) * jump phiA phiB
        (∀ dx' uL uC uR phiL phiC phiR, 0 < dx' →
          let rhsC := fvSourceRHSEnergy1D fNum sMomLog sErgLog dx' uL uC uR phiL phiC phiR
          let H := energyVarTotalEnergyNumFlux1D fNum
          rhsC 2 + phiC * rhsC 0 = -(H uC uR phiC phiR - H uL uC phiL phiC) / dx') ∧
        fvSourceRHSEnergy1D fNum sMomLog sErgLog dx
          (u 3) (u 2) (u 1) (phi 3) (phi 2) (phi 1) ≠ 0) ∧
    (∀ fRho ∈
      ({fun a b ↦ Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b),
        fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)}
          : Set _),
      IsTECFlux K γ (tecFlux1D K γ fRho) ∧ IsKEPFlux K γ (tecFlux1D K γ fRho) ∧
        IsKEPFlux K γ (ecFlux1D K γ fRho)) := by
  dsimp only
  let u : ℝ → Fin 3 → ℝ := fun ρ ↦ ![ρ, 0, K * (ρ * θ₀) ^ γ / (γ - 1)]
  let phi : ℝ → ℝ := fun ρ ↦ -(K * γ * θ₀ ^ γ / (γ - 1)) * (ρ ^ (γ - 1) - (3 : ℝ) ^ (γ - 1))
  change (u 3 ∈ admissibleSetEnergy1D γ ∧ u 2 ∈ admissibleSetEnergy1D γ ∧
    u 1 ∈ admissibleSetEnergy1D γ ∧ _) ∧ _
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hθγ0 : θ₀ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hθ₀ γ).ne'
  have hK0 : K ≠ 0 := hK.ne'
  have hp : ∀ ρ : ℝ, pressureEnergy1D γ (u ρ) = K * (ρ * θ₀) ^ γ := fun ρ ↦ by
    simp only [u, pressureEnergy1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp; ring
  have hadm : ∀ ρ : ℝ, 0 < ρ → u ρ ∈ admissibleSetEnergy1D γ := fun ρ hρ ↦ by
    rw [mem_admissibleSetEnergy1D_iff]
    refine ⟨hρ, ?_⟩
    simpa only [pressureEnergy1D_apply] using show 0 < pressureEnergy1D γ (u ρ) by
      rw [hp ρ]; positivity
  have hBal : ∀ ρ : ℝ,
      (ρ ^ (γ - 1) - (3 : ℝ) ^ (γ - 1)) / (γ - 1) = -(phi ρ - 0) / (K * γ * θ₀ ^ γ) :=
    fun ρ ↦ by dsimp [phi]; field_simp; ring
  have hTab2 := table2_log_source_not_wb_isentropic hK hγ hθ₀ hdx
  dsimp only at hTab2
  refine ⟨⟨hadm 3 (by norm_num), hadm 2 (by norm_num), hadm 1 (by norm_num),
      hp 3, hp 2, hp 1, hBal 3, hBal 2, hBal 1, fun fNum hf0 hf1 ↦
        ⟨fun dx' uL uC uR phiL phiC phiR hdx' ↦
          fv_tec_with_geopotential_energy dx' _ fNum uL uC uR phiL phiC phiR hdx' hf0, ?_⟩⟩,
    fun fRho _ ↦ ⟨tecFlux1D_isTECFlux_local hγ _,
      fun _ _ _ _ ↦ by simp [tecFlux1D_one, tecFlux1D_zero, mul_comm],
      fun _ _ _ _ ↦ by simp [ecFlux1D_one, ecFlux1D_zero, mul_comm]⟩⟩
  suffices h1Ne : fvSourceRHSEnergy1D fNum
      (fun a b phiA phiB ↦ -Real.logarithmicMean (a 0) (b 0) * jump phiA phiB)
      (fun a b phiA phiB ↦
        -(Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)) *
          jump phiA phiB)
      dx (u 3) (u 2) (u 1) (phi 3) (phi 2) (phi 1) 1 ≠ 0 from fun hVec ↦ h1Ne (congr_fun hVec 1)
  have hv0 : ∀ ρ : ℝ, velocity1D (u ρ) = 0 := fun ρ ↦ by simp [u, velocity1D_apply]
  have hu0 : ∀ ρ : ℝ, (u ρ) 0 = ρ := fun _ ↦ rfl
  rw [fvSourceRHSEnergy1D_one, hf1, hf1, hv0 3, hv0 2, hv0 1, arithMean_self, zero_mul, zero_add,
    hp 2, hp 1, hp 3, hu0 3, hu0 2, hu0 1]
  have hWb := hTab2.2.2.1
  simp only [arithMean_apply, jump_apply] at hWb ⊢
  exact fun hEq ↦ hWb (by linear_combination -hEq)

end Witnesses

end Papers.arxiv_2509_10311
