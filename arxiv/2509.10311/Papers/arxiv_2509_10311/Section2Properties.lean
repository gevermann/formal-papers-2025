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

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Section 2: Structure-Preserving Two-Point Flux Properties and Positivity

Formalization of Section 2 of Artiano, Knoth, Spichtinger, and Ranocha (`arXiv:2509.10311`)
under standard Lean axioms:

- **KEP and PEP verification**: `isKEPFlux_tecFlux1D`, `isPEPFlux_tecFlux1D`,
  `isKEPFlux_ecFlux1D`, `isPEPFlux_ecFlux1D_of_logMean`, `isKEPFlux_etecFlux1D`,
  `isPEPFlux_etecFlux1D`.
- **Lemma 2.3**: `fv_preserves_pressure_equilibrium_iff` — equivalence between finite-volume
  semi-discrete preservation of constant pressure and velocity across positive density profiles and
  the pressure-equilibrium-preserving (`IsPEPFlux`) condition.
- **Lemmas 2.5–2.11 and Theorem 2.4**: `tec_identity_of_const_pv`, `isTECFlux_of_const_pv`,
  `ec_flux_rhotheta_of_const_pv_of_ne`, `ec_flux_rhotheta_of_const_pv`, `ec_pep_flux_of_const_pv`,
  `ec_pep_no_pressure_density_of_const_v`, `ec_pep_kep_no_pressure_density_of_const_v`,
  `tec_rhotheta_of_const_v`, `stolarskyDiffMean_ne_div_logarithmicMean_witness`,
  `no_pressure_independent_ec_tec_pep_flux`, `continuousOn_etecFlux1D`,
  `ec_tec_pep_of_const_v`, `unique_ec_tec_kep_pep_of_const_v`,
  `unique_ec_tec_kep_pep_of_const_v_continuous`,
  `ec_tec_kep_pep_of_const_p`, `ec_tec_kep_pep_of_const_p_continuous`,
  `const_p_perturbation_is_ec_tec_kep_pep`, and `chi_symm_of_symm`.
- **Admissible-set convexity and Corollary 2.12**: `convex_admissibleSet1D` and
  `fv_pressure_positivity_of_stolarskyFlux` (non-negativity of potential temperature and pressure
  after an explicit Euler finite-volume update under a CFL bound).
- The continuous diagonal extension of Lemma 2.8, the Section 2 dry-air witness, and the Table 1
  classification and separation theorems live in
  `Papers/arxiv_2509_10311/Section2Summary.lean`.

## Source correspondence

- `section2.tex` (`\label{sec:two_point_flux_properties}`, and Table 1 `\label{summary_fluxes}`).
-/

public section

open NumericalAnalysis.SummationByParts
open scoped Topology

namespace Papers.arxiv_2509_10311

/-! ### Private Algebraic Helpers -/

private theorem rhotheta_eq_of_pressureTheta1D_eq {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hp : pressureTheta1D K γ uL = pressureTheta1D K γ uR) :
    uL 2 = uR 2 := by
  simp only [pressureTheta1D_apply] at hp
  have hpow : (uL 2) ^ γ = (uR 2) ^ γ := mul_left_cancel₀ hK.ne' hp
  exact Real.rpow_left_inj huL.2.le huR.2.le (by linarith) |>.mp hpow

private theorem state_eq_of_const_rho_pv {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (h0 : uL 0 = uR 0) (hv : velocity1D uL = velocity1D uR)
    (hp : pressureTheta1D K γ uL = pressureTheta1D K γ uR) :
    uL = uR := by
  have h2 : uL 2 = uR 2 := rhotheta_eq_of_pressureTheta1D_eq hK hγ huL huR hp
  simp only [velocity1D_apply] at hv
  have h1 : uL 1 = uR 1 := by
    have hρ0 : uL 0 ≠ 0 := huL.1.ne'
    rw [h0] at hv hρ0
    exact (div_left_inj₀ hρ0).mp hv
  ext c
  fin_cases c <;> assumption

private theorem ec_flux_density_eq_mul_logMean
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hEC : IsECFlux fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hne : uL 0 / uL 2 ≠ uR 0 / uR 2) :
    fNum uL uR 0 = Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) * fNum uL uR 2 := by
  have haL : 0 < uL 0 / uL 2 := div_pos huL.1 huL.2
  have haR : 0 < uR 0 / uR 2 := div_pos huR.1 huR.2
  have hlog : Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) *
      jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) =
      jump (uL 0 / uL 2) (uR 0 / uR 2) := by
    simp only [jump_apply]
    have hmul := Real.logarithmicMean_mul_sub_log haL haR
    linarith
  have hec := hEC uL huL uR huR
  rw [← hlog] at hec
  have hfac : jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) *
      (fNum uL uR 0 - Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) * fNum uL uR 2) = 0 := by
    linarith
  have hjne : jump (Real.log (uL 0 / uL 2)) (Real.log (uR 0 / uR 2)) ≠ 0 := by
    simp only [jump_apply, sub_ne_zero]
    exact fun h ↦ hne (Real.log_injOn_pos haL haR h.symm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hjne)

/-! ### 1. KEP and PEP Verification for TEC, EC, and ETEC Fluxes -/

section FluxProperties

/-- The 1D TEC flux `tecFlux1D` is kinetic-energy-preserving (`IsKEPFlux`). -/
theorem isKEPFlux_tecFlux1D (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsKEPFlux K γ (tecFlux1D K γ fRho) := by
  intro uL _ uR _
  simp only [tecFlux1D_zero, tecFlux1D_one]
  ring

/-- For `1 < γ` and `0 < K`, the 1D TEC flux `tecFlux1D` is pressure-equilibrium-preserving
(`IsPEPFlux`). -/
theorem isPEPFlux_tecFlux1D {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsPEPFlux K γ (tecFlux1D K γ fRho) := by
  intro uL huL uR huR hv hp
  have h2 : uL 2 = uR 2 := rhotheta_eq_of_pressureTheta1D_eq hK hγ huL huR hp
  refine ⟨?_, ?_⟩
  · simp only [tecFlux1D_zero, tecFlux1D_one, hv, hp, arithMean_self]
    ring
  · simp only [tecFlux1D_two, h2, hv, arithMean_self, Real.stolarskyDiffMean_self hγ huR.2.le]

/-- The 1D EC flux `ecFlux1D` is kinetic-energy-preserving (`IsKEPFlux`). -/
theorem isKEPFlux_ecFlux1D (K γ : ℝ) (fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsKEPFlux K γ (ecFlux1D K γ fRho) := by
  intro uL _ uR _
  simp only [ecFlux1D_zero, ecFlux1D_one]
  ring

/-- For `1 < γ` and `0 < K`, the 1D EC flux `ecFlux1D` is pressure-equilibrium-preserving
(`IsPEPFlux`) when the density flux uses the logarithmic mean of density. -/
theorem isPEPFlux_ecFlux1D_of_logMean {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hfRho : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
      fRho uL uR = Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR)) :
    IsPEPFlux K γ (ecFlux1D K γ fRho) := by
  intro uL huL uR huR hv hp
  have h2 : uL 2 = uR 2 := rhotheta_eq_of_pressureTheta1D_eq hK hγ huL huR hp
  refine ⟨?_, ?_⟩
  · simp only [ecFlux1D_zero, ecFlux1D_one, hv, hp, arithMean_self]
    ring
  · simp only [ecFlux1D_two, hfRho uL huL uR huR, hv, arithMean_self, ← h2]
    have hdivL : uL 0 / uL 2 = (uL 2)⁻¹ * uL 0 := by ring
    have hdivR : uR 0 / uL 2 = (uL 2)⁻¹ * uR 0 := by ring
    rw [hdivL, hdivR, Real.logarithmicMean_smul (inv_nonneg.mpr huL.2.le)]
    have hlogPos : 0 < Real.logarithmicMean (uL 0) (uR 0) := Real.logarithmicMean_pos huL.1 huR.1
    have h2ne : uL 2 ≠ 0 := huL.2.ne'
    have hlogNe : Real.logarithmicMean (uL 0) (uR 0) ≠ 0 := hlogPos.ne'
    field_simp

/-- The 1D ETEC flux `etecFlux1D` is kinetic-energy-preserving (`IsKEPFlux`). -/
theorem isKEPFlux_etecFlux1D (K γ : ℝ) : IsKEPFlux K γ (etecFlux1D K γ) := by
  intro uL _ uR _
  simp only [etecFlux1D_one]
  ring

/-- For `1 < γ` and `0 < K`, the 1D ETEC flux `etecFlux1D` is pressure-equilibrium-preserving
(`IsPEPFlux`). -/
theorem isPEPFlux_etecFlux1D {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ) :
    IsPEPFlux K γ (etecFlux1D K γ) := by
  intro uL huL uR huR hv hp
  have h2 : uL 2 = uR 2 := rhotheta_eq_of_pressureTheta1D_eq hK hγ huL huR hp
  refine ⟨?_, ?_⟩
  · simp only [etecFlux1D_zero, etecFlux1D_one, hv, hp, arithMean_self]
    ring
  · simp only [etecFlux1D_two, h2, hv, arithMean_self, Real.stolarskyDiffMean_self hγ huR.2.le]

end FluxProperties

/-! ### 2. Lemma 2.3: Finite-Volume Pressure Equilibrium Preservation -/

section PressureEquilibrium

/-- **Lemma 2.3**: For `1 < γ`, `0 < K`, `0 < dx`, and a consistent two-point flux `fNum` on
`admissibleSet1D`, the 1D finite-volume semi-discretization preserves constant pressure `p₀ > 0`
and constant velocity `v₀` across all positive density profiles if and only if `IsPEPFlux K γ fNum`.
-/
theorem fv_preserves_pressure_equilibrium_iff {K γ dx : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (hdx : 0 < dx) {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hCons : ∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u) :
    (∀ p₀ > 0, ∀ (v₀ : ℝ) (ρ : ℤ → ℝ), (∀ i, 0 < ρ i) →
      let u : ℤ → Fin 3 → ℝ := fun i ↦ ![ρ i, ρ i * v₀, (p₀ / K) ^ (1 / γ)]
      let du : ℤ → Fin 3 → ℝ := fun i c ↦
        -(fNum (u i) (u (i + 1)) c - fNum (u (i - 1)) (u i) c) / dx
      ∀ i : ℤ,
        du i 1 - velocity1D (u i) * du i 0 = 0 ∧
          γ * K * (u i 2) ^ (γ - 1) * du i 2 = 0) ↔
    IsPEPFlux K γ fNum := by
  have hγ0 : γ ≠ 0 := by linarith
  constructor
  · intro hPres uL huL uR huR hv hp
    have hp₀ : 0 < pressureTheta1D K γ uL := pressureTheta1D_pos hK huL
    have h2 : uL 2 = uR 2 := rhotheta_eq_of_pressureTheta1D_eq hK hγ huL huR hp
    have hrpow : (pressureTheta1D K γ uL / K) ^ (1 / γ) = uL 2 := by
      simp only [pressureTheta1D_apply]
      rw [mul_div_cancel_left₀ _ hK.ne', ← Real.rpow_mul huL.2.le, mul_one_div_cancel hγ0,
        Real.rpow_one]
    let ρ : ℤ → ℝ := fun i ↦ if i ≤ 0 then uL 0 else uR 0
    have hρ : ∀ i, 0 < ρ i := by
      intro i
      dsimp only [ρ]
      split_ifs
      · exact huL.1
      · exact huR.1
    have hu_neg1 : (![ρ (-1), ρ (-1) * velocity1D uL,
        (pressureTheta1D K γ uL / K) ^ (1 / γ)] : Fin 3 → ℝ) = uL := by
      ext c
      fin_cases c
      · simp [ρ]
      · simp [ρ, velocity1D_apply, mul_div_cancel₀ _ huL.1.ne']
      · exact hrpow
    have hu_zero : (![ρ 0, ρ 0 * velocity1D uL,
        (pressureTheta1D K γ uL / K) ^ (1 / γ)] : Fin 3 → ℝ) = uL := by
      ext c
      fin_cases c
      · simp [ρ]
      · simp [ρ, velocity1D_apply, mul_div_cancel₀ _ huL.1.ne']
      · exact hrpow
    have hu_one : (![ρ 1, ρ 1 * velocity1D uL,
        (pressureTheta1D K γ uL / K) ^ (1 / γ)] : Fin 3 → ℝ) = uR := by
      ext c
      fin_cases c
      · simp [ρ]
      · change (if (1 : ℤ) ≤ 0 then uL 0 else uR 0) * velocity1D uL = uR 1
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hv, velocity1D_apply,
          mul_div_cancel₀ _ huR.1.ne']
      · exact hrpow.trans h2
    have h0 := hPres (pressureTheta1D K γ uL) hp₀ (velocity1D uL) ρ hρ 0
    dsimp only at h0
    have hsub1 : (0 : ℤ) - 1 = -1 := rfl
    have hadd1 : (0 : ℤ) + 1 = 1 := rfl
    rw [hsub1, hadd1, hu_neg1, hu_zero, hu_one, hCons uL huL] at h0
    rcases h0 with ⟨hVel, hPress⟩
    refine ⟨?_, ?_⟩
    · have hnum : -(fNum uL uR 1 - eulerFluxTheta1D K γ uL 1) -
          velocity1D uL * -(fNum uL uR 0 - eulerFluxTheta1D K γ uL 0) = 0 := by
        have hmul := congrArg (· * dx) hVel
        simp only [zero_mul] at hmul
        calc
          -(fNum uL uR 1 - eulerFluxTheta1D K γ uL 1) -
              velocity1D uL * -(fNum uL uR 0 - eulerFluxTheta1D K γ uL 0)
            = -(fNum uL uR 1 - eulerFluxTheta1D K γ uL 1) / dx * dx -
                velocity1D uL * (-(fNum uL uR 0 - eulerFluxTheta1D K γ uL 0) / dx * dx) := by
              rw [div_mul_cancel₀ _ hdx.ne', div_mul_cancel₀ _ hdx.ne']
          _ = (-(fNum uL uR 1 - eulerFluxTheta1D K γ uL 1) / dx -
                velocity1D uL * (-(fNum uL uR 0 - eulerFluxTheta1D K γ uL 0) / dx)) * dx := by
              ring
          _ = 0 := hmul
      simp only [eulerFluxTheta1D_zero, eulerFluxTheta1D_one, velocity1D_apply] at hnum
      have hquad : (uL 1) ^ 2 / uL 0 - (uL 1 / uL 0) * uL 1 = 0 := by ring
      simp only [velocity1D_apply]
      linarith
    · have hcoeff : γ * K * (uL 2) ^ (γ - 1) ≠ 0 := by
        have hpos : 0 < γ * K * (uL 2) ^ (γ - 1) :=
          mul_pos (mul_pos (by linarith) hK) (Real.rpow_pos_of_pos huL.2 _)
        exact hpos.ne'
      have hdiv0 : -(fNum uL uR 2 - eulerFluxTheta1D K γ uL 2) / dx = 0 :=
        (mul_eq_zero.mp hPress).resolve_left hcoeff
      have hnum0 : -(fNum uL uR 2 - eulerFluxTheta1D K γ uL 2) = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right hdx.ne'
      simp only [eulerFluxTheta1D_two] at hnum0
      linarith
  · intro hPEP p₀ hp₀ v₀ ρ hρ
    dsimp only
    intro k
    let u : ℤ → Fin 3 → ℝ := fun j ↦ ![ρ j, ρ j * v₀, (p₀ / K) ^ (1 / γ)]
    have huAdm : ∀ j, u j ∈ admissibleSet1D := by
      intro j
      simp only [mem_admissibleSet1D_iff, u, Matrix.cons_val_zero, Matrix.cons_val_two]
      exact ⟨hρ j, Real.rpow_pos_of_pos (div_pos hp₀ hK) _⟩
    have huVel : ∀ j, velocity1D (u j) = v₀ := by
      intro j
      simp only [velocity1D_apply, u, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact mul_div_cancel_left₀ _ (hρ j).ne'
    have huPress : ∀ j, pressureTheta1D K γ (u j) = p₀ := by
      intro j
      change K * ((p₀ / K) ^ (1 / γ)) ^ γ = p₀
      rw [← Real.rpow_mul (div_nonneg hp₀.le hK.le), one_div_mul_cancel hγ0, Real.rpow_one,
        mul_div_cancel₀ _ hK.ne']
    have hR := hPEP (u k) (huAdm k) (u (k + 1)) (huAdm (k + 1))
      ((huVel k).trans (huVel (k + 1)).symm) ((huPress k).trans (huPress (k + 1)).symm)
    have hL := hPEP (u (k - 1)) (huAdm (k - 1)) (u k) (huAdm k)
      ((huVel (k - 1)).trans (huVel k).symm) ((huPress (k - 1)).trans (huPress k).symm)
    rw [huVel k, huPress k] at hR
    rw [huVel (k - 1), huPress (k - 1)] at hL
    change -(fNum (u k) (u (k + 1)) 1 - fNum (u (k - 1)) (u k) 1) / dx -
        velocity1D (u k) * (-(fNum (u k) (u (k + 1)) 0 - fNum (u (k - 1)) (u k) 0) / dx) = 0 ∧
      γ * K * (u k 2) ^ (γ - 1) *
        (-(fNum (u k) (u (k + 1)) 2 - fNum (u (k - 1)) (u k) 2) / dx) = 0
    rw [huVel k]
    have hu2 : u (k - 1) 2 = u k 2 := rfl
    refine ⟨?_, ?_⟩
    · rw [hR.1, hL.1]
      ring
    · rw [hR.2, hL.2, hu2]
      ring

end PressureEquilibrium

/-! ### 3. Lemmas 2.5–2.11 and Theorem 2.4: Characterization of Fluxes -/

section Characterization

/-- **Lemma 2.5** (TEC part): when pressure and velocity are constant,
every jump in the TEC identity vanishes identically for any two-point flux `fNum`. -/
theorem tec_identity_of_const_pv {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR)
    (hp : pressureTheta1D K γ uL = pressureTheta1D K γ uR) :
    -(1 / 2 : ℝ) * jump ((uL 1) ^ 2 / (uL 0) ^ 2) ((uR 1) ^ 2 / (uR 0) ^ 2) * fNum uL uR 0 +
        jump (velocity1D uL) (velocity1D uR) * fNum uL uR 1 +
        γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) * fNum uL uR 2 -
        K * jump ((uL 2) ^ γ * velocity1D uL) ((uR 2) ^ γ * velocity1D uR) = 0 := by
  have h2 : uL 2 = uR 2 := rhotheta_eq_of_pressureTheta1D_eq hK hγ huL huR hp
  have hvsq : (uL 1) ^ 2 / (uL 0) ^ 2 = (uR 1) ^ 2 / (uR 0) ^ 2 := by
    have hsq : (velocity1D uL) ^ 2 = (velocity1D uR) ^ 2 := congrArg (· ^ 2) hv
    simp only [velocity1D_apply, div_pow] at hsq
    exact hsq
  simp only [hv, h2, hvsq, jump_self]
  ring

/-- **Lemma 2.5**: when pressure and velocity are constant, any KEP
two-point flux satisfies both the TEC identity and the KEP equilibrium relation. -/
theorem isTECFlux_of_const_pv {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hKEP : IsKEPFlux K γ fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR)
    (hp : pressureTheta1D K γ uL = pressureTheta1D K γ uR) :
    (-(1 / 2 : ℝ) * jump ((uL 1) ^ 2 / (uL 0) ^ 2) ((uR 1) ^ 2 / (uR 0) ^ 2) * fNum uL uR 0 +
        jump (velocity1D uL) (velocity1D uR) * fNum uL uR 1 +
        γ / (γ - 1) * K * jump ((uL 2) ^ (γ - 1)) ((uR 2) ^ (γ - 1)) * fNum uL uR 2 -
        K * jump ((uL 2) ^ γ * velocity1D uL) ((uR 2) ^ γ * velocity1D uR) = 0) ∧
      fNum uL uR 1 = velocity1D uL * fNum uL uR 0 + pressureTheta1D K γ uL := by
  refine ⟨tec_identity_of_const_pv hK hγ fNum huL huR hv hp, ?_⟩
  have h := hKEP uL huL uR huR
  rw [← hv, ← hp, arithMean_self, arithMean_self] at h
  linarith

/-- **Lemma 2.6** (`\label{ECconstantvp}`, off-diagonal case `ρ_L ≠ ρ_R`): for constant pressure
and `uL 0 ≠ uR 0`, any EC numerical flux satisfies
`f^{num}_{ρθ} = f^{num}_ρ ⦃ρ⦄_{log}^{-1} (ρθ)` without needing diagonal consistency. -/
theorem ec_flux_rhotheta_of_const_pv_of_ne {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hp : pressureTheta1D K γ uL = pressureTheta1D K γ uR)
    (hEC : IsECFlux fNum) (h0 : uL 0 ≠ uR 0) :
    fNum uL uR 2 = fNum uL uR 0 * (Real.logarithmicMean (uL 0) (uR 0))⁻¹ * uL 2 := by
  have h2 : uL 2 = uR 2 := rhotheta_eq_of_pressureTheta1D_eq hK hγ huL huR hp
  have hne : uL 0 / uL 2 ≠ uR 0 / uR 2 := by
    rw [← h2]
    exact fun h ↦ h0 ((div_left_inj₀ huL.2.ne').mp h)
  have h0eq := ec_flux_density_eq_mul_logMean hEC huL huR hne
  rw [← h2] at h0eq
  have hdivL : uL 0 / uL 2 = (uL 2)⁻¹ * uL 0 := by ring
  have hdivR : uR 0 / uL 2 = (uL 2)⁻¹ * uR 0 := by ring
  rw [hdivL, hdivR, Real.logarithmicMean_smul (inv_nonneg.mpr huL.2.le)] at h0eq
  have hlogNe : Real.logarithmicMean (uL 0) (uR 0) ≠ 0 :=
    (Real.logarithmicMean_pos huL.1 huR.1).ne'
  have h2ne : uL 2 ≠ 0 := huL.2.ne'
  rw [h0eq]
  field_simp

/-- **Lemma 2.6**: for constant pressure and velocity, an EC and
consistent numerical flux satisfies `f^{num}_{ρθ} = f^{num}_ρ ⦃ρ⦄_{log}^{-1} (ρθ)`. -/
theorem ec_flux_rhotheta_of_const_pv {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR)
    (hp : pressureTheta1D K γ uL = pressureTheta1D K γ uR)
    (hEC : IsECFlux fNum) (hConsL : fNum uL uL = eulerFluxTheta1D K γ uL) :
    fNum uL uR 2 = fNum uL uR 0 * (Real.logarithmicMean (uL 0) (uR 0))⁻¹ * uL 2 := by
  by_cases h0 : uL 0 = uR 0
  · have hu : uL = uR := state_eq_of_const_rho_pv hK hγ huL huR h0 hv hp
    subst hu
    rw [hConsL, Real.logarithmicMean_self huL.1.le]
    simp only [eulerFluxTheta1D_zero, eulerFluxTheta1D_two, velocity1D_apply]
    have hρ0 : uL 0 ≠ 0 := huL.1.ne'
    field_simp
  · exact ec_flux_rhotheta_of_const_pv_of_ne hK hγ huL huR hp hEC h0

/-- **Lemma 2.7**: for constant pressure and velocity, a consistent EC and
PEP numerical flux is uniquely determined as `f_ρ = ⦃ρ⦄_{log} v`, `f_{ρv} = f_ρ v + p`, and
`f_{ρθ} = (ρθ) v`. -/
theorem ec_pep_flux_of_const_pv {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hCons : ∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u)
    (hEC : IsECFlux fNum) (hPEP : IsPEPFlux K γ fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR)
    (hp : pressureTheta1D K γ uL = pressureTheta1D K γ uR) :
    fNum uL uR 0 = Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL ∧
      fNum uL uR 1 = fNum uL uR 0 * velocity1D uL + pressureTheta1D K γ uL ∧
      fNum uL uR 2 = uL 2 * velocity1D uL := by
  rcases hPEP uL huL uR huR hv hp with ⟨h1, h2⟩
  have hec := ec_flux_rhotheta_of_const_pv hK hγ huL huR hv hp hEC (hCons uL huL)
  have hlogNe : Real.logarithmicMean (uL 0) (uR 0) ≠ 0 :=
    (Real.logarithmicMean_pos huL.1 huR.1).ne'
  have h2ne : uL 2 ≠ 0 := huL.2.ne'
  have h0 : fNum uL uR 0 = Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL := by
    have heq : fNum uL uR 0 * (Real.logarithmicMean (uL 0) (uR 0))⁻¹ * uL 2 =
        uL 2 * velocity1D uL := hec.symm.trans h2
    calc
      fNum uL uR 0
        = (fNum uL uR 0 * (Real.logarithmicMean (uL 0) (uR 0))⁻¹ * uL 2) *
            ((uL 2)⁻¹ * Real.logarithmicMean (uL 0) (uR 0)) := by field_simp
      _ = (uL 2 * velocity1D uL) * ((uL 2)⁻¹ * Real.logarithmicMean (uL 0) (uR 0)) := by
          rw [heq]
      _ = Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL := by field_simp
  refine ⟨h0, ?_, h2⟩
  linarith

/-- **Lemma 2.8**: for constant velocity `v`, a consistent EC and PEP numerical flux whose density
flux depends only on `(ρ_L, ρ_R, v)` (independent of pressure) satisfies
`f_ρ = ⦃ρ⦄_{log} v` and, whenever `θ_L ≠ θ_R`, `f_{ρθ} = (⦃ρ⦄_{log} / ⦃1 / θ⦄_{log}) v`. -/
theorem ec_pep_no_pressure_density_of_const_v {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hCons : ∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u)
    (hEC : IsECFlux fNum) (hPEP : IsPEPFlux K γ fNum)
    (hNoP : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
      ∀ uL' ∈ admissibleSet1D, ∀ uR' ∈ admissibleSet1D,
      uL' 0 = uL 0 → uR' 0 = uR 0 →
      velocity1D uL = velocity1D uR →
      velocity1D uL' = velocity1D uL → velocity1D uR' = velocity1D uR →
      fNum uL uR 0 = fNum uL' uR' 0)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR) :
    fNum uL uR 0 = Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL ∧
      (uL 0 / uL 2 ≠ uR 0 / uR 2 →
        fNum uL uR 2 =
          (Real.logarithmicMean (uL 0) (uR 0) /
            Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)) * velocity1D uL) := by
  let uL' : Fin 3 → ℝ := ![uL 0, uL 0 * velocity1D uL, uL 2]
  let uR' : Fin 3 → ℝ := ![uR 0, uR 0 * velocity1D uL, uL 2]
  have huL' : uL' ∈ admissibleSet1D := ⟨huL.1, huL.2⟩
  have huR' : uR' ∈ admissibleSet1D := ⟨huR.1, huL.2⟩
  have hvL' : velocity1D uL' = velocity1D uL := by
    simp only [velocity1D_apply, uL', Matrix.cons_val_one, Matrix.cons_val_zero]
    exact mul_div_cancel_left₀ _ huL.1.ne'
  have hvR' : velocity1D uR' = velocity1D uR := by
    simp only [velocity1D_apply, uR', Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (mul_div_cancel_left₀ _ huR.1.ne').trans hv
  have hp' : pressureTheta1D K γ uL' = pressureTheta1D K γ uR' := rfl
  have h0eq : fNum uL uR 0 = fNum uL' uR' 0 :=
    hNoP uL huL uR huR uL' huL' uR' huR' rfl rfl hv hvL' hvR'
  have hLem7 := ec_pep_flux_of_const_pv hK hγ hCons hEC hPEP huL' huR'
    (hvL'.trans (hv.trans hvR'.symm)) hp'
  have h0 : fNum uL uR 0 = Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL := by
    rw [h0eq, hLem7.1, hvL']
    rfl
  refine ⟨h0, ?_⟩
  intro hne
  have hec := ec_flux_density_eq_mul_logMean hEC huL huR hne
  have hlogPos : 0 < Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) :=
    Real.logarithmicMean_pos (div_pos huL.1 huL.2) (div_pos huR.1 huR.2)
  have hlogNe : Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) ≠ 0 := hlogPos.ne'
  rw [h0] at hec
  calc
    fNum uL uR 2
      = (Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) * fNum uL uR 2) /
          Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) := by field_simp
    _ = (Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL) /
          Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) := by rw [← hec]
    _ = (Real.logarithmicMean (uL 0) (uR 0) /
          Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)) * velocity1D uL := by ring

/-- **Lemma 2.8** (full three-component form): for constant velocity `v`, a consistent EC, KEP,
and PEP numerical flux whose density flux is independent of pressure satisfies
`f_ρ = ⦃ρ⦄_{log} v`, `f_{ρv} = f_ρ v + ⦃p⦄`, and (for `θ_L ≠ θ_R`)
`f_{ρθ} = (⦃ρ⦄_{log} / ⦃1 / θ⦄_{log}) v`. -/
theorem ec_pep_kep_no_pressure_density_of_const_v {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hCons : ∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u)
    (hEC : IsECFlux fNum) (hKEP : IsKEPFlux K γ fNum) (hPEP : IsPEPFlux K γ fNum)
    (hNoP : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
      ∀ uL' ∈ admissibleSet1D, ∀ uR' ∈ admissibleSet1D,
      uL' 0 = uL 0 → uR' 0 = uR 0 →
      velocity1D uL = velocity1D uR →
      velocity1D uL' = velocity1D uL → velocity1D uR' = velocity1D uR →
      fNum uL uR 0 = fNum uL' uR' 0)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR) :
    fNum uL uR 0 = Real.logarithmicMean (uL 0) (uR 0) * velocity1D uL ∧
      fNum uL uR 1 =
        fNum uL uR 0 * velocity1D uL +
          arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) ∧
      (uL 0 / uL 2 ≠ uR 0 / uR 2 →
        fNum uL uR 2 =
          (Real.logarithmicMean (uL 0) (uR 0) /
            Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2)) * velocity1D uL) := by
  have hbase := ec_pep_no_pressure_density_of_const_v hK hγ hCons hEC hPEP hNoP huL huR hv
  refine ⟨hbase.1, ?_, hbase.2⟩
  have hkep := hKEP uL huL uR huR
  rw [← hv, arithMean_self] at hkep
  linarith

/-- **Lemma 2.9**: for `1 < γ`, `0 < K`, and constant velocity `v`, any TEC
and PEP numerical flux has potential-temperature flux `f_{ρθ} = ⦃ρθ⦄_γ v`. -/
theorem tec_rhotheta_of_const_v {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hTEC : IsTECFlux K γ fNum) (hPEP : IsPEPFlux K γ fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR) :
    fNum uL uR 2 = Real.stolarskyDiffMean γ (uL 2) (uR 2) * velocity1D uL := by
  by_cases h2 : uL 2 = uR 2
  · have hp : pressureTheta1D K γ uL = pressureTheta1D K γ uR := by
      simp only [pressureTheta1D_apply, h2]
    rw [h2, Real.stolarskyDiffMean_self hγ huR.2.le, ← h2]
    exact (hPEP uL huL uR huR hv hp).2
  · have htec := hTEC uL huL uR huR
    have hvsq : (uL 1) ^ 2 / (uL 0) ^ 2 = (uR 1) ^ 2 / (uR 0) ^ 2 := by
      have hsq : (velocity1D uL) ^ 2 = (velocity1D uR) ^ 2 := congrArg (· ^ 2) hv
      simp only [velocity1D_apply, div_pow] at hsq
      exact hsq
    simp only [hv, hvsq, jump_self, mul_zero, zero_mul, zero_add] at htec
    have hj : jump ((uL 2) ^ γ * velocity1D uR) ((uR 2) ^ γ * velocity1D uR) =
        ((uR 2) ^ γ - (uL 2) ^ γ) * velocity1D uR := by
      simp only [jump_apply]
      ring
    rw [hj] at htec
    have hpowNe : (uL 2) ^ (γ - 1) ≠ (uR 2) ^ (γ - 1) :=
      fun h ↦ h2 ((Real.rpow_left_inj huL.2.le huR.2.le (by linarith)).mp h)
    have hjumpNe : (uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1) ≠ 0 := sub_ne_zero.mpr hpowNe.symm
    have hγ0 : γ ≠ 0 := by linarith
    have hγ1 : γ - 1 ≠ 0 := by linarith
    have hK0 : K ≠ 0 := hK.ne'
    have hstol := Real.stolarskyDiffMean_of_ne hγ huL.2.le huR.2.le h2
    have hnumEq : ((uR 2) ^ γ - (uL 2) ^ γ) / ((uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1)) =
        ((uL 2) ^ γ - (uR 2) ^ γ) / ((uL 2) ^ (γ - 1) - (uR 2) ^ (γ - 1)) := by
      have hnum : (uR 2) ^ γ - (uL 2) ^ γ = -((uL 2) ^ γ - (uR 2) ^ γ) := by ring
      have hden : (uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1) =
          -((uL 2) ^ (γ - 1) - (uR 2) ^ (γ - 1)) := by ring
      rw [hnum, hden, neg_div_neg_eq]
    simp only [jump_apply] at htec
    have hsolve : fNum uL uR 2 =
        ((γ - 1) / γ) * (((uR 2) ^ γ - (uL 2) ^ γ) /
          ((uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1))) * velocity1D uR := by
      have h1 : γ / (γ - 1) * K * ((uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1)) * fNum uL uR 2 =
          K * (((uR 2) ^ γ - (uL 2) ^ γ) * velocity1D uR) := by linarith
      calc
        fNum uL uR 2
          = (γ / (γ - 1) * K * ((uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1)) * fNum uL uR 2) /
              (γ / (γ - 1) * K * ((uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1))) := by field_simp
        _ = (K * (((uR 2) ^ γ - (uL 2) ^ γ) * velocity1D uR)) /
              (γ / (γ - 1) * K * ((uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1))) := by rw [h1]
        _ = ((γ - 1) / γ) * (((uR 2) ^ γ - (uL 2) ^ γ) /
              ((uR 2) ^ (γ - 1) - (uL 2) ^ (γ - 1))) * velocity1D uR := by field_simp
    rw [hsolve, hnumEq, ← hstol, hv]

/-- **Impossibility witness** (`section2.tex:192-197`): for any `1 < γ`, `u_L = (1, 0, 1)`, and
`u_R = (2, 0, 4)`, the Stolarsky mean `⦃ρθ⦄_γ > ⦃1, 4⦄_{log} = 3 / (2 log 2) > 2 =
⦃ρ⦄_{log} / ⦃1 / θ⦄_{log}`, ruling out a pressure-independent density flux that is simultaneously
EC, TEC, and PEP for any fixed `γ > 1`. -/
theorem stolarskyDiffMean_ne_div_logarithmicMean_witness {γ : ℝ} (hγ : 1 < γ) :
    let uL : Fin 3 → ℝ := ![1, 0, 1]
    let uR : Fin 3 → ℝ := ![2, 0, 4]
    Real.stolarskyDiffMean γ (uL 2) (uR 2) ≠
      Real.logarithmicMean (uL 0) (uR 0) /
        Real.logarithmicMean (uL 0 / uL 2) (uR 0 / uR 2) := by
  change Real.stolarskyDiffMean γ 1 4 ≠
    Real.logarithmicMean 1 2 / Real.logarithmicMean (1 / 1) (2 / 4)
  have h1 : (1 : ℝ) / 1 = (1 / 2) * 2 := by norm_num
  have h2 : (2 : ℝ) / 4 = (1 / 2) * 1 := by norm_num
  rw [h1, h2, Real.logarithmicMean_smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.logarithmicMean_comm 2 1]
  have hpos : 0 < Real.logarithmicMean 1 2 := Real.logarithmicMean_pos zero_lt_one zero_lt_two
  have hne : Real.logarithmicMean 1 2 ≠ 0 := hpos.ne'
  have hden : Real.logarithmicMean 1 2 / (1 / 2 * Real.logarithmicMean 1 2) = 2 := by
    field_simp
  rw [hden]
  have hexp : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
    have hpow := pow_lt_pow_left₀ (Real.add_one_lt_exp (by norm_num : (1 / 8 : ℝ) ≠ 0))
      (by positivity) (by decide : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hlog2 : Real.log 2 < 3 / 4 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp
  have hlog14 : (2 : ℝ) < Real.logarithmicMean 1 4 := by
    rw [Real.logarithmicMean_of_pos_ne zero_lt_one (by norm_num) (by norm_num),
      Real.log_one, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow,
      show ((1 : ℝ) - (2 : ℝ) ^ (2 : ℕ)) / (0 - ((2 : ℕ) : ℝ) * Real.log 2) =
        3 / (2 * Real.log 2) by push_cast; ring,
      lt_div_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two))]
    linarith
  exact (lt_trans hlog14 (Real.logarithmicMean_lt_stolarskyDiffMean hγ zero_le_one (by norm_num)
    (by norm_num))).ne'

/-- **Impossibility theorem** (`section2.tex:192-197`): for any fixed `0 < K` and `1 < γ`, no
consistent two-point numerical flux on `admissibleSet1D` can be simultaneously EC (`IsECFlux`),
TEC (`IsTECFlux K γ`), and PEP (`IsPEPFlux K γ`) while having a density flux `fNum · · 0`
independent of pressure at constant velocity. -/
theorem no_pressure_independent_ec_tec_pep_flux {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ) :
    ¬ ∃ fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ),
      (∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u) ∧
        IsECFlux fNum ∧
        IsTECFlux K γ fNum ∧
        IsPEPFlux K γ fNum ∧
        (∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
          ∀ uL' ∈ admissibleSet1D, ∀ uR' ∈ admissibleSet1D,
          uL' 0 = uL 0 → uR' 0 = uR 0 →
          velocity1D uL = velocity1D uR →
          velocity1D uL' = velocity1D uL → velocity1D uR' = velocity1D uR →
          fNum uL uR 0 = fNum uL' uR' 0) := by
  rintro ⟨fNum, hCons, hEC, hTEC, hPEP, hNoP⟩
  let uL : Fin 3 → ℝ := ![1, 1, 1]
  let uR : Fin 3 → ℝ := ![2, 2, 4]
  have huL : uL ∈ admissibleSet1D := by simp [admissibleSet1D_def, uL]
  have huR : uR ∈ admissibleSet1D := by simp [admissibleSet1D_def, uR]
  have hv : velocity1D uL = velocity1D uR := by simp [velocity1D_apply, uL, uR]
  have hv1 : velocity1D uL = 1 := by simp [velocity1D_apply, uL]
  have hne : uL 0 / uL 2 ≠ uR 0 / uR 2 := by norm_num [uL, uR]
  have htec2 := tec_rhotheta_of_const_v hK hγ hTEC hPEP huL huR hv
  have hec2 := (ec_pep_no_pressure_density_of_const_v hK hγ hCons hEC hPEP hNoP huL huR hv).2 hne
  have heq : Real.stolarskyDiffMean γ (1 : ℝ) 4 =
      Real.logarithmicMean (1 : ℝ) 2 / Real.logarithmicMean ((1 : ℝ) / 1) (2 / 4) := by
    have h2 : fNum uL uR 2 = Real.stolarskyDiffMean γ (1 : ℝ) 4 := by
      simpa [uL, uR, hv1] using htec2
    have h2' : fNum uL uR 2 =
        Real.logarithmicMean (1 : ℝ) 2 / Real.logarithmicMean ((1 : ℝ) / 1) (2 / 4) := by
      simpa [uL, uR, hv1] using hec2
    exact h2.symm.trans h2'
  exact stolarskyDiffMean_ne_div_logarithmicMean_witness hγ heq

private lemma continuousAt_stolarskyDiffMean_right {γ a b : ℝ}
    (hγ : 1 < γ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun x : ℝ ↦ Real.stolarskyDiffMean γ a x) b := by
  rcases eq_or_ne a b with rfl | hab
  · rw [ContinuousAt, Real.stolarskyDiffMean_self hγ ha.le]
    have hle : (fun x : ℝ ↦ min a x) ≤ᶠ[𝓝 a] fun x ↦ Real.stolarskyDiffMean γ a x := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact Real.min_le_stolarskyDiffMean hγ ha.le hx.le
    have hge : (fun x : ℝ ↦ Real.stolarskyDiffMean γ a x) ≤ᶠ[𝓝 a] fun x ↦ max a x := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact Real.stolarskyDiffMean_le_max hγ ha.le hx.le
    have hmin : Filter.Tendsto (fun x : ℝ ↦ min a x) (𝓝 a) (𝓝 a) := by
      simpa using ((continuous_const (y := a)).min continuous_id).tendsto a
    have hmax : Filter.Tendsto (fun x : ℝ ↦ max a x) (𝓝 a) (𝓝 a) := by
      simpa using ((continuous_const (y := a)).max continuous_id).tendsto a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax hle hge
  · have hden_ne : a ^ (γ - 1) - b ^ (γ - 1) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hab ((Real.rpow_left_inj ha.le hb.le (by linarith)).mp h))
    have hcont : ContinuousAt
        (fun x : ℝ ↦ ((γ - 1) / γ) * ((a ^ γ - x ^ γ) / (a ^ (γ - 1) - x ^ (γ - 1)))) b := by
      refine continuousAt_const.mul ((continuousAt_const.sub
        (continuousAt_id.rpow_const (Or.inl hb.ne'))).div
        (continuousAt_const.sub (continuousAt_id.rpow_const (Or.inl hb.ne'))) hden_ne)
    refine hcont.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hb, isOpen_ne.mem_nhds hab.symm] with x hx hxa
    exact (Real.stolarskyDiffMean_of_ne hγ ha.le hx.le (Ne.symm hxa)).symm

private lemma continuousAt_logarithmicMean_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun x : ℝ ↦ Real.logarithmicMean a x) b := by
  rcases eq_or_ne a b with rfl | hab
  · rw [ContinuousAt, Real.logarithmicMean_self ha.le]
    have hle : (fun x : ℝ ↦ min a x) ≤ᶠ[𝓝 a] fun x ↦ Real.logarithmicMean a x := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact Real.min_le_logarithmicMean ha.le hx.le
    have hge : (fun x : ℝ ↦ Real.logarithmicMean a x) ≤ᶠ[𝓝 a] fun x ↦ max a x := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact Real.logarithmicMean_le_max ha.le hx.le
    have hmin : Filter.Tendsto (fun x : ℝ ↦ min a x) (𝓝 a) (𝓝 a) := by
      simpa using ((continuous_const (y := a)).min continuous_id).tendsto a
    have hmax : Filter.Tendsto (fun x : ℝ ↦ max a x) (𝓝 a) (𝓝 a) := by
      simpa using ((continuous_const (y := a)).max continuous_id).tendsto a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax hle hge
  · have hden_ne : Real.log a - Real.log b ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hab (Real.log_injOn_pos ha hb h))
    have hcont : ContinuousAt
        (fun x : ℝ ↦ (a - x) / (Real.log a - Real.log x)) b :=
      (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.sub (Real.continuousAt_log hb.ne')) hden_ne
    refine hcont.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hb, isOpen_ne.mem_nhds hab.symm] with x hx hxa
    exact (Real.logarithmicMean_of_pos_ne ha hx (Ne.symm hxa)).symm

/-- Continuity of `etecFlux1D K γ uL` on `admissibleSet1D` for `1 < γ` and
`uL ∈ admissibleSet1D`. -/
theorem continuousOn_etecFlux1D (K : ℝ) {γ : ℝ} (hγ : 1 < γ)
    {uL : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) :
    ContinuousOn (fun uR ↦ etecFlux1D K γ uL uR) admissibleSet1D := by
  intro uR huR
  refine ContinuousAt.continuousWithinAt ?_
  rw [continuousAt_pi]
  have hc0 : ContinuousAt (fun y : Fin 3 → ℝ ↦ y 0) uR :=
    (continuous_apply (0 : Fin 3)).continuousAt
  have hc1 : ContinuousAt (fun y : Fin 3 → ℝ ↦ y 1) uR :=
    (continuous_apply (1 : Fin 3)).continuousAt
  have hc2 : ContinuousAt (fun y : Fin 3 → ℝ ↦ y 2) uR :=
    (continuous_apply (2 : Fin 3)).continuousAt
  have hvel : ContinuousAt velocity1D uR := hc1.div hc0 huR.1.ne'
  have hpress : ContinuousAt (pressureTheta1D K γ) uR :=
    continuousAt_const.mul (hc2.rpow_const (Or.inl huR.2.ne'))
  have harithVel : ContinuousAt (fun y ↦ arithMean (velocity1D uL) (velocity1D y)) uR :=
    (continuousAt_const.add hvel).div_const 2
  have harithPress :
      ContinuousAt (fun y ↦ arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ y)) uR :=
    (continuousAt_const.add hpress).div_const 2
  have hstol : ContinuousAt (fun y ↦ Real.stolarskyDiffMean γ (uL 2) (y 2)) uR :=
    ContinuousAt.comp (f := fun y : Fin 3 → ℝ ↦ y 2)
      (continuousAt_stolarskyDiffMean_right hγ huL.2 huR.2) hc2
  have hlog :
      ContinuousAt (fun y ↦ Real.logarithmicMean (uL 0 / uL 2) (y 0 / y 2)) uR :=
    ContinuousAt.comp (f := fun y : Fin 3 → ℝ ↦ y 0 / y 2)
      (continuousAt_logarithmicMean_right (div_pos huL.1 huL.2) (div_pos huR.1 huR.2))
      (hc0.div hc2 huR.2.ne')
  have h0 : ContinuousAt (fun y ↦ etecFlux1D K γ uL y 0) uR := by
    change ContinuousAt
      (fun y ↦ Real.stolarskyDiffMean γ (uL 2) (y 2) * arithMean (velocity1D uL) (velocity1D y) *
        Real.logarithmicMean (uL 0 / uL 2) (y 0 / y 2)) uR
    exact (hstol.mul harithVel).mul hlog
  intro i
  fin_cases i
  · exact h0
  · change ContinuousAt
      (fun y ↦ etecFlux1D K γ uL y 0 * arithMean (velocity1D uL) (velocity1D y) +
        arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ y)) uR
    exact (h0.mul harithVel).add harithPress
  · change ContinuousAt
      (fun y ↦ Real.stolarskyDiffMean γ (uL 2) (y 2) * arithMean (velocity1D uL) (velocity1D y))
      uR
    exact hstol.mul harithVel

/-- **Lemma 2.10** (`\label{lemma58}`, `section2.tex:199-235`, KEP-free two-component form):
for `1 < γ`, `0 < K`, and constant velocity `v_L = v_R` with distinct specific volumes
`1 / θ_L ≠ 1 / θ_R`, any EC, TEC, and PEP numerical flux agrees with `etecFlux1D K γ` in the
density and potential-temperature components. -/
theorem ec_tec_pep_of_const_v {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hEC : IsECFlux fNum) (hTEC : IsTECFlux K γ fNum) (hPEP : IsPEPFlux K γ fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR) (hne : uL 0 / uL 2 ≠ uR 0 / uR 2) :
    fNum uL uR 0 = etecFlux1D K γ uL uR 0 ∧ fNum uL uR 2 = etecFlux1D K γ uL uR 2 := by
  have h2 : fNum uL uR 2 = etecFlux1D K γ uL uR 2 := by
    rw [tec_rhotheta_of_const_v hK hγ hTEC hPEP huL huR hv]
    simp only [etecFlux1D_two, hv, arithMean_self]
  have h0 : fNum uL uR 0 = etecFlux1D K γ uL uR 0 := by
    rw [ec_flux_density_eq_mul_logMean hEC huL huR hne, h2]
    simp only [etecFlux1D_zero, etecFlux1D_two]
    ring
  exact ⟨h0, h2⟩

/-- **Lemma 2.10** and **Theorem 2.4** (`\label{theorem1}`, uniqueness):
for `1 < γ`, `0 < K`, and constant velocity `v_L = v_R` with distinct specific volumes
`1 / θ_L ≠ 1 / θ_R`, any numerical flux that is EC, TEC, KEP, and PEP agrees identically with
`etecFlux1D K γ`. -/
theorem unique_ec_tec_kep_pep_of_const_v {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hEC : IsECFlux fNum) (hTEC : IsTECFlux K γ fNum)
    (hKEP : IsKEPFlux K γ fNum) (hPEP : IsPEPFlux K γ fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR) (hne : uL 0 / uL 2 ≠ uR 0 / uR 2) :
    fNum uL uR = etecFlux1D K γ uL uR := by
  obtain ⟨h0, h2⟩ := ec_tec_pep_of_const_v hK hγ hEC hTEC hPEP huL huR hv hne
  have h1 : fNum uL uR 1 = etecFlux1D K γ uL uR 1 := by
    rw [hKEP uL huL uR huR, h0]
    simp only [etecFlux1D_one]
    ring
  ext c
  fin_cases c <;> assumption

/-- **Theorem 2.4** (`\label{theorem1}`, full continuous uniqueness at constant velocity):
for `1 < γ`, `0 < K`, and ANY admissible states `uL, uR ∈ admissibleSet1D` with constant velocity
`velocity1D uL = velocity1D uR` (including the diagonal `θ_L = θ_R`), any EC, TEC, KEP, and PEP
numerical flux continuous within `admissibleSet1D` at `uR` agrees with `etecFlux1D K γ uL uR`. -/
theorem unique_ec_tec_kep_pep_of_const_v_continuous {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hEC : IsECFlux fNum) (hTEC : IsTECFlux K γ fNum)
    (hKEP : IsKEPFlux K γ fNum) (hPEP : IsPEPFlux K γ fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hv : velocity1D uL = velocity1D uR)
    (hCont : ContinuousWithinAt (fun y ↦ fNum uL y) admissibleSet1D uR) :
    fNum uL uR = etecFlux1D K γ uL uR := by
  by_cases hne : uL 0 / uL 2 ≠ uR 0 / uR 2
  · exact unique_ec_tec_kep_pep_of_const_v hK hγ hEC hTEC hKEP hPEP huL huR hv hne
  · push Not at hne
    let uSeq : ℕ → Fin 3 → ℝ :=
      fun n ↦ ![uR 0 + 1 / ((n : ℝ) + 1), (uR 0 + 1 / ((n : ℝ) + 1)) * velocity1D uR, uR 2]
    have huSeqAdm : ∀ n : ℕ, uSeq n ∈ admissibleSet1D := by
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by dsimp [uSeq]; linarith [huR.1], huR.2⟩
    have huSeqVel : ∀ n : ℕ, velocity1D uL = velocity1D (uSeq n) := by
      intro n
      have hpos : uR 0 + 1 / ((n : ℝ) + 1) ≠ 0 := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith [huR.1]
      simp only [velocity1D_apply, uSeq, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mul_div_cancel_left₀ _ hpos]
      simpa only [velocity1D_apply] using hv
    have huSeqNe : ∀ n : ℕ, uL 0 / uL 2 ≠ uSeq n 0 / uSeq n 2 := by
      intro n hEq
      rw [hne] at hEq
      have h0Eq := (div_left_inj₀ huR.2.ne').mp hEq
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [uSeq] at h0Eq
      linarith
    have huSeqLim : Filter.Tendsto uSeq Filter.atTop (𝓝 uR) := by
      rw [tendsto_pi_nhds]
      have h0Lim : Filter.Tendsto (fun n : ℕ ↦ uR 0 + 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 (uR 0)) := by
        simpa using (tendsto_const_nhds (x := uR 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
      intro i
      fin_cases i
      · exact h0Lim
      · have h1Eq : uR 0 * velocity1D uR = uR 1 := by
          simp only [velocity1D_apply]
          exact mul_div_cancel₀ _ huR.1.ne'
        have h1Lim : Filter.Tendsto
            (fun n : ℕ ↦ (uR 0 + 1 / ((n : ℝ) + 1)) * velocity1D uR)
            Filter.atTop (𝓝 (uR 1)) := by
          rw [← h1Eq]
          exact h0Lim.mul tendsto_const_nhds
        exact h1Lim
      · exact tendsto_const_nhds
    have huSeqWithin : Filter.Tendsto uSeq Filter.atTop (𝓝[admissibleSet1D] uR) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within uSeq huSeqLim
        (Filter.Eventually.of_forall huSeqAdm)
    have hLimF : Filter.Tendsto (fun n ↦ fNum uL (uSeq n)) Filter.atTop (𝓝 (fNum uL uR)) :=
      hCont.tendsto.comp huSeqWithin
    have hLimE : Filter.Tendsto (fun n ↦ etecFlux1D K γ uL (uSeq n)) Filter.atTop
        (𝓝 (etecFlux1D K γ uL uR)) :=
      (continuousOn_etecFlux1D K hγ huL uR huR).tendsto.comp huSeqWithin
    have hEqSeq : (fun n ↦ fNum uL (uSeq n)) = (fun n ↦ etecFlux1D K γ uL (uSeq n)) := by
      funext n
      exact unique_ec_tec_kep_pep_of_const_v hK hγ hEC hTEC hKEP hPEP
        huL (huSeqAdm n) (huSeqVel n) (huSeqNe n)
    rw [hEqSeq] at hLimF
    exact tendsto_nhds_unique hLimF hLimE

/-- **Lemma 2.11**: for `1 < γ`, `0 < K`, and constant pressure `p_L = p_R`, any consistent EC,
TEC, KEP, and PEP numerical flux has perturbation `χ := f_ρ - ⦃ρ⦄_{log} ⦃v⦄` vanishing when
`v_L = v_R`, momentum flux `f_{ρv} = f_ρ ⦃v⦄ + ⦃p⦄`, and (for `ρ_L ≠ ρ_R`) potential-temperature
flux `f_{ρθ} = (ρθ) ⦃v⦄ + ((ρθ) / ⦃ρ⦄_{log}) χ`. -/
theorem ec_tec_kep_pep_of_const_p {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hCons : ∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u)
    (hEC : IsECFlux fNum) (hKEP : IsKEPFlux K γ fNum) (hPEP : IsPEPFlux K γ fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hp : pressureTheta1D K γ uL = pressureTheta1D K γ uR) :
    let χ :=
      fNum uL uR 0 -
        Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR)
    (velocity1D uL = velocity1D uR → χ = 0) ∧
      fNum uL uR 1 =
        fNum uL uR 0 * arithMean (velocity1D uL) (velocity1D uR) +
          arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) ∧
      (uL 0 ≠ uR 0 →
        fNum uL uR 2 =
          uL 2 * arithMean (velocity1D uL) (velocity1D uR) +
            (uL 2 / Real.logarithmicMean (uL 0) (uR 0)) * χ) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    have hLem7 := ec_pep_flux_of_const_pv hK hγ hCons hEC hPEP huL huR hv hp
    rw [hLem7.1, hv, arithMean_self, sub_self]
  · rw [hKEP uL huL uR huR]
    ring
  · intro h0
    have hec := ec_flux_rhotheta_of_const_pv_of_ne hK hγ huL huR hp hEC h0
    have hlogNe : Real.logarithmicMean (uL 0) (uR 0) ≠ 0 :=
      (Real.logarithmicMean_pos huL.1 huR.1).ne'
    have h2ne : uL 2 ≠ 0 := huL.2.ne'
    rw [hec]
    field_simp
    ring

/-- **Lemma 2.11** (full continuous form, `section2.tex:243-255`): for `1 < γ`, `0 < K`, and
ALL admissible states `uL, uR ∈ admissibleSet1D` with constant pressure `p_L = p_R` (including
`ρ_L = ρ_R`), any consistent EC, KEP, and PEP numerical flux continuous within `admissibleSet1D`
at `uR` satisfies all three perturbation identities with
`χ := f_ρ - ⦃ρ⦄_{log} ⦃v⦄`. -/
theorem ec_tec_kep_pep_of_const_p_continuous {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hCons : ∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u)
    (hEC : IsECFlux fNum) (hKEP : IsKEPFlux K γ fNum) (hPEP : IsPEPFlux K γ fNum)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hp : pressureTheta1D K γ uL = pressureTheta1D K γ uR)
    (hCont : ContinuousWithinAt (fun y ↦ fNum uL y) admissibleSet1D uR) :
    let χ :=
      fNum uL uR 0 -
        Real.logarithmicMean (uL 0) (uR 0) * arithMean (velocity1D uL) (velocity1D uR)
    (velocity1D uL = velocity1D uR → χ = 0) ∧
      fNum uL uR 1 =
        fNum uL uR 0 * arithMean (velocity1D uL) (velocity1D uR) +
          arithMean (pressureTheta1D K γ uL) (pressureTheta1D K γ uR) ∧
      fNum uL uR 2 =
        uL 2 * arithMean (velocity1D uL) (velocity1D uR) +
          (uL 2 / Real.logarithmicMean (uL 0) (uR 0)) * χ := by
  dsimp only
  have hBase := ec_tec_kep_pep_of_const_p hK hγ hCons hEC hKEP hPEP huL huR hp
  refine ⟨hBase.1, hBase.2.1, ?_⟩
  by_cases h0 : uL 0 ≠ uR 0
  · exact hBase.2.2 h0
  · push Not at h0
    let uSeq : ℕ → Fin 3 → ℝ := fun n ↦ ![uR 0 + 1 / ((n : ℝ) + 1), uR 1, uR 2]
    have huSeqAdm : ∀ n : ℕ, uSeq n ∈ admissibleSet1D := by
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by dsimp [uSeq]; linarith [huR.1], huR.2⟩
    have huSeqP : ∀ n : ℕ, pressureTheta1D K γ uL = pressureTheta1D K γ (uSeq n) :=
      fun _ ↦ hp
    have huSeqNe : ∀ n : ℕ, uL 0 ≠ uSeq n 0 := by
      intro n hEq
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [uSeq] at hEq
      linarith
    have huSeqLim : Filter.Tendsto uSeq Filter.atTop (𝓝 uR) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · change Filter.Tendsto (fun n : ℕ ↦ uR 0 + 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (uR 0))
        simpa using (tendsto_const_nhds (x := uR 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
      · change Filter.Tendsto (fun _ : ℕ ↦ uR 1) Filter.atTop (𝓝 (uR 1))
        exact tendsto_const_nhds
      · change Filter.Tendsto (fun _ : ℕ ↦ uR 2) Filter.atTop (𝓝 (uR 2))
        exact tendsto_const_nhds
    have huSeqWithin : Filter.Tendsto uSeq Filter.atTop (𝓝[admissibleSet1D] uR) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within uSeq huSeqLim
        (Filter.Eventually.of_forall huSeqAdm)
    have hLimF : Filter.Tendsto (fun n ↦ fNum uL (uSeq n)) Filter.atTop (𝓝 (fNum uL uR)) :=
      hCont.tendsto.comp huSeqWithin
    have hLim2 :
        Filter.Tendsto (fun n ↦ fNum uL (uSeq n) 2) Filter.atTop (𝓝 (fNum uL uR 2)) :=
      (continuous_apply (2 : Fin 3)).continuousAt.tendsto.comp hLimF
    have hLim0 :
        Filter.Tendsto (fun n ↦ fNum uL (uSeq n) 0) Filter.atTop (𝓝 (fNum uL uR 0)) :=
      (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp hLimF
    have h0Lim : Filter.Tendsto (fun n : ℕ ↦ uSeq n 0) Filter.atTop (𝓝 (uR 0)) :=
      (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp huSeqLim
    have hLimVel : Filter.Tendsto (fun n ↦ velocity1D (uSeq n)) Filter.atTop
        (𝓝 (velocity1D uR)) := by
      change Filter.Tendsto (fun n : ℕ ↦ uR 1 / uSeq n 0) Filter.atTop (𝓝 (uR 1 / uR 0))
      exact (tendsto_const_nhds (x := uR 1)).div h0Lim huR.1.ne'
    have hLimLog : Filter.Tendsto (fun n ↦ Real.logarithmicMean (uL 0) (uSeq n 0))
        Filter.atTop (𝓝 (Real.logarithmicMean (uL 0) (uR 0))) :=
      (continuousAt_logarithmicMean_right huL.1 huR.1).tendsto.comp h0Lim
    have hLogNe : Real.logarithmicMean (uL 0) (uR 0) ≠ 0 :=
      (Real.logarithmicMean_pos huL.1 huR.1).ne'
    have hLimArithVel :
        Filter.Tendsto (fun n ↦ arithMean (velocity1D uL) (velocity1D (uSeq n)))
          Filter.atTop (𝓝 (arithMean (velocity1D uL) (velocity1D uR))) :=
      (tendsto_const_nhds.add hLimVel).div_const 2
    have hLimRHS : Filter.Tendsto
        (fun n ↦ uL 2 * arithMean (velocity1D uL) (velocity1D (uSeq n)) +
          (uL 2 / Real.logarithmicMean (uL 0) (uSeq n 0)) *
            (fNum uL (uSeq n) 0 -
              Real.logarithmicMean (uL 0) (uSeq n 0) *
                arithMean (velocity1D uL) (velocity1D (uSeq n))))
        Filter.atTop
        (𝓝 (uL 2 * arithMean (velocity1D uL) (velocity1D uR) +
          (uL 2 / Real.logarithmicMean (uL 0) (uR 0)) *
            (fNum uL uR 0 -
              Real.logarithmicMean (uL 0) (uR 0) *
                arithMean (velocity1D uL) (velocity1D uR)))) :=
      (tendsto_const_nhds.mul hLimArithVel).add
        ((tendsto_const_nhds.div hLimLog hLogNe).mul
          (hLim0.sub (hLimLog.mul hLimArithVel)))
    have hEqSeq : (fun n ↦ fNum uL (uSeq n) 2) =
        (fun n ↦ uL 2 * arithMean (velocity1D uL) (velocity1D (uSeq n)) +
          (uL 2 / Real.logarithmicMean (uL 0) (uSeq n 0)) *
            (fNum uL (uSeq n) 0 -
              Real.logarithmicMean (uL 0) (uSeq n 0) *
                arithMean (velocity1D uL) (velocity1D (uSeq n)))) := by
      funext n
      exact (ec_tec_kep_pep_of_const_p hK hγ hCons hEC hKEP hPEP
        huL (huSeqAdm n) (huSeqP n)).2.2 (huSeqNe n)
    rw [hEqSeq] at hLim2
    exact tendsto_nhds_unique hLim2 hLimRHS

/-- **Converse of Lemma 2.11** (`section2.tex:267-276`): for `0 < K` and `1 < γ`, any symmetric
perturbation `χ` on `admissibleSet1D` that vanishes when `velocity1D a = velocity1D b` yields
an EC flux `ecFlux1D K γ (fun a b ↦ ⦃ρ⦄_{log} ⦃v⦄ + χ a b)` that is consistent, symmetric,
TEC on all constant-pressure state pairs, EC, KEP, and PEP on `admissibleSet1D`. -/
theorem const_p_perturbation_is_ec_tec_kep_pep {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {χ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, χ a b = χ b a)
    (hVanish : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D,
      velocity1D a = velocity1D b → χ a b = 0) :
    let fNum := ecFlux1D K γ
      (fun a b ↦
        Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b) + χ a b)
    (∀ u ∈ admissibleSet1D, fNum u u = eulerFluxTheta1D K γ u) ∧
      (∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, fNum a b = fNum b a) ∧
      (∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D,
        pressureTheta1D K γ a = pressureTheta1D K γ b →
        -(1 / 2 : ℝ) * jump ((a 1) ^ 2 / (a 0) ^ 2) ((b 1) ^ 2 / (b 0) ^ 2) * fNum a b 0 +
            jump (velocity1D a) (velocity1D b) * fNum a b 1 +
            γ / (γ - 1) * K * jump ((a 2) ^ (γ - 1)) ((b 2) ^ (γ - 1)) * fNum a b 2 -
            K * jump ((a 2) ^ γ * velocity1D a) ((b 2) ^ γ * velocity1D b) = 0) ∧
      IsECFlux fNum ∧
      IsKEPFlux K γ fNum ∧
      IsPEPFlux K γ fNum := by
  dsimp only
  let fRho : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
    fun a b ↦ Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b) + χ a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hpos : 0 < u 0 / u 2 := div_pos hu.1 hu.2
    have hχ : χ u u = 0 := hVanish u hu u hu rfl
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, ecFlux1D_zero, eulerFluxTheta1D_zero, hχ,
        Real.logarithmicMean_self hu.1.le, arithMean_self, velocity1D_apply, add_zero]
      exact mul_div_cancel₀ _ hu.1.ne'
    · simp only [Fin.mk_one, ecFlux1D_one, eulerFluxTheta1D_one, hχ,
        Real.logarithmicMean_self hu.1.le, arithMean_self, velocity1D_apply, add_zero]
      rw [mul_div_cancel₀ _ hu.1.ne']
      ring
    · simp only [Fin.reduceFinMk, ecFlux1D_two, eulerFluxTheta1D_two, hχ,
        Real.logarithmicMean_self hu.1.le, Real.logarithmicMean_self hpos.le, arithMean_self,
        velocity1D_apply, add_zero]
      field_simp [hu.1.ne', hu.2.ne']
  · intro a ha b hb
    have hf0 : fRho a b = fRho b a := by
      simp only [fRho, Real.logarithmicMean_comm, arithMean_comm, hSym a ha b hb]
    ext i
    fin_cases i
    · exact hf0
    · change ecFlux1D K γ fRho a b 1 = ecFlux1D K γ fRho b a 1
      simp only [ecFlux1D_one, hf0, arithMean_apply]
      ring
    · change ecFlux1D K γ fRho a b 2 = ecFlux1D K γ fRho b a 2
      simp only [ecFlux1D_two, hf0]
      rw [Real.logarithmicMean_comm (a 0 / a 2)]
  · intro a ha b hb hp
    have h2 : a 2 = b 2 := rhotheta_eq_of_pressureTheta1D_eq hK hγ ha hb hp
    have hsq : jump ((a 1) ^ 2 / (a 0) ^ 2) ((b 1) ^ 2 / (b 0) ^ 2) =
        2 * jump (velocity1D a) (velocity1D b) * arithMean (velocity1D a) (velocity1D b) := by
      have h := jump_sq (velocity1D a) (velocity1D b)
      simp only [velocity1D_apply, div_pow] at h
      exact h
    simp only [ecFlux1D_zero, ecFlux1D_one, h2, hsq, pressureTheta1D_apply, jump_apply,
      arithMean_apply]
    ring
  · intro a ha b hb
    have ha_pos : 0 < a 0 / a 2 := div_pos ha.1 ha.2
    have hb_pos : 0 < b 0 / b 2 := div_pos hb.1 hb.2
    have hpos := Real.logarithmicMean_pos ha_pos hb_pos
    have hlog := Real.logarithmicMean_mul_sub_log ha_pos hb_pos
    simp only [ecFlux1D_zero, ecFlux1D_two, jump_apply]
    field_simp [hpos.ne']
    linear_combination fRho a b * (-hlog)
  · exact isKEPFlux_ecFlux1D K γ fRho
  · intro a ha b hb hv hp
    have h2 : a 2 = b 2 := rhotheta_eq_of_pressureTheta1D_eq hK hγ ha hb hp
    have hχ : χ a b = 0 := hVanish a ha b hb hv
    refine ⟨?_, ?_⟩
    · simp only [ecFlux1D_one, ecFlux1D_zero, hv, hp, arithMean_self]
      ring
    · simp only [ecFlux1D_two, hχ, hv, arithMean_self, add_zero, ← h2]
      have hdivL : a 0 / a 2 = (a 2)⁻¹ * a 0 := by ring
      have hdivR : b 0 / a 2 = (a 2)⁻¹ * b 0 := by ring
      rw [hdivL, hdivR, Real.logarithmicMean_smul (inv_nonneg.mpr ha.2.le)]
      have hlogPos : 0 < Real.logarithmicMean (a 0) (b 0) :=
        Real.logarithmicMean_pos ha.1 hb.1
      have h2ne : a 2 ≠ 0 := ha.2.ne'
      have hlogNe : Real.logarithmicMean (a 0) (b 0) ≠ 0 := hlogPos.ne'
      field_simp

/-- Symmetry of the constant-pressure density perturbation `χ` in Lemma 2.11
(`section2.tex:244-254`) when `fNum` is symmetric on `admissibleSet1D`. -/
theorem chi_symm_of_symm {fNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, fNum a b = fNum b a) :
    let χ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦
      fNum a b 0 - Real.logarithmicMean (a 0) (b 0) * arithMean (velocity1D a) (velocity1D b)
    ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, χ a b = χ b a := by
  intro χ a ha b hb
  simp only [χ, congr_fun (hSym a ha b hb) 0, Real.logarithmicMean_comm, arithMean_comm]

end Characterization

/-! ### 4. Convexity of Admissible States and Corollary 2.12 (Pressure Positivity) -/

section Positivity

/-- Convexity of the 1D admissible state set `admissibleSet1D` (`section2.tex:282-285`). -/
theorem convex_admissibleSet1D : Convex ℝ admissibleSet1D := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb _
  exact ⟨add_pos (mul_pos ha hx.1) (mul_pos hb hy.1),
    add_pos (mul_pos ha hx.2) (mul_pos hb hy.2)⟩

/-- **Corollary 2.12**: for `1 < γ ≤ 2`, `0 < K`, `0 < dx`, `0 ≤ dt`, local Lax-Friedrichs wave
speeds `lamL ≥ max |v_L| |v_C|`, `lamR ≥ max |v_C| |v_R|`, global bound `lam ≥ max lamL lamR`
(`0 < lam`), and CFL condition `dt ≤ dx / (2 * lam)`, the first-order explicit Euler finite-volume
update with potential-temperature flux `f^{num}_{ρθ} = ⦃ρθ⦄_γ ⦃v⦄ - (λ / 2) ⟦ρθ⟧` preserves
non-negativity of `ρθ` and pressure `p = K (ρθ)^γ`. -/
theorem fv_pressure_positivity_of_stolarskyFlux {K γ dx dt lamL lamR lam : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hK : 0 < K) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    {uL uC uR : Fin 3 → ℝ}
    (huL : uL ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huR : uR ∈ admissibleSet1D)
    (hlamL : max |velocity1D uL| |velocity1D uC| ≤ lamL)
    (hlamR : max |velocity1D uC| |velocity1D uR| ≤ lamR)
    (hlam : max lamL lamR ≤ lam) (hlamPos : 0 < lam)
    (hcfl : dt ≤ dx / (2 * lam)) :
    let fR :=
      Real.stolarskyDiffMean γ (uC 2) (uR 2) * arithMean (velocity1D uC) (velocity1D uR) -
        (lamR / 2) * jump (uC 2) (uR 2)
    let fL :=
      Real.stolarskyDiffMean γ (uL 2) (uC 2) * arithMean (velocity1D uL) (velocity1D uC) -
        (lamL / 2) * jump (uL 2) (uC 2)
    0 ≤ uC 2 - (dt / dx) * (fR - fL) ∧
      0 ≤ K * (uC 2 - (dt / dx) * (fR - fL)) ^ γ := by
  dsimp only
  have hlamL_le : lamL ≤ lam := le_trans (le_max_left _ _) hlam
  have hlamR_le : lamR ≤ lam := le_trans (le_max_right _ _) hlam
  have hlamL_nonneg : 0 ≤ lamL := le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) hlamL
  have hlamR_nonneg : 0 ≤ lamR := le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) hlamR
  have hcfl1 : 0 ≤ 1 - (dt / dx) * (lamL + lamR) := by
    have hprod : (dt / dx) * (lamL + lamR) ≤ 1 := by
      have h1 : (dt / dx) * (lamL + lamR) ≤ (dx / (2 * lam) / dx) * (2 * lam) := by
        apply mul_le_mul (div_le_div_of_nonneg_right hcfl hdx.le) (by linarith)
          (add_nonneg hlamL_nonneg hlamR_nonneg)
          (div_nonneg (div_nonneg hdx.le (by linarith)) hdx.le)
      have h2 : (dx / (2 * lam) / dx) * (2 * lam) = 1 := by
        have hdx0 : dx ≠ 0 := hdx.ne'
        have h2lam0 : 2 * lam ≠ 0 := by linarith
        field_simp
      linarith
    linarith
  have hR_nonneg :
      0 ≤ lamR * (uC 2 + uR 2) -
        Real.stolarskyDiffMean γ (uC 2) (uR 2) * (velocity1D uC + velocity1D uR) := by
    have hmR_nonneg : 0 ≤ Real.stolarskyDiffMean γ (uC 2) (uR 2) :=
      Real.stolarskyDiffMean_nonneg _ _ _
    have hmR_le : Real.stolarskyDiffMean γ (uC 2) (uR 2) ≤ (uC 2 + uR 2) / 2 :=
      Real.stolarskyDiffMean_le_arithMean hγ1 hγ2 huC.2.le huR.2.le
    have habsR : |velocity1D uC + velocity1D uR| ≤ 2 * lamR := by
      have h1 : |velocity1D uC| ≤ lamR := le_trans (le_max_left _ _) hlamR
      have h2 : |velocity1D uR| ≤ lamR := le_trans (le_max_right _ _) hlamR
      linarith [abs_add_le (velocity1D uC) (velocity1D uR)]
    have hmul1 : Real.stolarskyDiffMean γ (uC 2) (uR 2) * (velocity1D uC + velocity1D uR) ≤
        Real.stolarskyDiffMean γ (uC 2) (uR 2) * |velocity1D uC + velocity1D uR| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hmR_nonneg
    have hmul2 : Real.stolarskyDiffMean γ (uC 2) (uR 2) * |velocity1D uC + velocity1D uR| ≤
        ((uC 2 + uR 2) / 2) * (2 * lamR) :=
      mul_le_mul hmR_le habsR (abs_nonneg _) (by linarith [huC.2, huR.2])
    linarith
  have hL_nonneg :
      0 ≤ lamL * (uL 2 + uC 2) +
        Real.stolarskyDiffMean γ (uL 2) (uC 2) * (velocity1D uL + velocity1D uC) := by
    have hmL_nonneg : 0 ≤ Real.stolarskyDiffMean γ (uL 2) (uC 2) :=
      Real.stolarskyDiffMean_nonneg _ _ _
    have hmL_le : Real.stolarskyDiffMean γ (uL 2) (uC 2) ≤ (uL 2 + uC 2) / 2 :=
      Real.stolarskyDiffMean_le_arithMean hγ1 hγ2 huL.2.le huC.2.le
    have habsL : |velocity1D uL + velocity1D uC| ≤ 2 * lamL := by
      have h1 : |velocity1D uL| ≤ lamL := le_trans (le_max_left _ _) hlamL
      have h2 : |velocity1D uC| ≤ lamL := le_trans (le_max_right _ _) hlamL
      linarith [abs_add_le (velocity1D uL) (velocity1D uC)]
    have hmul1 : Real.stolarskyDiffMean γ (uL 2) (uC 2) * (-(velocity1D uL + velocity1D uC)) ≤
        Real.stolarskyDiffMean γ (uL 2) (uC 2) * |velocity1D uL + velocity1D uC| :=
      mul_le_mul_of_nonneg_left (neg_le_abs _) hmL_nonneg
    have hmul2 : Real.stolarskyDiffMean γ (uL 2) (uC 2) * |velocity1D uL + velocity1D uC| ≤
        ((uL 2 + uC 2) / 2) * (2 * lamL) :=
      mul_le_mul hmL_le habsL (abs_nonneg _) (by linarith [huL.2, huC.2])
    linarith
  have hstep : 0 ≤ uC 2 - (dt / dx) *
      ((Real.stolarskyDiffMean γ (uC 2) (uR 2) * arithMean (velocity1D uC) (velocity1D uR) -
          (lamR / 2) * jump (uC 2) (uR 2)) -
        (Real.stolarskyDiffMean γ (uL 2) (uC 2) * arithMean (velocity1D uL) (velocity1D uC) -
          (lamL / 2) * jump (uL 2) (uC 2))) := by
    have hid : uC 2 - (dt / dx) *
        ((Real.stolarskyDiffMean γ (uC 2) (uR 2) * arithMean (velocity1D uC) (velocity1D uR) -
            (lamR / 2) * jump (uC 2) (uR 2)) -
          (Real.stolarskyDiffMean γ (uL 2) (uC 2) * arithMean (velocity1D uL) (velocity1D uC) -
            (lamL / 2) * jump (uL 2) (uC 2))) =
        (1 - (dt / dx) * (lamL + lamR)) * uC 2 +
          (dt / (2 * dx)) * (lamR * (uC 2 + uR 2) -
            Real.stolarskyDiffMean γ (uC 2) (uR 2) * (velocity1D uC + velocity1D uR)) +
          (dt / (2 * dx)) * (lamL * (uL 2 + uC 2) +
            Real.stolarskyDiffMean γ (uL 2) (uC 2) * (velocity1D uL + velocity1D uC)) := by
      simp only [arithMean_apply, jump_apply]
      ring
    rw [hid]
    have hdt2dx : 0 ≤ dt / (2 * dx) := div_nonneg hdt (by linarith)
    exact add_nonneg
      (add_nonneg (mul_nonneg hcfl1 huC.2.le) (mul_nonneg hdt2dx hR_nonneg))
      (mul_nonneg hdt2dx hL_nonneg)
  exact ⟨hstep, mul_nonneg hK.le (Real.rpow_nonneg hstep γ)⟩

end Positivity

end Papers.arxiv_2509_10311
