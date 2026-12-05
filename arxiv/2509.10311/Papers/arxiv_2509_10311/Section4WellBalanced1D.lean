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

public import Papers.arxiv_2509_10311.Section4DGSEM1D

/-!
# Section 4: Well-Balanced 1D DGSEM Discretization and GLL Witness

Formalization of the well-balancedness results and GLL `P = 2` non-vacuity witness for the
one-dimensional flux-differencing DGSEM discretization with non-conservative geopotential source
terms (`section4.tex`):
- Lemma 4.3 (`\label{lemmaTDGSEM}`, `section4.tex:194-221`): well-balancedness of 1D DGSEM for
  constant background temperature `T` with arbitrary exterior hydrostatic boundary states
  (`dgsem1d_well_balanced_isothermal`, `dgsem1d_well_balanced_isothermal_tec`,
  `dgsem1d_well_balanced_isothermal_etec`).
- Lemma 4.4 (`section4.tex:224-237`): well-balancedness of 1D DGSEM for constant background
  potential temperature `θ` with arbitrary exterior hydrostatic boundary states
  (`dgsem1d_well_balanced_isentropic`, `dgsem1d_well_balanced_isentropic_tec`,
  `dgsem1d_well_balanced_isentropic_etec`).
- GLL `P = 2` (`N = 3` LGL nodes) non-vacuity witness (`gll_two_section4_dgsem1d_witness`) on
  dry-air parameters instantiating Lemmas 4.1, 4.2 (TEC and ETEC), 4.3, and 4.4 with discontinuous
  boundary geopotentials.

## Main declarations

- `dgsem1dHydrostaticRHS`
- `dgsem1d_well_balanced_isothermal`, `dgsem1d_well_balanced_isothermal_tec`,
  `dgsem1d_well_balanced_isothermal_etec` (Lemma 4.3)
- `dgsem1d_well_balanced_isentropic`, `dgsem1d_well_balanced_isentropic_tec`,
  `dgsem1d_well_balanced_isentropic_etec` (Lemma 4.4)
- `gll_two_section4_dgsem1d_witness`

## Source correspondence

- `section4.tex` (`\label{sec:dgsem}`, `section4.tex:194-237`).

## Formalization notes

None.
-/

@[expose] public section

open NumericalAnalysis
open NumericalAnalysis.SummationByParts

namespace Papers.arxiv_2509_10311

/-- 1D DGSEM semi-discrete right-hand side for an augmented state `(u, φ)` with exterior
boundary states `(uL_ext, phiL_ext)` and `(uR_ext, phiR_ext)`, conservative volume flux `fVol`,
and non-conservative geopotential flux `geopotentialNonconsFlux1D rhoMean`. -/
noncomputable def dgsem1dHydrostaticRHS {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (K γ : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ) (hN : 2 ≤ N) : Fin N → Fin 4 → ℝ :=
  let w : Fin N → Fin 4 → ℝ := fun k ↦ augState1D (u k) (phi k)
  let wL_ext := augState1D uL_ext phiL_ext
  let wR_ext := augState1D uR_ext phiR_ext
  let gNum := geopotentialNonconsFlux1D rhoMean
  nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fVol gNum
    (fVol wL_ext (w ⟨0, by omega⟩)) (fVol (w ⟨N - 1, by omega⟩) wR_ext)
    (gNum (w ⟨0, by omega⟩) wL_ext) (gNum (w ⟨N - 1, by omega⟩) wR_ext) w

theorem dgsem1dHydrostaticRHS_def {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (K γ : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ) (hN : 2 ≤ N) :
    dgsem1dHydrostaticRHS p D K γ rhoMean fVol uL_ext uR_ext phiL_ext phiR_ext phi u hN =
      let w : Fin N → Fin 4 → ℝ := fun k ↦ augState1D (u k) (phi k)
      let wL_ext := augState1D uL_ext phiL_ext
      let wR_ext := augState1D uR_ext phiR_ext
      let gNum := geopotentialNonconsFlux1D rhoMean
      nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fVol gNum
        (fVol wL_ext (w ⟨0, by omega⟩)) (fVol (w ⟨N - 1, by omega⟩) wR_ext)
        (gNum (w ⟨0, by omega⟩) wL_ext) (gNum (w ⟨N - 1, by omega⟩) wR_ext) w := rfl

@[simp, grind =]
theorem dgsem1dHydrostaticRHS_apply {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (K γ : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ) (hN : 2 ≤ N) (i : Fin N) :
    dgsem1dHydrostaticRHS p D K γ rhoMean fVol uL_ext uR_ext phiL_ext phiR_ext phi u hN i =
      let w : Fin N → Fin 4 → ℝ := fun k ↦ augState1D (u k) (phi k)
      let wL_ext := augState1D uL_ext phiL_ext
      let wR_ext := augState1D uR_ext phiR_ext
      let gNum := geopotentialNonconsFlux1D rhoMean
      nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fVol gNum
        (fVol wL_ext (w ⟨0, by omega⟩)) (fVol (w ⟨N - 1, by omega⟩) wR_ext)
        (gNum (w ⟨0, by omega⟩) wL_ext) (gNum (w ⟨N - 1, by omega⟩) wR_ext) w i := rfl

/-- Augmented 1D Euler flux `(f_ρ, f_{ρv}, f_{ρE}, 0)` on `(ρ, m, ρE, φ)`. -/
noncomputable def augEulerFluxEnergy1D (γ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let f := eulerFluxEnergy1D γ (projState1D w)
  ![f 0, f 1, f 2, 0]

theorem augEulerFluxEnergy1D_def (γ : ℝ) (w : Fin 4 → ℝ) :
    augEulerFluxEnergy1D γ w =
      let f := eulerFluxEnergy1D γ (projState1D w)
      ![f 0, f 1, f 2, 0] := rfl

@[simp, grind =]
theorem augEulerFluxEnergy1D_zero (γ : ℝ) (w : Fin 4 → ℝ) :
    augEulerFluxEnergy1D γ w 0 = eulerFluxEnergy1D γ (projState1D w) 0 := rfl

@[simp, grind =]
theorem augEulerFluxEnergy1D_one (γ : ℝ) (w : Fin 4 → ℝ) :
    augEulerFluxEnergy1D γ w 1 = eulerFluxEnergy1D γ (projState1D w) 1 := rfl

@[simp, grind =]
theorem augEulerFluxEnergy1D_two (γ : ℝ) (w : Fin 4 → ℝ) :
    augEulerFluxEnergy1D γ w 2 = eulerFluxEnergy1D γ (projState1D w) 2 := rfl

@[simp, grind =]
theorem augEulerFluxEnergy1D_three (γ : ℝ) (w : Fin 4 → ℝ) :
    augEulerFluxEnergy1D γ w 3 = 0 := rfl

/-- General-closure 1D DGSEM semi-discrete right-hand side for an augmented state `(u, φ)` with
physical flux `fPhys`, exterior boundary states `(uL_ext, phiL_ext)` and `(uR_ext, phiR_ext)`,
conservative volume flux `fVol`, and non-conservative geopotential flux
`geopotentialNonconsFlux1D rhoMean`. -/
noncomputable def dgsem1dHydrostaticGeneralRHS {N : ℕ} (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (fPhys : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ) (hN : 2 ≤ N) : Fin N → Fin 4 → ℝ :=
  let w : Fin N → Fin 4 → ℝ := fun k ↦ augState1D (u k) (phi k)
  let wL_ext := augState1D uL_ext phiL_ext
  let wR_ext := augState1D uR_ext phiR_ext
  let gNum := geopotentialNonconsFlux1D rhoMean
  nonconsFluxDiffRHS p D fPhys fVol gNum
    (fVol wL_ext (w ⟨0, by omega⟩)) (fVol (w ⟨N - 1, by omega⟩) wR_ext)
    (gNum (w ⟨0, by omega⟩) wL_ext) (gNum (w ⟨N - 1, by omega⟩) wR_ext) w

theorem dgsem1dHydrostaticGeneralRHS_def {N : ℕ} (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (fPhys : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ) (hN : 2 ≤ N) :
    dgsem1dHydrostaticGeneralRHS p D fPhys rhoMean fVol uL_ext uR_ext phiL_ext phiR_ext
        phi u hN =
      let w : Fin N → Fin 4 → ℝ := fun k ↦ augState1D (u k) (phi k)
      let wL_ext := augState1D uL_ext phiL_ext
      let wR_ext := augState1D uR_ext phiR_ext
      let gNum := geopotentialNonconsFlux1D rhoMean
      nonconsFluxDiffRHS p D fPhys fVol gNum
        (fVol wL_ext (w ⟨0, by omega⟩)) (fVol (w ⟨N - 1, by omega⟩) wR_ext)
        (gNum (w ⟨0, by omega⟩) wL_ext) (gNum (w ⟨N - 1, by omega⟩) wR_ext) w := rfl

@[simp, grind =]
theorem dgsem1dHydrostaticGeneralRHS_apply {N : ℕ} (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (fPhys : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ) (hN : 2 ≤ N) (i : Fin N) :
    dgsem1dHydrostaticGeneralRHS p D fPhys rhoMean fVol uL_ext uR_ext phiL_ext phiR_ext
        phi u hN i =
      let w : Fin N → Fin 4 → ℝ := fun k ↦ augState1D (u k) (phi k)
      let wL_ext := augState1D uL_ext phiL_ext
      let wR_ext := augState1D uR_ext phiR_ext
      let gNum := geopotentialNonconsFlux1D rhoMean
      nonconsFluxDiffRHS p D fPhys fVol gNum
        (fVol wL_ext (w ⟨0, by omega⟩)) (fVol (w ⟨N - 1, by omega⟩) wR_ext)
        (gNum (w ⟨0, by omega⟩) wL_ext) (gNum (w ⟨N - 1, by omega⟩) wR_ext) w i := rfl

/-- Total-energy `(ρ, ρv, ρE)` 1D DGSEM semi-discrete right-hand side for an augmented state
`(u, φ)` with physical flux `augEulerFluxEnergy1D γ`, exterior boundary states `(uL_ext, phiL_ext)`
and `(uR_ext, phiR_ext)`, conservative volume flux `fVol`, and non-conservative geopotential flux
`geopotentialNonconsFlux1D rhoMean`. -/
noncomputable def dgsem1dHydrostaticEnergyRHS {N : ℕ} (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ) (hN : 2 ≤ N) : Fin N → Fin 4 → ℝ :=
  dgsem1dHydrostaticGeneralRHS p D (augEulerFluxEnergy1D γ) rhoMean fVol
    uL_ext uR_ext phiL_ext phiR_ext phi u hN

theorem dgsem1dHydrostaticEnergyRHS_def {N : ℕ} (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ) (hN : 2 ≤ N) :
    dgsem1dHydrostaticEnergyRHS p D γ rhoMean fVol uL_ext uR_ext phiL_ext phiR_ext phi u hN =
      dgsem1dHydrostaticGeneralRHS p D (augEulerFluxEnergy1D γ) rhoMean fVol
        uL_ext uR_ext phiL_ext phiR_ext phi u hN := rfl

@[simp, grind =]
theorem dgsem1dHydrostaticEnergyRHS_apply {N : ℕ} (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ) (hN : 2 ≤ N) (i : Fin N) :
    dgsem1dHydrostaticEnergyRHS p D γ rhoMean fVol uL_ext uR_ext phiL_ext phiR_ext phi u hN i =
      dgsem1dHydrostaticGeneralRHS p D (augEulerFluxEnergy1D γ) rhoMean fVol
        uL_ext uR_ext phiL_ext phiR_ext phi u hN i := rfl

private lemma dgsem1d_hydrostatic_general_residual_eq_zero {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (pState : (Fin 3 → ℝ) → ℝ) (fPhys : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hfPhys : ∀ k : Fin N, fPhys (augState1D (u k) (phi k)) = ![0, pState (u k), 0, 0])
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hfVol : ∀ a b : Fin 4 → ℝ, a 1 = 0 → b 1 = 0 →
      fVol a b = ![0, arithMean (pState (projState1D a)) (pState (projState1D b)), 0, 0])
    (hvelL : uL_ext 1 = 0) (hvelR : uR_ext 1 = 0)
    (hpair : ∀ a b : Fin N,
      2 * fVol (augState1D (u a) (phi a)) (augState1D (u b) (phi b)) 1 +
        geopotentialNonconsFlux1D rhoMean
          (augState1D (u a) (phi a)) (augState1D (u b) (phi b)) 1 =
        2 * pState (u a))
    (hpairL :
      2 * fVol (augState1D uL_ext phiL_ext) (augState1D (u ⟨0, by omega⟩) (phi ⟨0, by omega⟩)) 1 +
        geopotentialNonconsFlux1D rhoMean
          (augState1D (u ⟨0, by omega⟩) (phi ⟨0, by omega⟩)) (augState1D uL_ext phiL_ext) 1 =
      2 * pState (u ⟨0, by omega⟩))
    (hpairR :
      2 * fVol (augState1D (u ⟨N - 1, by omega⟩) (phi ⟨N - 1, by omega⟩))
          (augState1D uR_ext phiR_ext) 1 +
        geopotentialNonconsFlux1D rhoMean
          (augState1D (u ⟨N - 1, by omega⟩) (phi ⟨N - 1, by omega⟩))
          (augState1D uR_ext phiR_ext) 1 =
      2 * pState (u ⟨N - 1, by omega⟩))
    (i : Fin N) :
    dgsem1dHydrostaticGeneralRHS p D fPhys rhoMean fVol uL_ext uR_ext phiL_ext phiR_ext
      phi u hN i = 0 := by
  rw [dgsem1dHydrostaticGeneralRHS_apply]
  dsimp only
  let w : Fin N → Fin 4 → ℝ := fun k ↦ augState1D (u k) (phi k)
  let wL_ext := augState1D uL_ext phiL_ext
  let wR_ext := augState1D uR_ext phiR_ext
  let gNum := geopotentialNonconsFlux1D rhoMean
  have heqFlux : ∀ k : Fin N, fPhys (w k) = ![0, pState (u k), 0, 0] := hfPhys
  have hfSurfL : fVol wL_ext (w ⟨0, by omega⟩) =
      ![0, arithMean (pState uL_ext) (pState (u ⟨0, by omega⟩)), 0, 0] := by
    simpa [wL_ext, w] using hfVol wL_ext (w ⟨0, by omega⟩) hvelL (hvel ⟨0, by omega⟩)
  have hfSurfR : fVol (w ⟨N - 1, by omega⟩) wR_ext =
      ![0, arithMean (pState (u ⟨N - 1, by omega⟩)) (pState uR_ext), 0, 0] := by
    simpa [w, wR_ext] using hfVol (w ⟨N - 1, by omega⟩) wR_ext (hvel ⟨N - 1, by omega⟩) hvelR
  have hbdy :
      boundaryPenalty p fPhys
          (fVol wL_ext (w ⟨0, by omega⟩)) (fVol (w ⟨N - 1, by omega⟩) wR_ext) w i +
        nonconsBoundaryPenalty p
          (gNum (w ⟨0, by omega⟩) wL_ext) (gNum (w ⟨N - 1, by omega⟩) wR_ext) i = 0 := by
    by_cases hi0 : i.1 = 0
    · have hN0 : 0 < N := by omega
      have hi_eq : i = ⟨0, hN0⟩ := Fin.ext hi0
      subst hi_eq
      rw [boundaryPenalty_zero hN p fPhys _ _ w, nonconsBoundaryPenalty_zero hN p _ _]
      ext c
      fin_cases c
      · simp [hfSurfL, heqFlux, gNum]
      · change (p ⟨0, by omega⟩)⁻¹ * (fVol wL_ext (w ⟨0, by omega⟩) 1 -
            fPhys (w ⟨0, by omega⟩) 1) +
          (p ⟨0, by omega⟩)⁻¹ * ((2⁻¹ : ℝ) * gNum (w ⟨0, by omega⟩) wL_ext 1) = 0
        rw [← mul_add]
        have h0 :
            (fVol wL_ext (w ⟨0, by omega⟩) 1 - fPhys (w ⟨0, by omega⟩) 1) +
              (2⁻¹ : ℝ) * gNum (w ⟨0, by omega⟩) wL_ext 1 = 0 := by
          have hf1 := congr_fun hfSurfL 1
          have he1 := congr_fun (heqFlux ⟨0, by omega⟩) 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hf1 he1
          have hp0 :
              2 * arithMean (pState uL_ext) (pState (u ⟨0, by omega⟩)) +
                gNum (w ⟨0, by omega⟩) wL_ext 1 =
              2 * pState (u ⟨0, by omega⟩) := by
            have hpL' := hpairL
            rw [hf1] at hpL'
            exact hpL'
          rw [hf1, he1]
          linarith
        rw [h0, mul_zero]
      · simp [hfSurfL, heqFlux, gNum]
      · simp [hfSurfL, heqFlux, gNum]
    · by_cases hiN : i.1 = N - 1
      · have hN1lt : N - 1 < N := Nat.sub_lt (by omega) zero_lt_one
        have hi_eq : i = ⟨N - 1, hN1lt⟩ := Fin.ext hiN
        subst hi_eq
        rw [boundaryPenalty_last hN p fPhys _ _ w, nonconsBoundaryPenalty_last hN p _ _]
        ext c
        fin_cases c
        · simp [hfSurfR, heqFlux, gNum]
        · change (p ⟨N - 1, by omega⟩)⁻¹ * (fPhys (w ⟨N - 1, by omega⟩) 1 -
              fVol (w ⟨N - 1, by omega⟩) wR_ext 1) +
            (p ⟨N - 1, by omega⟩)⁻¹ * -((2⁻¹ : ℝ) * gNum (w ⟨N - 1, by omega⟩) wR_ext 1) = 0
          rw [← mul_add]
          have hN1 :
              (fPhys (w ⟨N - 1, by omega⟩) 1 - fVol (w ⟨N - 1, by omega⟩) wR_ext 1) +
                -((2⁻¹ : ℝ) * gNum (w ⟨N - 1, by omega⟩) wR_ext 1) = 0 := by
            have hf1 := congr_fun hfSurfR 1
            have he1 := congr_fun (heqFlux ⟨N - 1, by omega⟩) 1
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hf1 he1
            have hpN :
                2 * arithMean (pState (u ⟨N - 1, by omega⟩)) (pState uR_ext) +
                  gNum (w ⟨N - 1, by omega⟩) wR_ext 1 =
                2 * pState (u ⟨N - 1, by omega⟩) := by
              have hpR' := hpairR
              rw [hf1] at hpR'
              exact hpR'
            rw [hf1, he1]
            linarith
          rw [hN1, mul_zero]
        · simp [hfSurfR, heqFlux, gNum]
        · simp [hfSurfR, heqFlux, gNum]
      · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero hi0
        have hiN' : i.1 < N - 1 := by omega
        rw [boundaryPenalty_interior p _ _ _ w hi0' hiN',
          nonconsBoundaryPenalty_interior p _ _ hi0' hiN', add_zero]
  ext c
  have hbc := congr_fun hbdy c
  simp only [Pi.add_apply, Pi.zero_apply] at hbc
  rw [nonconsFluxDiffRHS_apply, Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    add_assoc, hbc, add_zero]
  fin_cases c
  · simp [hfVol, hvel]
  · simp only [fluxDiffVolume_apply_coord, nonconsFluxDiffVolume_apply_coord]
    rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, sub_eq_add_neg, ← neg_add,
      ← Finset.sum_add_distrib]
    have hterm : ∀ n : Fin N,
        2 * D i n * fVol (w i) (w n) 1 + D i n * gNum (w i) (w n) 1 =
          D i n * (2 * pState (u i)) := fun n ↦ by
      have hp := hpair i n
      linear_combination D i n * hp
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.sum_mul, hFSBP.row_sum_eq_zero h1 i,
      zero_mul, neg_zero]
    rfl
  · simp [hfVol, hvel]
  · simp [hfVol, hvel]

private lemma isothermal_logMean_pair_general {R T C : ℝ} (hR : 0 < R) (hT : 0 < T)
    (pState : (Fin 3 → ℝ) → ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hrhoMean : ∀ a b, rhoMean a b = Real.logarithmicMean (a 0) (b 0))
    {a b : Fin 4 → ℝ}
    (ha_pos : 0 < a 0) (hb_pos : 0 < b 0)
    (ha_rho : a 0 = pState (projState1D a) / (R * T))
    (hb_rho : b 0 = pState (projState1D b) / (R * T))
    (ha_hydro : R * T * Real.log (a 0) + a 3 = C)
    (hb_hydro : R * T * Real.log (b 0) + b 3 = C)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hf1 : fVol a b 1 = arithMean (pState (projState1D a)) (pState (projState1D b))) :
    2 * fVol a b 1 + geopotentialNonconsFlux1D rhoMean a b 1 =
      2 * pState (projState1D a) := by
  have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
  have hlog : Real.log (b 0) - Real.log (a 0) = -(b 3 - a 3) / (R * T) :=
    (eq_div_iff hRT).mpr (by linarith)
  have hlm := Real.logarithmicMean_mul_sub_log hb_pos ha_pos
  have hlm_phi : Real.logarithmicMean (a 0) (b 0) * (b 3 - a 3) = R * T * (a 0 - b 0) := by
    have hneg : Real.logarithmicMean (a 0) (b 0) * (-(b 3 - a 3)) = R * T * (b 0 - a 0) := by
      calc Real.logarithmicMean (a 0) (b 0) * (-(b 3 - a 3))
        _ = Real.logarithmicMean (b 0) (a 0) * (-(b 3 - a 3)) := by
            rw [Real.logarithmicMean_comm]
        _ = R * T * (Real.logarithmicMean (b 0) (a 0) * (-(b 3 - a 3) / (R * T))) := by
            field_simp [hRT]
        _ = R * T * (Real.logarithmicMean (b 0) (a 0) * (Real.log (b 0) - Real.log (a 0))) := by
            rw [hlog]
        _ = R * T * (b 0 - a 0) := by rw [hlm]
    linarith
  have hpa : pState (projState1D a) = R * T * a 0 := by
    have h := ((eq_div_iff hRT).mp ha_rho).symm
    linarith
  have hpb : pState (projState1D b) = R * T * b 0 := by
    have h := ((eq_div_iff hRT).mp hb_rho).symm
    linarith
  simp only [geopotentialNonconsFlux1D_one, jump_apply, hrhoMean, projState1D_zero]
  rw [hf1, arithMean_apply, hlm_phi, hpa, hpb]
  ring

private lemma augTECFlux1D_hydrostatic_eq
    (K γ : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    {a b : Fin 4 → ℝ} (ha : a 1 = 0) (hb : b 1 = 0) :
    augTECFlux1D K γ rhoMean a b =
      ![0, arithMean (pressureTheta1D K γ (projState1D a))
        (pressureTheta1D K γ (projState1D b)), 0, 0] := by
  ext c
  fin_cases c
  · simp [augTECFlux1D_zero, velocity1D_apply, ha, hb]
  · simp [augTECFlux1D_one, velocity1D_apply, ha, hb]
  · simp [augTECFlux1D_two, velocity1D_apply, ha, hb]
  · rfl

/-- **General-closure Lemma 4.3 (`section4.tex:194-221`)**:
independently of the third closure equation (`ρθ`, `ρE`, or any general state pressure `pState`),
for any diagonal-norm FSBP operator `(F, x, p, D)` on `2 ≤ N` LGL nodes with `1 ∈ F`, if the
interior state `u` and exterior boundary states `(uL_ext, phiL_ext)`, `(uR_ext, phiR_ext)` are in
isothermal hydrostatic equilibrium (`v = 0`, `pState = R T ρ > 0`, `R T log ρ + φ = C`),
`fPhys` reduces to `![0, pState u, 0, 0]` at rest, and `fVol` reduces to
`![0, ⦃pState⦄, 0, 0]` at rest, then the 1D DGSEM semi-discrete residual with non-conservative
geopotential flux `⦃ρ⦄_{log} ⟦φ⟧` vanishes identically at every node `i : Fin N`. -/
theorem dgsem1d_well_balanced_isothermal_general {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {R T C : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (pState : (Fin 3 → ℝ) → ℝ) (fPhys : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hrho_pos : ∀ i, 0 < u i 0)
    (hrho : ∀ i, u i 0 = pState (u i) / (R * T))
    (hhydro : ∀ i, R * T * Real.log (u i 0) + phi i = C)
    (hvelL : uL_ext 1 = 0) (hrhoL_pos : 0 < uL_ext 0)
    (hrhoL : uL_ext 0 = pState uL_ext / (R * T))
    (hhydroL : R * T * Real.log (uL_ext 0) + phiL_ext = C)
    (hvelR : uR_ext 1 = 0) (hrhoR_pos : 0 < uR_ext 0)
    (hrhoR : uR_ext 0 = pState uR_ext / (R * T))
    (hhydroR : R * T * Real.log (uR_ext 0) + phiR_ext = C)
    (hfPhys : ∀ k : Fin N, fPhys (augState1D (u k) (phi k)) = ![0, pState (u k), 0, 0])
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hfVol : ∀ a b : Fin 4 → ℝ, a 1 = 0 → b 1 = 0 →
      fVol a b = ![0, arithMean (pState (projState1D a)) (pState (projState1D b)), 0, 0])
    (i : Fin N) :
    dgsem1dHydrostaticGeneralRHS p D fPhys (fun a b ↦ Real.logarithmicMean (a 0) (b 0)) fVol
      uL_ext uR_ext phiL_ext phiR_ext phi u hN i = 0 := by
  let w : Fin N → Fin 4 → ℝ := fun k ↦ augState1D (u k) (phi k)
  let wL_ext := augState1D uL_ext phiL_ext
  let wR_ext := augState1D uR_ext phiR_ext
  let rhoLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
  have hf1 : ∀ a b : Fin 4 → ℝ, a 1 = 0 → b 1 = 0 →
      fVol a b 1 = arithMean (pState (projState1D a)) (pState (projState1D b)) :=
    fun a b ha hb ↦ by
      have h := congr_fun (hfVol a b ha hb) 1
      simpa using h
  have hpair_node : ∀ a b : Fin N,
      2 * fVol (w a) (w b) 1 + geopotentialNonconsFlux1D rhoLog (w a) (w b) 1 =
        2 * pState (u a) := fun a b ↦ by
    simpa [w] using isothermal_logMean_pair_general hR hT pState rhoLog (fun _ _ ↦ rfl)
      (hrho_pos a) (hrho_pos b)
      (by simpa [w] using hrho a) (by simpa [w] using hrho b)
      (by simpa [w] using hhydro a) (by simpa [w] using hhydro b)
      fVol (hf1 (w a) (w b) (hvel a) (hvel b))
  have hpairL :
      2 * fVol wL_ext (w ⟨0, by omega⟩) 1 +
        geopotentialNonconsFlux1D rhoLog (w ⟨0, by omega⟩) wL_ext 1 =
      2 * pState (u ⟨0, by omega⟩) := by
    let i0 : Fin N := ⟨0, by omega⟩
    have hf1L : fVol wL_ext (w i0) 1 =
        arithMean (pState (projState1D (w i0))) (pState (projState1D wL_ext)) := by
      rw [hf1 wL_ext (w i0) hvelL (hvel i0), arithMean_comm]
    simpa [w, i0] using isothermal_logMean_pair_general hR hT pState rhoLog (fun _ _ ↦ rfl)
      (hrho_pos i0) hrhoL_pos
      (by simpa [w] using hrho i0) (by simpa [wL_ext] using hrhoL)
      (by simpa [w] using hhydro i0) (by simpa [wL_ext] using hhydroL)
      (fun x y ↦ fVol y x) hf1L
  have hpairR :
      2 * fVol (w ⟨N - 1, by omega⟩) wR_ext 1 +
        geopotentialNonconsFlux1D rhoLog (w ⟨N - 1, by omega⟩) wR_ext 1 =
      2 * pState (u ⟨N - 1, by omega⟩) := by
    let iN : Fin N := ⟨N - 1, by omega⟩
    simpa [w, iN] using isothermal_logMean_pair_general hR hT pState rhoLog (fun _ _ ↦ rfl)
      (hrho_pos iN) hrhoR_pos
      (by simpa [w] using hrho iN) (by simpa [wR_ext] using hrhoR)
      (by simpa [w] using hhydro iN) (by simpa [wR_ext] using hhydroR)
      fVol (hf1 (w iN) wR_ext (hvel iN) hvelR)
  exact dgsem1d_hydrostatic_general_residual_eq_zero hN hFSBP h1 pState fPhys rhoLog
    uL_ext uR_ext phiL_ext phiR_ext phi u hvel hfPhys fVol hfVol hvelL hvelR
    hpair_node hpairL hpairR i

/-- **Lemma 4.3 (`section4.tex:194-221`)**: for any diagonal-norm FSBP
operator `(F, x, p, D)` on `2 ≤ N` LGL nodes with `1 ∈ F`, if the interior state `u` and
arbitrary exterior boundary states `(uL_ext, phiL_ext)`, `(uR_ext, phiR_ext)` are in isothermal
hydrostatic equilibrium (`v = 0`, `p = R T ρ > 0`, `R T log ρ + φ = C`), with surface fluxes
`f^*_L = fVol(w_{L,ext}, w_0)`, `f^*_R = fVol(w_{N-1}, w_{R,ext})` and outward non-conservative
boundary fluxes `g^*_{(0,L)} = gNum(w_0, w_{L,ext})`, `g^*_{(N,R)} = gNum(w_{N-1}, w_{R,ext})`,
then the 1D DGSEM semi-discrete residual vanishes identically at every node `i : Fin N`. -/
theorem dgsem1d_well_balanced_isothermal {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ R T C : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hrho_pos : ∀ i, 0 < u i 0)
    (hrho : ∀ i, u i 0 = pressureTheta1D K γ (u i) / (R * T))
    (hhydro : ∀ i, R * T * Real.log (u i 0) + phi i = C)
    (hvelL : uL_ext 1 = 0) (hrhoL_pos : 0 < uL_ext 0)
    (hrhoL : uL_ext 0 = pressureTheta1D K γ uL_ext / (R * T))
    (hhydroL : R * T * Real.log (uL_ext 0) + phiL_ext = C)
    (hvelR : uR_ext 1 = 0) (hrhoR_pos : 0 < uR_ext 0)
    (hrhoR : uR_ext 0 = pressureTheta1D K γ uR_ext / (R * T))
    (hhydroR : R * T * Real.log (uR_ext 0) + phiR_ext = C)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hfVol : ∀ a b : Fin 4 → ℝ, a 1 = 0 → b 1 = 0 →
      fVol a b = ![0, arithMean (pressureTheta1D K γ (projState1D a))
        (pressureTheta1D K γ (projState1D b)), 0, 0])
    (i : Fin N) :
    dgsem1dHydrostaticRHS p D K γ (fun a b ↦ Real.logarithmicMean (a 0) (b 0)) fVol
      uL_ext uR_ext phiL_ext phiR_ext phi u hN i = 0 := by
  have hfPhys : ∀ k : Fin N,
      augEulerFluxTheta1D K γ (augState1D (u k) (phi k)) =
        ![0, pressureTheta1D K γ (u k), 0, 0] := fun k ↦ by
    ext c; fin_cases c <;>
      simp [augEulerFluxTheta1D_zero, augEulerFluxTheta1D_one, augEulerFluxTheta1D_two,
        augEulerFluxTheta1D_three, velocity1D_apply, hvel k]
  exact dgsem1d_well_balanced_isothermal_general hR hT hN hFSBP h1
    (pressureTheta1D K γ) (augEulerFluxTheta1D K γ)
    uL_ext uR_ext phiL_ext phiR_ext phi u hvel hrho_pos hrho hhydro
    hvelL hrhoL_pos hrhoL hhydroL hvelR hrhoR_pos hrhoR hhydroR hfPhys fVol hfVol i

/-- Concrete `augTECFlux1D` corollary of **Lemma 4.3**. -/
theorem dgsem1d_well_balanced_isothermal_tec {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ R T C : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hrho_pos : ∀ i, 0 < u i 0)
    (hrho : ∀ i, u i 0 = pressureTheta1D K γ (u i) / (R * T))
    (hhydro : ∀ i, R * T * Real.log (u i 0) + phi i = C)
    (hvelL : uL_ext 1 = 0) (hrhoL_pos : 0 < uL_ext 0)
    (hrhoL : uL_ext 0 = pressureTheta1D K γ uL_ext / (R * T))
    (hhydroL : R * T * Real.log (uL_ext 0) + phiL_ext = C)
    (hvelR : uR_ext 1 = 0) (hrhoR_pos : 0 < uR_ext 0)
    (hrhoR : uR_ext 0 = pressureTheta1D K γ uR_ext / (R * T))
    (hhydroR : R * T * Real.log (uR_ext 0) + phiR_ext = C)
    (i : Fin N) :
    let rhoLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    dgsem1dHydrostaticRHS p D K γ rhoLog (augTECFlux1D K γ rhoLog)
      uL_ext uR_ext phiL_ext phiR_ext phi u hN i = 0 :=
  dgsem1d_well_balanced_isothermal hR hT hN hFSBP h1 uL_ext uR_ext phiL_ext phiR_ext
    phi u hvel hrho_pos hrho hhydro hvelL hrhoL_pos hrhoL hhydroL hvelR hrhoR_pos hrhoR hhydroR
    (augTECFlux1D K γ (fun a b ↦ Real.logarithmicMean (a 0) (b 0)))
    (fun _ _ ha hb ↦ augTECFlux1D_hydrostatic_eq K γ _ ha hb) i

/-- Concrete ETEC (`augTECFlux1D K γ (etecRhoMean1D γ)`) corollary of **Lemma 4.3**. -/
theorem dgsem1d_well_balanced_isothermal_etec {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ R T C : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hrho_pos : ∀ i, 0 < u i 0)
    (hrho : ∀ i, u i 0 = pressureTheta1D K γ (u i) / (R * T))
    (hhydro : ∀ i, R * T * Real.log (u i 0) + phi i = C)
    (hvelL : uL_ext 1 = 0) (hrhoL_pos : 0 < uL_ext 0)
    (hrhoL : uL_ext 0 = pressureTheta1D K γ uL_ext / (R * T))
    (hhydroL : R * T * Real.log (uL_ext 0) + phiL_ext = C)
    (hvelR : uR_ext 1 = 0) (hrhoR_pos : 0 < uR_ext 0)
    (hrhoR : uR_ext 0 = pressureTheta1D K γ uR_ext / (R * T))
    (hhydroR : R * T * Real.log (uR_ext 0) + phiR_ext = C)
    (i : Fin N) :
    let rhoLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    dgsem1dHydrostaticRHS p D K γ rhoLog (augTECFlux1D K γ (etecRhoMean1D γ))
      uL_ext uR_ext phiL_ext phiR_ext phi u hN i = 0 :=
  dgsem1d_well_balanced_isothermal hR hT hN hFSBP h1 uL_ext uR_ext phiL_ext phiR_ext
    phi u hvel hrho_pos hrho hhydro hvelL hrhoL_pos hrhoL hhydroL hvelR hrhoR_pos hrhoR hhydroR
    (augTECFlux1D K γ (etecRhoMean1D γ))
    (fun _ _ ha hb ↦ augTECFlux1D_hydrostatic_eq K γ _ ha hb) i

/-- **Total-energy `(ρ, ρv, ρE)` specialization of Lemma 4.3 (`section4.tex:168-197`)**: for the
compressible Euler equations in `(ρ, ρv, ρE)` variables with
`augEulerFluxEnergy1D γ` and `pressureEnergy1D γ`, any diagonal-norm FSBP operator `(F, x, p, D)`
on `2 ≤ N` LGL nodes with `1 ∈ F` and any volume/surface flux reducing at rest (`v = 0`) to
`![0, ⦃pressureEnergy1D γ⦄, 0, 0]` preserves isothermal hydrostatic equilibrium identically. -/
theorem dgsem1d_well_balanced_isothermal_energy {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {γ R T C : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hrho_pos : ∀ i, 0 < u i 0)
    (hrho : ∀ i, u i 0 = pressureEnergy1D γ (u i) / (R * T))
    (hhydro : ∀ i, R * T * Real.log (u i 0) + phi i = C)
    (hvelL : uL_ext 1 = 0) (hrhoL_pos : 0 < uL_ext 0)
    (hrhoL : uL_ext 0 = pressureEnergy1D γ uL_ext / (R * T))
    (hhydroL : R * T * Real.log (uL_ext 0) + phiL_ext = C)
    (hvelR : uR_ext 1 = 0) (hrhoR_pos : 0 < uR_ext 0)
    (hrhoR : uR_ext 0 = pressureEnergy1D γ uR_ext / (R * T))
    (hhydroR : R * T * Real.log (uR_ext 0) + phiR_ext = C)
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hfVol : ∀ a b : Fin 4 → ℝ, a 1 = 0 → b 1 = 0 →
      fVol a b = ![0, arithMean (pressureEnergy1D γ (projState1D a))
        (pressureEnergy1D γ (projState1D b)), 0, 0])
    (i : Fin N) :
    dgsem1dHydrostaticEnergyRHS p D γ (fun a b ↦ Real.logarithmicMean (a 0) (b 0)) fVol
      uL_ext uR_ext phiL_ext phiR_ext phi u hN i = 0 := by
  have hfPhys : ∀ k : Fin N,
      augEulerFluxEnergy1D γ (augState1D (u k) (phi k)) =
        ![0, pressureEnergy1D γ (u k), 0, 0] := fun k ↦ by
    ext c; fin_cases c <;>
      simp [augEulerFluxEnergy1D_zero, augEulerFluxEnergy1D_one, augEulerFluxEnergy1D_two,
        augEulerFluxEnergy1D_three, velocity1D_apply, hvel k]
  exact dgsem1d_well_balanced_isothermal_general hR hT hN hFSBP h1
    (pressureEnergy1D γ) (augEulerFluxEnergy1D γ)
    uL_ext uR_ext phiL_ext phiR_ext phi u hvel hrho_pos hrho hhydro
    hvelL hrhoL_pos hrhoL hhydroL hvelR hrhoR_pos hrhoR hhydroR hfPhys fVol hfVol i

private lemma isentropic_stolarsky_pair_general {K γ θ₀ ρ₀ phi₀ : ℝ}
    (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (pState : (Fin 3 → ℝ) → ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hrhoMean : ∀ a b, rhoMean a b = Real.stolarskyDiffMean γ (a 0) (b 0))
    {a b : Fin 4 → ℝ}
    (ha_pos : 0 < a 0) (hb_pos : 0 < b 0)
    (ha_p : pState (projState1D a) = K * (a 0 * θ₀) ^ γ)
    (hb_p : pState (projState1D b) = K * (b 0 * θ₀) ^ γ)
    (ha_hydro : ((a 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(a 3 - phi₀) / (K * γ * θ₀ ^ γ))
    (hb_hydro : ((b 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(b 3 - phi₀) / (K * γ * θ₀ ^ γ))
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hf1 : fVol a b 1 = arithMean (pState (projState1D a)) (pState (projState1D b))) :
    2 * fVol a b 1 + geopotentialNonconsFlux1D rhoMean a b 1 =
      2 * pState (projState1D a) := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ0 : γ ≠ 0 := by linarith
  have hθγ : θ₀ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hθ₀ γ).ne'
  have hsm := Real.stolarskyDiffMean_mul_sub_rpow hγ ha_pos.le hb_pos.le
  have hdiff : ((b 0) ^ (γ - 1) - (a 0) ^ (γ - 1)) / (γ - 1) =
      -(b 3 - a 3) / (K * γ * θ₀ ^ γ) := by
    have hsub : ((b 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) -
        ((a 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) =
        -(b 3 - phi₀) / (K * γ * θ₀ ^ γ) - -(a 3 - phi₀) / (K * γ * θ₀ ^ γ) := by
      rw [hb_hydro, ha_hydro]
    have hden : K * γ * θ₀ ^ γ ≠ 0 := mul_ne_zero (mul_ne_zero hK.ne' hγ0) hθγ
    field_simp [hγ1, hden] at hsub ⊢
    linarith
  have hphi_jump : -(b 3 - a 3) =
      K * (γ / (γ - 1)) * θ₀ ^ γ * ((b 0) ^ (γ - 1) - (a 0) ^ (γ - 1)) := by
    have hden : K * γ * θ₀ ^ γ ≠ 0 := mul_ne_zero (mul_ne_zero hK.ne' hγ0) hθγ
    have hmul : -(b 3 - a 3) =
        (((b 0) ^ (γ - 1) - (a 0) ^ (γ - 1)) / (γ - 1)) * (K * γ * θ₀ ^ γ) :=
      (div_eq_iff hden).mp hdiff.symm
    rw [hmul]; field_simp [hγ1]
  have hst_phi : Real.stolarskyDiffMean γ (a 0) (b 0) * (b 3 - a 3) =
      K * θ₀ ^ γ * ((a 0) ^ γ - (b 0) ^ γ) := by
    calc Real.stolarskyDiffMean γ (a 0) (b 0) * (b 3 - a 3)
      _ = -(Real.stolarskyDiffMean γ (a 0) (b 0) * (-(b 3 - a 3))) := by ring
      _ = -(Real.stolarskyDiffMean γ (a 0) (b 0) *
            (K * (γ / (γ - 1)) * θ₀ ^ γ * ((b 0) ^ (γ - 1) - (a 0) ^ (γ - 1)))) := by
          rw [hphi_jump]
      _ = K * (γ / (γ - 1)) * θ₀ ^ γ *
            (Real.stolarskyDiffMean γ (a 0) (b 0) * ((a 0) ^ (γ - 1) - (b 0) ^ (γ - 1))) := by
          ring
      _ = K * (γ / (γ - 1)) * θ₀ ^ γ * (((γ - 1) / γ) * ((a 0) ^ γ - (b 0) ^ γ)) := by rw [hsm]
      _ = K * θ₀ ^ γ * ((a 0) ^ γ - (b 0) ^ γ) := by field_simp [hγ0, hγ1]
  have hpa : pState (projState1D a) = K * θ₀ ^ γ * (a 0) ^ γ := by
    rw [ha_p, Real.mul_rpow ha_pos.le hθ₀.le]; ring
  have hpb : pState (projState1D b) = K * θ₀ ^ γ * (b 0) ^ γ := by
    rw [hb_p, Real.mul_rpow hb_pos.le hθ₀.le]; ring
  simp only [geopotentialNonconsFlux1D_one, jump_apply, hrhoMean, projState1D_zero]
  rw [hf1, arithMean_apply, hst_phi, hpa, hpb]
  ring

/-- **General-closure Lemma 4.4 (`section4.tex:199-212`)**: independently of the third closure
equation (`ρθ`, `ρE`, or any general state pressure `pState`), for any diagonal-norm FSBP operator
`(F, x, p, D)` on `2 ≤ N` LGL nodes with `1 ∈ F`, if the interior state `u` and exterior boundary
states `(uL_ext, phiL_ext)`, `(uR_ext, phiR_ext)` are in constant-potential-temperature
hydrostatic equilibrium (`v = 0`, `ρ > 0`, `pState = K (ρ θ₀)^γ`, and
`(ρ^{γ-1} - ρ₀^{γ-1}) / (γ - 1) = -(φ - φ₀) / (K γ θ₀^γ)` with `1 < γ, 0 < K, 0 < θ₀`),
`fPhys` reduces to `![0, pState u, 0, 0]` at rest, and `fVol` reduces to
`![0, ⦃pState⦄, 0, 0]` at rest, then the 1D DGSEM semi-discrete residual with non-conservative
geopotential flux `⦃ρ⦄_γ ⟦φ⟧` vanishes identically at every node `i : Fin N`. -/
theorem dgsem1d_well_balanced_isentropic_general {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ θ₀ ρ₀ phi₀ : ℝ} (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (pState : (Fin 3 → ℝ) → ℝ) (fPhys : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hrho_pos : ∀ i, 0 < u i 0)
    (hp : ∀ i, pState (u i) = K * (u i 0 * θ₀) ^ γ)
    (hhydro : ∀ i,
      ((u i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi i - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelL : uL_ext 1 = 0) (hrhoL_pos : 0 < uL_ext 0)
    (hpL : pState uL_ext = K * (uL_ext 0 * θ₀) ^ γ)
    (hhydroL :
      ((uL_ext 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiL_ext - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelR : uR_ext 1 = 0) (hrhoR_pos : 0 < uR_ext 0)
    (hpR : pState uR_ext = K * (uR_ext 0 * θ₀) ^ γ)
    (hhydroR :
      ((uR_ext 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiR_ext - phi₀) / (K * γ * θ₀ ^ γ))
    (hfPhys : ∀ k : Fin N, fPhys (augState1D (u k) (phi k)) = ![0, pState (u k), 0, 0])
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hfVol : ∀ a b : Fin 4 → ℝ, a 1 = 0 → b 1 = 0 →
      fVol a b = ![0, arithMean (pState (projState1D a)) (pState (projState1D b)), 0, 0])
    (i : Fin N) :
    dgsem1dHydrostaticGeneralRHS p D fPhys (fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)) fVol
      uL_ext uR_ext phiL_ext phiR_ext phi u hN i = 0 := by
  let w : Fin N → Fin 4 → ℝ := fun k ↦ augState1D (u k) (phi k)
  let wL_ext := augState1D uL_ext phiL_ext
  let wR_ext := augState1D uR_ext phiR_ext
  let rhoStol : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
  have hf1 : ∀ a b : Fin 4 → ℝ, a 1 = 0 → b 1 = 0 →
      fVol a b 1 = arithMean (pState (projState1D a)) (pState (projState1D b)) :=
    fun a b ha hb ↦ by
      have h := congr_fun (hfVol a b ha hb) 1
      simpa using h
  have hpair_node : ∀ a b : Fin N,
      2 * fVol (w a) (w b) 1 + geopotentialNonconsFlux1D rhoStol (w a) (w b) 1 =
        2 * pState (u a) := fun a b ↦ by
    simpa [w] using isentropic_stolarsky_pair_general hγ hK hθ₀ pState rhoStol (fun _ _ ↦ rfl)
      (hrho_pos a) (hrho_pos b)
      (by simpa [w] using hp a) (by simpa [w] using hp b)
      (by simpa [w] using hhydro a) (by simpa [w] using hhydro b)
      fVol (hf1 (w a) (w b) (hvel a) (hvel b))
  have hpairL :
      2 * fVol wL_ext (w ⟨0, by omega⟩) 1 +
        geopotentialNonconsFlux1D rhoStol (w ⟨0, by omega⟩) wL_ext 1 =
      2 * pState (u ⟨0, by omega⟩) := by
    let i0 : Fin N := ⟨0, by omega⟩
    have hf1L : fVol wL_ext (w i0) 1 =
        arithMean (pState (projState1D (w i0))) (pState (projState1D wL_ext)) := by
      rw [hf1 wL_ext (w i0) hvelL (hvel i0), arithMean_comm]
    simpa [w, i0] using isentropic_stolarsky_pair_general hγ hK hθ₀ pState rhoStol (fun _ _ ↦ rfl)
      (hrho_pos i0) hrhoL_pos
      (by simpa [w] using hp i0) (by simpa [wL_ext] using hpL)
      (by simpa [w] using hhydro i0) (by simpa [wL_ext] using hhydroL)
      (fun x y ↦ fVol y x) hf1L
  have hpairR :
      2 * fVol (w ⟨N - 1, by omega⟩) wR_ext 1 +
        geopotentialNonconsFlux1D rhoStol (w ⟨N - 1, by omega⟩) wR_ext 1 =
      2 * pState (u ⟨N - 1, by omega⟩) := by
    let iN : Fin N := ⟨N - 1, by omega⟩
    simpa [w, iN] using isentropic_stolarsky_pair_general hγ hK hθ₀ pState rhoStol (fun _ _ ↦ rfl)
      (hrho_pos iN) hrhoR_pos
      (by simpa [w] using hp iN) (by simpa [wR_ext] using hpR)
      (by simpa [w] using hhydro iN) (by simpa [wR_ext] using hhydroR)
      fVol (hf1 (w iN) wR_ext (hvel iN) hvelR)
  exact dgsem1d_hydrostatic_general_residual_eq_zero hN hFSBP h1 pState fPhys rhoStol
    uL_ext uR_ext phiL_ext phiR_ext phi u hvel hfPhys fVol hfVol hvelL hvelR
    hpair_node hpairL hpairR i

/-- **Lemma 4.4 (`section4.tex:199-212`)**: for any diagonal-norm FSBP operator `(F, x, p, D)` on
`2 ≤ N` LGL nodes with `1 ∈ F`, if the interior state `u` and arbitrary exterior boundary states
`(uL_ext, phiL_ext)`, `(uR_ext, phiR_ext)` are in constant-potential-temperature hydrostatic
equilibrium (`v = 0`, `θ = θ₀ > 0`, `ρ > 0`, `p = K (ρ θ₀)^γ`, and
`(ρ^{γ-1} - ρ₀^{γ-1}) / (γ - 1) = -(φ - φ₀) / (K γ θ₀^γ)` with `1 < γ, 0 < K`), with surface
fluxes `f^*_L = fVol(w_{L,ext}, w_0)`, `f^*_R = fVol(w_{N-1}, w_{R,ext})` and outward
non-conservative boundary fluxes `g^*_{(0,L)} = gNum(w_0, w_{L,ext})`,
`g^*_{(N,R)} = gNum(w_{N-1}, w_{R,ext})`, then the 1D DGSEM semi-discrete residual vanishes
identically at every node `i : Fin N`. -/
theorem dgsem1d_well_balanced_isentropic {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ θ₀ ρ₀ phi₀ : ℝ} (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hrho_pos : ∀ i, 0 < u i 0)
    (hrhotheta : ∀ i, u i 2 = u i 0 * θ₀)
    (hhydro : ∀ i,
      ((u i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi i - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelL : uL_ext 1 = 0) (hrhoL_pos : 0 < uL_ext 0)
    (hrhothetaL : uL_ext 2 = uL_ext 0 * θ₀)
    (hhydroL :
      ((uL_ext 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiL_ext - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelR : uR_ext 1 = 0) (hrhoR_pos : 0 < uR_ext 0)
    (hrhothetaR : uR_ext 2 = uR_ext 0 * θ₀)
    (hhydroR :
      ((uR_ext 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiR_ext - phi₀) / (K * γ * θ₀ ^ γ))
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hfVol : ∀ a b : Fin 4 → ℝ, a 1 = 0 → b 1 = 0 →
      fVol a b = ![0, arithMean (pressureTheta1D K γ (projState1D a))
        (pressureTheta1D K γ (projState1D b)), 0, 0])
    (i : Fin N) :
    dgsem1dHydrostaticRHS p D K γ (fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)) fVol
      uL_ext uR_ext phiL_ext phiR_ext phi u hN i = 0 := by
  have hfPhys : ∀ k : Fin N,
      augEulerFluxTheta1D K γ (augState1D (u k) (phi k)) =
        ![0, pressureTheta1D K γ (u k), 0, 0] := fun k ↦ by
    ext c; fin_cases c <;>
      simp [augEulerFluxTheta1D_zero, augEulerFluxTheta1D_one, augEulerFluxTheta1D_two,
        augEulerFluxTheta1D_three, velocity1D_apply, hvel k]
  exact dgsem1d_well_balanced_isentropic_general hγ hK hθ₀ hN hFSBP h1
    (pressureTheta1D K γ) (augEulerFluxTheta1D K γ)
    uL_ext uR_ext phiL_ext phiR_ext phi u hvel hrho_pos
    (fun k ↦ by rw [pressureTheta1D_apply, hrhotheta k]) hhydro
    hvelL hrhoL_pos (by rw [pressureTheta1D_apply, hrhothetaL]) hhydroL
    hvelR hrhoR_pos (by rw [pressureTheta1D_apply, hrhothetaR]) hhydroR
    hfPhys fVol hfVol i

/-- Concrete `augTECFlux1D` corollary of **Lemma 4.4** (`section4.tex:199-212`). -/
theorem dgsem1d_well_balanced_isentropic_tec {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ θ₀ ρ₀ phi₀ : ℝ} (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hrho_pos : ∀ i, 0 < u i 0)
    (hrhotheta : ∀ i, u i 2 = u i 0 * θ₀)
    (hhydro : ∀ i,
      ((u i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi i - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelL : uL_ext 1 = 0) (hrhoL_pos : 0 < uL_ext 0)
    (hrhothetaL : uL_ext 2 = uL_ext 0 * θ₀)
    (hhydroL :
      ((uL_ext 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiL_ext - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelR : uR_ext 1 = 0) (hrhoR_pos : 0 < uR_ext 0)
    (hrhothetaR : uR_ext 2 = uR_ext 0 * θ₀)
    (hhydroR :
      ((uR_ext 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiR_ext - phi₀) / (K * γ * θ₀ ^ γ))
    (i : Fin N) :
    let rhoStol : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    dgsem1dHydrostaticRHS p D K γ rhoStol (augTECFlux1D K γ rhoStol)
      uL_ext uR_ext phiL_ext phiR_ext phi u hN i = 0 :=
  dgsem1d_well_balanced_isentropic hγ hK hθ₀ hN hFSBP h1 uL_ext uR_ext phiL_ext phiR_ext
    phi u hvel hrho_pos hrhotheta hhydro hvelL hrhoL_pos hrhothetaL hhydroL
    hvelR hrhoR_pos hrhothetaR hhydroR
    (augTECFlux1D K γ (fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)))
    (fun _ _ ha hb ↦ augTECFlux1D_hydrostatic_eq K γ _ ha hb) i

/-- Concrete ETEC (`augTECFlux1D K γ (etecRhoMean1D γ)`) corollary of **Lemma 4.4**
(`section4.tex:199-212`). -/
theorem dgsem1d_well_balanced_isentropic_etec {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ θ₀ ρ₀ phi₀ : ℝ} (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hrho_pos : ∀ i, 0 < u i 0)
    (hrhotheta : ∀ i, u i 2 = u i 0 * θ₀)
    (hhydro : ∀ i,
      ((u i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi i - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelL : uL_ext 1 = 0) (hrhoL_pos : 0 < uL_ext 0)
    (hrhothetaL : uL_ext 2 = uL_ext 0 * θ₀)
    (hhydroL :
      ((uL_ext 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiL_ext - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelR : uR_ext 1 = 0) (hrhoR_pos : 0 < uR_ext 0)
    (hrhothetaR : uR_ext 2 = uR_ext 0 * θ₀)
    (hhydroR :
      ((uR_ext 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiR_ext - phi₀) / (K * γ * θ₀ ^ γ))
    (i : Fin N) :
    let rhoStol : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    dgsem1dHydrostaticRHS p D K γ rhoStol (augTECFlux1D K γ (etecRhoMean1D γ))
      uL_ext uR_ext phiL_ext phiR_ext phi u hN i = 0 :=
  dgsem1d_well_balanced_isentropic hγ hK hθ₀ hN hFSBP h1 uL_ext uR_ext phiL_ext phiR_ext
    phi u hvel hrho_pos hrhotheta hhydro hvelL hrhoL_pos hrhothetaL hhydroL
    hvelR hrhoR_pos hrhothetaR hhydroR
    (augTECFlux1D K γ (etecRhoMean1D γ))
    (fun _ _ ha hb ↦ augTECFlux1D_hydrostatic_eq K γ _ ha hb) i

/-- **Total-energy `(ρ, ρv, ρE)` specialization of Lemma 4.4 (`section4.tex:199-212`)**: for the
compressible Euler equations in `(ρ, ρv, ρE)` variables with `augEulerFluxEnergy1D γ` and
`pressureEnergy1D γ`, any diagonal-norm FSBP operator `(F, x, p, D)` on `2 ≤ N` LGL nodes with
`1 ∈ F` and any volume/surface flux reducing at rest (`v = 0`) to
`![0, ⦃pressureEnergy1D γ⦄, 0, 0]` preserves constant-potential-temperature hydrostatic
equilibrium identically. -/
theorem dgsem1d_well_balanced_isentropic_energy {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ θ₀ ρ₀ phi₀ : ℝ} (hγ : 1 < γ) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (uL_ext uR_ext : Fin 3 → ℝ) (phiL_ext phiR_ext : ℝ)
    (phi : Fin N → ℝ) (u : Fin N → Fin 3 → ℝ)
    (hvel : ∀ i, u i 1 = 0)
    (hrho_pos : ∀ i, 0 < u i 0)
    (hp : ∀ i, pressureEnergy1D γ (u i) = K * (u i 0 * θ₀) ^ γ)
    (hhydro : ∀ i,
      ((u i 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phi i - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelL : uL_ext 1 = 0) (hrhoL_pos : 0 < uL_ext 0)
    (hpL : pressureEnergy1D γ uL_ext = K * (uL_ext 0 * θ₀) ^ γ)
    (hhydroL :
      ((uL_ext 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiL_ext - phi₀) / (K * γ * θ₀ ^ γ))
    (hvelR : uR_ext 1 = 0) (hrhoR_pos : 0 < uR_ext 0)
    (hpR : pressureEnergy1D γ uR_ext = K * (uR_ext 0 * θ₀) ^ γ)
    (hhydroR :
      ((uR_ext 0) ^ (γ - 1) - ρ₀ ^ (γ - 1)) / (γ - 1) = -(phiR_ext - phi₀) / (K * γ * θ₀ ^ γ))
    (fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hfVol : ∀ a b : Fin 4 → ℝ, a 1 = 0 → b 1 = 0 →
      fVol a b = ![0, arithMean (pressureEnergy1D γ (projState1D a))
        (pressureEnergy1D γ (projState1D b)), 0, 0])
    (i : Fin N) :
    dgsem1dHydrostaticEnergyRHS p D γ (fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)) fVol
      uL_ext uR_ext phiL_ext phiR_ext phi u hN i = 0 := by
  have hfPhys : ∀ k : Fin N,
      augEulerFluxEnergy1D γ (augState1D (u k) (phi k)) =
        ![0, pressureEnergy1D γ (u k), 0, 0] := fun k ↦ by
    ext c; fin_cases c <;>
      simp [augEulerFluxEnergy1D_zero, augEulerFluxEnergy1D_one, augEulerFluxEnergy1D_two,
        augEulerFluxEnergy1D_three, velocity1D_apply, hvel k]
  exact dgsem1d_well_balanced_isentropic_general hγ hK hθ₀ hN hFSBP h1
    (pressureEnergy1D γ) (augEulerFluxEnergy1D γ)
    uL_ext uR_ext phiL_ext phiR_ext phi u hvel hrho_pos hp hhydro
    hvelL hrhoL_pos hpL hhydroL hvelR hrhoR_pos hpR hhydroR hfPhys fVol hfVol i

/-! ### 4. GLL `P = 2` Non-Vacuity Witness -/

section Witnesses

/-- Dry-air isothermal hydrostatic state `(ρ, 0, ρθ)` at geopotential `z`. -/
noncomputable def dryAirIsoState (K γ p₀ R T z : ℝ) : Fin 3 → ℝ :=
  ![(p₀ / (R * T)) * Real.exp (-z / (R * T)), 0,
    ((p₀ * Real.exp (-z / (R * T))) / K) ^ (1 / γ)]

private lemma dryAirIsoState_pressure {K γ p₀ R T : ℝ} (hp₀ : 0 < p₀) (hK : 0 < K)
    (hγ : γ ≠ 0) (z : ℝ) :
    pressureTheta1D K γ (dryAirIsoState K γ p₀ R T z) = p₀ * Real.exp (-z / (R * T)) := by
  have hpos : 0 < p₀ * Real.exp (-z / (R * T)) / K :=
    div_pos (mul_pos hp₀ (Real.exp_pos _)) hK
  have h2 : dryAirIsoState K γ p₀ R T z 2 = ((p₀ * Real.exp (-z / (R * T))) / K) ^ (1 / γ) := rfl
  rw [pressureTheta1D_apply, h2, ← Real.rpow_mul hpos.le, one_div_mul_cancel hγ, Real.rpow_one,
    mul_div_cancel₀ _ hK.ne']

private lemma dryAirIsoState_hydro {p₀ R T z : ℝ} (hp₀ : 0 < p₀) (hR : 0 < R) (hT : 0 < T) :
    R * T * Real.log ((p₀ / (R * T)) * Real.exp (-z / (R * T))) + z =
      R * T * Real.log (p₀ / (R * T)) := by
  have hc : 0 < p₀ / (R * T) := div_pos hp₀ (mul_pos hR hT)
  have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hRT]
  ring

/-- Dry-air isentropic hydrostatic density profile `ρ(z)` for constant potential temperature
`θ₀`. -/
noncomputable def dryAirIsenDensity (γ p₀ R θ₀ z : ℝ) : ℝ :=
  (p₀ / (R * θ₀)) * (1 - ((γ - 1) / (γ * R * θ₀)) * z) ^ (1 / (γ - 1))

/-- Dry-air isentropic hydrostatic state `(ρ, 0, ρθ₀)` at geopotential `z`. -/
noncomputable def dryAirIsenState (γ p₀ R θ₀ z : ℝ) : Fin 3 → ℝ :=
  ![dryAirIsenDensity γ p₀ R θ₀ z, 0, dryAirIsenDensity γ p₀ R θ₀ z * θ₀]

private lemma dryAirIsenDensity_pos {γ p₀ R θ₀ z : ℝ} (hγ : γ = 7 / 5) (hp₀ : 0 < p₀)
    (hR : R = 287) (hθ₀ : θ₀ = 300) (hz : z ≤ 2000) :
    0 < dryAirIsenDensity γ p₀ R θ₀ z := by
  subst hγ hR hθ₀
  have hρ₀ : 0 < p₀ / (287 * 300) := div_pos hp₀ (by norm_num)
  have hb : 0 < 1 - ((7 / 5 - 1) / (7 / 5 * 287 * 300)) * z := by linarith
  exact mul_pos hρ₀ (Real.rpow_pos_of_pos hb _)

private lemma dryAirIsenDensity_hydro {K γ p₀ R θ₀ z : ℝ}
    (hK : K = eosConst p₀ R γ) (hγ : γ = 7 / 5) (hp₀ : 0 < p₀) (hR : R = 287) (hθ₀ : θ₀ = 300)
    (hz : z ≤ 2000) :
    ((dryAirIsenDensity γ p₀ R θ₀ z) ^ (γ - 1) - (p₀ / (R * θ₀)) ^ (γ - 1)) / (γ - 1) =
      -(z - 0) / (K * γ * θ₀ ^ γ) := by
  subst hK hγ hR hθ₀
  set ρ₀ : ℝ := p₀ / (287 * 300)
  have hρ₀ : 0 < ρ₀ := div_pos hp₀ (by norm_num)
  have hb : 0 < 1 - ((7 / 5 - 1) / (7 / 5 * 287 * 300)) * z := by linarith
  have hKpos : 0 < eosConst p₀ 287 (7 / 5) := eosConst_pos hp₀ (by norm_num)
  have hKId : eosConst p₀ 287 (7 / 5) * (300 : ℝ) ^ (7 / 5 : ℝ) * ρ₀ ^ ((7 / 5 : ℝ) - 1) =
      287 * 300 := by
    have hKρ : eosConst p₀ 287 (7 / 5) * (ρ₀ * 300) ^ (7 / 5 : ℝ) = p₀ := by
      have hρθ : ρ₀ * 300 = p₀ / 287 := by simp only [ρ₀]; field_simp [hp₀.ne']
      rw [hρθ, eosConst_apply, mul_assoc,
        ← Real.mul_rpow (div_pos (by norm_num) hp₀).le (div_pos hp₀ (by norm_num)).le]
      have h1 : (287 : ℝ) / p₀ * (p₀ / 287) = 1 := by field_simp [hp₀.ne']
      rw [h1, Real.one_rpow, mul_one]
    have hsplit : (ρ₀ * 300) ^ (7 / 5 : ℝ) =
        ρ₀ ^ ((7 / 5 : ℝ) - 1) * ρ₀ * (300 : ℝ) ^ (7 / 5 : ℝ) := by
      rw [Real.mul_rpow hρ₀.le (by norm_num), ← Real.rpow_add_one hρ₀.ne', sub_add_cancel]
    have hmul : eosConst p₀ 287 (7 / 5) * (300 : ℝ) ^ (7 / 5 : ℝ) *
        ρ₀ ^ ((7 / 5 : ℝ) - 1) * ρ₀ = p₀ := by
      calc eosConst p₀ 287 (7 / 5) * (300 : ℝ) ^ (7 / 5 : ℝ) * ρ₀ ^ ((7 / 5 : ℝ) - 1) * ρ₀
        _ = eosConst p₀ 287 (7 / 5) * (ρ₀ ^ ((7 / 5 : ℝ) - 1) * ρ₀ * (300 : ℝ) ^ (7 / 5 : ℝ)) := by
            ring
        _ = eosConst p₀ 287 (7 / 5) * (ρ₀ * 300) ^ (7 / 5 : ℝ) := by rw [← hsplit]
        _ = p₀ := hKρ
    have hdiv := congrArg (· / ρ₀) hmul
    rw [mul_div_cancel_right₀ _ hρ₀.ne'] at hdiv
    rw [hdiv]
    simp only [ρ₀]
    field_simp [hp₀.ne']
  simp only [dryAirIsenDensity]
  rw [Real.mul_rpow hρ₀.le (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le,
    show (1 / ((7 / 5 : ℝ) - 1)) * ((7 / 5 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
  have hden : eosConst p₀ 287 (7 / 5) * (7 / 5) * (300 : ℝ) ^ (7 / 5 : ℝ) ≠ 0 := by
    positivity
  have hlhs :
      (ρ₀ ^ ((7 / 5 : ℝ) - 1) * (1 - ((7 / 5 : ℝ) - 1) / (7 / 5 * 287 * 300) * z) -
          ρ₀ ^ ((7 / 5 : ℝ) - 1)) / ((7 / 5 : ℝ) - 1) =
        -(ρ₀ ^ ((7 / 5 : ℝ) - 1) * z) / (7 / 5 * 287 * 300) := by
    ring
  rw [hlhs, div_eq_div_iff (by norm_num) hden]
  calc -(ρ₀ ^ ((7 / 5 : ℝ) - 1) * z) *
        (eosConst p₀ 287 (7 / 5) * (7 / 5) * (300 : ℝ) ^ (7 / 5 : ℝ))
    _ = -(z * (7 / 5) *
          (eosConst p₀ 287 (7 / 5) * (300 : ℝ) ^ (7 / 5 : ℝ) * ρ₀ ^ ((7 / 5 : ℝ) - 1))) := by ring
    _ = -(z * (7 / 5) * (287 * 300)) := by rw [hKId]
    _ = -(z - 0) * (7 / 5 * 287 * 300) := by ring

/-- Concrete `P = 2` (`N = 3` LGL nodes, `isFSBPOperator_gll_two`, `const_mem_polySubmodule 2 1`)
non-vacuity witness on dry-air parameters (`γ = 7 / 5`, `R = 287`, `p₀ = 100000`, `T = 300`,
`θ₀ = 300`) with non-constant admissible states `u`, non-constant geopotentials `phi`, and
discontinuous geopotential across the element boundary (`phiL_ext ≠ phi 0` and
`wR 0 3 ≠ wL 1 3`), instantiating Lemmas 4.1, 4.2 (both TEC and ETEC on `M = 2` periodic
elements), 4.3, and 4.4. -/
theorem gll_two_section4_dgsem1d_witness :
    let γ : ℝ := 7 / 5
    let R : ℝ := 287
    let p₀ : ℝ := 100000
    let K : ℝ := eosConst p₀ R γ
    let T : ℝ := 300
    let θ₀ : ℝ := 300
    let p := DiscontinuousGalerkin.gllRefWeights 2
    let D := gllDiffMatrix 2
    let rhoLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let gSym : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ :=
      fun wL wR ↦ ![0, rhoLog (projState1D wL) (projState1D wR), 0, 0]
    let g : (Fin 4 → ℝ) → Fin 4 → ℝ := fun w ↦ ![0, w 3, 0, 0]
    let uElem : Fin 3 → Fin 3 → ℝ := ![ ![1, 10, 300], ![11 / 10, 15, 330], ![6 / 5, 18, 372] ]
    let phiElem : Fin 3 → ℝ := ![0, 500, 1000]
    let wElem : Fin 3 → Fin 4 → ℝ := fun k ↦ augState1D (uElem k) (phiElem k)
    let uPer : Fin 2 → Fin 3 → Fin 3 → ℝ :=
      ![ ![ ![1, 10, 300], ![11 / 10, 15, 330], ![6 / 5, 18, 372] ],
         ![ ![13 / 10, 20, 390], ![7 / 5, 22, 410], ![3 / 2, 25, 440] ] ]
    let phiPer : Fin 2 → Fin 3 → ℝ := ![ ![0, 500, 1000], ![1400, 1800, 2200] ]
    let next : Fin 2 → Fin 2 := fun e ↦ ⟨(e.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩
    let prev : Fin 2 → Fin 2 := fun e ↦ ⟨(e.1 + 2 - 1) % 2, Nat.mod_lt _ (by omega)⟩
    let wPer : Fin 2 → Fin 3 → Fin 4 → ℝ := fun e i ↦ augState1D (uPer e i) (phiPer e i)
    let wLPer : Fin 2 → Fin 4 → ℝ := fun e ↦ wPer e ⟨0, by omega⟩
    let wRPer : Fin 2 → Fin 4 → ℝ := fun e ↦ wPer e ⟨2, by omega⟩
    let fTEC := augTECFlux1D K γ rhoLog
    let gTEC := geopotentialNonconsFlux1D rhoLog
    let rhsTEC : Fin 2 → Fin 3 → Fin 4 → ℝ := fun e ↦
      nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fTEC gTEC
        (fTEC (wRPer (prev e)) (wLPer e)) (fTEC (wRPer e) (wLPer (next e)))
        (gTEC (wLPer e) (wRPer (prev e))) (gTEC (wRPer e) (wLPer (next e))) (wPer e)
    let fETEC := augTECFlux1D K γ (etecRhoMean1D γ)
    let gETEC := geopotentialNonconsFlux1D (etecRhoMean1D γ)
    let rhsETEC : Fin 2 → Fin 3 → Fin 4 → ℝ := fun e ↦
      nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fETEC gETEC
        (fETEC (wRPer (prev e)) (wLPer e)) (fETEC (wRPer e) (wLPer (next e)))
        (gETEC (wLPer e) (wRPer (prev e))) (gETEC (wRPer e) (wLPer (next e))) (wPer e)
    let phiIsoL : ℝ := -250
    let phiIsoR : ℝ := 1350
    let wIso : Fin 3 → Fin 4 → ℝ :=
      fun k ↦ augState1D (dryAirIsoState K γ p₀ R T (phiElem k)) (phiElem k)
    let wIsoL := augState1D (dryAirIsoState K γ p₀ R T phiIsoL) phiIsoL
    let wIsoR := augState1D (dryAirIsoState K γ p₀ R T phiIsoR) phiIsoR
    let rhoStol : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let fStol := augTECFlux1D K γ rhoStol
    let gStol := geopotentialNonconsFlux1D rhoStol
    let wIsen : Fin 3 → Fin 4 → ℝ :=
      fun k ↦ augState1D (dryAirIsenState γ p₀ R θ₀ (phiElem k)) (phiElem k)
    let wIsenL := augState1D (dryAirIsenState γ p₀ R θ₀ phiIsoL) phiIsoL
    let wIsenR := augState1D (dryAirIsenState γ p₀ R θ₀ phiIsoR) phiIsoR
    (wRPer 0 3 ≠ wLPer 1 3 ∧ phiIsoL ≠ phiElem 0 ∧ phiElem 2 ≠ phiIsoR) ∧
      (∀ j : Fin 3,
        p j • nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fTEC
            (antiSymmProdFlux gSym g) 0 0 0 0 wElem j =
          staggeredLeftFlux p D fTEC gSym g 0 0 wElem j -
            staggeredRightFlux p D fTEC gSym g 0 0 wElem j) ∧
      (∑ e : Fin 2, ∑ i : Fin 3,
        p i * (totalEntropyVarEnergyTheta1D K γ (wPer e i) ⬝ᵥ rhsTEC e i) = 0) ∧
      (∑ e : Fin 2, ∑ i : Fin 3,
        p i * (totalEntropyVarEnergyTheta1D K γ (wPer e i) ⬝ᵥ rhsETEC e i) = 0) ∧
      (∀ i : Fin 3,
        nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fTEC gTEC
          (fTEC wIsoL (wIso ⟨0, by omega⟩)) (fTEC (wIso ⟨2, by omega⟩) wIsoR)
          (gTEC (wIso ⟨0, by omega⟩) wIsoL) (gTEC (wIso ⟨2, by omega⟩) wIsoR) wIso i = 0) ∧
      (∀ i : Fin 3,
        nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fStol gStol
          (fStol wIsenL (wIsen ⟨0, by omega⟩)) (fStol (wIsen ⟨2, by omega⟩) wIsenR)
          (gStol (wIsen ⟨0, by omega⟩) wIsenL) (gStol (wIsen ⟨2, by omega⟩) wIsenR) wIsen i =
          0) := by
  dsimp only
  set γ : ℝ := 7 / 5
  set R : ℝ := 287
  set p₀ : ℝ := 100000
  set K : ℝ := eosConst p₀ R γ
  set T : ℝ := 300
  set θ₀ : ℝ := 300
  set p := DiscontinuousGalerkin.gllRefWeights 2
  set D := gllDiffMatrix 2
  have hγ : 1 < γ := by norm_num [γ]
  have hR : 0 < R := by norm_num [R]
  have hp₀ : 0 < p₀ := by norm_num [p₀]
  have hK : 0 < K := eosConst_pos hp₀ hR
  have hT : 0 < T := by norm_num [T]
  have hθ₀ : 0 < θ₀ := by norm_num [θ₀]
  have hFSBP := isFSBPOperator_gll_two
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ polySubmodule 2 := const_mem_polySubmodule 2 1
  let rhoLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
  have hrhoLogCons : ∀ u ∈ admissibleSet1D, rhoLog u u = u 0 := fun u hu ↦
    Real.logarithmicMean_self hu.1.le
  have hrhoLogSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, rhoLog a b = rhoLog b a :=
    fun a _ b _ ↦ Real.logarithmicMean_comm (a 0) (b 0)
  let uElem : Fin 3 → Fin 3 → ℝ := ![ ![1, 10, 300], ![11 / 10, 15, 330], ![6 / 5, 18, 372] ]
  let phiElem : Fin 3 → ℝ := ![0, 500, 1000]
  have huElem : ∀ k : Fin 3, uElem k ∈ admissibleSet1D := fun k ↦ by
    fin_cases k <;> (rw [mem_admissibleSet1D_iff]; norm_num [uElem])
  have hwElem : ∀ k : Fin 3, augState1D (uElem k) (phiElem k) ∈ augAdmissibleSet1D := fun k ↦ by
    rw [mem_augAdmissibleSet1D_iff, projState1D_augState1D]
    exact huElem k
  have hconsF := augTECFlux1D_consistent (K := K) hγ rhoLog hrhoLogCons
  have hsymF := augTECFlux1D_symmetric K γ rhoLog hrhoLogSym
  have hsymG : IsSymmetricFlux augAdmissibleSet1D
      (fun wL wR : Fin 4 → ℝ ↦ ![0, rhoLog (projState1D wL) (projState1D wR), 0, 0]) := by
    rw [isSymmetricFlux_iff]
    intro wL hwL wR hwR
    ext c; fin_cases c <;> simp [hrhoLogSym (projState1D wL) hwL (projState1D wR) hwR]
  have h41 : ∀ j : Fin 3,
      p j • nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) (augTECFlux1D K γ rhoLog)
          (antiSymmProdFlux
            (fun wL wR : Fin 4 → ℝ ↦ ![0, rhoLog (projState1D wL) (projState1D wR), 0, 0])
            (fun w : Fin 4 → ℝ ↦ ![0, w 3, 0, 0]))
          0 0 0 0 (fun k ↦ augState1D (uElem k) (phiElem k)) j =
        staggeredLeftFlux p D (augTECFlux1D K γ rhoLog)
            (fun wL wR : Fin 4 → ℝ ↦ ![0, rhoLog (projState1D wL) (projState1D wR), 0, 0])
            (fun w : Fin 4 → ℝ ↦ ![0, w 3, 0, 0])
            0 0 (fun k ↦ augState1D (uElem k) (phiElem k)) j -
          staggeredRightFlux p D (augTECFlux1D K γ rhoLog)
            (fun wL wR : Fin 4 → ℝ ↦ ![0, rhoLog (projState1D wL) (projState1D wR), 0, 0])
            (fun w : Fin 4 → ℝ ↦ ![0, w 3, 0, 0])
            0 0 (fun k ↦ augState1D (uElem k) (phiElem k)) j := fun j ↦
    dgsem1d_staggered_flux_differencing
      (fun w : Fin 4 → ℝ ↦ ![0, w 3, 0, 0]) 0 0 0 0
      (by decide : 2 ≤ 3) hFSBP hconsF hsymF hsymG hwElem j
  let uPer : Fin 2 → Fin 3 → Fin 3 → ℝ :=
    ![ ![ ![1, 10, 300], ![11 / 10, 15, 330], ![6 / 5, 18, 372] ],
       ![ ![13 / 10, 20, 390], ![7 / 5, 22, 410], ![3 / 2, 25, 440] ] ]
  let phiPer : Fin 2 → Fin 3 → ℝ := ![ ![0, 500, 1000], ![1400, 1800, 2200] ]
  have huPer : ∀ e : Fin 2, ∀ i : Fin 3, uPer e i ∈ admissibleSet1D := fun e i ↦ by
    fin_cases e <;> fin_cases i <;> (rw [mem_admissibleSet1D_iff]; norm_num [uPer])
  have h42_tec := dgsem1d_periodic_totalEnergy_conserved (K := K)
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
    hγ hFSBP h1 hrhoLogCons hrhoLogSym huPer phiPer
  have h42_etec := dgsem1d_periodic_totalEnergy_conserved_etec (K := K)
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) hγ hFSBP h1 huPer phiPer
  have h43 : ∀ i : Fin 3,
      nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) (augTECFlux1D K γ rhoLog)
          (geopotentialNonconsFlux1D rhoLog)
          (augTECFlux1D K γ rhoLog
            (augState1D (dryAirIsoState K γ p₀ R T (-250)) (-250))
            (augState1D (dryAirIsoState K γ p₀ R T (phiElem ⟨0, by omega⟩))
              (phiElem ⟨0, by omega⟩)))
          (augTECFlux1D K γ rhoLog
            (augState1D (dryAirIsoState K γ p₀ R T (phiElem ⟨2, by omega⟩))
              (phiElem ⟨2, by omega⟩))
            (augState1D (dryAirIsoState K γ p₀ R T 1350) 1350))
          (geopotentialNonconsFlux1D rhoLog
            (augState1D (dryAirIsoState K γ p₀ R T (phiElem ⟨0, by omega⟩))
              (phiElem ⟨0, by omega⟩))
            (augState1D (dryAirIsoState K γ p₀ R T (-250)) (-250)))
          (geopotentialNonconsFlux1D rhoLog
            (augState1D (dryAirIsoState K γ p₀ R T (phiElem ⟨2, by omega⟩))
              (phiElem ⟨2, by omega⟩))
            (augState1D (dryAirIsoState K γ p₀ R T 1350) 1350))
          (fun k ↦ augState1D (dryAirIsoState K γ p₀ R T (phiElem k)) (phiElem k)) i = 0 := by
    intro i
    rw [← dgsem1dHydrostaticRHS_apply p D K γ rhoLog (augTECFlux1D K γ rhoLog)
      (dryAirIsoState K γ p₀ R T (-250)) (dryAirIsoState K γ p₀ R T 1350) (-250) 1350 phiElem
      (fun k ↦ dryAirIsoState K γ p₀ R T (phiElem k)) (by decide : 2 ≤ 3) i]
    exact dgsem1d_well_balanced_isothermal_tec hR hT (by decide : 2 ≤ 3) hFSBP h1
      (dryAirIsoState K γ p₀ R T (-250)) (dryAirIsoState K γ p₀ R T 1350) (-250) 1350 phiElem
      (fun k ↦ dryAirIsoState K γ p₀ R T (phiElem k))
      (fun _ ↦ rfl)
      (fun _ ↦ mul_pos (div_pos hp₀ (mul_pos hR hT)) (Real.exp_pos _))
      (fun k ↦ by
        rw [dryAirIsoState_pressure hp₀ hK (by linarith) (phiElem k)]
        dsimp [dryAirIsoState]; ring)
      (fun _ ↦ dryAirIsoState_hydro hp₀ hR hT)
      rfl (mul_pos (div_pos hp₀ (mul_pos hR hT)) (Real.exp_pos _))
      (by
        rw [dryAirIsoState_pressure hp₀ hK (by linarith) (-250)]
        dsimp [dryAirIsoState]; ring)
      (dryAirIsoState_hydro hp₀ hR hT)
      rfl (mul_pos (div_pos hp₀ (mul_pos hR hT)) (Real.exp_pos _))
      (by
        rw [dryAirIsoState_pressure hp₀ hK (by linarith) 1350]
        dsimp [dryAirIsoState]; ring)
      (dryAirIsoState_hydro hp₀ hR hT) i
  let rhoStol : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
  have h44 : ∀ i : Fin 3,
      nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) (augTECFlux1D K γ rhoStol)
          (geopotentialNonconsFlux1D rhoStol)
          (augTECFlux1D K γ rhoStol
            (augState1D (dryAirIsenState γ p₀ R θ₀ (-250)) (-250))
            (augState1D (dryAirIsenState γ p₀ R θ₀ (phiElem ⟨0, by omega⟩))
              (phiElem ⟨0, by omega⟩)))
          (augTECFlux1D K γ rhoStol
            (augState1D (dryAirIsenState γ p₀ R θ₀ (phiElem ⟨2, by omega⟩))
              (phiElem ⟨2, by omega⟩))
            (augState1D (dryAirIsenState γ p₀ R θ₀ 1350) 1350))
          (geopotentialNonconsFlux1D rhoStol
            (augState1D (dryAirIsenState γ p₀ R θ₀ (phiElem ⟨0, by omega⟩))
              (phiElem ⟨0, by omega⟩))
            (augState1D (dryAirIsenState γ p₀ R θ₀ (-250)) (-250)))
          (geopotentialNonconsFlux1D rhoStol
            (augState1D (dryAirIsenState γ p₀ R θ₀ (phiElem ⟨2, by omega⟩))
              (phiElem ⟨2, by omega⟩))
            (augState1D (dryAirIsenState γ p₀ R θ₀ 1350) 1350))
          (fun k ↦ augState1D (dryAirIsenState γ p₀ R θ₀ (phiElem k)) (phiElem k)) i = 0 := by
    intro i
    rw [← dgsem1dHydrostaticRHS_apply p D K γ rhoStol (augTECFlux1D K γ rhoStol)
      (dryAirIsenState γ p₀ R θ₀ (-250)) (dryAirIsenState γ p₀ R θ₀ 1350) (-250) 1350 phiElem
      (fun k ↦ dryAirIsenState γ p₀ R θ₀ (phiElem k)) (by decide : 2 ≤ 3) i]
    exact dgsem1d_well_balanced_isentropic_tec hγ hK hθ₀ (by decide : 2 ≤ 3) hFSBP h1
      (dryAirIsenState γ p₀ R θ₀ (-250)) (dryAirIsenState γ p₀ R θ₀ 1350) (-250) 1350 phiElem
      (fun k ↦ dryAirIsenState γ p₀ R θ₀ (phiElem k))
      (fun _ ↦ rfl)
      (fun k ↦ dryAirIsenDensity_pos rfl hp₀ rfl rfl
        (by fin_cases k <;> norm_num [phiElem]))
      (fun _ ↦ rfl)
      (fun k ↦ dryAirIsenDensity_hydro rfl rfl hp₀ rfl rfl
        (by fin_cases k <;> norm_num [phiElem]))
      rfl (dryAirIsenDensity_pos rfl hp₀ rfl rfl (by norm_num)) rfl
      (dryAirIsenDensity_hydro rfl rfl hp₀ rfl rfl (by norm_num))
      rfl (dryAirIsenDensity_pos rfl hp₀ rfl rfl (by norm_num)) rfl
      (dryAirIsenDensity_hydro rfl rfl hp₀ rfl rfl (by norm_num)) i
  exact ⟨⟨by norm_num [phiPer], by norm_num [phiElem], by norm_num [phiElem]⟩,
    h41, h42_tec, h42_etec, h43, h44⟩

/-- Dry-air isothermal hydrostatic state `(ρ, 0, ρE)` at geopotential `z`. -/
noncomputable def dryAirIsoEnergyState (γ p₀ R T z : ℝ) : Fin 3 → ℝ :=
  ![(p₀ / (R * T)) * Real.exp (-z / (R * T)), 0, p₀ * Real.exp (-z / (R * T)) / (γ - 1)]

private lemma dryAirIsoEnergyState_pressure {γ p₀ R T : ℝ} (hγ : γ ≠ 1) (z : ℝ) :
    pressureEnergy1D γ (dryAirIsoEnergyState γ p₀ R T z) = p₀ * Real.exp (-z / (R * T)) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  simp only [pressureEnergy1D_apply, dryAirIsoEnergyState, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [zero_pow two_ne_zero, zero_div, sub_zero, mul_div_cancel₀ _ hγ1]

/-- Dry-air isentropic hydrostatic state `(ρ, 0, ρE)` at geopotential `z`. -/
noncomputable def dryAirIsenEnergyState (K γ p₀ R θ₀ z : ℝ) : Fin 3 → ℝ :=
  ![dryAirIsenDensity γ p₀ R θ₀ z, 0, K * (dryAirIsenDensity γ p₀ R θ₀ z * θ₀) ^ γ / (γ - 1)]

private lemma dryAirIsenEnergyState_pressure {K γ p₀ R θ₀ : ℝ} (hγ : γ ≠ 1) (z : ℝ) :
    pressureEnergy1D γ (dryAirIsenEnergyState K γ p₀ R θ₀ z) =
      K * (dryAirIsenDensity γ p₀ R θ₀ z * θ₀) ^ γ := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  simp only [pressureEnergy1D_apply, dryAirIsenEnergyState, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [zero_pow two_ne_zero, zero_div, sub_zero, mul_div_cancel₀ _ hγ1]

private noncomputable def dryAirErgVolFlux1D (γ : ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (wL wR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let a := projState1D wL
  let b := projState1D wR
  let fRho := rhoMean a b * arithMean (velocity1D a) (velocity1D b)
  ![fRho,
    arithMean (velocity1D a) (velocity1D b) * fRho +
      arithMean (pressureEnergy1D γ a) (pressureEnergy1D γ b),
    arithMean (a 2 + pressureEnergy1D γ a) (b 2 + pressureEnergy1D γ b) *
      arithMean (velocity1D a) (velocity1D b),
    0]

private lemma dryAirErgVolFlux1D_hydrostatic_eq (γ : ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) {a b : Fin 4 → ℝ}
    (ha : a 1 = 0) (hb : b 1 = 0) :
    dryAirErgVolFlux1D γ rhoMean a b =
      ![0, arithMean (pressureEnergy1D γ (projState1D a))
        (pressureEnergy1D γ (projState1D b)), 0, 0] := by
  ext c
  fin_cases c <;> simp [dryAirErgVolFlux1D, velocity1D_apply, ha, hb]

private lemma gll_two_iso_energy_zero (i : Fin 3) :
    let γ : ℝ := 7 / 5
    let R : ℝ := 287
    let p₀ : ℝ := 100000
    let T : ℝ := 300
    let p := DiscontinuousGalerkin.gllRefWeights 2
    let D := gllDiffMatrix 2
    let phiElem : Fin 3 → ℝ := ![0, 500, 1000]
    let rhoLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    dgsem1dHydrostaticEnergyRHS p D γ rhoLog (dryAirErgVolFlux1D γ rhoLog)
      (dryAirIsoEnergyState γ p₀ R T (-250)) (dryAirIsoEnergyState γ p₀ R T 1350)
      (-250) 1350 phiElem (fun k ↦ dryAirIsoEnergyState γ p₀ R T (phiElem k))
      (by decide) i = 0 := by
  have hR : (0 : ℝ) < 287 := by norm_num
  have hT : (0 : ℝ) < 300 := by norm_num
  have hp₀ : (0 : ℝ) < 100000 := by norm_num
  have hγne : (7 / 5 : ℝ) ≠ 1 := by norm_num
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ polySubmodule 2 := const_mem_polySubmodule 2 1
  exact dgsem1d_well_balanced_isothermal_energy hR hT (by decide : 2 ≤ 3)
    isFSBPOperator_gll_two h1
    (dryAirIsoEnergyState (7 / 5) 100000 287 300 (-250))
    (dryAirIsoEnergyState (7 / 5) 100000 287 300 1350)
    (-250) 1350 ![0, 500, 1000]
    (fun k ↦ dryAirIsoEnergyState (7 / 5) 100000 287 300 ((![0, 500, 1000] : Fin 3 → ℝ) k))
    (fun _ ↦ rfl) (fun _ ↦ mul_pos (div_pos hp₀ (mul_pos hR hT)) (Real.exp_pos _))
    (fun k ↦ by
      rw [dryAirIsoEnergyState_pressure hγne ((![0, 500, 1000] : Fin 3 → ℝ) k)]
      dsimp [dryAirIsoEnergyState]; ring)
    (fun _ ↦ dryAirIsoState_hydro hp₀ hR hT)
    rfl (mul_pos (div_pos hp₀ (mul_pos hR hT)) (Real.exp_pos _))
    (by
      rw [dryAirIsoEnergyState_pressure hγne (-250)]
      dsimp [dryAirIsoEnergyState]; ring)
    (dryAirIsoState_hydro hp₀ hR hT)
    rfl (mul_pos (div_pos hp₀ (mul_pos hR hT)) (Real.exp_pos _))
    (by
      rw [dryAirIsoEnergyState_pressure hγne 1350]
      dsimp [dryAirIsoEnergyState]; ring)
    (dryAirIsoState_hydro hp₀ hR hT)
    (dryAirErgVolFlux1D (7 / 5) (fun a b ↦ Real.logarithmicMean (a 0) (b 0)))
    (fun _ _ ha hb ↦ dryAirErgVolFlux1D_hydrostatic_eq (7 / 5) _ ha hb) i

private lemma gll_two_isen_energy_zero (i : Fin 3) :
    let γ : ℝ := 7 / 5
    let R : ℝ := 287
    let p₀ : ℝ := 100000
    let K : ℝ := eosConst p₀ R γ
    let θ₀ : ℝ := 300
    let p := DiscontinuousGalerkin.gllRefWeights 2
    let D := gllDiffMatrix 2
    let phiElem : Fin 3 → ℝ := ![0, 500, 1000]
    let rhoStol : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    dgsem1dHydrostaticEnergyRHS p D γ rhoStol (dryAirErgVolFlux1D γ rhoStol)
      (dryAirIsenEnergyState K γ p₀ R θ₀ (-250)) (dryAirIsenEnergyState K γ p₀ R θ₀ 1350)
      (-250) 1350 phiElem (fun k ↦ dryAirIsenEnergyState K γ p₀ R θ₀ (phiElem k))
      (by decide) i = 0 := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hγne : (7 / 5 : ℝ) ≠ 1 := by norm_num
  have hR : (0 : ℝ) < 287 := by norm_num
  have hp₀ : (0 : ℝ) < 100000 := by norm_num
  have hK : 0 < eosConst 100000 287 (7 / 5) := eosConst_pos hp₀ hR
  have hθ₀ : (0 : ℝ) < 300 := by norm_num
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ polySubmodule 2 := const_mem_polySubmodule 2 1
  exact dgsem1d_well_balanced_isentropic_energy hγ hK hθ₀ (by decide : 2 ≤ 3)
    isFSBPOperator_gll_two h1
    (dryAirIsenEnergyState (eosConst 100000 287 (7 / 5)) (7 / 5) 100000 287 300 (-250))
    (dryAirIsenEnergyState (eosConst 100000 287 (7 / 5)) (7 / 5) 100000 287 300 1350)
    (-250) 1350 ![0, 500, 1000]
    (fun k ↦ dryAirIsenEnergyState (eosConst 100000 287 (7 / 5)) (7 / 5) 100000 287 300
      ((![0, 500, 1000] : Fin 3 → ℝ) k))
    (fun _ ↦ rfl)
    (fun k ↦ dryAirIsenDensity_pos rfl hp₀ rfl rfl (by fin_cases k <;> norm_num))
    (fun k ↦ dryAirIsenEnergyState_pressure hγne ((![0, 500, 1000] : Fin 3 → ℝ) k))
    (fun k ↦ dryAirIsenDensity_hydro rfl rfl hp₀ rfl rfl (by fin_cases k <;> norm_num))
    rfl (dryAirIsenDensity_pos rfl hp₀ rfl rfl (by norm_num))
    (dryAirIsenEnergyState_pressure hγne (-250))
    (dryAirIsenDensity_hydro rfl rfl hp₀ rfl rfl (by norm_num))
    rfl (dryAirIsenDensity_pos rfl hp₀ rfl rfl (by norm_num))
    (dryAirIsenEnergyState_pressure hγne 1350)
    (dryAirIsenDensity_hydro rfl rfl hp₀ rfl rfl (by norm_num))
    (dryAirErgVolFlux1D (7 / 5) (fun a b ↦ Real.stolarskyDiffMean (7 / 5) (a 0) (b 0)))
    (fun _ _ ha hb ↦ dryAirErgVolFlux1D_hydrostatic_eq (7 / 5) _ ha hb) i

/-- Concrete `P = 2` (`N = 3` LGL nodes) non-vacuity witness on dry-air parameters for the
total-energy `(ρ, ρv, ρE)` specialization of Lemmas 4.3 and 4.4
(`dgsem1d_well_balanced_isothermal_energy` and `dgsem1d_well_balanced_isentropic_energy`) with
discontinuous boundary geopotentials. -/
theorem gll_two_section4_dgsem1d_energy_witness :
    let γ : ℝ := 7 / 5
    let R : ℝ := 287
    let p₀ : ℝ := 100000
    let K : ℝ := eosConst p₀ R γ
    let T : ℝ := 300
    let θ₀ : ℝ := 300
    let p := DiscontinuousGalerkin.gllRefWeights 2
    let D := gllDiffMatrix 2
    let phiElem : Fin 3 → ℝ := ![0, 500, 1000]
    let phiL : ℝ := -250
    let phiR : ℝ := 1350
    let rhoLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.logarithmicMean (a 0) (b 0)
    let rhoStol : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b ↦ Real.stolarskyDiffMean γ (a 0) (b 0)
    let fErg : ((Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ :=
      fun rhoMean wL wR ↦
        let a := projState1D wL
        let b := projState1D wR
        let fRho := rhoMean a b * arithMean (velocity1D a) (velocity1D b)
        ![fRho,
          arithMean (velocity1D a) (velocity1D b) * fRho +
            arithMean (pressureEnergy1D γ a) (pressureEnergy1D γ b),
          arithMean (a 2 + pressureEnergy1D γ a) (b 2 + pressureEnergy1D γ b) *
            arithMean (velocity1D a) (velocity1D b),
          0]
    let uIso := fun k ↦ dryAirIsoEnergyState γ p₀ R T (phiElem k)
    let uIsen := fun k ↦ dryAirIsenEnergyState K γ p₀ R θ₀ (phiElem k)
    (phiL ≠ phiElem 0 ∧ phiElem 2 ≠ phiR) ∧
      (∀ i : Fin 3,
        dgsem1dHydrostaticEnergyRHS p D γ rhoLog (fErg rhoLog)
          (dryAirIsoEnergyState γ p₀ R T phiL) (dryAirIsoEnergyState γ p₀ R T phiR)
          phiL phiR phiElem uIso (by decide) i = 0) ∧
      (∀ i : Fin 3,
        dgsem1dHydrostaticEnergyRHS p D γ rhoStol (fErg rhoStol)
          (dryAirIsenEnergyState K γ p₀ R θ₀ phiL) (dryAirIsenEnergyState K γ p₀ R θ₀ phiR)
          phiL phiR phiElem uIsen (by decide) i = 0) :=
  ⟨⟨by norm_num, by norm_num⟩, gll_two_iso_energy_zero, gll_two_isen_energy_zero⟩

end Witnesses

end Papers.arxiv_2509_10311
