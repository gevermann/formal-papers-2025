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
public import Papers.arxiv_2509_10311.Section1Fluxes

/-!
# Section 4: Entropy-Conservative 1D DGSEM Discretization

Formalization of the one-dimensional flux-differencing DGSEM discretization with non-conservative
geopotential source terms (`section4.tex`):
- Augmented state carrier `augState1D`, projection `projState1D`, admissible set
  `augAdmissibleSet1D`, non-conservative geopotential fluctuation `geopotentialNonconsFlux1D`,
  anti-symmetric product decompositions for `(r_{ρθ}, b_{ρθ})` and `(r_{ρE}, b_{ρE})`
  (`section4.tex:91-100`), augmented total-energy entropy variables
  `totalEntropyVarEnergyTheta1D`, augmented Euler flux `augEulerFluxTheta1D`, augmented TEC flux
  `augTECFlux1D`, and ETEC density mean `etecRhoMean1D`.
- Lemma 4.1 (`\label{fluxg}`, `section4.tex:51-80`): staggered subcell flux-differencing
  reformulation of 1D DGSEM for anti-symmetric product non-conservative fluctuations
  (`dgsem1d_staggered_flux_differencing`, `dgsem1d_staggered_flux_differencing_geopotential`,
  `dgsem1d_staggered_flux_differencing_geopotentialEnergy`).
- Lemma 4.2 (`section4.tex:106-189, 191`): total energy conservation (`TEC`) of 1D DGSEM with
  non-conservative geopotential source in potential-temperature variables
  (`dgsem1d_tec_with_geopotential_theta`, `dgsem1d_periodic_totalEnergy_conserved`,
  `dgsem1d_tec_with_geopotential_etec`, `dgsem1d_periodic_totalEnergy_conserved_etec`), in
  total-energy variables (`dgsem1d_tec_with_geopotential_energy`), and kinetic+potential energy
  preservation (`dgsem1d_kpep_with_geopotential`).

Well-balancedness for isothermal and isentropic hydrostatic equilibria (Lemmas 4.3–4.4) and the
GLL `P = 2` non-vacuity witness are formalized in
`Papers/arxiv_2509_10311/Section4WellBalanced1D.lean`.

## Main declarations

- `augState1D`, `projState1D`, `geopotentialNonconsFlux1D`,
  `geopotentialNonconsFlux1D_eq_antiSymmProdFlux`,
  `geopotentialNonconsFlux1D_eq_antiSymmProdFlux_one`, `geopotentialEnergyNonconsFlux1D`,
  `geopotentialEnergyNonconsFlux1D_eq_antiSymmProdFlux`, `totalEntropyVarEnergyTheta1D`,
  `augEulerFluxTheta1D`, `augTECFlux1D`, `etecRhoMean1D`, `augAdmissibleSet1D`
- `augTECFlux1D_consistent`, `augTECFlux1D_symmetric`
- `dgsem1d_staggered_flux_differencing`, `dgsem1d_staggered_flux_differencing_geopotential`,
  `dgsem1d_staggered_flux_differencing_geopotentialEnergy` (Lemma 4.1)
- `dgsem1d_tec_with_geopotential_theta`, `dgsem1d_periodic_totalEnergy_conserved`,
  `dgsem1d_tec_with_geopotential_etec`, `dgsem1d_periodic_totalEnergy_conserved_etec`,
  `dgsem1d_tec_with_geopotential_energy`, `dgsem1d_kpep_with_geopotential` (Lemma 4.2)

## Source correspondence

- `section4.tex` (`\label{sec:dgsem}`, `\label{DGSEM1D}` at
  `section4.tex:40-41`, `\label{fluxg}` at `section4.tex:51-80`, `(r_{ρθ}, b_{ρθ})` and
  `(r_{ρE}, b_{ρE})` at `section4.tex:91-100`, Lemma 4.2 at `section4.tex:106-189`, and
  remaining energy/KPEP properties at `section4.tex:191`).

## Formalization notes

- In `section4.tex` (`v4`), Eq. `\eqref{DGSEM1D}`
  (`section4.tex:40-41`) prints `+ ∑_{j=0}^N Q_{ij} g^{vol}_{(i,j)}`, whereas the entropy
  contraction at `section4.tex:152` uses `- ∑_{j=0}^N Q_{ij} g^{vol}_{(i,j)}` (matching
  `nonconsFluxDiffRHS` in `PaperLib.NumericalAnalysis.SummationByParts.Nonconservative`).
- In the proof of Lemma 4.1 (`\label{fluxg}`, `section4.tex:74`), the explicit `Γ_{(i,k)}`
  display reuses the summation dummy index `i` and prints `b_j` in place of the node vector
  `b_i`; `staggeredLeftFlux` and `staggeredRightFlux` in `PaperLib` use the exact node
  evaluation `g (u j)`.
- Lemma 4.2 (`section4.tex:115`) in `v4` explicitly assumes both volume and surface fluxes
  `f^{vol}, f^*` are of form `(TECflux)` or `(ETECflux)`, matching
  `dgsem1d_periodic_totalEnergy_conserved` and `dgsem1d_periodic_totalEnergy_conserved_etec`.
-/

@[expose] public section

open NumericalAnalysis.SummationByParts

namespace Papers.arxiv_2509_10311

/-- Augmented state `(ρ, m, ρθ, φ) : Fin 4 → ℝ` coupling a 1D conserved state `u : Fin 3 → ℝ`
with the static geopotential `φ : ℝ` (`∂_t φ = 0`). -/
def augState1D (u : Fin 3 → ℝ) (phi : ℝ) : Fin 4 → ℝ := ![u 0, u 1, u 2, phi]

@[simp, grind =]
theorem augState1D_zero (u : Fin 3 → ℝ) (phi : ℝ) : augState1D u phi 0 = u 0 := rfl

@[simp, grind =]
theorem augState1D_one (u : Fin 3 → ℝ) (phi : ℝ) : augState1D u phi 1 = u 1 := rfl

@[simp, grind =]
theorem augState1D_two (u : Fin 3 → ℝ) (phi : ℝ) : augState1D u phi 2 = u 2 := rfl

@[simp, grind =]
theorem augState1D_three (u : Fin 3 → ℝ) (phi : ℝ) : augState1D u phi 3 = phi := rfl

/-- Projection of an augmented state `w : Fin 4 → ℝ` onto the 3 conserved Euler components. -/
def projState1D (w : Fin 4 → ℝ) : Fin 3 → ℝ := ![w 0, w 1, w 2]

@[simp, grind =]
theorem projState1D_zero (w : Fin 4 → ℝ) : projState1D w 0 = w 0 := rfl

@[simp, grind =]
theorem projState1D_one (w : Fin 4 → ℝ) : projState1D w 1 = w 1 := rfl

@[simp, grind =]
theorem projState1D_two (w : Fin 4 → ℝ) : projState1D w 2 = w 2 := rfl

@[simp, grind =]
theorem projState1D_augState1D (u : Fin 3 → ℝ) (phi : ℝ) :
    projState1D (augState1D u phi) = u := by
  ext i; fin_cases i <;> rfl

/-- Non-conservative two-point geopotential fluctuation `(0, ρ̄(u_L, u_R) ⟦φ⟧, 0, 0)` on augmented
states `(ρ, m, ρθ, φ)` (`section4.tex:93, 113, 122`). -/
noncomputable def geopotentialNonconsFlux1D (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, rhoMean (projState1D wL) (projState1D wR) * jump (wL 3) (wR 3), 0, 0]

@[simp, grind =]
theorem geopotentialNonconsFlux1D_zero (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) :
    geopotentialNonconsFlux1D rhoMean wL wR 0 = 0 := rfl

@[simp, grind =]
theorem geopotentialNonconsFlux1D_one (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) :
    geopotentialNonconsFlux1D rhoMean wL wR 1 =
      rhoMean (projState1D wL) (projState1D wR) * jump (wL 3) (wR 3) := rfl

@[simp, grind =]
theorem geopotentialNonconsFlux1D_two (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) :
    geopotentialNonconsFlux1D rhoMean wL wR 2 = 0 := rfl

@[simp, grind =]
theorem geopotentialNonconsFlux1D_three (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) :
    geopotentialNonconsFlux1D rhoMean wL wR 3 = 0 := rfl

/-- `geopotentialNonconsFlux1D` has the anti-symmetric product form `antiSymmProdFlux gSym g`
with `gSym wL wR = ![0, rhoMean (projState1D wL) (projState1D wR), 0, 0]` and
`g w = ![0, w 3, 0, 0]` (`section4.tex:59, 93`). -/
theorem geopotentialNonconsFlux1D_eq_antiSymmProdFlux
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    geopotentialNonconsFlux1D rhoMean =
      antiSymmProdFlux
        (fun wL wR : Fin 4 → ℝ ↦ ![0, rhoMean (projState1D wL) (projState1D wR), 0, 0])
        (fun w : Fin 4 → ℝ ↦ ![0, w 3, 0, 0]) := by
  ext wL wR c; fin_cases c <;> simp [geopotentialNonconsFlux1D, antiSymmProdFlux_apply, jump_apply]

/-- Equivalent `v4` anti-symmetric product decomposition of `geopotentialNonconsFlux1D` matching
`r_{ρθ}(u) = ρ 1` and `b_{ρθ}(u)^T = (0, φ, 0)` (`section4.tex:93`):
`gSym wL wR = ![rm, rm, rm, 0]` (with `rm = rhoMean (projState1D wL) (projState1D wR)`) and
`g w = ![0, w 3, 0, 0]`. -/
theorem geopotentialNonconsFlux1D_eq_antiSymmProdFlux_one
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    geopotentialNonconsFlux1D rhoMean =
      antiSymmProdFlux
        (fun wL wR : Fin 4 → ℝ ↦
          let rm := rhoMean (projState1D wL) (projState1D wR)
          ![rm, rm, rm, 0])
        (fun w : Fin 4 → ℝ ↦ ![0, w 3, 0, 0]) := by
  ext wL wR c; fin_cases c <;> simp [geopotentialNonconsFlux1D, antiSymmProdFlux_apply, jump_apply]

/-- Total-energy plus geopotential entropy variables `q = (ω_{ρE,1} + φ, ω_{ρE,2}, ω_{ρE,3}, 0)`
on augmented states `(ρ, m, ρθ, φ)` (`section4.tex:125-140`). -/
noncomputable def totalEntropyVarEnergyTheta1D (K γ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(1 / 2 : ℝ) * ((w 1) ^ 2 / (w 0) ^ 2) + w 3, velocity1D (projState1D w),
    γ / (γ - 1) * K * (w 2) ^ (γ - 1), 0]

@[simp, grind =]
theorem totalEntropyVarEnergyTheta1D_zero (K γ : ℝ) (w : Fin 4 → ℝ) :
    totalEntropyVarEnergyTheta1D K γ w 0 = -(1 / 2 : ℝ) * ((w 1) ^ 2 / (w 0) ^ 2) + w 3 := rfl

@[simp, grind =]
theorem totalEntropyVarEnergyTheta1D_one (K γ : ℝ) (w : Fin 4 → ℝ) :
    totalEntropyVarEnergyTheta1D K γ w 1 = velocity1D (projState1D w) := rfl

@[simp, grind =]
theorem totalEntropyVarEnergyTheta1D_two (K γ : ℝ) (w : Fin 4 → ℝ) :
    totalEntropyVarEnergyTheta1D K γ w 2 = γ / (γ - 1) * K * (w 2) ^ (γ - 1) := rfl

@[simp, grind =]
theorem totalEntropyVarEnergyTheta1D_three (K γ : ℝ) (w : Fin 4 → ℝ) :
    totalEntropyVarEnergyTheta1D K γ w 3 = 0 := rfl

/-- **Lemma 4.1 (`\label{fluxg}`, `section4.tex:51-80`)**: for any diagonal-norm FSBP operator
`(F, x, p, D)` on `2 ≤ N` LGL nodes, consistent symmetric conservative two-point flux `fVol`, and
symmetric `gSym`, the 1D DGSEM discretization (`\label{DGSEM1D}`, `section4.tex:40-41`) with
anti-symmetric product non-conservative volume term `g^{vol}_{jk} = g^{sym}_{jk} ∘ ⟦g⟧_{jk}`
telescopes at every node `j : Fin N` as a staggered subcell flux difference
`Γ_{(j, j-1)} - Γ_{(j, j+1)}`. -/
theorem dgsem1d_staggered_flux_differencing {N m : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {fVol gSym : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (g : (Fin m → ℝ) → (Fin m → ℝ)) (fSurfL fSurfR gSurfL gSurfR : Fin m → ℝ)
    {u : Fin N → Fin m → ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (hcons : IsConsistentFlux Ω f fVol) (hsymF : IsSymmetricFlux Ω fVol)
    (hsymG : IsSymmetricFlux Ω gSym) (hu : ∀ k, u k ∈ Ω) (j : Fin N) :
    p j • nonconsFluxDiffRHS p D f fVol (antiSymmProdFlux gSym g)
        fSurfL fSurfR gSurfL gSurfR u j =
      staggeredLeftFlux p D fVol gSym g fSurfL gSurfL u j -
        staggeredRightFlux p D fVol gSym g fSurfR gSurfR u j :=
  staggered_telescoping g fSurfL fSurfR gSurfL gSurfR hN hFSBP hcons hsymF hsymG hu j

/-- Augmented 1D Euler flux `(f_ρ, f_{ρv}, f_{ρθ}, 0)` on `(ρ, m, ρθ, φ)`. -/
noncomputable def augEulerFluxTheta1D (K γ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let f := eulerFluxTheta1D K γ (projState1D w)
  ![f 0, f 1, f 2, 0]

theorem augEulerFluxTheta1D_def (K γ : ℝ) (w : Fin 4 → ℝ) :
    augEulerFluxTheta1D K γ w =
      let f := eulerFluxTheta1D K γ (projState1D w)
      ![f 0, f 1, f 2, 0] := rfl

@[simp, grind =]
theorem augEulerFluxTheta1D_zero (K γ : ℝ) (w : Fin 4 → ℝ) :
    augEulerFluxTheta1D K γ w 0 = eulerFluxTheta1D K γ (projState1D w) 0 := rfl

@[simp, grind =]
theorem augEulerFluxTheta1D_one (K γ : ℝ) (w : Fin 4 → ℝ) :
    augEulerFluxTheta1D K γ w 1 = eulerFluxTheta1D K γ (projState1D w) 1 := rfl

@[simp, grind =]
theorem augEulerFluxTheta1D_two (K γ : ℝ) (w : Fin 4 → ℝ) :
    augEulerFluxTheta1D K γ w 2 = eulerFluxTheta1D K γ (projState1D w) 2 := rfl

@[simp, grind =]
theorem augEulerFluxTheta1D_three (K γ : ℝ) (w : Fin 4 → ℝ) :
    augEulerFluxTheta1D K γ w 3 = 0 := rfl

/-- Augmented 1D TEC two-point flux with density flux `ρ̄(u_L, u_R) ⦃v⦄` on `(ρ, m, ρθ, φ)`. -/
noncomputable def augTECFlux1D (K γ : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let f := tecFlux1D K γ
    (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    (projState1D wL) (projState1D wR)
  ![f 0, f 1, f 2, 0]

theorem augTECFlux1D_def (K γ : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) :
    augTECFlux1D K γ rhoMean wL wR =
      let f := tecFlux1D K γ
        (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b))
        (projState1D wL) (projState1D wR)
      ![f 0, f 1, f 2, 0] := rfl

@[simp, grind =]
theorem augTECFlux1D_zero (K γ : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) :
    augTECFlux1D K γ rhoMean wL wR 0 =
      tecFlux1D K γ (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b))
        (projState1D wL) (projState1D wR) 0 := rfl

@[simp, grind =]
theorem augTECFlux1D_one (K γ : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) :
    augTECFlux1D K γ rhoMean wL wR 1 =
      tecFlux1D K γ (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b))
        (projState1D wL) (projState1D wR) 1 := rfl

@[simp, grind =]
theorem augTECFlux1D_two (K γ : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) :
    augTECFlux1D K γ rhoMean wL wR 2 =
      tecFlux1D K γ (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b))
        (projState1D wL) (projState1D wR) 2 := rfl

@[simp, grind =]
theorem augTECFlux1D_three (K γ : ℝ) (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (wL wR : Fin 4 → ℝ) :
    augTECFlux1D K γ rhoMean wL wR 3 = 0 := rfl

/-- State-dependent density mean `⦃ρθ⦄_γ ⦃1 / θ⦄_{log}` generating the 1D ETEC flux
(`section1.tex:212-222`, `section4.tex:115`). -/
noncomputable def etecRhoMean1D (γ : ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  Real.stolarskyDiffMean γ (a 2) (b 2) * Real.logarithmicMean (a 0 / a 2) (b 0 / b 2)

theorem etecRhoMean1D_def (γ : ℝ) (a b : Fin 3 → ℝ) :
    etecRhoMean1D γ a b =
      Real.stolarskyDiffMean γ (a 2) (b 2) * Real.logarithmicMean (a 0 / a 2) (b 0 / b 2) := rfl

@[simp, grind =]
theorem etecRhoMean1D_apply (γ : ℝ) (a b : Fin 3 → ℝ) :
    etecRhoMean1D γ a b =
      Real.stolarskyDiffMean γ (a 2) (b 2) * Real.logarithmicMean (a 0 / a 2) (b 0 / b 2) := rfl

theorem etecRhoMean1D_consistent {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ admissibleSet1D) :
    etecRhoMean1D γ u u = u 0 := by
  have hu1 := (mem_admissibleSet1D_iff u).mp hu
  have hpos : 0 < u 0 / u 2 := div_pos hu1.1 hu1.2
  simp only [etecRhoMean1D_apply, Real.stolarskyDiffMean_self hγ hu1.2.le,
    Real.logarithmicMean_self hpos.le]
  field_simp [hu1.2.ne']

theorem etecRhoMean1D_symmetric (γ : ℝ) (a b : Fin 3 → ℝ) :
    etecRhoMean1D γ a b = etecRhoMean1D γ b a := by
  simp only [etecRhoMean1D_apply, Real.stolarskyDiffMean_comm, Real.logarithmicMean_comm]

theorem augTECFlux1D_etecRhoMean1D_eq_etecFlux1D (K γ : ℝ) (wL wR : Fin 4 → ℝ) :
    augTECFlux1D K γ (etecRhoMean1D γ) wL wR =
      let f := etecFlux1D K γ (projState1D wL) (projState1D wR)
      ![f 0, f 1, f 2, 0] := by
  ext c
  fin_cases c
  · simp only [Fin.zero_eta, augTECFlux1D_zero, tecFlux1D_zero, etecFlux1D_zero,
      etecRhoMean1D_apply, Matrix.cons_val_zero]
    ring
  · simp only [Fin.mk_one, augTECFlux1D_one, tecFlux1D_one, etecFlux1D_one,
      etecFlux1D_zero, etecRhoMean1D_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · rfl
  · rfl

/-- Admissible set `{ w : Fin 4 → ℝ | projState1D w ∈ admissibleSet1D }` of augmented states. -/
def augAdmissibleSet1D : Set (Fin 4 → ℝ) := { w | projState1D w ∈ admissibleSet1D }

theorem augAdmissibleSet1D_def :
    augAdmissibleSet1D = { w : Fin 4 → ℝ | projState1D w ∈ admissibleSet1D } := rfl

@[simp, grind =]
theorem mem_augAdmissibleSet1D_iff (w : Fin 4 → ℝ) :
    w ∈ augAdmissibleSet1D ↔ projState1D w ∈ admissibleSet1D := Iff.rfl

/-- Specialization of **Lemma 4.1 (`\label{fluxg}`, `section4.tex:51-80, 93`)** directly to the
non-conservative geopotential fluctuation `geopotentialNonconsFlux1D rhoMean` via
`geopotentialNonconsFlux1D_eq_antiSymmProdFlux`. -/
theorem dgsem1d_staggered_flux_differencing_geopotential {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fSurfL fSurfR gSurfL gSurfR : Fin 4 → ℝ)
    {w : Fin N → Fin 4 → ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (hcons : IsConsistentFlux augAdmissibleSet1D f fVol)
    (hsymF : IsSymmetricFlux augAdmissibleSet1D fVol)
    (hrhoSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, rhoMean a b = rhoMean b a)
    (hw : ∀ k, w k ∈ augAdmissibleSet1D) (j : Fin N) :
    p j • nonconsFluxDiffRHS p D f fVol (geopotentialNonconsFlux1D rhoMean)
        fSurfL fSurfR gSurfL gSurfR w j =
      staggeredLeftFlux p D fVol
          (fun wL wR : Fin 4 → ℝ ↦ ![0, rhoMean (projState1D wL) (projState1D wR), 0, 0])
          (fun z : Fin 4 → ℝ ↦ ![0, z 3, 0, 0]) fSurfL gSurfL w j -
        staggeredRightFlux p D fVol
          (fun wL wR : Fin 4 → ℝ ↦ ![0, rhoMean (projState1D wL) (projState1D wR), 0, 0])
          (fun z : Fin 4 → ℝ ↦ ![0, z 3, 0, 0]) fSurfR gSurfR w j := by
  rw [geopotentialNonconsFlux1D_eq_antiSymmProdFlux]
  refine dgsem1d_staggered_flux_differencing (fun z : Fin 4 → ℝ ↦ ![0, z 3, 0, 0])
    fSurfL fSurfR gSurfL gSurfR hN hFSBP hcons hsymF (fun wL hwL wR hwR ↦ ?_) hw j
  ext c
  fin_cases c <;>
    simp [hrhoSym (projState1D wL) ((mem_augAdmissibleSet1D_iff wL).mp hwL)
      (projState1D wR) ((mem_augAdmissibleSet1D_iff wR).mp hwR)]

/-- Consistency of `augTECFlux1D` on `augAdmissibleSet1D` when `rhoMean` is consistent. -/
theorem augTECFlux1D_consistent {K γ : ℝ} (hγ : 1 < γ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hrhoCons : ∀ u ∈ admissibleSet1D, rhoMean u u = u 0) :
    IsConsistentFlux augAdmissibleSet1D (augEulerFluxTheta1D K γ)
      (augTECFlux1D K γ rhoMean) := by
  intro w hw
  have hcons := tecFlux1D_consistent (K := K) (γ := γ)
    (fRho := fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b)) hγ
    (fun u hu ↦ by
      simp only [hrhoCons u hu, arithMean_apply, velocity1D_apply]
      have hne : u 0 ≠ 0 := hu.1.ne'
      field_simp [hne]; ring)
    (projState1D w) ((mem_augAdmissibleSet1D_iff w).mp hw)
  ext c; fin_cases c
  · simp only [Fin.zero_eta, augTECFlux1D_zero, augEulerFluxTheta1D_zero]; exact congr_fun hcons 0
  · simp only [Fin.mk_one, augTECFlux1D_one, augEulerFluxTheta1D_one]; exact congr_fun hcons 1
  · simp only [Fin.reduceFinMk, augTECFlux1D_two, augEulerFluxTheta1D_two]; exact congr_fun hcons 2
  · simp only [Fin.reduceFinMk, augTECFlux1D_three, augEulerFluxTheta1D_three]

/-- Symmetry of `augTECFlux1D` on `augAdmissibleSet1D` when `rhoMean` is symmetric. -/
theorem augTECFlux1D_symmetric (K γ : ℝ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hrhoSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, rhoMean a b = rhoMean b a) :
    IsSymmetricFlux augAdmissibleSet1D (augTECFlux1D K γ rhoMean) := by
  intro wL hwL wR hwR
  have hsym := tecFlux1D_symmetric (K := K) (γ := γ)
    (fRho := fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b))
    (fun uL huL uR huR ↦ by simp only [hrhoSym uL huL uR huR, arithMean_comm])
    (projState1D wL) ((mem_augAdmissibleSet1D_iff wL).mp hwL)
    (projState1D wR) ((mem_augAdmissibleSet1D_iff wR).mp hwR)
  ext c; fin_cases c
  · simp only [Fin.zero_eta, augTECFlux1D_zero]; exact congr_fun hsym 0
  · simp only [Fin.mk_one, augTECFlux1D_one]; exact congr_fun hsym 1
  · simp only [Fin.reduceFinMk, augTECFlux1D_two]; exact congr_fun hsym 2
  · simp only [Fin.reduceFinMk, augTECFlux1D_three]

/-- Augmented total-energy entropy variables `(ω_{ρE,1}, ω_{ρE,2}, ω_{ρE,3}, 0)`. -/
private noncomputable def augEntropyVarEnergyTheta1D (K γ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(1 / 2 : ℝ) * ((w 1) ^ 2 / (w 0) ^ 2), velocity1D (projState1D w),
    γ / (γ - 1) * K * (w 2) ^ (γ - 1), 0]

private lemma dotProduct_fin4 (a b : Fin 4 → ℝ) :
    a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
  simp [dotProduct, Fin.sum_univ_four]

private lemma stolarsky_tec_cancellation {K γ : ℝ} (hγ : 1 < γ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (γ / (γ - 1) * K * (b ^ (γ - 1) - a ^ (γ - 1))) * Real.stolarskyDiffMean γ a b =
      K * (b ^ γ - a ^ γ) := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ0 : γ ≠ 0 := by linarith
  have hsm := Real.stolarskyDiffMean_mul_sub_rpow hγ ha hb
  calc (γ / (γ - 1) * K * (b ^ (γ - 1) - a ^ (γ - 1))) * Real.stolarskyDiffMean γ a b
    _ = -(γ / (γ - 1) * K * (Real.stolarskyDiffMean γ a b * (a ^ (γ - 1) - b ^ (γ - 1)))) := by
        ring
    _ = -(γ / (γ - 1) * K * (((γ - 1) / γ) * (a ^ γ - b ^ γ))) := by rw [hsm]
    _ = K * (b ^ γ - a ^ γ) := by
        field_simp [hγ0, hγ1]
        ring

private lemma augTECFlux1D_isEC {K γ : ℝ} (hγ : 1 < γ)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hrhoCons : ∀ u ∈ admissibleSet1D, rhoMean u u = u 0)
    (hrhoSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, rhoMean a b = rhoMean b a) :
    IsEntropyConservativeFlux augAdmissibleSet1D (augEulerFluxTheta1D K γ)
      (fun w ↦ totalEnergyFluxTheta1D K γ (projState1D w))
      (augEntropyVarEnergyTheta1D K γ)
      (augTECFlux1D K γ rhoMean) := by
  rw [isEntropyConservativeFlux_iff]
  refine ⟨augTECFlux1D_consistent hγ rhoMean hrhoCons,
    augTECFlux1D_symmetric K γ rhoMean hrhoSym, fun wL hwL wR hwR ↦ ?_⟩
  rw [mem_augAdmissibleSet1D_iff] at hwL hwR
  have hfluxL : fluxPotential (augEulerFluxTheta1D K γ)
      (fun w ↦ totalEnergyFluxTheta1D K γ (projState1D w))
      (augEntropyVarEnergyTheta1D K γ) wL =
      fluxPotentialEnergyTheta1D K γ (projState1D wL) := by
    rw [fluxPotential_apply, ← fluxPotential_totalEnergyFluxTheta1D (by linarith : γ ≠ 1) hwL,
      fluxPotential_apply]
    simp [augEulerFluxTheta1D_zero, augEulerFluxTheta1D_one, augEulerFluxTheta1D_two,
      augEulerFluxTheta1D_three, augEntropyVarEnergyTheta1D, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three]
  have hfluxR : fluxPotential (augEulerFluxTheta1D K γ)
      (fun w ↦ totalEnergyFluxTheta1D K γ (projState1D w))
      (augEntropyVarEnergyTheta1D K γ) wR =
      fluxPotentialEnergyTheta1D K γ (projState1D wR) := by
    rw [fluxPotential_apply, ← fluxPotential_totalEnergyFluxTheta1D (by linarith : γ ≠ 1) hwR,
      fluxPotential_apply]
    simp [augEulerFluxTheta1D_zero, augEulerFluxTheta1D_one, augEulerFluxTheta1D_two,
      augEulerFluxTheta1D_three, augEntropyVarEnergyTheta1D, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three]
  rw [hfluxL, hfluxR]
  have hst := stolarsky_tec_cancellation (K := K) hγ (a := wL 2) (b := wR 2) hwL.2.le hwR.2.le
  simp only [augTECFlux1D_zero, augTECFlux1D_one, augTECFlux1D_two, augTECFlux1D_three,
    augEntropyVarEnergyTheta1D, tecFlux1D_zero, tecFlux1D_one, tecFlux1D_two,
    fluxPotentialEnergyTheta1D_apply, pressureTheta1D_apply, velocity1D_apply,
    arithMean_apply, projState1D_zero, projState1D_one, projState1D_two, dotProduct_fin4,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination -((wR 1 / wR 0 + wL 1 / wL 0) / 2) * hst

private lemma geopotentialNonconsFlux1D_isSkew
    {rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hrhoSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, rhoMean a b = rhoMean b a) :
    IsSkewSymmetricFlux augAdmissibleSet1D (geopotentialNonconsFlux1D rhoMean) := by
  rw [isSkewSymmetricFlux_iff]
  intro wL hwL wR hwR
  rw [mem_augAdmissibleSet1D_iff] at hwL hwR
  ext c; fin_cases c <;>
    simp [geopotentialNonconsFlux1D_zero, geopotentialNonconsFlux1D_one,
      geopotentialNonconsFlux1D_two, geopotentialNonconsFlux1D_three,
      jump_apply, hrhoSym (projState1D wL) hwL (projState1D wR) hwR]
  ring

private lemma stiffness_double_sum_boundary {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} (hN : 2 ≤ N)
    (hFSBP : IsFSBPOperator F x p D) (A : Fin N → Fin N → ℝ)
    (hAsym : ∀ i j, A j i = A i j) :
    ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * A i j =
      (2⁻¹ : ℝ) * (A ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ - A ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  have hswap : ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * A i j =
      ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D j i * A i j := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hAsym j i]
  have h2 : 2 * (∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * A i j) =
      A ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ - A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    rw [two_mul]; nth_rw 2 [hswap]; rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    have hentry : ∀ i j : Fin N,
        stiffnessMatrix p D i j * A i j + stiffnessMatrix p D j i * A i j =
          sbpBoundaryOp N i j * A i j := fun i j ↦ by
      have hij := congr_fun (congr_fun hFSBP.sbp_eq i) j
      simp only [Matrix.add_apply, Matrix.transpose_apply] at hij
      linear_combination A i j * hij
    simp_rw [hentry]
    have hdiag : ∀ i : Fin N, ∑ j : Fin N, sbpBoundaryOp N i j * A i j =
        sbpBoundaryOp N i i * A i i := fun i ↦
      Finset.sum_eq_single i (fun j _ hji ↦ by rw [sbpBoundaryOp_apply_of_ne hN hji.symm, zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    simp_rw [hdiag]
    have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
      simp only [ne_eq, Fin.mk.injEq]; omega
    rw [Finset.sum_eq_add _ _ hne _ (by simp) (by simp)]
    · rw [sbpBoundaryOp_apply_zero_zero hN, sbpBoundaryOp_apply_last_last hN]; ring
    · intro i _ hnot
      have hi0 : 0 < i.1 := by have : i.1 ≠ 0 := fun h ↦ hnot.1 (Fin.ext h); omega
      have hiN : i.1 < N - 1 := by have : i.1 ≠ N - 1 := fun h ↦ hnot.2 (Fin.ext h); omega
      rw [sbpBoundaryOp_apply_interior hN hi0 hiN, zero_mul]
  linarith

/-- **Lemma 4.2 (Single-element 1D DGSEM TEC with geopotential,
`section4.tex:112-115, 121-189`)**: given `(ρ, ρv, ρθ)` states `u : Fin N → Fin 3 → ℝ` in
`admissibleSet1D` (`2 ≤ N`), geopotential `phi : Fin N → ℝ`, diagonal-norm FSBP operator
`(F, x, p, D)` with `1 ∈ F`, conservative TEC flux `augTECFlux1D K γ rhoMean` with consistent
symmetric `rhoMean`, and non-conservative geopotential fluctuation
`geopotentialNonconsFlux1D rhoMean`, contracting the 1D DGSEM semi-discretization
`nonconsFluxDiffRHS` against `totalEntropyVarEnergyTheta1D K γ (augState1D (u i) (phi i))` reduces
the entire element volume integral to pure element-boundary surface flux terms. -/
theorem dgsem1d_tec_with_geopotential_theta {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ : ℝ} (hγ : 1 < γ) (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    {rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hrhoCons : ∀ u ∈ admissibleSet1D, rhoMean u u = u 0)
    (hrhoSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, rhoMean a b = rhoMean b a)
    (fSurfL fSurfR gSurfL gSurfR : Fin 4 → ℝ)
    {u : Fin N → Fin 3 → ℝ} (hu : ∀ i, u i ∈ admissibleSet1D) (phi : Fin N → ℝ) :
    let w : Fin N → Fin 4 → ℝ := fun i ↦ augState1D (u i) (phi i)
    let rhs := nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) (augTECFlux1D K γ rhoMean)
      (geopotentialNonconsFlux1D rhoMean) fSurfL fSurfR gSurfL gSurfR w
    ∑ i : Fin N, p i * (totalEntropyVarEnergyTheta1D K γ (w i) ⬝ᵥ rhs i) =
      (fluxPotentialEnergyTheta1D K γ (u ⟨N - 1, by omega⟩) -
          totalEntropyVarEnergyTheta1D K γ (w ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR) -
        (fluxPotentialEnergyTheta1D K γ (u ⟨0, by omega⟩) -
          totalEntropyVarEnergyTheta1D K γ (w ⟨0, by omega⟩) ⬝ᵥ fSurfL) +
      (2⁻¹ : ℝ) * (totalEntropyVarEnergyTheta1D K γ (w ⟨0, by omega⟩) ⬝ᵥ gSurfL -
        totalEntropyVarEnergyTheta1D K γ (w ⟨N - 1, by omega⟩) ⬝ᵥ gSurfR) := by
  dsimp only
  let w : Fin N → Fin 4 → ℝ := fun i ↦ augState1D (u i) (phi i)
  have hw : ∀ i, w i ∈ augAdmissibleSet1D := fun i ↦ by
    rw [mem_augAdmissibleSet1D_iff, projState1D_augState1D]
    exact hu i
  have hgSkew := geopotentialNonconsFlux1D_isSkew hrhoSym
  have hsplit : ∀ i : Fin N,
      totalEntropyVarEnergyTheta1D K γ (w i) ⬝ᵥ
          nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) (augTECFlux1D K γ rhoMean)
            (geopotentialNonconsFlux1D rhoMean) fSurfL fSurfR gSurfL gSurfR w i =
        augEntropyVarEnergyTheta1D K γ (w i) ⬝ᵥ
            fluxDiffRHS p D (augEulerFluxTheta1D K γ) (augTECFlux1D K γ rhoMean)
              fSurfL fSurfR w i -
          totalEntropyVarEnergyTheta1D K γ (w i) ⬝ᵥ
            nonconsFluxDiffVolume D (geopotentialNonconsFlux1D rhoMean) w i +
          totalEntropyVarEnergyTheta1D K γ (w i) ⬝ᵥ
            nonconsBoundaryPenalty p gSurfL gSurfR i +
          phi i * (-fluxDiffVolume D (augTECFlux1D K γ rhoMean) w i 0 +
            boundaryPenalty p (augEulerFluxTheta1D K γ) fSurfL fSurfR w i 0) := by
    intro i
    rw [nonconsFluxDiffRHS_apply,
      fluxDiffRHS_apply p D (augEulerFluxTheta1D K γ) (augTECFlux1D K γ rhoMean) fSurfL fSurfR w i]
    simp only [totalEntropyVarEnergyTheta1D_zero, totalEntropyVarEnergyTheta1D_one,
      totalEntropyVarEnergyTheta1D_two, totalEntropyVarEnergyTheta1D_three,
      augEntropyVarEnergyTheta1D, dotProduct_fin4, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      w, augState1D_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  conv_lhs =>
    arg 2; ext i; rw [hsplit i]
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1st := sum_weight_mul_dotProduct_fluxDiffRHS hN hFSBP h1
    (augTECFlux1D_isEC (K := K) hγ rhoMean hrhoCons hrhoSym) hw
    (fSurfL := fSurfL) (fSurfR := fSurfR)
  rw [h1st, sum_weight_mul_dotProduct_nonconsFluxDiffVolume hN hFSBP hgSkew hw
      (fun i ↦ totalEntropyVarEnergyTheta1D K γ (w i)),
    sum_weight_mul_dotProduct_nonconsBoundaryPenalty hN (fun i ↦ (hFSBP.weight_pos i).ne')
      gSurfL gSurfR (fun i ↦ totalEntropyVarEnergyTheta1D K γ (w i))]
  have hnc_vol :
      (2⁻¹ : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          stiffnessMatrix p D i j *
            ((totalEntropyVarEnergyTheta1D K γ (w i) + totalEntropyVarEnergyTheta1D K γ (w j)) ⬝ᵥ
              geopotentialNonconsFlux1D rhoMean (w i) (w j)) =
        ∑ i : Fin N, ∑ j : Fin N,
          stiffnessMatrix p D i j *
            ((phi j - phi i) * augTECFlux1D K γ rhoMean (w i) (w j) 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dotProduct_fin4, Pi.add_apply, totalEntropyVarEnergyTheta1D_one,
      geopotentialNonconsFlux1D_zero, geopotentialNonconsFlux1D_one,
      geopotentialNonconsFlux1D_two, geopotentialNonconsFlux1D_three, jump_apply,
      augTECFlux1D_zero, tecFlux1D_zero, arithMean_apply, w, augState1D_three,
      projState1D_augState1D]
    ring
  have hphi_vol :
      ∑ i : Fin N, p i * (phi i * (-fluxDiffVolume D (augTECFlux1D K γ rhoMean) w i 0)) =
        -(∑ i : Fin N, ∑ j : Fin N,
          stiffnessMatrix p D i j * (2 * phi i * augTECFlux1D K γ rhoMean (w i) (w j) 0)) := by
    simp only [fluxDiffVolume_apply_coord, stiffnessMatrix_apply, mul_neg, Finset.mul_sum,
      Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
    ring
  have hvol_comb :
      (∑ i : Fin N, p i * (phi i * (-fluxDiffVolume D (augTECFlux1D K γ rhoMean) w i 0))) -
        ((2⁻¹ : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          stiffnessMatrix p D i j *
            ((totalEntropyVarEnergyTheta1D K γ (w i) + totalEntropyVarEnergyTheta1D K γ (w j)) ⬝ᵥ
              geopotentialNonconsFlux1D rhoMean (w i) (w j))) =
      -(2⁻¹ : ℝ) * (2 * phi ⟨N - 1, by omega⟩ *
          augTECFlux1D K γ rhoMean (w ⟨N - 1, by omega⟩) (w ⟨N - 1, by omega⟩) 0 -
        2 * phi ⟨0, by omega⟩ *
          augTECFlux1D K γ rhoMean (w ⟨0, by omega⟩) (w ⟨0, by omega⟩) 0) := by
    rw [hphi_vol, hnc_vol, sub_eq_add_neg, ← neg_add]
    simp_rw [← Finset.sum_add_distrib]
    have hsum_in' :
        (∑ i : Fin N, ∑ j : Fin N,
          (stiffnessMatrix p D i j * (2 * phi i * augTECFlux1D K γ rhoMean (w i) (w j) 0) +
            stiffnessMatrix p D i j * ((phi j - phi i) * augTECFlux1D K γ rhoMean (w i) (w j) 0))) =
        ∑ i : Fin N, ∑ j : Fin N,
          stiffnessMatrix p D i j * ((phi i + phi j) * augTECFlux1D K γ rhoMean (w i) (w j) 0) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_in', stiffness_double_sum_boundary hN hFSBP _ (fun i j ↦ by
      simp only [augTECFlux1D_zero, tecFlux1D_zero, projState1D_augState1D, w, arithMean_comm]
      rw [hrhoSym (u j) (hu j) (u i) (hu i)]
      ring)]
    ring
  have hphi_bdy :
      ∑ i : Fin N, p i * (phi i * boundaryPenalty p (augEulerFluxTheta1D K γ) fSurfL fSurfR w i 0) =
        phi ⟨N - 1, by omega⟩ * (augEulerFluxTheta1D K γ (w ⟨N - 1, by omega⟩) 0 - fSurfR 0) -
          phi ⟨0, by omega⟩ * (augEulerFluxTheta1D K γ (w ⟨0, by omega⟩) 0 - fSurfL 0) := by
    have hb := sum_weight_mul_dotProduct_boundaryPenalty (hN := by omega)
      (fun i ↦ (hFSBP.weight_pos i).ne') (augEulerFluxTheta1D K γ) fSurfL fSurfR w
      (fun i c ↦ if c = 0 then phi i else 0)
    have hdot : ∀ i : Fin N,
        ((fun c : Fin 4 ↦ if c = 0 then phi i else 0) ⬝ᵥ
          boundaryPenalty p (augEulerFluxTheta1D K γ) fSurfL fSurfR w i) =
        phi i * boundaryPenalty p (augEulerFluxTheta1D K γ) fSurfL fSurfR w i 0 := fun i ↦ by
      simp [dotProduct_fin4]
    simp_rw [hdot] at hb
    simp [dotProduct_fin4] at hb
    simp only [boundaryPenalty_def, augEulerFluxTheta1D_zero, eulerFluxTheta1D_zero,
      projState1D_one]
    linarith
  have hcons0 : augTECFlux1D K γ rhoMean (w ⟨0, by omega⟩) (w ⟨0, by omega⟩) 0 =
      augEulerFluxTheta1D K γ (w ⟨0, by omega⟩) 0 := by
    simp only [augTECFlux1D_zero, augEulerFluxTheta1D_zero, tecFlux1D_zero, eulerFluxTheta1D_zero,
      w, projState1D_augState1D, hrhoCons (u ⟨0, by omega⟩) (hu ⟨0, by omega⟩),
      arithMean_apply, velocity1D_apply]
    have hne : u ⟨0, by omega⟩ 0 ≠ 0 := (hu ⟨0, by omega⟩).1.ne'
    field_simp [hne]
    ring
  have hconsN : augTECFlux1D K γ rhoMean (w ⟨N - 1, by omega⟩) (w ⟨N - 1, by omega⟩) 0 =
      augEulerFluxTheta1D K γ (w ⟨N - 1, by omega⟩) 0 := by
    simp only [augTECFlux1D_zero, augEulerFluxTheta1D_zero, tecFlux1D_zero, eulerFluxTheta1D_zero,
      w, projState1D_augState1D, hrhoCons (u ⟨N - 1, by omega⟩) (hu ⟨N - 1, by omega⟩),
      arithMean_apply, velocity1D_apply]
    have hne : u ⟨N - 1, by omega⟩ 0 ≠ 0 := (hu ⟨N - 1, by omega⟩).1.ne'
    field_simp [hne]
    ring
  rw [hcons0, hconsN] at hvol_comb
  have hrem :
      -(2⁻¹ : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          stiffnessMatrix p D i j *
            ((totalEntropyVarEnergyTheta1D K γ (w i) + totalEntropyVarEnergyTheta1D K γ (w j)) ⬝ᵥ
              geopotentialNonconsFlux1D rhoMean (w i) (w j)) +
        (∑ i : Fin N, p i * (phi i * (-fluxDiffVolume D (augTECFlux1D K γ rhoMean) w i 0)) +
          ∑ i : Fin N,
            p i * (phi i * boundaryPenalty p (augEulerFluxTheta1D K γ) fSurfL fSurfR w i 0)) =
      -(2⁻¹ : ℝ) * (2 * phi ⟨N - 1, by omega⟩ *
          augEulerFluxTheta1D K γ (w ⟨N - 1, by omega⟩) 0 -
        2 * phi ⟨0, by omega⟩ *
          augEulerFluxTheta1D K γ (w ⟨0, by omega⟩) 0) +
        (phi ⟨N - 1, by omega⟩ * (augEulerFluxTheta1D K γ (w ⟨N - 1, by omega⟩) 0 - fSurfR 0) -
          phi ⟨0, by omega⟩ * (augEulerFluxTheta1D K γ (w ⟨0, by omega⟩) 0 - fSurfL 0)) := by
    linear_combination hvol_comb + hphi_bdy
  have hfp : ∀ k : Fin N,
      fluxPotential (augEulerFluxTheta1D K γ)
        (fun z ↦ totalEnergyFluxTheta1D K γ (projState1D z))
        (augEntropyVarEnergyTheta1D K γ) (w k) =
      fluxPotentialEnergyTheta1D K γ (u k) := fun k ↦ by
    rw [fluxPotential_apply, ← fluxPotential_totalEnergyFluxTheta1D (by linarith : γ ≠ 1) (hu k),
      fluxPotential_apply]
    simp [w, augEulerFluxTheta1D_zero, augEulerFluxTheta1D_one, augEulerFluxTheta1D_two,
      augEulerFluxTheta1D_three, augEntropyVarEnergyTheta1D, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_four]
  calc _
    _ = (fluxPotential (augEulerFluxTheta1D K γ)
          (fun w ↦ totalEnergyFluxTheta1D K γ (projState1D w))
          (augEntropyVarEnergyTheta1D K γ) (w ⟨N - 1, by omega⟩) -
        augEntropyVarEnergyTheta1D K γ (w ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR -
        (fluxPotential (augEulerFluxTheta1D K γ)
          (fun w ↦ totalEnergyFluxTheta1D K γ (projState1D w))
          (augEntropyVarEnergyTheta1D K γ) (w ⟨0, by omega⟩) -
        augEntropyVarEnergyTheta1D K γ (w ⟨0, by omega⟩) ⬝ᵥ fSurfL) +
        (2⁻¹ : ℝ) * (totalEntropyVarEnergyTheta1D K γ (w ⟨0, by omega⟩) ⬝ᵥ gSurfL -
          totalEntropyVarEnergyTheta1D K γ (w ⟨N - 1, by omega⟩) ⬝ᵥ gSurfR)) +
        (-(2⁻¹ : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          stiffnessMatrix p D i j *
            ((totalEntropyVarEnergyTheta1D K γ (w i) + totalEntropyVarEnergyTheta1D K γ (w j)) ⬝ᵥ
              geopotentialNonconsFlux1D rhoMean (w i) (w j)) +
        (∑ i : Fin N, p i * (phi i * (-fluxDiffVolume D (augTECFlux1D K γ rhoMean) w i 0)) +
          ∑ i : Fin N,
            p i * (phi i * boundaryPenalty p (augEulerFluxTheta1D K γ) fSurfL fSurfR w i 0))) := by
      ring
    _ = _ := by
      rw [hrem, hfp ⟨N - 1, by omega⟩, hfp ⟨0, by omega⟩]
      simp only [dotProduct_fin4, totalEntropyVarEnergyTheta1D_zero,
        totalEntropyVarEnergyTheta1D_one, totalEntropyVarEnergyTheta1D_two,
        totalEntropyVarEnergyTheta1D_three, augEntropyVarEnergyTheta1D,
        w, augState1D_three, projState1D_augState1D,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

/-- Single-element ETEC specialization of **Lemma 4.2** (`section4.tex:115, 121-189`). -/
theorem dgsem1d_tec_with_geopotential_etec {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ : ℝ} (hγ : 1 < γ) (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (fSurfL fSurfR gSurfL gSurfR : Fin 4 → ℝ)
    {u : Fin N → Fin 3 → ℝ} (hu : ∀ i, u i ∈ admissibleSet1D) (phi : Fin N → ℝ) :
    let w : Fin N → Fin 4 → ℝ := fun i ↦ augState1D (u i) (phi i)
    let rhs := nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ)
      (augTECFlux1D K γ (etecRhoMean1D γ))
      (geopotentialNonconsFlux1D (etecRhoMean1D γ)) fSurfL fSurfR gSurfL gSurfR w
    ∑ i : Fin N, p i * (totalEntropyVarEnergyTheta1D K γ (w i) ⬝ᵥ rhs i) =
      (fluxPotentialEnergyTheta1D K γ (u ⟨N - 1, by omega⟩) -
          totalEntropyVarEnergyTheta1D K γ (w ⟨N - 1, by omega⟩) ⬝ᵥ fSurfR) -
        (fluxPotentialEnergyTheta1D K γ (u ⟨0, by omega⟩) -
          totalEntropyVarEnergyTheta1D K γ (w ⟨0, by omega⟩) ⬝ᵥ fSurfL) +
      (2⁻¹ : ℝ) * (totalEntropyVarEnergyTheta1D K γ (w ⟨0, by omega⟩) ⬝ᵥ gSurfL -
        totalEntropyVarEnergyTheta1D K γ (w ⟨N - 1, by omega⟩) ⬝ᵥ gSurfR) :=
  dgsem1d_tec_with_geopotential_theta hγ hN hFSBP h1
    (fun _ hu' ↦ etecRhoMean1D_consistent hγ hu')
    (fun a _ b _ ↦ etecRhoMean1D_symmetric γ a b)
    fSurfL fSurfR gSurfL gSurfR hu phi

private lemma interface_tec_geopotential_cancellation {K γ : ℝ}
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hrhoSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, rhoMean a b = rhoMean b a)
    {wL wR : Fin 4 → ℝ} (hwL : wL ∈ augAdmissibleSet1D) (hwR : wR ∈ augAdmissibleSet1D)
    (hTEC :
      (entropyVarEnergyTheta1D K γ (projState1D wR) -
        entropyVarEnergyTheta1D K γ (projState1D wL)) ⬝ᵥ
          projState1D (augTECFlux1D K γ rhoMean wL wR) =
        fluxPotentialEnergyTheta1D K γ (projState1D wR) -
          fluxPotentialEnergyTheta1D K γ (projState1D wL)) :
    (fluxPotentialEnergyTheta1D K γ (projState1D wL) -
        totalEntropyVarEnergyTheta1D K γ wL ⬝ᵥ augTECFlux1D K γ rhoMean wL wR) -
      (fluxPotentialEnergyTheta1D K γ (projState1D wR) -
        totalEntropyVarEnergyTheta1D K γ wR ⬝ᵥ augTECFlux1D K γ rhoMean wL wR) +
      (2⁻¹ : ℝ) *
        (totalEntropyVarEnergyTheta1D K γ wR ⬝ᵥ geopotentialNonconsFlux1D rhoMean wR wL -
          totalEntropyVarEnergyTheta1D K γ wL ⬝ᵥ geopotentialNonconsFlux1D rhoMean wL wR) = 0 := by
  rw [mem_augAdmissibleSet1D_iff] at hwL hwR
  have hsym := hrhoSym (projState1D wL) hwL (projState1D wR) hwR
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, Pi.sub_apply,
    totalEntropyVarEnergyTheta1D_zero, totalEntropyVarEnergyTheta1D_one,
    totalEntropyVarEnergyTheta1D_two, totalEntropyVarEnergyTheta1D_three,
    entropyVarEnergyTheta1D_zero, entropyVarEnergyTheta1D_one, entropyVarEnergyTheta1D_two,
    geopotentialNonconsFlux1D_zero, geopotentialNonconsFlux1D_one,
    geopotentialNonconsFlux1D_two, geopotentialNonconsFlux1D_three,
    augTECFlux1D_zero, augTECFlux1D_one, augTECFlux1D_two, augTECFlux1D_three,
    tecFlux1D_zero, tecFlux1D_one, tecFlux1D_two,
    projState1D_zero, projState1D_one, projState1D_two,
    arithMean_apply, jump_apply, hsym] at hTEC ⊢
  linear_combination hTEC

/-- **Lemma 4.2 (Periodic multi-element 1D DGSEM total energy conservation,
`section4.tex:112-115, 188`)**: across `M` periodic elements (`1 ≤ M`), with volume and surface
fluxes `augTECFlux1D K γ rhoMean` (per `section4.tex:115`) and outward non-conservative boundary
fluxes `g^*_{(0,L)} = geopotentialNonconsFlux1D rhoMean (wL e) (wR (prev e))` and
`g^*_{(N,R)} = geopotentialNonconsFlux1D rhoMean (wR e) (wL (next e))`, the total semi-discrete
rate of change of total energy plus geopotential sums to zero. -/
theorem dgsem1d_periodic_totalEnergy_conserved {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N)
    {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ : ℝ} (hγ : 1 < γ) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    {rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hrhoCons : ∀ u ∈ admissibleSet1D, rhoMean u u = u 0)
    (hrhoSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, rhoMean a b = rhoMean b a)
    {u : Fin M → Fin N → Fin 3 → ℝ} (hu : ∀ e i, u e i ∈ admissibleSet1D)
    (phi : Fin M → Fin N → ℝ) :
    let next : Fin M → Fin M := fun e ↦ ⟨(e.1 + 1) % M, Nat.mod_lt _ (by omega)⟩
    let prev : Fin M → Fin M := fun e ↦ ⟨(e.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩
    let w : Fin M → Fin N → Fin 4 → ℝ := fun e i ↦ augState1D (u e i) (phi e i)
    let wL : Fin M → Fin 4 → ℝ := fun e ↦ w e ⟨0, by omega⟩
    let wR : Fin M → Fin 4 → ℝ := fun e ↦ w e ⟨N - 1, by omega⟩
    let fNum := augTECFlux1D K γ rhoMean
    let gNum := geopotentialNonconsFlux1D rhoMean
    let rhs : Fin M → Fin N → Fin 4 → ℝ := fun e ↦
      nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fNum gNum
        (fNum (wR (prev e)) (wL e)) (fNum (wR e) (wL (next e)))
        (gNum (wL e) (wR (prev e))) (gNum (wR e) (wL (next e))) (w e)
    ∑ e : Fin M, ∑ i : Fin N, p i * (totalEntropyVarEnergyTheta1D K γ (w e i) ⬝ᵥ rhs e i) = 0 := by
  dsimp only
  let next : Fin M → Fin M := fun e ↦ ⟨(e.1 + 1) % M, Nat.mod_lt _ (by omega)⟩
  let prev : Fin M → Fin M := fun e ↦ ⟨(e.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩
  let w : Fin M → Fin N → Fin 4 → ℝ := fun e i ↦ augState1D (u e i) (phi e i)
  let wL : Fin M → Fin 4 → ℝ := fun e ↦ w e ⟨0, by omega⟩
  let wR : Fin M → Fin 4 → ℝ := fun e ↦ w e ⟨N - 1, by omega⟩
  let fNum := augTECFlux1D K γ rhoMean
  let gNum := geopotentialNonconsFlux1D rhoMean
  have hnext_prev : ∀ e : Fin M, prev (next e) = e := fun e ↦ by
    ext; dsimp [prev, next]
    have h1 : (e.1 + 1) % M + M - 1 = (e.1 + 1) % M + (M - 1) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show e.1 + 1 + (M - 1) = e.1 + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt e.2]
  have hnext_bij : Function.Bijective next := by
    refine ⟨fun a b h ↦ ?_, fun e ↦ ⟨prev e, ?_⟩⟩
    · rw [← hnext_prev a, ← hnext_prev b, h]
    · ext; dsimp [prev, next]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show e.1 + M - 1 + 1 = e.1 + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt e.2]
  have hwL : ∀ e, wL e ∈ augAdmissibleSet1D := fun e ↦ by
    rw [mem_augAdmissibleSet1D_iff, projState1D_augState1D]
    exact hu e ⟨0, by omega⟩
  have hwR : ∀ e, wR e ∈ augAdmissibleSet1D := fun e ↦ by
    rw [mem_augAdmissibleSet1D_iff, projState1D_augState1D]
    exact hu e ⟨N - 1, by omega⟩
  have hTEC := (isTECFlux_iff_tadmor_jump_totalEnergy K γ
    (tecFlux1D K γ (fun a b ↦ rhoMean a b * arithMean (velocity1D a) (velocity1D b)))).mp
    (isTECFlux_tecFlux1D hγ _)
  have helem : ∀ e : Fin M,
      ∑ i : Fin N, p i * (totalEntropyVarEnergyTheta1D K γ (w e i) ⬝ᵥ
        nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fNum gNum
          (fNum (wR (prev e)) (wL e)) (fNum (wR e) (wL (next e)))
          (gNum (wL e) (wR (prev e))) (gNum (wR e) (wL (next e))) (w e) i) =
      (fluxPotentialEnergyTheta1D K γ (u e ⟨N - 1, by omega⟩) -
          totalEntropyVarEnergyTheta1D K γ (wR e) ⬝ᵥ fNum (wR e) (wL (next e))) -
        (fluxPotentialEnergyTheta1D K γ (u e ⟨0, by omega⟩) -
          totalEntropyVarEnergyTheta1D K γ (wL e) ⬝ᵥ fNum (wR (prev e)) (wL e)) +
      (2⁻¹ : ℝ) *
        (totalEntropyVarEnergyTheta1D K γ (wL e) ⬝ᵥ gNum (wL e) (wR (prev e)) -
          totalEntropyVarEnergyTheta1D K γ (wR e) ⬝ᵥ gNum (wR e) (wL (next e))) := fun e ↦
    dgsem1d_tec_with_geopotential_theta hγ hN hFSBP h1 hrhoCons hrhoSym _ _ _ _ (hu e) (phi e)
  rw [Finset.sum_congr rfl fun e _ ↦ helem e]
  have hshiftF : ∑ e : Fin M,
      (fluxPotentialEnergyTheta1D K γ (u e ⟨0, by omega⟩) -
        totalEntropyVarEnergyTheta1D K γ (wL e) ⬝ᵥ fNum (wR (prev e)) (wL e)) =
      ∑ e : Fin M,
        (fluxPotentialEnergyTheta1D K γ (u (next e) ⟨0, by omega⟩) -
          totalEntropyVarEnergyTheta1D K γ (wL (next e)) ⬝ᵥ fNum (wR e) (wL (next e))) := by
    refine (Fintype.sum_bijective next hnext_bij _ _ fun e ↦ ?_).symm
    rw [hnext_prev]
  have hshiftG : ∑ e : Fin M,
      totalEntropyVarEnergyTheta1D K γ (wL e) ⬝ᵥ gNum (wL e) (wR (prev e)) =
      ∑ e : Fin M,
        totalEntropyVarEnergyTheta1D K γ (wL (next e)) ⬝ᵥ gNum (wL (next e)) (wR e) := by
    refine (Fintype.sum_bijective next hnext_bij _ _ fun e ↦ ?_).symm
    rw [hnext_prev]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hshiftF ⊢
  rw [hshiftF, hshiftG]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hiface := interface_tec_geopotential_cancellation rhoMean hrhoSym (hwR e) (hwL (next e))
    (hTEC (projState1D (wR e)) (hwR e) (projState1D (wL (next e))) (hwL (next e)))
  have hpR : projState1D (wR e) = u e ⟨N - 1, by omega⟩ := projState1D_augState1D _ _
  have hpL : projState1D (wL (next e)) = u (next e) ⟨0, by omega⟩ := projState1D_augState1D _ _
  rw [hpR, hpL] at hiface
  linarith

/-- Periodic multi-element ETEC specialization of **Lemma 4.2** (`section4.tex:115, 188`). -/
theorem dgsem1d_periodic_totalEnergy_conserved_etec {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N)
    {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ : ℝ} (hγ : 1 < γ) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    {u : Fin M → Fin N → Fin 3 → ℝ} (hu : ∀ e i, u e i ∈ admissibleSet1D)
    (phi : Fin M → Fin N → ℝ) :
    let next : Fin M → Fin M := fun e ↦ ⟨(e.1 + 1) % M, Nat.mod_lt _ (by omega)⟩
    let prev : Fin M → Fin M := fun e ↦ ⟨(e.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩
    let w : Fin M → Fin N → Fin 4 → ℝ := fun e i ↦ augState1D (u e i) (phi e i)
    let wL : Fin M → Fin 4 → ℝ := fun e ↦ w e ⟨0, by omega⟩
    let wR : Fin M → Fin 4 → ℝ := fun e ↦ w e ⟨N - 1, by omega⟩
    let fNum := augTECFlux1D K γ (etecRhoMean1D γ)
    let gNum := geopotentialNonconsFlux1D (etecRhoMean1D γ)
    let rhs : Fin M → Fin N → Fin 4 → ℝ := fun e ↦
      nonconsFluxDiffRHS p D (augEulerFluxTheta1D K γ) fNum gNum
        (fNum (wR (prev e)) (wL e)) (fNum (wR e) (wL (next e)))
        (gNum (wL e) (wR (prev e))) (gNum (wR e) (wL (next e))) (w e)
    ∑ e : Fin M, ∑ i : Fin N, p i * (totalEntropyVarEnergyTheta1D K γ (w e i) ⬝ᵥ rhs e i) = 0 :=
  dgsem1d_periodic_totalEnergy_conserved hM hN hγ hFSBP h1
    (fun _ hu' ↦ etecRhoMean1D_consistent hγ hu')
    (fun a _ b _ ↦ etecRhoMean1D_symmetric γ a b) hu phi

/-- Non-conservative two-point geopotential fluctuation
`(0, ρ̄(u_L, u_R) ⟦φ⟧, f^{num}_ρ(u_L, u_R) ⟦φ⟧, 0)` on augmented total-energy states
`(ρ, m, ρE, φ)` (`section3.tex:140`, `section4.tex:97, 191`). -/
noncomputable def geopotentialEnergyNonconsFlux1D
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (wL wR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, rhoMean (projState1D wL) (projState1D wR) * jump (wL 3) (wR 3),
    fNum wL wR 0 * jump (wL 3) (wR 3), 0]

theorem geopotentialEnergyNonconsFlux1D_def
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (wL wR : Fin 4 → ℝ) :
    geopotentialEnergyNonconsFlux1D rhoMean fNum wL wR =
      ![0, rhoMean (projState1D wL) (projState1D wR) * jump (wL 3) (wR 3),
        fNum wL wR 0 * jump (wL 3) (wR 3), 0] := rfl

@[simp, grind =]
theorem geopotentialEnergyNonconsFlux1D_zero
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (wL wR : Fin 4 → ℝ) :
    geopotentialEnergyNonconsFlux1D rhoMean fNum wL wR 0 = 0 := rfl

@[simp, grind =]
theorem geopotentialEnergyNonconsFlux1D_one
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (wL wR : Fin 4 → ℝ) :
    geopotentialEnergyNonconsFlux1D rhoMean fNum wL wR 1 =
      rhoMean (projState1D wL) (projState1D wR) * jump (wL 3) (wR 3) := rfl

@[simp, grind =]
theorem geopotentialEnergyNonconsFlux1D_two
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (wL wR : Fin 4 → ℝ) :
    geopotentialEnergyNonconsFlux1D rhoMean fNum wL wR 2 =
      fNum wL wR 0 * jump (wL 3) (wR 3) := rfl

@[simp, grind =]
theorem geopotentialEnergyNonconsFlux1D_three
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (wL wR : Fin 4 → ℝ) :
    geopotentialEnergyNonconsFlux1D rhoMean fNum wL wR 3 = 0 := rfl

/-- `geopotentialEnergyNonconsFlux1D` has the anti-symmetric product form
`antiSymmProdFlux gSym g` matching `r_{ρE}(u)^T = (0, ρ, ρv)` and `b_{ρE}(u)^T = (0, φ, φ)`
(`section4.tex:97`):
`gSym wL wR = ![0, rhoMean (projState1D wL) (projState1D wR), fNum wL wR 0, 0]` and
`g w = ![0, w 3, w 3, 0]`. -/
theorem geopotentialEnergyNonconsFlux1D_eq_antiSymmProdFlux
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ) :
    geopotentialEnergyNonconsFlux1D rhoMean fNum =
      antiSymmProdFlux
        (fun wL wR : Fin 4 → ℝ ↦
          ![0, rhoMean (projState1D wL) (projState1D wR), fNum wL wR 0, 0])
        (fun w : Fin 4 → ℝ ↦ ![0, w 3, w 3, 0]) := by
  ext wL wR c
  fin_cases c <;>
    simp [geopotentialEnergyNonconsFlux1D, antiSymmProdFlux_apply, jump_apply]

/-- Specialization of **Lemma 4.1 (`\label{fluxg}`, `section4.tex:51-80, 97`)** directly to the
total-energy non-conservative geopotential fluctuation
`geopotentialEnergyNonconsFlux1D rhoMean fNum` via
`geopotentialEnergyNonconsFlux1D_eq_antiSymmProdFlux`, whenever `rhoMean` is symmetric on
`admissibleSet1D` and `(a, b ↦ fNum a b 0)` is symmetric on `augAdmissibleSet1D` (e.g. from
`IsSymmetricFlux augAdmissibleSet1D fNum`). -/
theorem dgsem1d_staggered_flux_differencing_geopotentialEnergy {N : ℕ}
    {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {fVol : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (fSurfL fSurfR gSurfL gSurfR : Fin 4 → ℝ)
    {w : Fin N → Fin 4 → ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (hcons : IsConsistentFlux augAdmissibleSet1D f fVol)
    (hsymF : IsSymmetricFlux augAdmissibleSet1D fVol)
    (hrhoSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, rhoMean a b = rhoMean b a)
    (hfNum0Sym : ∀ a ∈ augAdmissibleSet1D, ∀ b ∈ augAdmissibleSet1D, fNum a b 0 = fNum b a 0)
    (hw : ∀ k, w k ∈ augAdmissibleSet1D) (j : Fin N) :
    p j • nonconsFluxDiffRHS p D f fVol (geopotentialEnergyNonconsFlux1D rhoMean fNum)
        fSurfL fSurfR gSurfL gSurfR w j =
      staggeredLeftFlux p D fVol
          (fun wL wR : Fin 4 → ℝ ↦
            ![0, rhoMean (projState1D wL) (projState1D wR), fNum wL wR 0, 0])
          (fun z : Fin 4 → ℝ ↦ ![0, z 3, z 3, 0]) fSurfL gSurfL w j -
        staggeredRightFlux p D fVol
          (fun wL wR : Fin 4 → ℝ ↦
            ![0, rhoMean (projState1D wL) (projState1D wR), fNum wL wR 0, 0])
          (fun z : Fin 4 → ℝ ↦ ![0, z 3, z 3, 0]) fSurfR gSurfR w j := by
  rw [geopotentialEnergyNonconsFlux1D_eq_antiSymmProdFlux]
  refine dgsem1d_staggered_flux_differencing (fun z : Fin 4 → ℝ ↦ ![0, z 3, z 3, 0])
    fSurfL fSurfR gSurfL gSurfR hN hFSBP hcons hsymF (fun wL hwL wR hwR ↦ ?_) hw j
  ext c
  fin_cases c
  · rfl
  · exact hrhoSym (projState1D wL) ((mem_augAdmissibleSet1D_iff wL).mp hwL)
      (projState1D wR) ((mem_augAdmissibleSet1D_iff wR).mp hwR)
  · exact hfNum0Sym wL hwL wR hwR
  · rfl

/-- **1D DGSEM TEC for `(ρ, ρv, ρE)` with geopotential** (`section4.tex:97, 191`): for the
total-energy Euler system `(ρ, ρv, ρE)` with geopotential `φ`, a symmetric consistent conservative
flux `fNum` and non-conservative geopotential flux `geopotentialEnergyNonconsFlux1D rhoMean fNum`,
contracting `nonconsFluxDiffRHS` against `(φ, 0, 1, 0)` (i.e. `rhs i 2 + φ i * rhs i 0`) reduces
the element volume integral to pure element-boundary surface fluxes. -/
theorem dgsem1d_tec_with_geopotential_energy {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {γ : ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hfCons : IsConsistentFlux augAdmissibleSet1D
      (fun w : Fin 4 → ℝ ↦ ![eulerFluxEnergy1D γ (projState1D w) 0,
        eulerFluxEnergy1D γ (projState1D w) 1, eulerFluxEnergy1D γ (projState1D w) 2, 0]) fNum)
    (hfSym : IsSymmetricFlux augAdmissibleSet1D fNum)
    (fSurfL fSurfR gSurfL gSurfR : Fin 4 → ℝ)
    {u : Fin N → Fin 3 → ℝ} (hu : ∀ i, u i ∈ admissibleSet1D) (phi : Fin N → ℝ) :
    let w : Fin N → Fin 4 → ℝ := fun i ↦ augState1D (u i) (phi i)
    let augF : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z ↦
      ![eulerFluxEnergy1D γ (projState1D z) 0, eulerFluxEnergy1D γ (projState1D z) 1,
        eulerFluxEnergy1D γ (projState1D z) 2, 0]
    let gNum := geopotentialEnergyNonconsFlux1D rhoMean fNum
    let rhs := nonconsFluxDiffRHS p D augF fNum gNum fSurfL fSurfR gSurfL gSurfR w
    ∑ i : Fin N, p i * (rhs i 2 + phi i * rhs i 0) =
      ((fSurfL 2 + phi ⟨0, by omega⟩ * fSurfL 0) -
        (fSurfR 2 + phi ⟨N - 1, by omega⟩ * fSurfR 0)) +
      (2⁻¹ : ℝ) *
        ((gSurfL 2 + phi ⟨0, by omega⟩ * gSurfL 0) -
          (gSurfR 2 + phi ⟨N - 1, by omega⟩ * gSurfR 0)) := by
  dsimp only
  let w : Fin N → Fin 4 → ℝ := fun i ↦ augState1D (u i) (phi i)
  let augF : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z ↦
    ![eulerFluxEnergy1D γ (projState1D z) 0, eulerFluxEnergy1D γ (projState1D z) 1,
      eulerFluxEnergy1D γ (projState1D z) 2, 0]
  let gNum := geopotentialEnergyNonconsFlux1D rhoMean fNum
  have hw : ∀ i, w i ∈ augAdmissibleSet1D := fun i ↦ by
    rw [mem_augAdmissibleSet1D_iff, projState1D_augState1D]; exact hu i
  have hcons0 : fNum (w ⟨0, by omega⟩) (w ⟨0, by omega⟩) 0 = augF (w ⟨0, by omega⟩) 0 :=
    congr_fun ((isConsistentFlux_iff augAdmissibleSet1D augF fNum).mp hfCons
      (w ⟨0, by omega⟩) (hw ⟨0, by omega⟩)) 0
  have hconsN : fNum (w ⟨N - 1, by omega⟩) (w ⟨N - 1, by omega⟩) 0 =
      augF (w ⟨N - 1, by omega⟩) 0 :=
    congr_fun ((isConsistentFlux_iff augAdmissibleSet1D augF fNum).mp hfCons
      (w ⟨N - 1, by omega⟩) (hw ⟨N - 1, by omega⟩)) 0
  have hcons2_0 : fNum (w ⟨0, by omega⟩) (w ⟨0, by omega⟩) 2 = augF (w ⟨0, by omega⟩) 2 :=
    congr_fun ((isConsistentFlux_iff augAdmissibleSet1D augF fNum).mp hfCons
      (w ⟨0, by omega⟩) (hw ⟨0, by omega⟩)) 2
  have hcons2_N : fNum (w ⟨N - 1, by omega⟩) (w ⟨N - 1, by omega⟩) 2 =
      augF (w ⟨N - 1, by omega⟩) 2 :=
    congr_fun ((isConsistentFlux_iff augAdmissibleSet1D augF fNum).mp hfCons
      (w ⟨N - 1, by omega⟩) (hw ⟨N - 1, by omega⟩)) 2
  let Φ : Fin N → Fin N → ℝ :=
    fun i j ↦ fNum (w i) (w j) 2 + arithMean (phi i) (phi j) * fNum (w i) (w j) 0
  have hst := stiffness_double_sum_boundary hN hFSBP Φ (fun i j ↦ by
    have hs := (isSymmetricFlux_iff augAdmissibleSet1D fNum).mp hfSym (w i) (hw i) (w j) (hw j)
    have hs0 := congr_fun hs 0
    have hs2 := congr_fun hs 2
    dsimp only [Φ]
    rw [hs0, hs2, arithMean_comm])
  have hpair : ∀ i j : Fin N,
      2 * (stiffnessMatrix p D i j * Φ i j) =
        p i * (2 * D i j * fNum (w i) (w j) 2 +
          phi i * (2 * D i j * fNum (w i) (w j) 0) +
          (D i j * gNum (w i) (w j) 2 + phi i * (D i j * gNum (w i) (w j) 0))) := by
    intro i j
    rw [stiffnessMatrix_apply]
    simp only [Φ, gNum, geopotentialEnergyNonconsFlux1D_zero, geopotentialEnergyNonconsFlux1D_two,
      w, augState1D_three, arithMean_apply, jump_apply]
    ring
  have hvol_comb :
      ∑ i : Fin N, p i * (fluxDiffVolume D fNum w i 2 + nonconsFluxDiffVolume D gNum w i 2 +
          phi i * (fluxDiffVolume D fNum w i 0 + nonconsFluxDiffVolume D gNum w i 0)) =
        (augF (w ⟨N - 1, by omega⟩) 2 + phi ⟨N - 1, by omega⟩ * augF (w ⟨N - 1, by omega⟩) 0) -
          (augF (w ⟨0, by omega⟩) 2 + phi ⟨0, by omega⟩ * augF (w ⟨0, by omega⟩) 0) := by
    have hdiag0 : Φ ⟨0, by omega⟩ ⟨0, by omega⟩ =
        augF (w ⟨0, by omega⟩) 2 + phi ⟨0, by omega⟩ * augF (w ⟨0, by omega⟩) 0 := by
      simp only [Φ, hcons0, hcons2_0, arithMean_self]
    have hdiagN : Φ ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ =
        augF (w ⟨N - 1, by omega⟩) 2 + phi ⟨N - 1, by omega⟩ * augF (w ⟨N - 1, by omega⟩) 0 := by
      simp only [Φ, hconsN, hcons2_N, arithMean_self]
    have h2st :
        Φ ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ - Φ ⟨0, by omega⟩ ⟨0, by omega⟩ =
          2 * ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * Φ i j := by
      linarith [hst]
    rw [← hdiag0, ← hdiagN, h2st, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fluxDiffVolume_apply_coord, nonconsFluxDiffVolume_apply_coord,
      fluxDiffVolume_apply_coord, nonconsFluxDiffVolume_apply_coord]
    have hA : p i * ∑ j : Fin N, 2 * D i j * fNum (w i) (w j) 2 =
        ∑ j : Fin N, p i * (2 * D i j * fNum (w i) (w j) 2) := Finset.mul_sum _ _ _
    have hB : p i * ∑ j : Fin N, D i j * gNum (w i) (w j) 2 =
        ∑ j : Fin N, p i * (D i j * gNum (w i) (w j) 2) := Finset.mul_sum _ _ _
    have hC : p i * (phi i * ∑ j : Fin N, 2 * D i j * fNum (w i) (w j) 0) =
        ∑ j : Fin N, p i * (phi i * (2 * D i j * fNum (w i) (w j) 0)) := by
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hD : p i * (phi i * ∑ j : Fin N, D i j * gNum (w i) (w j) 0) =
        ∑ j : Fin N, p i * (phi i * (D i j * gNum (w i) (w j) 0)) := by
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc
      p i * ((∑ j : Fin N, 2 * D i j * fNum (w i) (w j) 2) +
            (∑ j : Fin N, D i j * gNum (w i) (w j) 2) +
            phi i * ((∑ j : Fin N, 2 * D i j * fNum (w i) (w j) 0) +
              (∑ j : Fin N, D i j * gNum (w i) (w j) 0)))
        = (∑ j : Fin N, p i * (2 * D i j * fNum (w i) (w j) 2)) +
            (∑ j : Fin N, p i * (D i j * gNum (w i) (w j) 2)) +
            ((∑ j : Fin N, p i * (phi i * (2 * D i j * fNum (w i) (w j) 0))) +
              (∑ j : Fin N, p i * (phi i * (D i j * gNum (w i) (w j) 0)))) := by
            rw [mul_add, mul_add, mul_add, mul_add, hA, hB, hC, hD]
      _ = ∑ j : Fin N, p i * (2 * D i j * fNum (w i) (w j) 2 +
            phi i * (2 * D i j * fNum (w i) (w j) 0) +
            (D i j * gNum (w i) (w j) 2 + phi i * (D i j * gNum (w i) (w j) 0))) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin N, 2 * (stiffnessMatrix p D i j * Φ i j) :=
            Finset.sum_congr rfl fun j _ ↦ (hpair i j).symm
      _ = 2 * ∑ j : Fin N, stiffnessMatrix p D i j * Φ i j := (Finset.mul_sum _ _ _).symm
  have herg_bdy :
      ∑ i : Fin N, p i * boundaryPenalty p augF fSurfL fSurfR w i 2 =
        (augF (w ⟨N - 1, by omega⟩) 2 - fSurfR 2) -
          (augF (w ⟨0, by omega⟩) 2 - fSurfL 2) := by
    have hb := sum_weight_mul_dotProduct_boundaryPenalty (hN := by omega)
      (fun i ↦ (hFSBP.weight_pos i).ne') augF fSurfL fSurfR w
      (fun _ ↦ (![0, 0, 1, 0] : Fin 4 → ℝ))
    have hdot : ∀ i : Fin N,
        ((![0, 0, 1, 0] : Fin 4 → ℝ) ⬝ᵥ boundaryPenalty p augF fSurfL fSurfR w i) =
          boundaryPenalty p augF fSurfL fSurfR w i 2 := fun i ↦ by
      simp only [dotProduct_fin4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    simp_rw [hdot] at hb
    rw [hb]
    simp only [dotProduct_fin4, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hphi_bdy :
      ∑ i : Fin N, p i * (phi i * boundaryPenalty p augF fSurfL fSurfR w i 0) =
        phi ⟨N - 1, by omega⟩ * (augF (w ⟨N - 1, by omega⟩) 0 - fSurfR 0) -
          phi ⟨0, by omega⟩ * (augF (w ⟨0, by omega⟩) 0 - fSurfL 0) := by
    have hb := sum_weight_mul_dotProduct_boundaryPenalty (hN := by omega)
      (fun i ↦ (hFSBP.weight_pos i).ne') augF fSurfL fSurfR w
      (fun i ↦ (![phi i, 0, 0, 0] : Fin 4 → ℝ))
    have hdot : ∀ i : Fin N,
        ((![phi i, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ boundaryPenalty p augF fSurfL fSurfR w i) =
          phi i * boundaryPenalty p augF fSurfL fSurfR w i 0 := fun i ↦ by
      simp only [dotProduct_fin4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    simp_rw [hdot] at hb
    rw [hb]
    simp only [dotProduct_fin4, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hbdy_noncons :
      ∑ i : Fin N, p i *
          (nonconsBoundaryPenalty p gSurfL gSurfR i 2 +
            phi i * nonconsBoundaryPenalty p gSurfL gSurfR i 0) =
        (2⁻¹ : ℝ) *
          ((gSurfL 2 + phi ⟨0, by omega⟩ * gSurfL 0) -
            (gSurfR 2 + phi ⟨N - 1, by omega⟩ * gSurfR 0)) := by
    have hb := sum_weight_mul_dotProduct_nonconsBoundaryPenalty (hN := by omega)
      (fun i ↦ (hFSBP.weight_pos i).ne') gSurfL gSurfR
      (fun i ↦ (![phi i, 0, 1, 0] : Fin 4 → ℝ))
    have hdot : ∀ i : Fin N,
        ((![phi i, 0, 1, 0] : Fin 4 → ℝ) ⬝ᵥ nonconsBoundaryPenalty p gSurfL gSurfR i) =
          nonconsBoundaryPenalty p gSurfL gSurfR i 2 +
            phi i * nonconsBoundaryPenalty p gSurfL gSurfR i 0 := fun i ↦ by
      simp only [dotProduct_fin4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    simp_rw [hdot] at hb
    rw [hb]
    simp only [dotProduct_fin4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsum :
      ∑ i : Fin N, p i *
          (nonconsFluxDiffRHS p D augF fNum gNum fSurfL fSurfR gSurfL gSurfR w i 2 +
            phi i * nonconsFluxDiffRHS p D augF fNum gNum fSurfL fSurfR gSurfL gSurfR w i 0) =
        -(∑ i : Fin N, p i * (fluxDiffVolume D fNum w i 2 + nonconsFluxDiffVolume D gNum w i 2 +
            phi i * (fluxDiffVolume D fNum w i 0 + nonconsFluxDiffVolume D gNum w i 0))) +
          (∑ i : Fin N, p i * boundaryPenalty p augF fSurfL fSurfR w i 2) +
          (∑ i : Fin N, p i * (phi i * boundaryPenalty p augF fSurfL fSurfR w i 0)) +
          ∑ i : Fin N, p i *
            (nonconsBoundaryPenalty p gSurfL gSurfR i 2 +
              phi i * nonconsBoundaryPenalty p gSurfL gSurfR i 0) := by
    have hpt : ∀ i : Fin N,
        p i *
            (nonconsFluxDiffRHS p D augF fNum gNum fSurfL fSurfR gSurfL gSurfR w i 2 +
              phi i * nonconsFluxDiffRHS p D augF fNum gNum fSurfL fSurfR gSurfL gSurfR w i 0) =
          -(p i * (fluxDiffVolume D fNum w i 2 + nonconsFluxDiffVolume D gNum w i 2 +
              phi i * (fluxDiffVolume D fNum w i 0 + nonconsFluxDiffVolume D gNum w i 0))) +
            p i * boundaryPenalty p augF fSurfL fSurfR w i 2 +
            p i * (phi i * boundaryPenalty p augF fSurfL fSurfR w i 0) +
            p i *
              (nonconsBoundaryPenalty p gSurfL gSurfR i 2 +
                phi i * nonconsBoundaryPenalty p gSurfL gSurfR i 0) := fun i ↦ by
      rw [nonconsFluxDiffRHS_apply]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hsum, hvol_comb, herg_bdy, hphi_bdy, hbdy_noncons]
  ring

/-- **1D DGSEM KPEP with geopotential** (`section4.tex:97, 191`): for any KEP numerical flux `fNum`
(`f^{num}_ρ = rhoMean * ⦃v⦄` and `f^{num}_{ρv} = ⦃v⦄ f^{num}_ρ + ⦃p⦄`), contracting the
1D DGSEM semi-discretization against `(-v² / 2 + φ, v, 0, 0)` telescopes the kinetic and
potential energy fluxes to the element boundaries minus discrete volume pressure work. -/
theorem dgsem1d_kpep_with_geopotential {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (pState : (Fin 3 → ℝ) → ℝ) (fPhys : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hfPhys0 : ∀ z ∈ augAdmissibleSet1D, fPhys z 0 = z 1)
    (hfPhys1 : ∀ z ∈ augAdmissibleSet1D,
      fPhys z 1 = z 1 * velocity1D (projState1D z) + pState (projState1D z))
    (rhoMean : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hrhoCons : ∀ s ∈ admissibleSet1D, rhoMean s s = s 0)
    (hrhoSym : ∀ a ∈ admissibleSet1D, ∀ b ∈ admissibleSet1D, rhoMean a b = rhoMean b a)
    (fNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hfCons : IsConsistentFlux augAdmissibleSet1D fPhys fNum)
    (hfSym : IsSymmetricFlux augAdmissibleSet1D fNum)
    (hfRho : ∀ a b, fNum a b 0 =
      rhoMean (projState1D a) (projState1D b) *
        arithMean (velocity1D (projState1D a)) (velocity1D (projState1D b)))
    (hfMom : ∀ a b, fNum a b 1 =
      arithMean (velocity1D (projState1D a)) (velocity1D (projState1D b)) * fNum a b 0 +
        arithMean (pState (projState1D a)) (pState (projState1D b)))
    (fSurfL fSurfR gSurfL gSurfR : Fin 4 → ℝ)
    {u : Fin N → Fin 3 → ℝ} (hu : ∀ i, u i ∈ admissibleSet1D) (phi : Fin N → ℝ) :
    let w : Fin N → Fin 4 → ℝ := fun i ↦ augState1D (u i) (phi i)
    let gNum := geopotentialNonconsFlux1D rhoMean
    let rhs := nonconsFluxDiffRHS p D fPhys fNum gNum fSurfL fSurfR gSurfL gSurfR w
    let kpFlux : (Fin 3 → ℝ) → ℝ → ℝ := fun s ph ↦
      ((2⁻¹ : ℝ) * (s 0 * (velocity1D s) ^ 2) + s 0 * ph + pState s) * velocity1D s
    ∑ i : Fin N, p i *
        (velocity1D (u i) * rhs i 1 - (2⁻¹ : ℝ) * (velocity1D (u i)) ^ 2 * rhs i 0 +
          phi i * rhs i 0) =
      (((u ⟨N - 1, by omega⟩ 1 * velocity1D (u ⟨N - 1, by omega⟩) +
            pState (u ⟨N - 1, by omega⟩) - fSurfR 1) * velocity1D (u ⟨N - 1, by omega⟩) +
          (phi ⟨N - 1, by omega⟩ - (2⁻¹ : ℝ) * (velocity1D (u ⟨N - 1, by omega⟩)) ^ 2) *
            (u ⟨N - 1, by omega⟩ 1 - fSurfR 0) -
          kpFlux (u ⟨N - 1, by omega⟩) (phi ⟨N - 1, by omega⟩)) -
        ((u ⟨0, by omega⟩ 1 * velocity1D (u ⟨0, by omega⟩) +
            pState (u ⟨0, by omega⟩) - fSurfL 1) * velocity1D (u ⟨0, by omega⟩) +
          (phi ⟨0, by omega⟩ - (2⁻¹ : ℝ) * (velocity1D (u ⟨0, by omega⟩)) ^ 2) *
            (u ⟨0, by omega⟩ 1 - fSurfL 0) -
          kpFlux (u ⟨0, by omega⟩) (phi ⟨0, by omega⟩))) +
      (2⁻¹ : ℝ) *
        ((velocity1D (u ⟨0, by omega⟩) * gSurfL 1 +
            (phi ⟨0, by omega⟩ - (2⁻¹ : ℝ) * (velocity1D (u ⟨0, by omega⟩)) ^ 2) * gSurfL 0) -
          (velocity1D (u ⟨N - 1, by omega⟩) * gSurfR 1 +
            (phi ⟨N - 1, by omega⟩ - (2⁻¹ : ℝ) * (velocity1D (u ⟨N - 1, by omega⟩)) ^ 2) *
              gSurfR 0)) +
      ∑ i : Fin N, p i * (pState (u i) * ∑ j : Fin N, D i j * velocity1D (u j)) := by
  dsimp only
  let w : Fin N → Fin 4 → ℝ := fun i ↦ augState1D (u i) (phi i)
  let gNum := geopotentialNonconsFlux1D rhoMean
  let q : Fin N → Fin 4 → ℝ := fun i ↦
    ![-(2⁻¹ : ℝ) * (velocity1D (u i)) ^ 2 + phi i, velocity1D (u i), 0, 0]
  let kpFlux : (Fin 3 → ℝ) → ℝ → ℝ := fun s ph ↦
    ((2⁻¹ : ℝ) * (s 0 * (velocity1D s) ^ 2) + s 0 * ph + pState s) * velocity1D s
  let Φ : Fin N → Fin N → ℝ := fun i j ↦
    (2⁻¹ : ℝ) * fNum (w i) (w j) 0 * (velocity1D (u i) * velocity1D (u j)) +
      (2⁻¹ : ℝ) * rhoMean (u i) (u j) *
        (phi i * velocity1D (u j) + phi j * velocity1D (u i)) +
      (2⁻¹ : ℝ) * (pState (u i) * velocity1D (u j) + pState (u j) * velocity1D (u i))
  have hw : ∀ i, w i ∈ augAdmissibleSet1D := fun i ↦ by
    rw [mem_augAdmissibleSet1D_iff, projState1D_augState1D]; exact hu i
  have hcons_diag : ∀ k : Fin N,
      fNum (w k) (w k) 0 = u k 1 ∧
        fNum (w k) (w k) 1 = u k 1 * velocity1D (u k) + pState (u k) := fun k ↦ by
    have hc := (isConsistentFlux_iff augAdmissibleSet1D fPhys fNum).mp hfCons (w k) (hw k)
    refine ⟨?_, ?_⟩
    · rw [congr_fun hc 0, hfPhys0 (w k) (hw k)]; rfl
    · rw [congr_fun hc 1, hfPhys1 (w k) (hw k), projState1D_augState1D]; rfl
  have hvel_u : ∀ k : Fin N, u k 1 = u k 0 * velocity1D (u k) := fun k ↦ by
    rw [velocity1D_apply, mul_div_cancel₀ _ (hu k).1.ne']
  have hst := stiffness_double_sum_boundary hN hFSBP Φ (fun i j ↦ by
    have hs0 := congr_fun ((isSymmetricFlux_iff augAdmissibleSet1D fNum).mp hfSym
      (w i) (hw i) (w j) (hw j)) 0
    have hrho_sym := hrhoSym (u i) (hu i) (u j) (hu j)
    dsimp only [Φ]
    rw [hs0, hrho_sym]
    ring)
  have hpair_eq : ∀ i j : Fin N,
      2 * (stiffnessMatrix p D i j * Φ i j) =
        p i * (D i j * (2 * (q i ⬝ᵥ fNum (w i) (w j)) + (q i ⬝ᵥ gNum (w i) (w j)))) +
          p i * (pState (u i) * (D i j * velocity1D (u j))) -
          p i * (pState (u i) * (D i j * velocity1D (u i))) := by
    intro i j
    rw [stiffnessMatrix_apply]
    simp only [Φ, q, gNum, dotProduct_fin4, geopotentialNonconsFlux1D_zero,
      geopotentialNonconsFlux1D_one, geopotentialNonconsFlux1D_two,
      geopotentialNonconsFlux1D_three, w, projState1D_augState1D, augState1D_three,
      jump_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hfMom (w i) (w j), hfRho (w i) (w j)]
    simp only [w, projState1D_augState1D, arithMean_apply]
    ring
  have hvol_sum :
      ∑ i : Fin N, p i *
          ((q i ⬝ᵥ fluxDiffVolume D fNum w i) +
            (q i ⬝ᵥ nonconsFluxDiffVolume D gNum w i)) =
        (kpFlux (u ⟨N - 1, by omega⟩) (phi ⟨N - 1, by omega⟩) -
          kpFlux (u ⟨0, by omega⟩) (phi ⟨0, by omega⟩)) -
          ∑ i : Fin N, p i * (pState (u i) * ∑ j : Fin N,
            D i j * velocity1D (u j)) := by
    have hdiag_kp : ∀ k : Fin N, Φ k k = kpFlux (u k) (phi k) := fun k ↦ by
      simp only [Φ, kpFlux]
      rw [(hcons_diag k).1, hvel_u k, hrhoCons (u k) (hu k)]
      ring
    have hvol_f :
        ∑ i : Fin N, p i * (q i ⬝ᵥ fluxDiffVolume D fNum w i) =
          ∑ i : Fin N, ∑ j : Fin N, p i * (D i j * (2 * (q i ⬝ᵥ fNum (w i) (w j)))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fluxDiffVolume_apply, dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]; ring
    have hvol_g :
        ∑ i : Fin N, p i * (q i ⬝ᵥ nonconsFluxDiffVolume D gNum w i) =
          ∑ i : Fin N, ∑ j : Fin N, p i * (D i j * (q i ⬝ᵥ gNum (w i) (w j))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nonconsFluxDiffVolume_apply, dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]
    have hp_j :
        ∑ i : Fin N, ∑ j : Fin N, p i * (pState (u i) * (D i j * velocity1D (u j))) =
          ∑ i : Fin N, p i * (pState (u i) * ∑ j : Fin N, D i j * velocity1D (u j)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hp_i :
        ∑ i : Fin N, ∑ j : Fin N, p i * (pState (u i) * (D i j * velocity1D (u i))) =
          0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hconst_zero : ∑ j : Fin N, D i j = 0 := hFSBP.row_sum_eq_zero h1 i
      calc
        ∑ j : Fin N, p i * (pState (u i) * (D i j * velocity1D (u i)))
          = ∑ j : Fin N, (p i * pState (u i) * velocity1D (u i)) * D i j :=
              Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (p i * pState (u i) * velocity1D (u i)) * ∑ j : Fin N, D i j :=
              (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hconst_zero, mul_zero]
    have hcomb :
        kpFlux (u ⟨N - 1, by omega⟩) (phi ⟨N - 1, by omega⟩) -
            kpFlux (u ⟨0, by omega⟩) (phi ⟨0, by omega⟩) =
          (∑ i : Fin N, p i *
              ((q i ⬝ᵥ fluxDiffVolume D fNum w i) +
                (q i ⬝ᵥ nonconsFluxDiffVolume D gNum w i))) +
            ∑ i : Fin N, p i * (pState (u i) * ∑ j : Fin N,
              D i j * velocity1D (u j)) := by
      rw [← hdiag_kp ⟨0, by omega⟩, ← hdiag_kp ⟨N - 1, by omega⟩]
      have h2st :
          Φ ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ - Φ ⟨0, by omega⟩ ⟨0, by omega⟩ =
            2 * ∑ i : Fin N, ∑ j : Fin N, stiffnessMatrix p D i j * Φ i j := by
        linarith [hst]
      rw [h2st]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hvol_f, hvol_g, ← hp_j]
      conv_rhs => rw [← sub_zero (_ + _ + _), ← hp_i]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpair_eq i j]
      ring
    linarith
  have hbdy_cons :
      ∑ i : Fin N, p i * (q i ⬝ᵥ boundaryPenalty p fPhys fSurfL fSurfR w i) =
        ((u ⟨N - 1, by omega⟩ 1 * velocity1D (u ⟨N - 1, by omega⟩) +
            pState (u ⟨N - 1, by omega⟩)) * velocity1D (u ⟨N - 1, by omega⟩) +
            (phi ⟨N - 1, by omega⟩ - (2⁻¹ : ℝ) * (velocity1D (u ⟨N - 1, by omega⟩)) ^ 2) *
              u ⟨N - 1, by omega⟩ 1 -
            (fSurfR 1 * velocity1D (u ⟨N - 1, by omega⟩) +
              (phi ⟨N - 1, by omega⟩ - (2⁻¹ : ℝ) * (velocity1D (u ⟨N - 1, by omega⟩)) ^ 2) *
                fSurfR 0)) -
          ((u ⟨0, by omega⟩ 1 * velocity1D (u ⟨0, by omega⟩) +
              pState (u ⟨0, by omega⟩)) * velocity1D (u ⟨0, by omega⟩) +
              (phi ⟨0, by omega⟩ - (2⁻¹ : ℝ) * (velocity1D (u ⟨0, by omega⟩)) ^ 2) *
                u ⟨0, by omega⟩ 1 -
              (fSurfL 1 * velocity1D (u ⟨0, by omega⟩) +
                (phi ⟨0, by omega⟩ - (2⁻¹ : ℝ) * (velocity1D (u ⟨0, by omega⟩)) ^ 2) *
                  fSurfL 0)) := by
    have hb := sum_weight_mul_dotProduct_boundaryPenalty (hN := by omega)
      (fun i ↦ (hFSBP.weight_pos i).ne') fPhys fSurfL fSurfR w q
    rw [hb]
    simp only [q, dotProduct_fin4, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, add_zero]
    rw [hfPhys0 _ (hw ⟨0, by omega⟩), hfPhys1 _ (hw ⟨0, by omega⟩),
      hfPhys0 _ (hw ⟨N - 1, by omega⟩), hfPhys1 _ (hw ⟨N - 1, by omega⟩)]
    simp only [w, projState1D_augState1D, augState1D_one]
    ring
  have hbdy_noncons :
      ∑ i : Fin N, p i * (q i ⬝ᵥ nonconsBoundaryPenalty p gSurfL gSurfR i) =
        (2⁻¹ : ℝ) *
          ((velocity1D (u ⟨0, by omega⟩) * gSurfL 1 +
              (phi ⟨0, by omega⟩ - (2⁻¹ : ℝ) * (velocity1D (u ⟨0, by omega⟩)) ^ 2) * gSurfL 0) -
            (velocity1D (u ⟨N - 1, by omega⟩) * gSurfR 1 +
              (phi ⟨N - 1, by omega⟩ - (2⁻¹ : ℝ) * (velocity1D (u ⟨N - 1, by omega⟩)) ^ 2) *
                gSurfR 0)) := by
    have hb := sum_weight_mul_dotProduct_nonconsBoundaryPenalty (hN := by omega)
      (fun i ↦ (hFSBP.weight_pos i).ne') gSurfL gSurfR q
    rw [hb]
    simp only [q, dotProduct_fin4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero]
    ring
  have hsplit :
      ∑ i : Fin N, p i *
          (velocity1D (u i) *
              nonconsFluxDiffRHS p D fPhys fNum gNum fSurfL fSurfR gSurfL gSurfR w i 1 -
            (2⁻¹ : ℝ) * (velocity1D (u i)) ^ 2 *
              nonconsFluxDiffRHS p D fPhys fNum gNum fSurfL fSurfR gSurfL gSurfR w i 0 +
            phi i *
              nonconsFluxDiffRHS p D fPhys fNum gNum fSurfL fSurfR gSurfL gSurfR w i 0) =
        -(∑ i : Fin N, p i *
            ((q i ⬝ᵥ fluxDiffVolume D fNum w i) +
              (q i ⬝ᵥ nonconsFluxDiffVolume D gNum w i))) +
          ∑ i : Fin N, p i * (q i ⬝ᵥ boundaryPenalty p fPhys fSurfL fSurfR w i) +
          ∑ i : Fin N, p i * (q i ⬝ᵥ nonconsBoundaryPenalty p gSurfL gSurfR i) := by
    have hpt : ∀ i : Fin N,
        p i *
            (velocity1D (u i) *
                nonconsFluxDiffRHS p D fPhys fNum gNum fSurfL fSurfR gSurfL gSurfR w i 1 -
              (2⁻¹ : ℝ) * (velocity1D (u i)) ^ 2 *
                nonconsFluxDiffRHS p D fPhys fNum gNum fSurfL fSurfR gSurfL gSurfR w i 0 +
              phi i *
                nonconsFluxDiffRHS p D fPhys fNum gNum fSurfL fSurfR gSurfL gSurfR w i 0) =
          -(p i *
              ((q i ⬝ᵥ fluxDiffVolume D fNum w i) +
                (q i ⬝ᵥ nonconsFluxDiffVolume D gNum w i))) +
            p i * (q i ⬝ᵥ boundaryPenalty p fPhys fSurfL fSurfR w i) +
            p i * (q i ⬝ᵥ nonconsBoundaryPenalty p gSurfL gSurfR i) := fun i ↦ by
      simp only [nonconsFluxDiffRHS_def, q, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        dotProduct_fin4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, add_zero]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hsplit, hvol_sum, hbdy_cons, hbdy_noncons, hvel_u ⟨0, by omega⟩, hvel_u ⟨N - 1, by omega⟩]
  simp only [kpFlux]
  ring

end Papers.arxiv_2509_10311
