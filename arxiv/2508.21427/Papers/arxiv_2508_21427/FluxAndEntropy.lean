module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_21427.ConservativeSystem

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Conservative Fluxes, Entropies, and Tadmor Potentials for Ultra-Relativistic Euler

Formalization of Section 2 (`lines 329–375`) and `\eqref{cons_sys_flux}` (`lines 411–437`) of
Ferdinand Thein and Hendrik Ranocha, *Computing Radially-Symmetric Solutions of the
Ultra-Relativistic Euler Equations with Entropy-Stable Discontinuous Galerkin Methods*
(`arXiv:2508.21427`, `manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Conservative flux, entropies, entropy variables, and Tadmor flux potential**:
  `primFlux`, `consFlux`, `consFlux_primToCons`, `consFlux_eq_primFlux`, `physEntropyPrim`,
  `physEntropy`, `physEntropyFluxPrim`, `physEntropyFlux`, `physEntropy_eq_sqrt`,
  `physEntropyFlux_eq_div_sqrt`, `mathEntropy`, `mathEntropyFlux`, `physEntropyVarsPrim`,
  `physEntropyVars`, `mathEntropyVars`, `physEntropyVars_castSucc_eq`,
  `physEntropyVars_last_eq`, `hasFDerivAt_consPressure`, `hasFDerivAt_physEntropy`,
  `fderiv_physEntropy`, `fderiv_mathEntropy`, `physFluxPotential`, `mathFluxPotential`,
  `physFluxPotential_eq_prim`, `physFluxPotential_eq`,
  `mathFluxPotential_eq_neg_physFluxPotential`, `isEntropyConservativeFlux_phys_iff_math`.
* **Multi-dimensional and boundary witnesses**: `witnessPrimVel2D`, `witnessConsState2D`,
  `witnessPrimVel3D`, `witnessConsState3D`, `witness_2D_admissible`, `witness_3D_admissible`,
  `not_mem_consAdmissibleSet_zero`, `not_mem_consAdmissibleSet_null`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 2
  (`\label{sec:eqns}`, lines 329–375) and `\eqref{cons_sys_flux}` (lines 411–437):
  - `lines 329–341` (`\eqref{def:entropy}`, `\eqref{def:entropy_flux}`): `physEntropyPrim`,
    `physEntropy`, `physEntropyFluxPrim`, `physEntropyFlux`, `mathEntropy`, `mathEntropyFlux`.
  - `lines 353–365` (`\eqref{deriv_eta_cons}`): `physEntropyVarsPrim`, `physEntropyVars`,
    `mathEntropyVars`, `hasFDerivAt_physEntropy`, `fderiv_physEntropy`.
  - `lines 368–374` (`\eqref{eq:flux_potential}`): `physFluxPotential`, `mathFluxPotential`,
    `physFluxPotential_eq_prim`, `physFluxPotential_eq`,
    `isEntropyConservativeFlux_phys_iff_math`.
  - `lines 411–437` (`\eqref{cons_sys_flux}`): `primFlux`, `consFlux`, `consFlux_primToCons`,
    `consFlux_eq_primFlux`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology
open NumericalAnalysis.SummationByParts

private lemma sqrt_four_mul_pressure_add {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    Real.sqrt (4 * consPressure w * (energyComp w + consPressure w)) =
      2 * Real.sqrt (consPressure w) * Real.sqrt (energyComp w + consPressure w) := by
  rw [mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul (consPressure_pos_of_mem hw).le,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), mul_assoc]

/-! ### 3. Physical Flux, Entropies, Entropy Variables, and Flux Potential -/

section FluxAndEntropy

/-- Physical flux `F_k` in coordinate direction `k` in primitive variables
`\eqref{cons_sys_flux}`. -/
noncomputable def primFlux {d : ℕ} (k : Fin d) (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 1) → ℝ :=
  Fin.lastCases (4 * p * u k * lorentzFactor u)
    (fun j ↦ (if j = k then p else 0) + 4 * p * u j * u k)
theorem primFlux_def {d : ℕ} (k : Fin d) :
    primFlux k = fun p u ↦ Fin.lastCases (4 * p * u k * lorentzFactor u)
      (fun j ↦ (if j = k then p else 0) + 4 * p * u j * u k) := rfl
theorem primFlux_apply {d : ℕ} (k : Fin d) (p : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) :
    primFlux k p u i = Fin.lastCases (4 * p * u k * lorentzFactor u)
      (fun j ↦ (if j = k then p else 0) + 4 * p * u j * u k) i := rfl

/-- Spatial momentum flux component `j` of `primFlux k p u`. -/
theorem primFlux_castSucc {d : ℕ} (k : Fin d) (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    primFlux k p u j.castSucc = (if j = k then p else 0) + 4 * p * u j * u k := by
  simp [primFlux_apply]

/-- Energy flux component of `primFlux k p u`. -/
theorem primFlux_last {d : ℕ} (k : Fin d) (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    primFlux k p u (Fin.last d) = 4 * p * u k * lorentzFactor u := by simp [primFlux_apply]

/-- Physical flux `F_k` in coordinate direction `k` in conserved variables
`\eqref{cons_sys_flux}`. -/
noncomputable def consFlux {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.lastCases (w k.castSucc)
    (fun j ↦ (if j = k then consPressure w else 0) +
      w j.castSucc * w k.castSucc / (energyComp w + consPressure w))
theorem consFlux_def {d : ℕ} (k : Fin d) :
    consFlux k = fun w ↦ Fin.lastCases (w k.castSucc)
      (fun j ↦ (if j = k then consPressure w else 0) +
        w j.castSucc * w k.castSucc / (energyComp w + consPressure w)) := rfl
theorem consFlux_apply {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    consFlux k w i = Fin.lastCases (w k.castSucc)
      (fun j ↦ (if j = k then consPressure w else 0) +
        w j.castSucc * w k.castSucc / (energyComp w + consPressure w)) i := rfl

/-- Spatial momentum flux component `j` of `consFlux k w`. -/
theorem consFlux_castSucc {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) (j : Fin d) :
    consFlux k w j.castSucc =
      (if j = k then consPressure w else 0) +
        w j.castSucc * w k.castSucc / (energyComp w + consPressure w) := by
  simp [consFlux_apply]

/-- Energy flux component of `consFlux k w`. -/
theorem consFlux_last {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) :
    consFlux k w (Fin.last d) = w k.castSucc := by simp [consFlux_apply]

/-- Equivalence of conservative and primitive flux expressions for `0 < p`. -/
theorem consFlux_primToCons {d : ℕ} (k : Fin d) {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) : consFlux k (primToCons p u) = primFlux k p u := by
  have hΓ := lorentzFactor_pos u
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [consFlux_last, primFlux_last, primToCons_castSucc]
  · rw [consFlux_castSucc, primFlux_castSucc, consPressure_primToCons hp, energyComp_primToCons,
      primToCons_castSucc, primToCons_castSucc]
    have hdenom : p * (3 + 4 * ‖u‖ ^ 2) + p = 4 * p * lorentzFactor u ^ 2 := by
      rw [lorentzFactor_sq]; ring
    rw [hdenom]; field_simp [hp.ne', hΓ.ne']

/-- Equivalence of conservative and primitive flux expressions on `consAdmissibleSet d`. -/
theorem consFlux_eq_primFlux {d : ℕ} (k : Fin d) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    consFlux k w = primFlux k (consPressure w) (consVelocity w) := by
  conv_lhs => rw [← primToCons_consPrim hw]
  exact consFlux_primToCons k (consPressure_pos_of_mem hw) (consVelocity w)

/-- Concave physical entropy `\eqref{def:entropy}` in primitive variables:
`η(p, u) = p^(3/4) √(1 + ‖u‖²)`. -/
noncomputable def physEntropyPrim {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p ^ (3 / 4 : ℝ) * lorentzFactor u
theorem physEntropyPrim_def {d : ℕ} :
    (physEntropyPrim (d := d)) = fun p u ↦ p ^ (3 / 4 : ℝ) * lorentzFactor u := rfl
theorem physEntropyPrim_apply {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    physEntropyPrim p u = p ^ (3 / 4 : ℝ) * lorentzFactor u := rfl

/-- Concave physical entropy `η(w)` in conserved variables. -/
noncomputable def physEntropy {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ :=
  physEntropyPrim (consPressure w) (consVelocity w)
theorem physEntropy_def {d : ℕ} :
    (physEntropy (d := d)) = fun w ↦ physEntropyPrim (consPressure w) (consVelocity w) := rfl
theorem physEntropy_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    physEntropy w = physEntropyPrim (consPressure w) (consVelocity w) := rfl

/-- Physical entropy flux `\eqref{def:entropy_flux}` in primitive variables:
`q_k(p, u) = p^(3/4) u_k`. -/
noncomputable def physEntropyFluxPrim {d : ℕ} (k : Fin d) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ := p ^ (3 / 4 : ℝ) * u k
theorem physEntropyFluxPrim_def {d : ℕ} (k : Fin d) :
    physEntropyFluxPrim k = fun p u ↦ p ^ (3 / 4 : ℝ) * u k := rfl
@[simp, grind =]
theorem physEntropyFluxPrim_apply {d : ℕ} (k : Fin d) (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    physEntropyFluxPrim k p u = p ^ (3 / 4 : ℝ) * u k := rfl

/-- Physical entropy flux `q_k(w)` in conserved variables. -/
noncomputable def physEntropyFlux {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) : ℝ :=
  physEntropyFluxPrim k (consPressure w) (consVelocity w)
theorem physEntropyFlux_def {d : ℕ} (k : Fin d) :
    physEntropyFlux k = fun w ↦ physEntropyFluxPrim k (consPressure w) (consVelocity w) := rfl
theorem physEntropyFlux_apply {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) :
    physEntropyFlux k w = physEntropyFluxPrim k (consPressure w) (consVelocity w) := rfl

/-- Evaluation of `physEntropy` on `primToCons p u` (`0 < p`). -/
theorem physEntropy_primToCons {d : ℕ} {p : ℝ} (hp : 0 < p) (u : EuclideanSpace ℝ (Fin d)) :
    physEntropy (primToCons p u) = physEntropyPrim p u := by
  rw [physEntropy_apply, consPressure_primToCons hp, consVelocity_primToCons hp]

/-- Evaluation of `physEntropyFlux` on `primToCons p u` (`0 < p`). -/
theorem physEntropyFlux_primToCons {d : ℕ} (k : Fin d) {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    physEntropyFlux k (primToCons p u) = physEntropyFluxPrim k p u := by
  rw [physEntropyFlux_apply, consPressure_primToCons hp, consVelocity_primToCons hp]

private lemma rpow_three_fourths_eq_quarter_mul_sqrt {p : ℝ} (hp : 0 < p) :
    p ^ (3 / 4 : ℝ) = p ^ (1 / 4 : ℝ) * Real.sqrt p := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]; norm_num

/-- Singularity-free formula `η(w) = p(w)^(1/4) √(w_{d+1} + p(w)) / 2` on `consAdmissibleSet d`. -/
theorem physEntropy_eq_sqrt {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    physEntropy w =
      (consPressure w) ^ (1 / 4 : ℝ) * Real.sqrt (energyComp w + consPressure w) / 2 := by
  have hp := consPressure_pos_of_mem hw
  have hs_p : Real.sqrt (consPressure w) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [physEntropy_apply, physEntropyPrim_apply, lorentzFactor_consVelocity hw,
    rpow_three_fourths_eq_quarter_mul_sqrt hp]
  field_simp [hs_p]

/-- Singularity-free formula `q_k(w) = w_k p(w)^(1/4) / (2 √(w_{d+1} + p(w)))` on
`consAdmissibleSet d`. -/
theorem physEntropyFlux_eq_div_sqrt {d : ℕ} (k : Fin d) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    physEntropyFlux k w =
      w k.castSucc * (consPressure w) ^ (1 / 4 : ℝ) /
        (2 * Real.sqrt (energyComp w + consPressure w)) := by
  have hp := consPressure_pos_of_mem hw
  have hEp := energyComp_add_consPressure_pos_of_mem hw
  have hs_p : Real.sqrt (consPressure w) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hs_Ep : Real.sqrt (energyComp w + consPressure w) ≠ 0 := (Real.sqrt_pos.mpr hEp).ne'
  rw [physEntropyFlux_apply, physEntropyFluxPrim_apply, consVelocity_apply, PiLp.smul_apply,
    smul_eq_mul, momentumVec_apply, sqrt_four_mul_pressure_add hw,
    rpow_three_fourths_eq_quarter_mul_sqrt hp]
  field_simp [hs_p, hs_Ep]

/-- Mathematical (convex) entropy `η̃(w) = -η(w)`. -/
noncomputable def mathEntropy {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ := -physEntropy w
theorem mathEntropy_def {d : ℕ} : (mathEntropy (d := d)) = fun w ↦ -physEntropy w := rfl
@[simp, grind =]
theorem mathEntropy_apply {d : ℕ} (w : Fin (d + 1) → ℝ) : mathEntropy w = -physEntropy w := rfl

/-- Mathematical entropy flux `q̃_k(w) = -q_k(w)`. -/
noncomputable def mathEntropyFlux {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) : ℝ :=
  -physEntropyFlux k w
theorem mathEntropyFlux_def {d : ℕ} (k : Fin d) :
    mathEntropyFlux k = fun w ↦ -physEntropyFlux k w := rfl
@[simp, grind =]
theorem mathEntropyFlux_apply {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) :
    mathEntropyFlux k w = -physEntropyFlux k w := rfl

/-- Physical entropy variables `\eqref{deriv_eta_cons}` in primitive coordinates. -/
noncomputable def physEntropyVarsPrim {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 1) → ℝ :=
  Fin.lastCases ((1 / 4 : ℝ) * (physEntropyPrim p u / p))
    (fun j ↦ -(1 / 4 : ℝ) * (physEntropyPrim p u / p) * (u j / lorentzFactor u))
theorem physEntropyVarsPrim_def {d : ℕ} :
    (physEntropyVarsPrim (d := d)) =
      fun p u ↦ Fin.lastCases ((1 / 4 : ℝ) * (physEntropyPrim p u / p))
        (fun j ↦ -(1 / 4 : ℝ) * (physEntropyPrim p u / p) * (u j / lorentzFactor u)) := rfl
theorem physEntropyVarsPrim_apply {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) :
    physEntropyVarsPrim p u i =
      Fin.lastCases ((1 / 4 : ℝ) * (physEntropyPrim p u / p))
        (fun j ↦ -(1 / 4 : ℝ) * (physEntropyPrim p u / p) * (u j / lorentzFactor u)) i := rfl

/-- Spatial entropy variable component `j` in primitive coordinates. -/
theorem physEntropyVarsPrim_castSucc {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    physEntropyVarsPrim p u j.castSucc =
      -(1 / 4 : ℝ) * (physEntropyPrim p u / p) * (u j / lorentzFactor u) := by
  simp [physEntropyVarsPrim_apply]

/-- Energy entropy variable component in primitive coordinates. -/
theorem physEntropyVarsPrim_last {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    physEntropyVarsPrim p u (Fin.last d) = (1 / 4 : ℝ) * (physEntropyPrim p u / p) := by
  simp [physEntropyVarsPrim_apply]

/-- Simplified primitive form `h_j = -(1/4) p^(-1/4) u_j` for `0 < p`. -/
theorem physEntropyVarsPrim_castSucc_eq {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    physEntropyVarsPrim p u j.castSucc = -(1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * u j := by
  have hΓ : lorentzFactor u ≠ 0 := (lorentzFactor_pos u).ne'
  have hpow : p ^ (3 / 4 : ℝ) / p = p ^ (-(1 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp]; norm_num
  rw [physEntropyVarsPrim_castSucc, physEntropyPrim_apply]
  calc
    -(1 / 4 : ℝ) * (p ^ (3 / 4 : ℝ) * lorentzFactor u / p) * (u j / lorentzFactor u)
        = -(1 / 4 : ℝ) * (p ^ (3 / 4 : ℝ) / p) * u j * (lorentzFactor u / lorentzFactor u) := by
          ring
    _ = -(1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * u j := by rw [hpow, div_self hΓ, mul_one]

/-- Simplified primitive form `h_{d+1} = (1/4) p^(-1/4) Γ(u)` for `0 < p`. -/
theorem physEntropyVarsPrim_last_eq {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    physEntropyVarsPrim p u (Fin.last d) =
      (1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * lorentzFactor u := by
  have hpow : p ^ (3 / 4 : ℝ) / p = p ^ (-(1 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp]; norm_num
  rw [physEntropyVarsPrim_last, physEntropyPrim_apply, mul_div_right_comm, hpow, mul_assoc]

/-- Physical entropy variables `h(w)` in conserved coordinates. -/
noncomputable def physEntropyVars {d : ℕ} (w : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  physEntropyVarsPrim (consPressure w) (consVelocity w)
theorem physEntropyVars_def {d : ℕ} :
    (physEntropyVars (d := d)) = fun w ↦ physEntropyVarsPrim (consPressure w) (consVelocity w) :=
  rfl
theorem physEntropyVars_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    physEntropyVars w = physEntropyVarsPrim (consPressure w) (consVelocity w) := rfl

/-- Evaluation of `physEntropyVars` on `primToCons p u` (`0 < p`). -/
theorem physEntropyVars_primToCons {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    physEntropyVars (primToCons p u) = physEntropyVarsPrim p u := by
  rw [physEntropyVars_apply, consPressure_primToCons hp, consVelocity_primToCons hp]

private lemma rpow_neg_quarter_eq_sqrt_div_three_fourths {p : ℝ} (hp : 0 < p) :
    p ^ (-(1 / 4 : ℝ)) = Real.sqrt p / p ^ (3 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  have hmul : p ^ (-(1 / 4 : ℝ)) * p ^ (3 / 4 : ℝ) = p ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hp]; norm_num
  exact eq_div_of_mul_eq (Real.rpow_pos_of_pos hp _).ne' hmul

/-- Smooth square-root formula on `consAdmissibleSet d`:
`h_j(w) = -w_j / (8 p(w)^(3/4) √(w_{d+1} + p(w)))`. -/
theorem physEntropyVars_castSucc_eq {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (j : Fin d) :
    physEntropyVars w j.castSucc =
      -w j.castSucc /
        (8 * (consPressure w) ^ (3 / 4 : ℝ) * Real.sqrt (energyComp w + consPressure w)) := by
  have hp := consPressure_pos_of_mem hw
  have hEp := energyComp_add_consPressure_pos_of_mem hw
  have hs_p : Real.sqrt (consPressure w) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hs_Ep : Real.sqrt (energyComp w + consPressure w) ≠ 0 := (Real.sqrt_pos.mpr hEp).ne'
  rw [physEntropyVars_apply, physEntropyVarsPrim_castSucc_eq hp, consVelocity_apply,
    PiLp.smul_apply, smul_eq_mul, momentumVec_apply, sqrt_four_mul_pressure_add hw,
    rpow_neg_quarter_eq_sqrt_div_three_fourths hp]
  field_simp [hs_p, hs_Ep]; ring

/-- Smooth square-root formula on `consAdmissibleSet d`:
`h_{d+1}(w) = √(w_{d+1} + p(w)) / (8 p(w)^(3/4))`. -/
theorem physEntropyVars_last_eq {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    physEntropyVars w (Fin.last d) =
      Real.sqrt (energyComp w + consPressure w) / (8 * (consPressure w) ^ (3 / 4 : ℝ)) := by
  have hp := consPressure_pos_of_mem hw
  have hs_p : Real.sqrt (consPressure w) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [physEntropyVars_apply, physEntropyVarsPrim_last_eq hp, lorentzFactor_consVelocity hw,
    rpow_neg_quarter_eq_sqrt_div_three_fourths hp]
  field_simp [hs_p]; ring

/-- Mathematical entropy variables `h̃(w) = -h(w)`. -/
noncomputable def mathEntropyVars {d : ℕ} (w : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  -physEntropyVars w
theorem mathEntropyVars_def {d : ℕ} :
    (mathEntropyVars (d := d)) = fun w ↦ -physEntropyVars w := rfl
@[simp, grind =]
theorem mathEntropyVars_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    mathEntropyVars w = -physEntropyVars w := rfl

/-! #### Fréchet derivatives of `consPressure`, `physEntropy`, and `mathEntropy` -/

private noncomputable def coordProj (d : ℕ) (i : Fin (d + 1)) : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i

private lemma sum_neg_div_mul {d : ℕ} (w v : Fin (d + 1) → ℝ) (c : ℝ) :
    (∑ j : Fin d, -w j.castSucc / c * v j.castSucc) =
      -(∑ j : Fin d, w j.castSucc * v j.castSucc) / c := by
  rw [show (∑ j : Fin d, -w j.castSucc / c * v j.castSucc) =
      ∑ j : Fin d, -(w j.castSucc * v j.castSucc) / c
    from Finset.sum_congr rfl fun j _ ↦ by ring, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Fréchet derivative of `consDiscriminant` at every `w : Fin (d + 1) → ℝ`. -/
theorem hasFDerivAt_consDiscriminant {d : ℕ} (w : Fin (d + 1) → ℝ) :
    HasFDerivAt (consDiscriminant (d := d))
      ((8 * energyComp w) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d) -
        ∑ j : Fin d, (6 * w j.castSucc) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) j.castSucc)
      w := by
  have hE : HasFDerivAt (energyComp (d := d)) (coordProj d (Fin.last d)) w :=
    (coordProj d (Fin.last d)).hasFDerivAt
  have hE2 : HasFDerivAt (fun w' ↦ 4 * (energyComp w') ^ 2)
      ((8 * energyComp w) • coordProj d (Fin.last d)) w := by
    refine (((hE.pow 2).const_mul (4 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [coordProj]; ring
  have hmom : HasFDerivAt (fun w' : Fin (d + 1) → ℝ ↦ 3 * ‖momentumVec w'‖ ^ 2)
      (∑ j : Fin d, (6 * w j.castSucc) • coordProj d j.castSucc) w := by
    have hsum : (fun w' : Fin (d + 1) → ℝ ↦ 3 * ‖momentumVec w'‖ ^ 2) =
        fun w' ↦ ∑ j : Fin d, 3 * (w' j.castSucc) ^ 2 := by
      funext w'; rw [norm_sq_momentumVec, Finset.mul_sum]
    have hsum' : HasFDerivAt (fun w' : Fin (d + 1) → ℝ ↦ ∑ j : Fin d, 3 * (w' j.castSucc) ^ 2)
        (∑ j : Fin d, (6 * w j.castSucc) • coordProj d j.castSucc) w := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      refine (((coordProj d j.castSucc).hasFDerivAt.pow 2).const_mul (3 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [coordProj]; ring
    exact hsum'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ congrFun hsum y)
  have hdiff := (hE2.sub hmom).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact hdiff.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [coordProj])

/-- Fréchet derivative `\eqref{eq:aux-pres-der-1}` of `consPressure` on `consAdmissibleSet d`. -/
theorem hasFDerivAt_consPressure {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    HasFDerivAt (consPressure (d := d))
      (∑ i : Fin (d + 1),
        (Fin.lastCases
          ((energyComp w - consPressure w) / (energyComp w + 3 * consPressure w))
          (fun j ↦ -w j.castSucc / (energyComp w + 3 * consPressure w)) i : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i)
      w := by
  have hDpos := consDiscriminant_pos_of_mem hw
  have hE := energyComp_pos_of_mem_consAdmissibleSet hw
  have hp := consPressure_pos_of_mem hw
  have hdenom : energyComp w + 3 * consPressure w ≠ 0 :=
    (by positivity : 0 < energyComp w + 3 * consPressure w).ne'
  have hE_f : HasFDerivAt (energyComp (d := d)) (coordProj d (Fin.last d)) w :=
    (coordProj d (Fin.last d)).hasFDerivAt
  have hraw :=
    (hE_f.neg.add ((hasFDerivAt_consDiscriminant w).sqrt hDpos.ne')).const_mul (1 / 3 : ℝ)
  refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sum_apply, smul_apply, add_apply, neg_apply, sub_apply, smul_eq_mul, coordProj,
    ContinuousLinearMap.proj_apply, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
    Fin.lastCases_last, energyComp_add_three_mul_consPressure_eq_sqrt]
  have hS1 : (∑ j : Fin d, 6 * w j.castSucc * v j.castSucc) =
      6 * ∑ j : Fin d, w j.castSucc * v j.castSucc := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hS1, sum_neg_div_mul w v (Real.sqrt (consDiscriminant w)),
    ← energyComp_add_three_mul_consPressure_eq_sqrt w]
  field_simp [hdenom]; ring

/-- Fréchet differentiability of the physical entropy `\eqref{def:entropy}` on
`consAdmissibleSet d` with gradient equal to the entropy variables `\eqref{deriv_eta_cons}`. -/
theorem hasFDerivAt_physEntropy {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    HasFDerivAt (physEntropy (d := d))
      (∑ i : Fin (d + 1), physEntropyVars w i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i)
      w := by
  have hp := consPressure_pos_of_mem hw
  have hEp := energyComp_add_consPressure_pos_of_mem hw
  have hE := energyComp_pos_of_mem_consAdmissibleSet hw
  have hdenom : energyComp w + 3 * consPressure w ≠ 0 :=
    (by positivity : 0 < energyComp w + 3 * consPressure w).ne'
  have hs_Ep : Real.sqrt (energyComp w + consPressure w) ≠ 0 := (Real.sqrt_pos.mpr hEp).ne'
  have hp34 : (consPressure w) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hp_f := hasFDerivAt_consPressure hw
  have hE_f : HasFDerivAt (energyComp (d := d)) (coordProj d (Fin.last d)) w :=
    (coordProj d (Fin.last d)).hasFDerivAt
  have hprod :=
    ((hp_f.rpow_const (p := (1 / 4 : ℝ)) (Or.inl hp.ne')).mul
      ((hE_f.add hp_f).sqrt hEp.ne')).const_mul (1 / 2 : ℝ)
  have heq : (fun w' ↦ (1 / 2 : ℝ) *
      ((consPressure w') ^ (1 / 4 : ℝ) * Real.sqrt (energyComp w' + consPressure w'))) =ᶠ[𝓝 w]
      physEntropy :=
    Filter.eventually_of_mem ((isOpen_consAdmissibleSet d).mem_nhds hw) fun _ hw' ↦ by
      rw [physEntropy_eq_sqrt hw']; ring
  refine (hprod.congr_of_eventuallyEq heq.symm).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hp_neg34 : (consPressure w) ^ ((1 / 4 : ℝ) - 1) = ((consPressure w) ^ (3 / 4 : ℝ))⁻¹ := by
    rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hp.le]
  have hp_14 : (consPressure w) ^ (1 / 4 : ℝ) =
      consPressure w / (consPressure w) ^ (3 / 4 : ℝ) :=
    eq_div_of_mul_eq hp34 (by rw [← Real.rpow_add hp]; norm_num)
  simp only [sum_apply, smul_apply, add_apply, Pi.add_apply, smul_eq_mul, coordProj,
    ContinuousLinearMap.proj_apply, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
    Fin.lastCases_last, physEntropyVars_castSucc_eq hw, physEntropyVars_last_eq hw,
    hp_neg34, hp_14]
  rw [sum_neg_div_mul w v (energyComp w + 3 * consPressure w),
    sum_neg_div_mul w v
      (8 * (consPressure w) ^ (3 / 4 : ℝ) * Real.sqrt (energyComp w + consPressure w))]
  field_simp [hp34, hs_Ep, hdenom]
  rw [Real.sq_sqrt hEp.le]; ring

/-- Fréchet derivative of `physEntropy` on `consAdmissibleSet d`:
`fderiv ℝ physEntropy w v = physEntropyVars w ⬝ᵥ v`. -/
theorem fderiv_physEntropy {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d)
    (v : Fin (d + 1) → ℝ) : fderiv ℝ physEntropy w v = physEntropyVars w ⬝ᵥ v := by
  rw [(hasFDerivAt_physEntropy hw).fderiv]; simp [dotProduct]

/-- Fréchet derivative of `mathEntropy` on `consAdmissibleSet d`:
`fderiv ℝ mathEntropy w v = mathEntropyVars w ⬝ᵥ v`. -/
theorem fderiv_mathEntropy {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d)
    (v : Fin (d + 1) → ℝ) : fderiv ℝ mathEntropy w v = mathEntropyVars w ⬝ᵥ v := by
  have hneg : HasFDerivAt (mathEntropy (d := d))
      (-(∑ i : Fin (d + 1), physEntropyVars w i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i)) w :=
    (hasFDerivAt_physEntropy hw).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hneg.fderiv]; simp [dotProduct]

/-! #### Tadmor Flux Potentials and Entropy-Conservative Flux Equivalence -/

/-- Physical Tadmor flux potential `\eqref{eq:flux_potential}`:
`ψ_k(w) = h(w) ⬝ᵥ F_k(w) - q_k(w)`. -/
noncomputable def physFluxPotential {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) : ℝ :=
  NumericalAnalysis.SummationByParts.fluxPotential
    (consFlux k) (physEntropyFlux k) physEntropyVars w
theorem physFluxPotential_def {d : ℕ} (k : Fin d) :
    physFluxPotential k = NumericalAnalysis.SummationByParts.fluxPotential
      (consFlux k) (physEntropyFlux k) physEntropyVars := rfl
theorem physFluxPotential_apply {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) :
    physFluxPotential k w = NumericalAnalysis.SummationByParts.fluxPotential
      (consFlux k) (physEntropyFlux k) physEntropyVars w := rfl

/-- Mathematical Tadmor flux potential `ψ̃_k(w) = h̃(w) ⬝ᵥ F_k(w) - q̃_k(w)`. -/
noncomputable def mathFluxPotential {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) : ℝ :=
  NumericalAnalysis.SummationByParts.fluxPotential
    (consFlux k) (mathEntropyFlux k) mathEntropyVars w
theorem mathFluxPotential_def {d : ℕ} (k : Fin d) :
    mathFluxPotential k = NumericalAnalysis.SummationByParts.fluxPotential
      (consFlux k) (mathEntropyFlux k) mathEntropyVars := rfl
theorem mathFluxPotential_apply {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) :
    mathFluxPotential k w = NumericalAnalysis.SummationByParts.fluxPotential
      (consFlux k) (mathEntropyFlux k) mathEntropyVars w := rfl

/-- Primitive-variable formula for the physical flux potential `\eqref{eq:flux_potential}`:
`ψ_k(w(p, u)) = -(1/4) η(p, u) u_k / Γ(u)` for `0 < p`. -/
theorem physFluxPotential_eq_prim {d : ℕ} (k : Fin d) {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    physFluxPotential k (primToCons p u) =
      -(1 / 4 : ℝ) * physEntropyPrim p u * (u k / lorentzFactor u) := by
  have hΓ : lorentzFactor u ≠ 0 := (lorentzFactor_pos u).ne'
  have hp34 : p ^ (-(1 / 4 : ℝ)) * p = p ^ (3 / 4 : ℝ) := by
    nth_rw 2 [← Real.rpow_one p]; rw [← Real.rpow_add hp]; norm_num
  rw [physFluxPotential_apply, fluxPotential_apply, consFlux_primToCons k hp,
    physEntropyFlux_primToCons k hp, physEntropyVars_primToCons hp, dotProduct,
    Fin.sum_univ_castSucc]
  simp only [physEntropyVarsPrim_castSucc_eq hp, physEntropyVarsPrim_last_eq hp,
    primFlux_castSucc, primFlux_last, physEntropyFluxPrim_apply, physEntropyPrim_apply]
  have hsum : (∑ j : Fin d,
      -(1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * u j * ((if j = k then p else 0) + 4 * p * u j * u k)) =
      -(1 / 4 : ℝ) * p ^ (3 / 4 : ℝ) * u k - p ^ (3 / 4 : ℝ) * u k * ‖u‖ ^ 2 := by
    have hsplit : ∀ j : Fin d,
        -(1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * u j *
            ((if j = k then p else 0) + 4 * p * u j * u k) =
          (if j = k then -(1 / 4 : ℝ) * p ^ (3 / 4 : ℝ) * u k else 0) -
            p ^ (3 / 4 : ℝ) * u k * (u j) ^ 2 := fun j ↦ by
      split_ifs with hjk
      · subst hjk
        calc
          -(1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * u j * (p + 4 * p * u j * u j)
              = -(1 / 4 : ℝ) * (p ^ (-(1 / 4 : ℝ)) * p) * u j -
                  (p ^ (-(1 / 4 : ℝ)) * p) * u j * (u j) ^ 2 := by ring
          _ = _ := by rw [hp34]
      · calc
          -(1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * u j * (0 + 4 * p * u j * u k)
              = -(p ^ (-(1 / 4 : ℝ)) * p) * u k * (u j) ^ 2 := by ring
          _ = _ := by rw [hp34]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      ← EuclideanSpace.real_norm_sq_eq]
  have hlast : (1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * lorentzFactor u *
      (4 * p * u k * lorentzFactor u) = p ^ (3 / 4 : ℝ) * u k * (1 + ‖u‖ ^ 2) := by
    calc
      _ = (p ^ (-(1 / 4 : ℝ)) * p) * u k * (lorentzFactor u ^ 2) := by ring
      _ = _ := by rw [hp34, lorentzFactor_sq]
  rw [hsum, hlast]
  calc
    -(1 / 4 : ℝ) * p ^ (3 / 4 : ℝ) * u k - p ^ (3 / 4 : ℝ) * u k * ‖u‖ ^ 2 +
        p ^ (3 / 4 : ℝ) * u k * (1 + ‖u‖ ^ 2) - p ^ (3 / 4 : ℝ) * u k
        = -(1 / 4 : ℝ) * p ^ (3 / 4 : ℝ) * u k := by ring
    _ = _ := by field_simp [hΓ]

/-- Closed-form conservative flux potential `\eqref{eq:flux_potential}` on `consAdmissibleSet d`:
`ψ_k(w) = -(1/4) η(w) u_k(w) / Γ(u(w))`. -/
theorem physFluxPotential_eq {d : ℕ} (k : Fin d) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    physFluxPotential k w =
      -(1 / 4 : ℝ) * physEntropy w * (consVelocity w k / lorentzFactor (consVelocity w)) := by
  have h1 := physFluxPotential_eq_prim k (consPressure_pos_of_mem hw) (consVelocity w)
  rw [primToCons_consPrim hw] at h1
  simpa [physEntropy_apply] using h1

/-- Flux potential equals `-1/4` times the physical entropy flux on `consAdmissibleSet d`. -/
theorem physFluxPotential_eq_neg_quarter_entropyFlux {d : ℕ} (k : Fin d) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    physFluxPotential k w = -(1 / 4 : ℝ) * physEntropyFlux k w := by
  have hΓ : lorentzFactor (consVelocity w) ≠ 0 := (lorentzFactor_pos _).ne'
  rw [physFluxPotential_eq k hw, physEntropy_apply, physEntropyPrim_apply, physEntropyFlux_apply,
    physEntropyFluxPrim_apply]
  field_simp [hΓ]

/-- Exact sign relation `ψ̃_k(w) = -ψ_k(w)` between mathematical and physical flux potentials. -/
theorem mathFluxPotential_eq_neg_physFluxPotential {d : ℕ} (k : Fin d) (w : Fin (d + 1) → ℝ) :
    mathFluxPotential k w = -physFluxPotential k w := by
  rw [mathFluxPotential_apply, physFluxPotential_apply, fluxPotential_apply, fluxPotential_apply,
    mathEntropyFlux_apply, mathEntropyVars_apply, neg_dotProduct]
  ring

/-- Equivalence of Tadmor's entropy-conservation condition between physical entropy
`(physEntropyFlux k, physEntropyVars)` and mathematical entropy
`(mathEntropyFlux k, mathEntropyVars)` on `consAdmissibleSet d`. -/
theorem isEntropyConservativeFlux_phys_iff_math {d : ℕ} (k : Fin d)
    (fEC : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ) :
    IsEntropyConservativeFlux (consAdmissibleSet d) (consFlux k) (physEntropyFlux k)
        physEntropyVars fEC ↔
      IsEntropyConservativeFlux (consAdmissibleSet d) (consFlux k) (mathEntropyFlux k)
        mathEntropyVars fEC := by
  simp only [isEntropyConservativeFlux_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_))
  have hu := mathFluxPotential_eq_neg_physFluxPotential k u
  have hv := mathFluxPotential_eq_neg_physFluxPotential k v
  have hw : mathEntropyVars u - mathEntropyVars v = -(physEntropyVars u - physEntropyVars v) := by
    simp only [mathEntropyVars_apply]; abel
  rw [physFluxPotential_apply, mathFluxPotential_apply] at hu hv
  rw [hu, hv, hw, neg_dotProduct]
  constructor <;> intro h <;> linarith

end FluxAndEntropy

/-! ### 4. Multi-Dimensional Admissible and Boundary Witnesses (`d = 2` and `d = 3`) -/

section Witnesses

/-- Non-zero 2D primitive velocity `(2, 2)` with rational Lorentz factor `Γ = 3`. -/
def witnessPrimVel2D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
theorem witnessPrimVel2D_def : witnessPrimVel2D = WithLp.toLp 2 ![2, 2] := rfl
@[simp, grind =]
theorem witnessPrimVel2D_apply (j : Fin 2) :
    witnessPrimVel2D j = (![2, 2] : Fin 2 → ℝ) j := rfl

/-- Non-zero 2D admissible conserved state `primToCons 1 witnessPrimVel2D = ![24, 24, 35]`. -/
noncomputable def witnessConsState2D : Fin 3 → ℝ := primToCons 1 witnessPrimVel2D
theorem witnessConsState2D_def : witnessConsState2D = primToCons 1 witnessPrimVel2D := rfl
theorem witnessConsState2D_apply (i : Fin 3) :
    witnessConsState2D i = primToCons 1 witnessPrimVel2D i := rfl

/-- Non-zero 3D primitive velocity `(2, 2, 4)` with rational Lorentz factor `Γ = 5`. -/
def witnessPrimVel3D : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 4]
theorem witnessPrimVel3D_def : witnessPrimVel3D = WithLp.toLp 2 ![2, 2, 4] := rfl
@[simp, grind =]
theorem witnessPrimVel3D_apply (j : Fin 3) :
    witnessPrimVel3D j = (![2, 2, 4] : Fin 3 → ℝ) j := rfl

/-- Non-zero 3D admissible conserved state `primToCons 1 witnessPrimVel3D = ![40, 40, 80, 99]`. -/
noncomputable def witnessConsState3D : Fin 4 → ℝ := primToCons 1 witnessPrimVel3D
theorem witnessConsState3D_def : witnessConsState3D = primToCons 1 witnessPrimVel3D := rfl
theorem witnessConsState3D_apply (i : Fin 4) :
    witnessConsState3D i = primToCons 1 witnessPrimVel3D i := rfl

/-- Concrete 2D intended-domain witness (`d = 2`, `u ≠ 0`) verifying `ValidSpaceDim 2`,
admissibility, positive pressure, and nonzero recovered velocity. -/
theorem witness_2D_admissible :
    ValidSpaceDim 2 ∧
      witnessConsState2D ∈ consAdmissibleSet 2 ∧
      0 < consPressure witnessConsState2D ∧
      consVelocity witnessConsState2D ≠ 0 ∧
      consPressure witnessConsState2D = 1 ∧
      consVelocity witnessConsState2D = witnessPrimVel2D := by
  have hu : witnessPrimVel2D ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
  have hv := consVelocity_primToCons one_pos witnessPrimVel2D
  exact ⟨validSpaceDim_two, primToCons_mem_consAdmissibleSet one_pos witnessPrimVel2D,
    by rw [witnessConsState2D_def, consPressure_primToCons one_pos]; exact one_pos,
    by rw [witnessConsState2D_def, hv]; exact hu,
    consPressure_primToCons one_pos witnessPrimVel2D, hv⟩

/-- Explicit coordinate values of the 2D witness state `![24, 24, 35]`. -/
theorem witnessConsState2D_eq : witnessConsState2D = ![24, 24, 35] := by
  have hnorm : ‖witnessPrimVel2D‖ ^ 2 = 8 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hΓ : lorentzFactor witnessPrimVel2D = 3 := by
    rw [lorentzFactor_apply, hnorm, show (1 + 8 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  ext i
  fin_cases i
  · change primToCons 1 witnessPrimVel2D (0 : Fin 2).castSucc = 24
    rw [primToCons_castSucc, hΓ, witnessPrimVel2D_apply]; norm_num
  · change primToCons 1 witnessPrimVel2D (1 : Fin 2).castSucc = 24
    rw [primToCons_castSucc, hΓ, witnessPrimVel2D_apply]; norm_num
  · change primToCons 1 witnessPrimVel2D (Fin.last 2) = 35
    rw [primToCons_last, hnorm]; norm_num

/-- Concrete 3D intended-domain witness (`d = 3`, `u ≠ 0`) verifying `ValidSpaceDim 3`,
admissibility, positive pressure, and nonzero recovered velocity. -/
theorem witness_3D_admissible :
    ValidSpaceDim 3 ∧
      witnessConsState3D ∈ consAdmissibleSet 3 ∧
      0 < consPressure witnessConsState3D ∧
      consVelocity witnessConsState3D ≠ 0 ∧
      consPressure witnessConsState3D = 1 ∧
      consVelocity witnessConsState3D = witnessPrimVel3D := by
  have hu : witnessPrimVel3D ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num at h0
  have hv := consVelocity_primToCons one_pos witnessPrimVel3D
  exact ⟨validSpaceDim_three, primToCons_mem_consAdmissibleSet one_pos witnessPrimVel3D,
    by rw [witnessConsState3D_def, consPressure_primToCons one_pos]; exact one_pos,
    by rw [witnessConsState3D_def, hv]; exact hu,
    consPressure_primToCons one_pos witnessPrimVel3D, hv⟩

/-- Explicit coordinate values of the 3D witness state `![40, 40, 80, 99]`. -/
theorem witnessConsState3D_eq : witnessConsState3D = ![40, 40, 80, 99] := by
  have hnorm : ‖witnessPrimVel3D‖ ^ 2 = 24 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
  have hΓ : lorentzFactor witnessPrimVel3D = 5 := by
    rw [lorentzFactor_apply, hnorm, show (1 + 24 : ℝ) = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  ext i
  fin_cases i
  · change primToCons 1 witnessPrimVel3D (0 : Fin 3).castSucc = 40
    rw [primToCons_castSucc, hΓ, witnessPrimVel3D_apply]; norm_num
  · change primToCons 1 witnessPrimVel3D (1 : Fin 3).castSucc = 40
    rw [primToCons_castSucc, hΓ, witnessPrimVel3D_apply]; norm_num
  · change primToCons 1 witnessPrimVel3D (2 : Fin 3).castSucc = 80
    rw [primToCons_castSucc, hΓ, witnessPrimVel3D_apply]; norm_num
  · change primToCons 1 witnessPrimVel3D (Fin.last 3) = 99
    rw [primToCons_last, hnorm]; norm_num

/-- Sharpness witness: the zero state is outside `consAdmissibleSet d`. -/
theorem not_mem_consAdmissibleSet_zero (d : ℕ) :
    (0 : Fin (d + 1) → ℝ) ∉ consAdmissibleSet d := by
  intro hw
  have hE := energyComp_pos_of_mem_consAdmissibleSet hw
  rw [energyComp_apply, Pi.zero_apply] at hE
  exact lt_irrefl 0 hE

/-- Sharpness witness: a lightlike state `‖w̄‖ = w_{d+1}` lies outside
`consAdmissibleSet (d + 1)`. -/
theorem not_mem_consAdmissibleSet_null (d : ℕ) :
    (fun i : Fin (d + 2) ↦ if i = 0 ∨ i = Fin.last (d + 1) then (1 : ℝ) else 0) ∉
      consAdmissibleSet (d + 1) := by
  intro hw
  rw [mem_consAdmissibleSet] at hw
  let w : Fin (d + 2) → ℝ := fun i ↦ if i = 0 ∨ i = Fin.last (d + 1) then 1 else 0
  have hnormsq : ‖momentumVec w‖ ^ 2 = 1 := by
    rw [norm_sq_momentumVec, Fin.sum_univ_succ]
    simp [w, Fin.castSucc_ne_last, Fin.succ_ne_zero]
  have hE : energyComp w = 1 := by simp [w]
  have hlt := (sq_lt_sq₀ (norm_nonneg _) (by rw [hE]; positivity)).mpr hw
  change ‖momentumVec w‖ ^ 2 < energyComp w ^ 2 at hlt
  rw [hnormsq, hE] at hlt
  norm_num at hlt

end Witnesses

end Papers.arxiv_2508_21427
