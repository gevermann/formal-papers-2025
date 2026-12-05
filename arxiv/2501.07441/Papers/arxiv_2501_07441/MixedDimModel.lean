module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Inga Berre, Eirik
   Keilegavlen, Kundan Kumar, "An Efficient Preconditioner for Mixed-Dimensional Contact
   Poromechanics Based on the Fixed Stress Splitting Scheme", arXiv:2501.07441,
   https://arxiv.org/abs/2501.07441, DOI: https://doi.org/10.1137/25m1731253. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.FrictionalContact
public import Papers.arxiv_2501_07441.PreconditionerTransfer

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mixed-Dimensional Contact Poromechanics Model and Constitutive Laws

This module formalizes the mathematical model of mixed-dimensional flow, poroelastic deformation,
and frictional contact fracture mechanics from Section 2 and Section 5.1 of Zabegaev et al.
(`arxiv-2501.07441`). Working directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`ℝ`, `EuclideanSpace ℝ (Fin d)`, `Matrix (Fin d) (Fin d) ℝ`, `Finset`, and
`Elasticity.*`), it establishes:

1. **Mixed-dimensional geometry and specific volume** (`Section 2.1`):
   subdomain specific volume `specificVolume D d a = a ^ (D - d)` for ambient dimension `D` and
   subdomain dimension `d ≤ D`, with exact specializations to the porous matrix (`d = D`),
   fractures (`d = D - 1`), fracture intersections (`d = D - 2`), and 0D intersection points
   (`d = 0`), together with strict positivity for positive aperture.
2. **Contact mechanics, force balance, Signorini–Coulomb complementarity, and Erratum A**
   (`Section 2.3` and `Section 5.1`):
   interface displacement jump `displacementJump`, total fracture traction
   `totalFractureTraction lam p_l n_l = lam - p_l • n_l` with normal/tangential decomposition and
   Newton's third-law surface traction balance `totalFractureTraction_balance`, Coulomb friction
   bound `frictionBound F lamN = -F * lamN`, exact Augmented Lagrangian complementarity equivalence
   `contact_complementarity_iff`, mutually exclusive three-state classification
   `contact_complementarity_trichotomy` (open, sticking, sliding), and both the repaired piecewise
   formula `tangentialComplementarity_eq_piecewise` and the two-sided counterexample
   `erratumA_tangential_branch_swap_false` to the swapped threshold in
   `eq:contact_equalities_for_fs`.
3. **Constitutive laws and internal flux continuity** (`Section 2.4` and `Section 2.5`):
   anisotropic matrix Darcy flux `darcyFlux` with gravitational potential and nonpositive hydraulic
   dissipation, cubic-law fracture permeability `fracturePermeability` with symmetry and positive
   definiteness, exponential slightly compressible fluid density `fluidDensity` and its exact
   pressure derivative, Darcy-type interface flux `interfaceDarcyFlux` and inter-dimensional
   upwinding `interdimUpwind`, Biot–Hooke total poromechanical stress `totalPoromechStress`
   bridged to `Elasticity.biotStress` and `Matrix.infinitesimalStrain`, Coussy matrix porosity
   `matrixPorosity` with pressure derivative `biotModulusInv`, Barton–Bandis plus shear-dilation
   roughness gap `fractureGap` with normal traction derivative `Elasticity.bartonBandisCompliance`,
   hydraulic `fractureAperture`, mean `intersectionAperture`, and internal normal mass-flux
   continuity quantities `subdomainNormalMassFlux` and `interfaceMassFlux`.
4. **`[Nontrivial]` 3D physical model witness**:
   `exists_mixedDimPoromechanics_witness_fin3` exhibits an explicit 3D (`EuclideanSpace ℝ (Fin 3)`)
   frictional contact poromechanics state simultaneously satisfying all constitutive laws, active
   sliding Signorini–Coulomb contact, surface traction balance, positive permeability, positive
   porosity and fluid density, and positive specific volumes across all four mixed-dimensional
   subdomain levels.

## Main declarations

* `Poromechanics.specificVolume`, `Poromechanics.specificVolume_ambient`,
  `Poromechanics.specificVolume_fracture`, `Poromechanics.specificVolume_intersection`,
  `Poromechanics.specificVolume_pos`: mixed-dimensional specific volume $\nu_i = a_i^{D - d_i}$.
* `Poromechanics.displacementJump`, `Poromechanics.totalFractureTraction`,
  `Poromechanics.normalComponent_totalFractureTraction`,
  `Poromechanics.tangentialComponent_totalFractureTraction`,
  `Poromechanics.totalFractureTraction_balance`: interface jump and fracture surface force balance.
* `Poromechanics.frictionBound`, `Poromechanics.frictionBound_nonneg`,
  `Poromechanics.contact_complementarity_iff`,
  `Poromechanics.contact_complementarity_trichotomy`: Signorini–Coulomb Augmented Lagrangian
  complementarity equivalence and open/sticking/sliding state trichotomy.
* `Poromechanics.swappedTangentialComplementarity`,
  `Poromechanics.tangentialComplementarity_eq_piecewise`,
  `Poromechanics.swappedTangentialComplementarity_one`,
  `Poromechanics.erratumA_tangential_branch_swap_false`: Erratum A counterexample, unit-parameter
  special case, and sharp repaired piecewise tangential complementarity.
* `Poromechanics.darcyFlux`, `Poromechanics.fracturePermeability`,
  `Poromechanics.fracturePermeability_isSymm`, `Poromechanics.fracturePermeability_posDef`,
  `Poromechanics.fluidDensity`, `Poromechanics.hasDerivAt_fluidDensity`,
  `Poromechanics.interfaceDarcyFlux`, `Poromechanics.interdimUpwind`: fluid flow constitutive laws.
* `Poromechanics.totalPoromechStress`, `Poromechanics.totalPoromechStress_eq_hooke`,
  `Poromechanics.isSymm_totalPoromechStress`, `Poromechanics.trace_totalPoromechStress`,
  `Poromechanics.matrixPorosity`, `Poromechanics.hasDerivAt_matrixPorosity_pressure`: solid stress
  and matrix porosity constitutive laws.
* `Poromechanics.fractureGap`, `Poromechanics.hasDerivAt_fractureGap_lamN`,
  `Poromechanics.fractureAperture`, `Poromechanics.intersectionAperture`,
  `Poromechanics.subdomainNormalMassFlux`, `Poromechanics.interfaceMassFlux`,
  `Poromechanics.exists_mixedDimPoromechanics_witness_fin3`: fracture roughness gap, apertures,
  internal mass flux, and 3D physical model witness.

## Source correspondence

Corresponds to `main.tex`:
* `\label{sec:model_description}`, `\label{sec:mix_dim_geo}` (lines 128–141):
  `specificVolume`, `specificVolume_ambient`, `specificVolume_fracture`,
  `specificVolume_intersection`, `specificVolume_zero_dim`, `specificVolume_pos`.
* `\label{eq:mass_conservation}`, lines 291–297:
  `subdomainNormalMassFlux`, `subdomainNormalMassFlux_ambient`, `interfaceMassFlux`,
  `interfaceMassFlux_zero_right`.
* `\label{eq:intf_force_balance}`, `\label{eq:contact_equalities}` (lines 159–226):
  `displacementJump`, `totalFractureTraction`, `normalComponent_totalFractureTraction`,
  `tangentialComponent_totalFractureTraction`, `totalFractureTraction_balance`, `frictionBound`,
  `frictionBound_nonneg`, `contact_complementarity_iff`, `contact_complementarity_trichotomy`,
  `regTangentialComplementarity_frictionBound_eq`.
* `\label{eq:contact_equalities_for_fs}` (lines 582–598):
  `swappedTangentialComplementarity`, `tangentialComplementarity_eq_piecewise`,
  `swappedTangentialComplementarity_one`, `erratumA_tangential_branch_swap_false`.
* `\label{sec:constitutive_laws}`,
  `\label{eq:interface_flow}` (lines 227–258):
  `darcyFlux`, `inner_darcyFlux_driving_nonpos`, `fracturePermeability`,
  `fracturePermeability_isSymm`, `fracturePermeability_posDef`, `fracturePermeability_posDef_iff`,
  `fluidDensity`, `fluidDensity_ref`, `fluidDensity_pos`, `hasDerivAt_fluidDensity`,
  `interfaceDarcyFlux`, `interfaceDarcyFlux_eq_zero_of_hydrostatic`, `interdimUpwind`,
  `interdimUpwind_of_pos`, `interdimUpwind_of_nonpos`.
* `\label{eq:poromech_stress}`, `\label{eq:fixed_stress_coefs}` (lines 260–273, line 435):
  `totalPoromechStress`, `totalPoromechStress_eq_hooke`, `isSymm_totalPoromechStress`,
  `trace_totalPoromechStress`, `matrixPorosity`, `matrixPorosity_ref`,
  `hasDerivAt_matrixPorosity_pressure`.
* `\label{eq:gap_function}`, `\label{eq:auxiliary_coefficients}`
  (lines 274–290, line 712):
  `fractureGap`, `fractureGap_zero_traction`, `hasDerivAt_fractureGap_lamN`,
  `fractureAperture`, `fractureAperture_pos`, `fractureAperture_pos_of_isNormalContact`,
  `intersectionAperture`, `intersectionAperture_const`, `intersectionAperture_pos`.

## Formalization Notes

* **Erratum A (`\label{eq:contact_equalities_for_fs}`, Section 5.1, lines 592–596)**:
  In reformulating the tangential Augmented Lagrangian complementarity residual piecewise, the
  manuscript writes the sticking/sliding threshold as $b > |\llbracket \mathbf{u} \rrbracket_\tau +
  c \boldsymbol{\lambda}_\tau|$ and $0 < b \le |\llbracket \mathbf{u} \rrbracket_\tau +
  c \boldsymbol{\lambda}_\tau|$ instead of $b > |\boldsymbol{\lambda}_\tau +
  c \llbracket \mathbf{u} \rrbracket_\tau|$ and $0 < b \le |\boldsymbol{\lambda}_\tau +
  c \llbracket \mathbf{u} \rrbracket_\tau|$, swapping the augmentation factor $c$ between
  $\llbracket \mathbf{u} \rrbracket_\tau$ and $\boldsymbol{\lambda}_\tau$ relative to
  `\label{eq:contact_equalities}` (line 221) and `\label{eq:auxiliary_coefficients}` (line 708).
  For $c \ne 1$, the resulting residual `swappedTangentialComplementarity c b lamT uT` fails both
  directions of equivalence with `Elasticity.IsCoulombFriction b lamT uT`:
  `erratumA_tangential_branch_swap_false` constructs explicit states on
  `EuclideanSpace ℝ (Fin 2)` with $c = 2, b = 2$ where (1) a physical sticking state satisfies
  `IsCoulombFriction` and `tangentialComplementarity = 0` yet is misclassified into the sliding
  branch with `swappedTangentialComplementarity ≠ 0`, and (2) an unphysical anti-aligned slip state
  satisfies `swappedTangentialComplementarity = 0` yet violates `IsCoulombFriction`. The sharp
  repaired piecewise identity is proved in `tangentialComplementarity_eq_piecewise`, while
  `swappedTangentialComplementarity_one` shows agreement at $c = 1$.
-/

@[expose] public section

open Elasticity Matrix
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2501_07441.Poromechanics

/-! ### 1. Mixed-Dimensional Geometry and Specific Volume -/

section MixedDimensionalGeometry

/-- Specific volume $\nu_i = a^{D - d}$ of a $d$-dimensional subdomain ($d \le D$) with hydraulic
aperture $a$ embedded in an ambient domain of dimension $D$. -/
def specificVolume (D d : ℕ) (a : ℝ) : ℝ :=
  a ^ (D - d)

/-- Definitional equation for `Poromechanics.specificVolume`. -/
theorem specificVolume_def (D d : ℕ) (a : ℝ) :
    specificVolume D d a = a ^ (D - d) := rfl

/-- Consistency in the ambient porous matrix ($d = D$): the specific volume equals $1$. -/
@[simp, grind =]
theorem specificVolume_ambient (D : ℕ) (a : ℝ) :
    specificVolume D D a = 1 := by
  rw [specificVolume_def, Nat.sub_self, pow_zero]

/-- Specific volume of a codimension-1 fracture ($d = D - 1$ for $1 \le D$) equals its aperture
$a$. -/
theorem specificVolume_fracture {D : ℕ} (hD : 1 ≤ D) (a : ℝ) :
    specificVolume D (D - 1) a = a := by
  rw [specificVolume_def, Nat.sub_sub_self hD, pow_one]

/-- Specific volume of a codimension-2 fracture intersection ($d = D - 2$ for $2 \le D$) equals
$a^2$. -/
theorem specificVolume_intersection {D : ℕ} (hD : 2 ≤ D) (a : ℝ) :
    specificVolume D (D - 2) a = a ^ 2 := by
  rw [specificVolume_def, Nat.sub_sub_self hD]

/-- Specific volume of a 0D intersection point ($d = 0$) equals $a^D$. -/
@[simp, grind =]
theorem specificVolume_zero_dim (D : ℕ) (a : ℝ) :
    specificVolume D 0 a = a ^ D := by
  rw [specificVolume_def, Nat.sub_zero]

/-- For positive aperture $a > 0$, the specific volume $\nu_i = a^{D - d}$ is strictly positive. -/
theorem specificVolume_pos {a : ℝ} (ha : 0 < a) (D d : ℕ) :
    0 < specificVolume D d a := by
  rw [specificVolume_def]
  exact pow_pos ha (D - d)

end MixedDimensionalGeometry

/-! ### 2. Contact Mechanics Relations, Complementarity, and Erratum A -/

section DisplacementJump

variable {E : Type*} [AddCommGroup E]

/-- Interface displacement jump $\llbracket \mathbf{u} \rrbracket = \mathbf{u}_+ - \mathbf{u}_-$
across a fracture interface. -/
def displacementJump (uPlus uMinus : E) : E :=
  uPlus - uMinus

/-- Definitional equation for `Poromechanics.displacementJump`. -/
theorem displacementJump_def (uPlus uMinus : E) :
    displacementJump uPlus uMinus = uPlus - uMinus := rfl

@[simp, grind =]
theorem displacementJump_self (u : E) :
    displacementJump u u = 0 :=
  sub_self u

end DisplacementJump

section TotalFractureTractionModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Total fracture traction $\boldsymbol{\lambda}_l - p_l \mathbf{n}_l$ combining mechanical contact
traction $\boldsymbol{\lambda}_l$ and isotropic fracture fluid pressure $-p_l \mathbf{I} \cdot
\mathbf{n}_l$. -/
def totalFractureTraction (lam : E) (p_l : ℝ) (n_l : E) : E :=
  lam - p_l • n_l

/-- Definitional equation for `Poromechanics.totalFractureTraction`. -/
theorem totalFractureTraction_def (lam : E) (p_l : ℝ) (n_l : E) :
    totalFractureTraction lam p_l n_l = lam - p_l • n_l := rfl

@[simp, grind =]
theorem totalFractureTraction_zero_pressure (lam n_l : E) :
    totalFractureTraction lam 0 n_l = lam := by
  simp [totalFractureTraction_def]

/-- Newton's third-law traction balance across the two opposing fracture surfaces: when
$\boldsymbol{\sigma}_+ \mathbf{n} = \boldsymbol{\lambda}_l - p_l \mathbf{n}_l$ and
$-\boldsymbol{\sigma}_- \mathbf{n} = \boldsymbol{\lambda}_l - p_l \mathbf{n}_l$, the opposing normal
matrix tractions sum to zero. -/
theorem totalFractureTraction_balance {σ_plus_n σ_minus_n lam n_l : E} {p_l : ℝ}
    (h_plus : σ_plus_n = totalFractureTraction lam p_l n_l)
    (h_minus : -σ_minus_n = totalFractureTraction lam p_l n_l) :
    σ_plus_n + σ_minus_n = 0 := by
  have h_eq : σ_minus_n = -totalFractureTraction lam p_l n_l := neg_eq_iff_eq_neg.mp h_minus
  rw [h_plus, h_eq, add_neg_cancel]

end TotalFractureTractionModule

section ContactJumpAndTraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp, grind =]
theorem normalComponent_displacementJump (n uPlus uMinus : E) :
    normalComponent n (displacementJump uPlus uMinus) =
      normalComponent n uPlus - normalComponent n uMinus := by
  rw [displacementJump_def, normalComponent_sub]

@[simp, grind =]
theorem tangentialComponent_displacementJump (n uPlus uMinus : E) :
    tangentialComponent n (displacementJump uPlus uMinus) =
      tangentialComponent n uPlus - tangentialComponent n uMinus := by
  rw [displacementJump_def, tangentialComponent_sub]

/-- Along a unit fracture normal $\mathbf{n}_l$, the normal component of the total fracture
traction equals $\lambda_n - p_l$. -/
theorem normalComponent_totalFractureTraction {n_l : E} (hn : ‖n_l‖ = 1) (lam : E) (p_l : ℝ) :
    normalComponent n_l (totalFractureTraction lam p_l n_l) =
      normalComponent n_l lam - p_l := by
  rw [totalFractureTraction_def, normalComponent_sub, normalComponent_smul,
    normalComponent_self hn, mul_one]

/-- Along a unit fracture normal $\mathbf{n}_l$, fluid pressure acts purely in the normal direction
and leaves the tangential traction component $\boldsymbol{\lambda}_\tau$ unchanged. -/
theorem tangentialComponent_totalFractureTraction {n_l : E} (hn : ‖n_l‖ = 1) (lam : E) (p_l : ℝ) :
    tangentialComponent n_l (totalFractureTraction lam p_l n_l) =
      tangentialComponent n_l lam := by
  rw [totalFractureTraction_def, tangentialComponent_sub, tangentialComponent_smul,
    tangentialComponent_self hn, smul_zero, sub_zero]

end ContactJumpAndTraction

section TotalFractureTractionEuclidean

/-- Matrix-vector form of the total fracture traction on `EuclideanSpace ℝ (Fin d)`:
$\boldsymbol{\lambda}_l - (p_l \mathbf{I}) \mathbf{n}_l =
\boldsymbol{\lambda}_l - p_l \mathbf{n}_l$. -/
theorem totalFractureTraction_eq_sub_one_toEuclideanLin {d : ℕ}
    (lam : EuclideanSpace ℝ (Fin d)) (p_l : ℝ) (n_l : EuclideanSpace ℝ (Fin d)) :
    totalFractureTraction lam p_l n_l =
      lam - (p_l • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin n_l := by
  rw [totalFractureTraction_def]
  congr 1
  ext i
  change p_l * n_l i = ((p_l • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec n_l.ofLp) i
  simp [Matrix.smul_mulVec]

end TotalFractureTractionEuclidean

section CoulombComplementarity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coulomb friction bound $b = -F \lambda_n$ for friction coefficient $F$ and normal contact
traction $\lambda_n$ (where compressive normal traction satisfies $\lambda_n \le 0$). -/
def frictionBound (F lamN : ℝ) : ℝ :=
  -F * lamN

/-- Definitional equation for `Poromechanics.frictionBound`. -/
theorem frictionBound_def (F lamN : ℝ) :
    frictionBound F lamN = -F * lamN := rfl

@[simp, grind =]
theorem frictionBound_zero_left (lamN : ℝ) :
    frictionBound 0 lamN = 0 := by
  simp [frictionBound_def]

@[simp, grind =]
theorem frictionBound_zero_right (F : ℝ) :
    frictionBound F 0 = 0 := by
  simp [frictionBound_def]

/-- For nonnegative friction coefficient $F \ge 0$ and compressive normal traction
$\lambda_n \le 0$, the Coulomb friction bound $b = -F \lambda_n$ is nonnegative. -/
theorem frictionBound_nonneg {F lamN : ℝ} (hF : 0 ≤ F) (hlam : lamN ≤ 0) :
    0 ≤ frictionBound F lamN := by
  rw [frictionBound_def]
  nlinarith

/-- Strict positivity of the Coulomb friction bound under $F > 0$ and active compressive contact
$\lambda_n < 0$. -/
theorem frictionBound_pos {F lamN : ℝ} (hF : 0 < F) (hlam : lamN < 0) :
    0 < frictionBound F lamN := by
  rw [frictionBound_def]
  nlinarith

/-- Coupled Augmented Lagrangian contact complementarity equivalence: for $c > 0$ and $F \ge 0$,
the normal and tangential complementarity residuals vanish simultaneously if and only if Signorini
non-penetration `Elasticity.IsNormalContact (uN - g) lamN` and Coulomb friction
`Elasticity.IsCoulombFriction (frictionBound F lamN) lamT uT` both hold. -/
theorem contact_complementarity_iff {c F uN g lamN : ℝ} {lamT uT : E}
    (hc : 0 < c) (hF : 0 ≤ F) :
    normalComplementarity c (uN - g) lamN = 0 ∧
      tangentialComplementarity c (frictionBound F lamN) lamT uT = 0 ↔
    IsNormalContact (uN - g) lamN ∧
      IsCoulombFriction (frictionBound F lamN) lamT uT := by
  constructor
  · rintro ⟨hN0, hT0⟩
    have hN : IsNormalContact (uN - g) lamN :=
      (normalComplementarity_eq_zero_iff hc).mp hN0
    have hb : 0 ≤ frictionBound F lamN :=
      frictionBound_nonneg hF (isNormalContact_iff _ _ |>.mp hN).2.1
    exact ⟨hN, (tangentialComplementarity_eq_zero_iff hc hb).mp hT0⟩
  · rintro ⟨hN, hT⟩
    have hb : 0 ≤ frictionBound F lamN :=
      frictionBound_nonneg hF (isNormalContact_iff _ _ |>.mp hN).2.1
    exact ⟨(normalComplementarity_eq_zero_iff hc).mpr hN,
      (tangentialComplementarity_eq_zero_iff hc hb).mpr hT⟩

/-- Above the numerical regularization threshold ($0 < b$ and $\varepsilon \le b$ for
$b = -F \lambda_n$), the $\varepsilon$-regularized tangential residual agrees with the exact
Augmented Lagrangian residual. -/
theorem regTangentialComplementarity_frictionBound_eq {c ε F lamN : ℝ}
    (hb : 0 < frictionBound F lamN) (hε : ε ≤ frictionBound F lamN) (lamT uT : E) :
    regTangentialComplementarity c ε (frictionBound F lamN) lamT uT =
      tangentialComplementarity c (frictionBound F lamN) lamT uT :=
  regTangentialComplementarity_eq_tangentialComplementarity_of_le hb hε lamT uT

/-- Mutually exclusive three-state classification (open, sticking, sliding) for roots of the
coupled Augmented Lagrangian contact complementarity equations with $c > 0$ and $F > 0$. -/
theorem contact_complementarity_trichotomy {c F uN g lamN : ℝ} {lamT uT : E}
    (hc : 0 < c) (hF : 0 < F)
    (hN0 : normalComplementarity c (uN - g) lamN = 0)
    (hT0 : tangentialComplementarity c (frictionBound F lamN) lamT uT = 0) :
    ((lamN = 0 ∧ lamT = 0) ∨
      (lamN < 0 ∧ ‖lamT‖ < frictionBound F lamN ∧ uT = 0) ∨
      (lamN < 0 ∧ ‖lamT‖ = frictionBound F lamN ∧ ∃ ζ : ℝ, 0 ≤ ζ ∧ uT = ζ • lamT)) ∧
    ¬ ((lamN = 0 ∧ lamT = 0) ∧
        (lamN < 0 ∧ ‖lamT‖ < frictionBound F lamN ∧ uT = 0)) ∧
    ¬ ((lamN = 0 ∧ lamT = 0) ∧
        (lamN < 0 ∧ ‖lamT‖ = frictionBound F lamN ∧ ∃ ζ : ℝ, 0 ≤ ζ ∧ uT = ζ • lamT)) ∧
    ¬ ((lamN < 0 ∧ ‖lamT‖ < frictionBound F lamN ∧ uT = 0) ∧
        (lamN < 0 ∧ ‖lamT‖ = frictionBound F lamN ∧ ∃ ζ : ℝ, 0 ≤ ζ ∧ uT = ζ • lamT)) := by
  obtain ⟨hN, hT⟩ := (contact_complementarity_iff hc hF.le).mp ⟨hN0, hT0⟩
  rw [frictionBound_def] at hT ⊢
  exact frictionalContact_trichotomy hF hN hT

/-- Three-branch piecewise representation of `Elasticity.tangentialComplementarity`, separating the
open (`b ≤ 0`), sticking (`‖lamT + c • uT‖ < b`), and sliding (`b ≤ ‖lamT + c • uT‖`) regimes. -/
theorem tangentialComplementarity_eq_piecewise (c b : ℝ) (lamT uT : E) :
    tangentialComplementarity c b lamT uT =
      if b ≤ 0 then lamT
      else if ‖lamT + c • uT‖ < b then (c * b) • uT
      else b • (lamT + c • uT) - ‖lamT + c • uT‖ • lamT := by
  by_cases hb : b ≤ 0
  · rw [tangentialComplementarity_of_nonpos hb, ite_eq_left hb]
  · have hbpos : 0 < b := not_le.mp hb
    rw [ite_eq_right hb]
    by_cases hlt : ‖lamT + c • uT‖ < b
    · rw [tangentialComplementarity_of_lt hbpos hlt, ite_eq_left hlt]
    · rw [tangentialComplementarity_of_le hbpos (not_lt.mp hlt), ite_eq_right hlt]

/-- Piecewise tangential expression testing the swapped branch threshold `‖uT + c • lamT‖ < b`
instead of the augmented trial traction norm `‖lamT + c • uT‖ < b`. -/
noncomputable def swappedTangentialComplementarity (c b : ℝ) (lamT uT : E) : E :=
  if b ≤ 0 then lamT
  else if ‖uT + c • lamT‖ < b then (c * b) • uT
  else b • (lamT + c • uT) - ‖lamT + c • uT‖ • lamT

/-- Definitional equation for `Poromechanics.swappedTangentialComplementarity`. -/
theorem swappedTangentialComplementarity_def (c b : ℝ) (lamT uT : E) :
    swappedTangentialComplementarity c b lamT uT =
      if b ≤ 0 then lamT
      else if ‖uT + c • lamT‖ < b then (c * b) • uT
      else b • (lamT + c • uT) - ‖lamT + c • uT‖ • lamT := rfl

@[simp, grind =]
theorem swappedTangentialComplementarity_of_nonpos {c b : ℝ} (hb : b ≤ 0) (lamT uT : E) :
    swappedTangentialComplementarity c b lamT uT = lamT := by
  rw [swappedTangentialComplementarity_def, ite_eq_left hb]

/-- Valid unit-parameter special case (`c = 1`): when the augmentation parameter equals `1`,
`uT + 1 • lamT = lamT + 1 • uT` and `swappedTangentialComplementarity` agrees identically with
`Elasticity.tangentialComplementarity`. -/
theorem swappedTangentialComplementarity_one (b : ℝ) (lamT uT : E) :
    swappedTangentialComplementarity 1 b lamT uT = tangentialComplementarity 1 b lamT uT := by
  rw [swappedTangentialComplementarity_def, tangentialComplementarity_eq_piecewise]
  have hcomm : uT + (1 : ℝ) • lamT = lamT + (1 : ℝ) • uT := by
    rw [one_smul, one_smul, add_comm]
  rw [hcomm]

end CoulombComplementarity

section ErratumA

/-- Two-sided counterexample refuting equivalence between `swappedTangentialComplementarity` and
`Elasticity.IsCoulombFriction` on `EuclideanSpace ℝ (Fin 2)` at `c = 2` and `b = 2`:
1. The sticking state `lamT₁ = (3/2, 0)`, `uT₁ = (0, 0)` (`‖lamT₁‖ < b`, `uT₁ = 0`) satisfies
   `IsCoulombFriction b lamT₁ uT₁` and `tangentialComplementarity c b lamT₁ uT₁ = 0`, yet
   `b ≤ ‖uT₁ + c • lamT₁‖` so `swappedTangentialComplementarity c b lamT₁ uT₁ ≠ 0`.
2. Conversely, `lamT₂ = (2, 0)`, `uT₂ = (-1/2, 0)` satisfies
   `swappedTangentialComplementarity c b lamT₂ uT₂ = 0`, yet violates
   `IsCoulombFriction b lamT₂ uT₂` (slip opposite to traction). -/
theorem erratumA_tangential_branch_swap_false :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let c : ℝ := 2
    let b : ℝ := 2
    let lamT₁ : EuclideanSpace ℝ (Fin 2) := (3 / 2 : ℝ) • e0
    let uT₁ : EuclideanSpace ℝ (Fin 2) := 0
    let lamT₂ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e0
    let uT₂ : EuclideanSpace ℝ (Fin 2) := (-1 / 2 : ℝ) • e0
    0 < c ∧ 0 < b ∧
    ‖lamT₁‖ < b ∧ uT₁ = 0 ∧
    IsCoulombFriction b lamT₁ uT₁ ∧
    tangentialComplementarity c b lamT₁ uT₁ = 0 ∧
    b ≤ ‖uT₁ + c • lamT₁‖ ∧
    swappedTangentialComplementarity c b lamT₁ uT₁ ≠ 0 ∧
    swappedTangentialComplementarity c b lamT₂ uT₂ = 0 ∧
    ¬ IsCoulombFriction b lamT₂ uT₂ := by
  intro e0 c b lamT₁ uT₁ lamT₂ uT₂
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hnorm_lam1 : ‖lamT₁‖ = 3 / 2 := by
    rw [show lamT₁ = (3 / 2 : ℝ) • e0 from rfl, norm_smul, he0]
    norm_num
  have hlt1 : ‖lamT₁‖ < b := by rw [hnorm_lam1]; norm_num [b]
  have hcoul1 : IsCoulombFriction b lamT₁ uT₁ :=
    (isCoulombFriction_iff b lamT₁ uT₁).mpr
      ⟨hlt1.le, fun _ ↦ rfl, fun _ heq ↦ absurd heq hlt1.ne⟩
  have htc1 : tangentialComplementarity c b lamT₁ uT₁ = 0 :=
    (tangentialComplementarity_eq_zero_iff (by norm_num [c]) (by norm_num [b])).mpr hcoul1
  have hswap_norm1 : ‖uT₁ + c • lamT₁‖ = 3 := by
    have hvec : uT₁ + c • lamT₁ = (3 : ℝ) • e0 := by
      simp only [uT₁, c, lamT₁, zero_add, smul_smul]
      norm_num
    rw [hvec, norm_smul, he0]
    norm_num
  have hge1 : b ≤ ‖uT₁ + c • lamT₁‖ := by rw [hswap_norm1]; norm_num [b]
  have hswap1_ne : swappedTangentialComplementarity c b lamT₁ uT₁ ≠ 0 := by
    rw [swappedTangentialComplementarity_def, ite_eq_right (by norm_num [b]),
      ite_eq_right (not_lt.mpr hge1)]
    have hvec : b • (lamT₁ + c • uT₁) - ‖lamT₁ + c • uT₁‖ • lamT₁ = (3 / 4 : ℝ) • e0 := by
      have hsum : lamT₁ + c • uT₁ = lamT₁ := by simp [uT₁]
      rw [hsum, hnorm_lam1]
      simp only [b, lamT₁, smul_smul, ← sub_smul]
      norm_num
    rw [hvec]
    intro h0
    have hnorm0 := congrArg norm h0
    rw [norm_smul, he0] at hnorm0
    norm_num at hnorm0
  have hswap2_eq : swappedTangentialComplementarity c b lamT₂ uT₂ = 0 := by
    have hge2 : b ≤ ‖uT₂ + c • lamT₂‖ := by
      have hvec : uT₂ + c • lamT₂ = (7 / 2 : ℝ) • e0 := by
        simp only [uT₂, c, lamT₂, smul_smul, ← add_smul]
        norm_num
      rw [hvec, norm_smul, he0]
      norm_num [b]
    rw [swappedTangentialComplementarity_def, ite_eq_right (by norm_num [b]),
      ite_eq_right (not_lt.mpr hge2)]
    have hsum : lamT₂ + c • uT₂ = e0 := by
      simp only [lamT₂, c, uT₂, smul_smul, ← add_smul]
      norm_num
    rw [hsum, he0, one_smul]
    simp [b, lamT₂]
  have hnot_coul2 : ¬ IsCoulombFriction b lamT₂ uT₂ := by
    intro hcoul2
    have hnorm2 : ‖lamT₂‖ = b := by
      rw [show lamT₂ = (2 : ℝ) • e0 from rfl, norm_smul, he0]
      norm_num [b]
    obtain ⟨ζ, hζ, heq⟩ := (isCoulombFriction_iff _ _ _ |>.mp hcoul2).2.2 (by norm_num [b]) hnorm2
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [uT₂, lamT₂, e0] at hcoord
    linarith
  exact ⟨by norm_num [c], by norm_num [b], hlt1, rfl, hcoul1, htc1, hge1, hswap1_ne,
    hswap2_eq, hnot_coul2⟩

end ErratumA

/-! ### 3. Constitutive Relations and Internal Flux Continuity -/

section DarcyAndPermeability

variable {d : ℕ}

/-- Volumetric Darcy fluid flux $\mathbf{v} = -\mu_f^{-1} \mathbf{K} (\nabla p - \rho_f \mathbf{g})$
for permeability tensor $\mathbf{K}$, fluid viscosity $\mu_f$, fluid density $\rho_f$, pressure
gradient $\nabla p$, and gravity vector $\mathbf{g}$. -/
noncomputable def darcyFlux (K : Matrix (Fin d) (Fin d) ℝ) (μ_f ρ_f : ℝ)
    (gradP g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(μ_f⁻¹ • K.toEuclideanLin (gradP - ρ_f • g))

/-- Definitional equation for `Poromechanics.darcyFlux`. -/
theorem darcyFlux_def (K : Matrix (Fin d) (Fin d) ℝ) (μ_f ρ_f : ℝ)
    (gradP g : EuclideanSpace ℝ (Fin d)) :
    darcyFlux K μ_f ρ_f gradP g = -(μ_f⁻¹ • K.toEuclideanLin (gradP - ρ_f • g)) := rfl

/-- Under hydrostatic equilibrium $\nabla p = \rho_f \mathbf{g}$, the Darcy flux vanishes. -/
@[simp, grind =]
theorem darcyFlux_hydrostatic (K : Matrix (Fin d) (Fin d) ℝ) (μ_f ρ_f : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    darcyFlux K μ_f ρ_f (ρ_f • g) g = 0 := by
  simp [darcyFlux_def]

@[simp, grind =]
theorem darcyFlux_zero_permeability (μ_f ρ_f : ℝ) (gradP g : EuclideanSpace ℝ (Fin d)) :
    darcyFlux (0 : Matrix (Fin d) (Fin d) ℝ) μ_f ρ_f gradP g = 0 := by
  simp [darcyFlux_def]

/-- At zero gravity $\mathbf{g} = 0$, the Darcy flux reduces to
$-\mu_f^{-1} \mathbf{K} \nabla p$. -/
theorem darcyFlux_zero_gravity (K : Matrix (Fin d) (Fin d) ℝ) (μ_f ρ_f : ℝ)
    (gradP : EuclideanSpace ℝ (Fin d)) :
    darcyFlux K μ_f ρ_f gradP 0 = -(μ_f⁻¹ • K.toEuclideanLin gradP) := by
  simp [darcyFlux_def]

/-- Affine difference linearity of `Poromechanics.darcyFlux` with respect to the pressure gradient
at fixed gravity. -/
theorem darcyFlux_sub_darcyFlux (K : Matrix (Fin d) (Fin d) ℝ) (μ_f ρ_f : ℝ)
    (gradP₁ gradP₂ g : EuclideanSpace ℝ (Fin d)) :
    darcyFlux K μ_f ρ_f gradP₁ g - darcyFlux K μ_f ρ_f gradP₂ g =
      -(μ_f⁻¹ • K.toEuclideanLin (gradP₁ - gradP₂)) := by
  calc
    darcyFlux K μ_f ρ_f gradP₁ g - darcyFlux K μ_f ρ_f gradP₂ g
      = -(μ_f⁻¹ • K.toEuclideanLin (gradP₁ - ρ_f • g) -
          μ_f⁻¹ • K.toEuclideanLin (gradP₂ - ρ_f • g)) := by
        rw [darcyFlux_def, darcyFlux_def]; abel
    _ = -(μ_f⁻¹ • K.toEuclideanLin ((gradP₁ - ρ_f • g) - (gradP₂ - ρ_f • g))) := by
        rw [← smul_sub, ← map_sub]
    _ = -(μ_f⁻¹ • K.toEuclideanLin (gradP₁ - gradP₂)) := by
        rw [sub_sub_sub_cancel_right]

/-- Nonpositivity of the Darcy power pairing $\langle \mathbf{v}, \nabla p - \rho_f \mathbf{g}
\rangle \le 0$ for positive viscosity $\mu_f > 0$ and positive semidefinite permeability
$\mathbf{K}$. -/
theorem inner_darcyFlux_driving_nonpos {K : Matrix (Fin d) (Fin d) ℝ} {μ_f : ℝ}
    (hK : K.PosSemidef) (hμ : 0 < μ_f) (ρ_f : ℝ) (gradP g : EuclideanSpace ℝ (Fin d)) :
    ⟪darcyFlux K μ_f ρ_f gradP g, gradP - ρ_f • g⟫_ℝ ≤ 0 := by
  rw [darcyFlux_def, inner_neg_left, real_inner_smul_left]
  have hpsd : 0 ≤ ⟪K.toEuclideanLin (gradP - ρ_f • g), gradP - ρ_f • g⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change 0 ≤ (gradP - ρ_f • g).ofLp ⬝ᵥ (K *ᵥ (gradP - ρ_f • g).ofLp)
    exact hK.dotProduct_mulVec_nonneg (gradP - ρ_f • g).ofLp
  have hprod : 0 ≤ μ_f⁻¹ * ⟪K.toEuclideanLin (gradP - ρ_f • g), gradP - ρ_f • g⟫_ℝ :=
    mul_nonneg (inv_nonneg.mpr hμ.le) hpsd
  linarith

/-- Cubic-law fracture permeability tensor $\mathbf{K}_f = \frac{a^2}{12} \mathbf{I}$ on a
$d$-dimensional fracture subdomain of hydraulic aperture $a$. -/
noncomputable def fracturePermeability (a : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (a ^ 2 / 12) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional equation for `Poromechanics.fracturePermeability`. -/
theorem fracturePermeability_def (a : ℝ) :
    fracturePermeability (d := d) a = (a ^ 2 / 12) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[simp, grind =]
theorem fracturePermeability_zero :
    fracturePermeability (d := d) 0 = 0 := by
  simp [fracturePermeability_def]

@[simp, grind =]
theorem fracturePermeability_neg (a : ℝ) :
    fracturePermeability (d := d) (-a) = fracturePermeability a := by
  simp [fracturePermeability_def]

/-- Cubic-law fracture permeability is symmetric for every aperture $a$. -/
theorem fracturePermeability_isSymm (a : ℝ) :
    (fracturePermeability (d := d) a).IsSymm := by
  rw [fracturePermeability_def]
  exact Matrix.isSymm_one.smul (a ^ 2 / 12)

/-- Cubic-law fracture permeability is positive semidefinite for every aperture $a$. -/
theorem fracturePermeability_posSemidef (a : ℝ) :
    (fracturePermeability (d := d) a).PosSemidef := by
  rw [fracturePermeability_def]
  exact Matrix.PosDef.one.posSemidef.smul (by positivity)

/-- For any nonzero aperture $a \ne 0$, the cubic-law fracture permeability tensor is strictly
positive definite. -/
theorem fracturePermeability_posDef {a : ℝ} (ha : a ≠ 0) :
    (fracturePermeability (d := d) a).PosDef := by
  rw [fracturePermeability_def]
  exact Matrix.PosDef.one.smul (div_pos (sq_pos_of_ne_zero ha) (by norm_num))

/-- In positive fracture dimension (`[NeZero d]`), `fracturePermeability a` is positive definite if
and only if $a \ne 0$. -/
theorem fracturePermeability_posDef_iff [NeZero d] {a : ℝ} :
    (fracturePermeability (d := d) a).PosDef ↔ a ≠ 0 := by
  refine ⟨fun h ha ↦ ?_, fracturePermeability_posDef⟩
  subst ha
  rw [fracturePermeability_zero] at h
  have hv : (fun _ : Fin d ↦ (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num at this
  have hpos := h.dotProduct_mulVec_pos hv
  simp at hpos

end DarcyAndPermeability

section FluidDensityAndInterfaceFlow

/-- Exponential slightly compressible fluid density law
$\rho^f(p) = \rho_r \exp(c_f (p - p_0))$ with reference density $\rho_r$, fluid compressibility
$c_f$, and reference pressure $p_0$. -/
noncomputable def fluidDensity (ρ_r c_f p₀ p : ℝ) : ℝ :=
  ρ_r * Real.exp (c_f * (p - p₀))

/-- Definitional equation for `Poromechanics.fluidDensity`. -/
theorem fluidDensity_def (ρ_r c_f p₀ p : ℝ) :
    fluidDensity ρ_r c_f p₀ p = ρ_r * Real.exp (c_f * (p - p₀)) := rfl

/-- At the reference pressure $p = p_0$, `fluidDensity` equals the reference density $\rho_r$. -/
@[simp, grind =]
theorem fluidDensity_ref (ρ_r c_f p₀ : ℝ) :
    fluidDensity ρ_r c_f p₀ p₀ = ρ_r := by
  simp [fluidDensity_def]

@[simp, grind =]
theorem fluidDensity_zero_compressibility (ρ_r p₀ p : ℝ) :
    fluidDensity ρ_r 0 p₀ p = ρ_r := by
  simp [fluidDensity_def]

/-- For positive reference density $\rho_r > 0$, `fluidDensity` is strictly positive at all
pressures. -/
theorem fluidDensity_pos {ρ_r : ℝ} (hρ : 0 < ρ_r) (c_f p₀ p : ℝ) :
    0 < fluidDensity ρ_r c_f p₀ p := by
  rw [fluidDensity_def]
  exact mul_pos hρ (Real.exp_pos _)

/-- Exact pressure derivative of the exponential fluid density law:
$\frac{\partial \rho^f}{\partial p}(p) = c_f \rho^f(p)$. -/
theorem hasDerivAt_fluidDensity (ρ_r c_f p₀ p : ℝ) :
    HasDerivAt (fluidDensity ρ_r c_f p₀) (c_f * fluidDensity ρ_r c_f p₀ p) p := by
  have hlin : HasDerivAt (fun x : ℝ ↦ c_f * (x - p₀)) c_f p := by
    simpa using ((hasDerivAt_id p).sub_const p₀).const_mul c_f
  have hexp :
      HasDerivAt (fun x : ℝ ↦ ρ_r * Real.exp (c_f * (x - p₀)))
        (ρ_r * (Real.exp (c_f * (p - p₀)) * c_f)) p :=
    hlin.exp.const_mul ρ_r
  have hval :
      ρ_r * (Real.exp (c_f * (p - p₀)) * c_f) = c_f * fluidDensity ρ_r c_f p₀ p := by
    rw [fluidDensity_def]; ring
  rw [hval] at hexp
  exact hexp

/-- Volumetric interface Darcy flux
$v_j = -\frac{\mathcal{K}_j}{\mu_j} \bigl(\frac{2}{a_l}(p_l - p_h) - g_n \rho_j\bigr)$ across a
matrix–fracture interface $\Gamma_j$ with normal distance $a_l / 2$. -/
noncomputable def interfaceDarcyFlux (K_j μ_j a_l p_l p_h ρ_j g_n : ℝ) : ℝ :=
  -(K_j / μ_j) * ((2 / a_l) * (p_l - p_h) - g_n * ρ_j)

/-- Definitional equation for `Poromechanics.interfaceDarcyFlux`. -/
theorem interfaceDarcyFlux_def (K_j μ_j a_l p_l p_h ρ_j g_n : ℝ) :
    interfaceDarcyFlux K_j μ_j a_l p_l p_h ρ_j g_n =
      -(K_j / μ_j) * ((2 / a_l) * (p_l - p_h) - g_n * ρ_j) := rfl

/-- Under interface hydrostatic balance $\frac{2}{a_l}(p_l - p_h) = g_n \rho_j$, the interface
Darcy flux vanishes. -/
theorem interfaceDarcyFlux_eq_zero_of_hydrostatic {K_j μ_j a_l p_l p_h ρ_j g_n : ℝ}
    (h : (2 / a_l) * (p_l - p_h) = g_n * ρ_j) :
    interfaceDarcyFlux K_j μ_j a_l p_l p_h ρ_j g_n = 0 := by
  rw [interfaceDarcyFlux_def, h, sub_self, mul_zero]

@[simp, grind =]
theorem interfaceDarcyFlux_eq_zero_of_eq_zero_gravity (K_j μ_j a_l p ρ_j : ℝ) :
    interfaceDarcyFlux K_j μ_j a_l p p ρ_j 0 = 0 := by
  simp [interfaceDarcyFlux_def]

/-- Without gravity ($g_n = 0$) and for $K_j > 0$, $\mu_j > 0$, $a_l > 0$, higher matrix pressure
$p_l < p_h$ drives positive flux $v_j > 0$ from the higher-dimensional matrix into the fracture. -/
theorem interfaceDarcyFlux_pos_of_lt {K_j μ_j a_l p_l p_h : ℝ}
    (hK : 0 < K_j) (hμ : 0 < μ_j) (ha : 0 < a_l) (hp : p_l < p_h) (ρ_j : ℝ) :
    0 < interfaceDarcyFlux K_j μ_j a_l p_l p_h ρ_j 0 := by
  have heq : interfaceDarcyFlux K_j μ_j a_l p_l p_h ρ_j 0 =
      (K_j / μ_j) * (2 / a_l) * (p_h - p_l) := by
    rw [interfaceDarcyFlux_def]; ring
  rw [heq]
  exact mul_pos (mul_pos (div_pos hK hμ) (div_pos (by norm_num) ha)) (sub_pos.mpr hp)

/-- Inter-dimensional upwinding of an advective interface quantity $\xi_j$: selects the
higher-dimensional neighbor value $\xi_h$ when $v_j > 0$ and the lower-dimensional neighbor value
$\xi_l$ otherwise. -/
noncomputable def interdimUpwind (v_j ξ_h ξ_l : ℝ) : ℝ :=
  if 0 < v_j then ξ_h else ξ_l

/-- Definitional equation for `Poromechanics.interdimUpwind`. -/
theorem interdimUpwind_def (v_j ξ_h ξ_l : ℝ) :
    interdimUpwind v_j ξ_h ξ_l = if 0 < v_j then ξ_h else ξ_l := rfl

@[simp, grind =]
theorem interdimUpwind_of_pos {v_j : ℝ} (hv : 0 < v_j) (ξ_h ξ_l : ℝ) :
    interdimUpwind v_j ξ_h ξ_l = ξ_h := by
  rw [interdimUpwind_def, ite_eq_left hv]

@[simp, grind =]
theorem interdimUpwind_of_nonpos {v_j : ℝ} (hv : v_j ≤ 0) (ξ_h ξ_l : ℝ) :
    interdimUpwind v_j ξ_h ξ_l = ξ_l := by
  rw [interdimUpwind_def, ite_eq_right (not_lt.mpr hv)]

@[simp, grind =]
theorem interdimUpwind_self (v_j ξ : ℝ) :
    interdimUpwind v_j ξ ξ = ξ := by
  rw [interdimUpwind_def]
  split_ifs <;> rfl

/-- Inter-dimensional upwinding preserves strict positivity of positive fluid properties (density,
viscosity). -/
theorem interdimUpwind_pos (v_j : ℝ) {ξ_h ξ_l : ℝ} (hh : 0 < ξ_h) (hl : 0 < ξ_l) :
    0 < interdimUpwind v_j ξ_h ξ_l := by
  rw [interdimUpwind_def]
  split_ifs
  · exact hh
  · exact hl

end FluidDensityAndInterfaceFlow

section PoromechanicalStressAndPorosity

/-- Total poromechanical stress tensor
$\boldsymbol{\sigma} = \boldsymbol{\sigma}_0 +
\boldsymbol{\sigma}_{\mathrm{Biot}}(\varepsilon(\nabla \mathbf{u}), p - p_0)$
with reference stress $\boldsymbol{\sigma}_0$, shear modulus $G$, Lamé first parameter $\lambda$,
Biot coefficient $\alpha$, reference pressure $p_0$, displacement gradient $\nabla \mathbf{u}$,
and pore pressure $p$. -/
noncomputable def totalPoromechStress {d : ℕ}
    (σ₀ : Matrix (Fin d) (Fin d) ℝ) (G lam α p₀ : ℝ)
    (gradU : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  σ₀ + biotStress lam G α (infinitesimalStrain gradU) (p - p₀)

/-- Definitional equation for `Poromechanics.totalPoromechStress`. -/
theorem totalPoromechStress_def {d : ℕ}
    (σ₀ : Matrix (Fin d) (Fin d) ℝ) (G lam α p₀ : ℝ)
    (gradU : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    totalPoromechStress σ₀ G lam α p₀ gradU p =
      σ₀ + biotStress lam G α (infinitesimalStrain gradU) (p - p₀) := rfl

/-- At zero displacement gradient and reference pressure $p = p_0$, the total poromechanical stress
equals the reference stress $\boldsymbol{\sigma}_0$. -/
@[simp, grind =]
theorem totalPoromechStress_ref {d : ℕ}
    (σ₀ : Matrix (Fin d) (Fin d) ℝ) (G lam α p₀ : ℝ) :
    totalPoromechStress σ₀ G lam α p₀ 0 p₀ = σ₀ := by
  simp [totalPoromechStress_def]

/-- Explicit Hooke–Biot expansion of `Poromechanics.totalPoromechStress`:
$\boldsymbol{\sigma} = \boldsymbol{\sigma}_0 + G (\nabla \mathbf{u} + \nabla \mathbf{u}^T) +
\lambda \mathrm{tr}(\nabla \mathbf{u}) \mathbf{I} - \alpha (p - p_0) \mathbf{I}$. -/
theorem totalPoromechStress_eq_hooke {d : ℕ}
    (σ₀ : Matrix (Fin d) (Fin d) ℝ) (G lam α p₀ : ℝ)
    (gradU : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    totalPoromechStress σ₀ G lam α p₀ gradU p =
      σ₀ + G • (gradU + gradUᵀ) + (lam * gradU.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        (α * (p - p₀)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [totalPoromechStress_def, biotStress_def, hookeStress_def, trace_infinitesimalStrain,
    infinitesimalStrain_def, smul_smul]
  have hG : (2 * G) * (1 / 2 : ℝ) = G := by ring
  rw [hG]
  abel

/-- Symmetry of `Poromechanics.totalPoromechStress` whenever the reference stress
$\boldsymbol{\sigma}_0$ is symmetric. -/
theorem isSymm_totalPoromechStress {d : ℕ}
    {σ₀ : Matrix (Fin d) (Fin d) ℝ} (hσ₀ : σ₀.IsSymm) (G lam α p₀ : ℝ)
    (gradU : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    (totalPoromechStress σ₀ G lam α p₀ gradU p).IsSymm := by
  rw [totalPoromechStress_def]
  exact hσ₀.add (isSymm_biotStress (isSymm_infinitesimalStrain gradU) (p - p₀))

/-- Trace of the total poromechanical stress tensor:
$\mathrm{tr}(\boldsymbol{\sigma}) = \mathrm{tr}(\boldsymbol{\sigma}_0) +
(2 G + d \lambda) \mathrm{tr}(\nabla \mathbf{u}) - d \alpha (p - p_0)$. -/
@[simp, grind =]
theorem trace_totalPoromechStress {d : ℕ}
    (σ₀ : Matrix (Fin d) (Fin d) ℝ) (G lam α p₀ : ℝ)
    (gradU : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    (totalPoromechStress σ₀ G lam α p₀ gradU p).trace =
      σ₀.trace + (2 * G + (d : ℝ) * lam) * gradU.trace - (d : ℝ) * α * (p - p₀) := by
  rw [totalPoromechStress_def, trace_add, trace_biotStress, trace_infinitesimalStrain,
    Fintype.card_fin]
  ring

/-- Coussy matrix porosity constitutive relation
$\varphi = \varphi_0 + \alpha (\nabla \cdot \mathbf{u}) + \frac{1}{M} (p - p_0)$, where
$\frac{1}{M} = \text{`biotModulusInv α φ₀ lam G`}$. -/
noncomputable def matrixPorosity (φ₀ α lam G p₀ divU p : ℝ) : ℝ :=
  φ₀ + α * divU + biotModulusInv α φ₀ lam G * (p - p₀)

/-- Definitional equation for `Poromechanics.matrixPorosity`. -/
theorem matrixPorosity_def (φ₀ α lam G p₀ divU p : ℝ) :
    matrixPorosity φ₀ α lam G p₀ divU p =
      φ₀ + α * divU + biotModulusInv α φ₀ lam G * (p - p₀) := rfl

/-- Expanded rational formula for `Poromechanics.matrixPorosity` in terms of $\varphi_0$, $\alpha$,
$\lambda$, and $G$. -/
theorem matrixPorosity_eq (φ₀ α lam G p₀ divU p : ℝ) :
    matrixPorosity φ₀ α lam G p₀ divU p =
      φ₀ + α * divU + (α - φ₀) * (1 - α) / (lam + 2 / 3 * G) * (p - p₀) := by
  rw [matrixPorosity_def, biotModulusInv_def]

/-- At zero volumetric strain and reference pressure $p = p_0$, `matrixPorosity` equals the
reference porosity $\varphi_0$. -/
@[simp, grind =]
theorem matrixPorosity_ref (φ₀ α lam G p₀ : ℝ) :
    matrixPorosity φ₀ α lam G p₀ 0 p₀ = φ₀ := by
  simp [matrixPorosity_def]

/-- Exact partial derivative of `matrixPorosity` with respect to pore pressure $p$:
$\frac{\partial \varphi}{\partial p} = \frac{1}{M} = \text{`biotModulusInv α φ₀ lam G`}$. -/
theorem hasDerivAt_matrixPorosity_pressure (φ₀ α lam G p₀ divU p : ℝ) :
    HasDerivAt (matrixPorosity φ₀ α lam G p₀ divU) (biotModulusInv α φ₀ lam G) p := by
  have hfun : matrixPorosity φ₀ α lam G p₀ divU =
      fun x ↦ (φ₀ + α * divU) + biotModulusInv α φ₀ lam G * (x - p₀) := by
    funext x; rw [matrixPorosity_def]
  rw [hfun]
  simpa using (((hasDerivAt_id p).sub_const p₀).const_mul
    (biotModulusInv α φ₀ lam G)).const_add (φ₀ + α * divU)

/-- Exact partial derivative of `matrixPorosity` with respect to volumetric strain
$\nabla \cdot \mathbf{u}$ equals the Biot coefficient $\alpha$. -/
theorem hasDerivAt_matrixPorosity_divU (φ₀ α lam G p₀ divU p : ℝ) :
    HasDerivAt (fun e ↦ matrixPorosity φ₀ α lam G p₀ e p) α divU := by
  have hfun : (fun e ↦ matrixPorosity φ₀ α lam G p₀ e p) =
      fun e ↦ (φ₀ + biotModulusInv α φ₀ lam G * (p - p₀)) + α * e := by
    funext e; rw [matrixPorosity_def]; ring
  rw [hfun]
  simpa using ((hasDerivAt_id divU).const_mul α).const_add
    (φ₀ + biotModulusInv α φ₀ lam G * (p - p₀))

end PoromechanicalStressAndPorosity

section FractureGapAndApertures

variable {E : Type*} [NormedAddCommGroup E]

/-- Fracture roughness gap function
$g(\lambda_n, \mathbf{u}_\tau) = g_0 + \frac{\Delta u_{\max} \lambda_n}{\Delta u_{\max} K_n -
\lambda_n} + \|\mathbf{u}_\tau\| \tan \theta$ combining steady-state gap $g_0$, Barton–Bandis
hyperbolic normal closure, and shear dilation with angle $\theta$. -/
noncomputable def fractureGap (g₀ duMax kn θ lamN : ℝ) (uT : E) : ℝ :=
  g₀ + bartonBandisClosure duMax kn lamN + ‖uT‖ * Real.tan θ

/-- Definitional equation for `Poromechanics.fractureGap`. -/
theorem fractureGap_def (g₀ duMax kn θ lamN : ℝ) (uT : E) :
    fractureGap g₀ duMax kn θ lamN uT =
      g₀ + bartonBandisClosure duMax kn lamN + ‖uT‖ * Real.tan θ := rfl

/-- At zero normal contact traction $\lambda_n = 0$, the Barton–Bandis closure vanishes and
`fractureGap` reduces to $g_0 + \|\mathbf{u}_\tau\| \tan \theta$. -/
@[simp, grind =]
theorem fractureGap_zero_traction (g₀ duMax kn θ : ℝ) (uT : E) :
    fractureGap g₀ duMax kn θ 0 uT = g₀ + ‖uT‖ * Real.tan θ := by
  simp [fractureGap_def]

/-- Exact derivative of `fractureGap` with respect to normal contact traction $\lambda_n$ away from
the Barton–Bandis asymptote $\Delta u_{\max} K_n - \lambda_n = 0$:
$\frac{\partial g}{\partial \lambda_n} = \beta_B = \text{`bartonBandisCompliance duMax kn lamN`}$.
-/
theorem hasDerivAt_fractureGap_lamN {g₀ duMax kn θ lamN : ℝ} (uT : E)
    (hne : duMax * kn - lamN ≠ 0) :
    HasDerivAt (fun l ↦ fractureGap g₀ duMax kn θ l uT)
      (bartonBandisCompliance duMax kn lamN) lamN := by
  have hfun : (fun l ↦ fractureGap g₀ duMax kn θ l uT) =
      fun l ↦ (g₀ + ‖uT‖ * Real.tan θ) + bartonBandisClosure duMax kn l := by
    funext l; rw [fractureGap_def]; ring
  rw [hfun]
  simpa using (hasDerivAt_bartonBandisClosure hne).const_add (g₀ + ‖uT‖ * Real.tan θ)

/-- Asymptotic lower bound on `fractureGap`: under compressive normal traction $\lambda_n \le 0$
with $\Delta u_{\max} > 0$, $K_n > 0$, and nonnegative dilation factor $\tan \theta \ge 0$, the
fracture gap stays strictly above $g_0 - \Delta u_{\max}$. -/
theorem sub_lt_fractureGap {g₀ duMax kn θ lamN : ℝ} (hdu : 0 < duMax) (hkn : 0 < kn)
    (hlam : lamN ≤ 0) (htan : 0 ≤ Real.tan θ) (uT : E) :
    g₀ - duMax < fractureGap g₀ duMax kn θ lamN uT := by
  rw [fractureGap_def]
  have hbb : -duMax < bartonBandisClosure duMax kn lamN :=
    neg_lt_bartonBandisClosure hdu hkn hlam
  have hdil : 0 ≤ ‖uT‖ * Real.tan θ := mul_nonneg (norm_nonneg uT) htan
  linarith

end FractureGapAndApertures

section AperturesAndFluxContinuity

/-- Hydraulic fracture aperture $a = a_0 + \llbracket \mathbf{u} \rrbracket_n$ from residual
hydraulic aperture $a_0$ and normal displacement jump $\llbracket \mathbf{u} \rrbracket_n$. -/
def fractureAperture (a₀ uN : ℝ) : ℝ :=
  a₀ + uN

/-- Definitional equation for `Poromechanics.fractureAperture`. -/
theorem fractureAperture_def (a₀ uN : ℝ) :
    fractureAperture a₀ uN = a₀ + uN := rfl

@[simp, grind =]
theorem fractureAperture_zero_jump (a₀ : ℝ) :
    fractureAperture a₀ 0 = a₀ := by
  simp [fractureAperture_def]

/-- For positive residual aperture $a_0 > 0$ and nonnegative normal jump $u_n \ge 0$, the fracture
aperture is strictly positive. -/
theorem fractureAperture_pos {a₀ uN : ℝ} (ha₀ : 0 < a₀) (huN : 0 ≤ uN) :
    0 < fractureAperture a₀ uN := by
  rw [fractureAperture_def]
  linarith

/-- Signorini non-penetration $u_n - g \ge 0$ with nonnegative roughness gap $g \ge 0$ and positive
residual aperture $a_0 > 0$ guarantees strict positivity of the fracture aperture $a_0 + u_n > 0$.
-/
theorem fractureAperture_pos_of_isNormalContact {a₀ uN g lamN : ℝ}
    (ha₀ : 0 < a₀) (hg : 0 ≤ g) (hN : IsNormalContact (uN - g) lamN) :
    0 < fractureAperture a₀ uN := by
  have hgap : 0 ≤ uN - g := (isNormalContact_iff _ _ |>.mp hN).1
  exact fractureAperture_pos ha₀ (by linarith)

/-- Mean intersection aperture $a_i = \frac{1}{|S|} \sum_{j \in S} a_j$ of an intersection
subdomain formed by a finite set $S$ of higher-dimensional fracture neighbors. -/
noncomputable def intersectionAperture {ι : Type*} (S : Finset ι) (a : ι → ℝ) : ℝ :=
  (∑ j ∈ S, a j) / S.card

/-- Definitional equation for `Poromechanics.intersectionAperture`. -/
theorem intersectionAperture_def {ι : Type*} (S : Finset ι) (a : ι → ℝ) :
    intersectionAperture S a = (∑ j ∈ S, a j) / S.card := rfl

@[simp, grind =]
theorem intersectionAperture_singleton {ι : Type*} (i : ι) (a : ι → ℝ) :
    intersectionAperture {i} a = a i := by
  simp [intersectionAperture_def]

/-- On any nonempty set $S$ of intersecting neighbors, the mean intersection aperture of a constant
aperture family equals that constant. -/
theorem intersectionAperture_const {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (c : ℝ) :
    intersectionAperture S (fun _ ↦ c) = c := by
  rw [intersectionAperture_def, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  exact mul_div_cancel_left₀ c hcard

/-- If $S$ is nonempty and every intersecting neighbor has strictly positive aperture $a_j > 0$,
then the mean intersection aperture is strictly positive. -/
theorem intersectionAperture_pos {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {a : ι → ℝ}
    (ha : ∀ j ∈ S, 0 < a j) :
    0 < intersectionAperture S a := by
  rw [intersectionAperture_def]
  exact div_pos (Finset.sum_pos ha hS) (Nat.cast_pos.mpr hS.card_pos)

/-- Subdomain normal fluid mass flux $\nu_i \rho_i^f (\mathbf{v}_i \cdot \mathbf{n}_h)$ across an
internal boundary with outer normal $\mathbf{n}_h$. -/
def subdomainNormalMassFlux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν_i ρ_i : ℝ) (v_i n_h : E) : ℝ :=
  ν_i * ρ_i * normalComponent n_h v_i

/-- Definitional equation for `Poromechanics.subdomainNormalMassFlux`. -/
theorem subdomainNormalMassFlux_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν_i ρ_i : ℝ) (v_i n_h : E) :
    subdomainNormalMassFlux ν_i ρ_i v_i n_h = ν_i * ρ_i * normalComponent n_h v_i := rfl

/-- In the ambient matrix ($d = D$), $\nu_i = 1$ and the subdomain normal mass flux reduces to
$\rho_i^f (\mathbf{v}_i \cdot \mathbf{n}_h)$. -/
theorem subdomainNormalMassFlux_ambient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : ℕ) (a ρ_i : ℝ) (v_i n_h : E) :
    subdomainNormalMassFlux (specificVolume D D a) ρ_i v_i n_h =
      ρ_i * normalComponent n_h v_i := by
  simp [subdomainNormalMassFlux_def]

/-- Interface fluid mass flux $\nu_j \rho_j^f v_j$ transferred across an interface with specific
volume $\nu_j$, fluid density $\rho_j^f$, and volumetric flux $v_j$. -/
def interfaceMassFlux (ν_j ρ_j v_j : ℝ) : ℝ :=
  ν_j * ρ_j * v_j

/-- Definitional equation for `Poromechanics.interfaceMassFlux`. -/
theorem interfaceMassFlux_def (ν_j ρ_j v_j : ℝ) :
    interfaceMassFlux ν_j ρ_j v_j = ν_j * ρ_j * v_j := rfl

/-- At an immersed fracture tip ($v_j = 0$), the interface fluid mass flux vanishes. -/
@[simp, grind =]
theorem interfaceMassFlux_zero_right (ν_j ρ_j : ℝ) :
    interfaceMassFlux ν_j ρ_j 0 = 0 := by
  simp [interfaceMassFlux_def]

end AperturesAndFluxContinuity

/-! ### 4. `[Nontrivial]` 3D Physical Contact Poromechanics Witness -/

section PhysicalModelWitness

/-- Explicit 3D (`EuclideanSpace ℝ (Fin 3)`) mixed-dimensional contact poromechanics configuration
simultaneously satisfying:
- unit fracture normal `‖n_l‖ = 1` and active sliding displacement jump (`uT ≠ 0`),
- Barton–Bandis roughness gap `g = fractureGap ...` with positive compliance,
- vanishing Augmented Lagrangian residuals `normalComplementarity = 0` and
  `tangentialComplementarity = 0`, Signorini non-penetration `IsNormalContact`, and active sliding
  Coulomb friction `IsCoulombFriction`,
- Newton's third-law fracture surface traction balance `σ_plus_n + σ_minus_n = 0`,
- strictly positive fracture aperture `a_frac > 0`, mean intersection aperture across two
  intersecting fractures on `Fin 2`, and specific volumes across all dimensions `d ∈ {0, 1, 2, 3}`,
- symmetric positive-definite 2D cubic-law fracture permeability and 3D matrix permeability,
  nonzero Darcy flux, positive compressible fluid density, positive matrix-to-fracture interface
  Darcy flux with active inter-dimensional upwinding, symmetric total poromechanical stress, and
  strictly positive matrix porosity and inverse Biot modulus. -/
theorem exists_mixedDimPoromechanics_witness_fin3 :
    ∃ (n_l uPlus uMinus lam σ_plus_n σ_minus_n gradP g_grav : EuclideanSpace ℝ (Fin 3))
      (K_mat σ₀ gradU : Matrix (Fin 3) (Fin 3) ℝ)
      (a_fam : Fin 2 → ℝ)
      (c F g₀ duMax kn θ a₀ p_l p_h p₀ ρ_r c_f μ_f G lam_lame α φ₀ : ℝ),
      let uJump := displacementJump uPlus uMinus
      let uN := normalComponent n_l uJump
      let uT := tangentialComponent n_l uJump
      let lamN := normalComponent n_l lam
      let lamT := tangentialComponent n_l lam
      let g := fractureGap g₀ duMax kn θ lamN uT
      let b := frictionBound F lamN
      let a_frac := fractureAperture a₀ uN
      let a_int := intersectionAperture Finset.univ a_fam
      let ρ_h := fluidDensity ρ_r c_f p₀ p_h
      let ρ_l := fluidDensity ρ_r c_f p₀ p_l
      let v_j := interfaceDarcyFlux 1 μ_f a_frac p_l p_h ρ_h 0
      ‖n_l‖ = 1 ∧ uT ≠ 0 ∧
      σ_plus_n = totalFractureTraction lam p_l n_l ∧
      -σ_minus_n = totalFractureTraction lam p_l n_l ∧
      σ_plus_n + σ_minus_n = 0 ∧
      normalComplementarity c (uN - g) lamN = 0 ∧
      tangentialComplementarity c b lamT uT = 0 ∧
      IsNormalContact (uN - g) lamN ∧
      IsCoulombFriction b lamT uT ∧
      0 < bartonBandisCompliance duMax kn lamN ∧
      0 < a_frac ∧ 0 < a_int ∧
      specificVolume 3 3 a_frac = 1 ∧
      0 < specificVolume 3 2 a_frac ∧
      0 < specificVolume 3 1 a_int ∧
      0 < specificVolume 3 0 a_int ∧
      K_mat.PosDef ∧
      (fracturePermeability (d := 2) a_frac).IsSymm ∧
      (fracturePermeability (d := 2) a_frac).PosDef ∧
      darcyFlux K_mat μ_f ρ_h gradP g_grav ≠ 0 ∧
      0 < ρ_h ∧ 0 < ρ_l ∧ 0 < v_j ∧
      interdimUpwind v_j ρ_h ρ_l = ρ_h ∧
      (totalPoromechStress σ₀ G lam_lame α p₀ gradU p_h).IsSymm ∧
      0 < biotModulusInv α φ₀ lam_lame G ∧
      0 < matrixPorosity φ₀ α lam_lame G p₀ gradU.trace p_h := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  let uPlus : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • e1
  let uMinus : EuclideanSpace ℝ (Fin 3) := e1
  let lam : EuclideanSpace ℝ (Fin 3) := (-6 : ℝ) • e0 + (3 : ℝ) • e1
  let tr_tot : EuclideanSpace ℝ (Fin 3) := totalFractureTraction lam (3 / 2) e0
  let a_fam : Fin 2 → ℝ := ![1 / 10, 1 / 5]
  refine ⟨e0, uPlus, uMinus, lam, tr_tot, -tr_tot, (2 : ℝ) • e0, 0,
    (1 : Matrix (Fin 3) (Fin 3) ℝ), 0, (1 : Matrix (Fin 3) (Fin 3) ℝ), a_fam,
    1, 1 / 2, 1, 2, 3, 0, 1 / 10, 3 / 2, 2, 1, 1000, 1 / 100, 1, 3, 2, 4 / 5, 1 / 5, ?_⟩
  have huJump : displacementJump uPlus uMinus = e1 := by
    rw [displacementJump_def]
    simp only [uPlus, uMinus]
    rw [two_smul, add_sub_cancel_left]
  have huN : normalComponent e0 (displacementJump uPlus uMinus) = 0 := by
    rw [huJump, normalComponent_def, he10]
  have huT : tangentialComponent e0 (displacementJump uPlus uMinus) = e1 := by
    rw [huJump, tangentialComponent_def, he10, zero_smul, sub_zero]
  have hlamN : normalComponent e0 lam = -6 := by
    rw [show lam = (-6 : ℝ) • e0 + (3 : ℝ) • e1 from rfl, normalComponent_add,
      normalComponent_smul, normalComponent_smul, normalComponent_self he0,
      normalComponent_def, he10]
    norm_num
  have hlamT : tangentialComponent e0 lam = (3 : ℝ) • e1 := by
    rw [show lam = (-6 : ℝ) • e0 + (3 : ℝ) • e1 from rfl, tangentialComponent_add,
      tangentialComponent_smul, tangentialComponent_smul, tangentialComponent_self he0,
      tangentialComponent_def, he10]
    simp
  have hg : fractureGap 1 2 3 0 (normalComponent e0 lam)
      (tangentialComponent e0 (displacementJump uPlus uMinus)) = 0 := by
    rw [hlamN, huT, fractureGap_def, bartonBandisClosure_def, Real.tan_zero]
    norm_num
  have hb : frictionBound (1 / 2) (normalComponent e0 lam) = 3 := by
    rw [hlamN, frictionBound_def]; norm_num
  have hN : IsNormalContact
      (normalComponent e0 (displacementJump uPlus uMinus) -
        fractureGap 1 2 3 0 (normalComponent e0 lam)
          (tangentialComponent e0 (displacementJump uPlus uMinus)))
      (normalComponent e0 lam) := by
    rw [huN, hg, hlamN, isNormalContact_iff]
    norm_num
  have hT : IsCoulombFriction (frictionBound (1 / 2) (normalComponent e0 lam))
      (tangentialComponent e0 lam)
      (tangentialComponent e0 (displacementJump uPlus uMinus)) := by
    rw [hb, hlamT, huT, isCoulombFriction_iff]
    have hnorm3 : ‖(3 : ℝ) • e1‖ = 3 := by rw [norm_smul, he1]; norm_num
    refine ⟨hnorm3.le, fun hlt ↦ absurd hnorm3 hlt.ne, fun _ _ ↦ ⟨1 / 3, by norm_num, ?_⟩⟩
    rw [smul_smul]; norm_num
  obtain ⟨hN0, hT0⟩ :=
    (contact_complementarity_iff (c := 1) (F := 1 / 2) (by norm_num) (by norm_num)).mpr ⟨hN, hT⟩
  have ha_frac : fractureAperture (1 / 10)
      (normalComponent e0 (displacementJump uPlus uMinus)) = 1 / 10 := by
    rw [huN, fractureAperture_zero_jump]
  have ha_int_pos : 0 < intersectionAperture Finset.univ a_fam := by
    refine intersectionAperture_pos Finset.univ_nonempty fun j _ ↦ ?_
    fin_cases j <;> simp [a_fam]
  have hvj_pos : 0 < interfaceDarcyFlux 1 1
      (fractureAperture (1 / 10) (normalComponent e0 (displacementJump uPlus uMinus)))
      (3 / 2) 2 (fluidDensity 1000 (1 / 100) 1 2) 0 := by
    rw [ha_frac]
    exact interfaceDarcyFlux_pos_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
  have hinvM_pos : 0 < biotModulusInv (4 / 5) (1 / 5) 2 3 :=
    biotModulusInv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨he0, ?_, rfl, neg_neg tr_tot, add_neg_cancel tr_tot, hN0, hT0, hN, hT, ?_,
    by rw [ha_frac]; norm_num, ha_int_pos, specificVolume_ambient 3 _,
    specificVolume_pos (by rw [ha_frac]; norm_num) 3 2,
    specificVolume_pos ha_int_pos 3 1,
    specificVolume_pos ha_int_pos 3 0,
    Matrix.PosDef.one, fracturePermeability_isSymm _,
    fracturePermeability_posDef (by rw [ha_frac]; norm_num),
    ?_, fluidDensity_pos (by norm_num) _ _ _, fluidDensity_pos (by norm_num) _ _ _,
    hvj_pos, interdimUpwind_of_pos hvj_pos _ _,
    isSymm_totalPoromechStress Matrix.isSymm_zero _ _ _ _ _ _,
    hinvM_pos, ?_⟩
  · rw [huT]
    intro h0
    have := congrArg norm h0
    simp [he1] at this
  · rw [hlamN]
    exact bartonBandisCompliance_pos (by norm_num) (by norm_num) (by norm_num)
  · rw [darcyFlux_zero_gravity]
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [e0] at hcoord
  · rw [matrixPorosity_def, trace_one, Fintype.card_fin]
    nlinarith

end PhysicalModelWitness

end Papers.arxiv_2501_07441.Poromechanics
