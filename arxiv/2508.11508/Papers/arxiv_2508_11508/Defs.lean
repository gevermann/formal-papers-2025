module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Nevland, Inga Berre, Jakub Wiktor
   Both, Eirik Keilegavlen, "Augmented Lagrangian Solvers for Poroelasticity with Fracture
   Contact Mechanics", arXiv:2508.11508, https://arxiv.org/abs/2508.11508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mixed-Dimensional Poroelastic Contact Model and Augmented Lagrangian Solvers

Definitions and foundational algebraic, differential, and geometric identities in Lean with
standard axioms for the discrete fracture-matrix poromechanical model with Coulomb frictional
contact and the three augmented Lagrangian nonlinear solvers of Nevland, Berre, Both, and
Keilegavlen (`arXiv:2508.11508`).

1. **Mixed-dimensional geometry**: subdomain specific volume $\mathcal{V}_i = a_i^{D - d_i}$,
   interface specific volume $\mathcal{V}_j = \Pi_j^i \mathcal{V}_i$, reconstructed fracture normal
   $\bm{n}_l = \Xi_j^l \Pi_j^h \bm{n}_h$, and orthogonal normal/tangential decompositions with
   continuous linear projections and the Pythagorean identity.
2. **Conservation laws and constitutive relations**: slightly compressible fluid density, matrix,
   cubic fracture, arithmetic-average intersection, and cubic interface permeabilities, Darcy
   volumetric and averaged interface fluxes with upstream density weighting, extended Hooke–Biot
   stress tensor bridged to `Elasticity.biotStressField`, matrix porosity, gravitational body force,
   and mixed-dimensional fluid mass and momentum balance residuals.
3. **Fracture contact mechanics, apertures, and boundary conditions**: displacement jumps and
   implicit-Euler slip increments, interface force balance and Newton's third law, Signorini
   nonpenetration complementarity, shear-dilation gap $g(u) = \tan(\psi) \|[[u]]_\tau\|$, Coulomb
   friction law with non-negative dissipation, volumetric/hydraulic apertures, and internal BCs.
4. **Augmented Lagrangian complementarity functions, return maps, and solver steps**: Hüeber normal
   and tangential complementarity functions, full semi-discrete residual, Uzawa trial tractions,
   Simo–Laursen return maps and max-function fixed-point formulas, regularized complementarity
   systems, and iteration/stopping predicates (`IsGNMStep`, `IsSolverConvergedAt`, `IsIRMStep`,
   `IsGNMRMStep`).

## Main declarations

- Geometry: `specificVolume`, `interfaceSpecificVolume`, `fractureNormal`, `normalComp`,
  `tangentialComp`, `normalCompCLM`, `tangentialCompCLM`.
- Conservation & constitutive laws: `fluidDensity`, `matrixPermeability`, `fracturePermeability`,
  `intersectionPermeability`, `interfacePermeability`, `darcyFluxField`,
  `darcyFluxField_matrix_zero_gravity`, `interfaceDarcyFlux`, `upstreamFluidDensity`,
  `poroelasticStressTensor`, `poroelasticStressField`, `poroelasticStressField_eq_biotStressField`,
  `matrixPorosity`, `poroelasticBodyForce`, `interfaceMassTransferTerm`,
  `fluidMassBalanceResidual`, `momentumBalanceResidual`.
- Contact mechanics, apertures & BCs: `displacementJump`, `normalDispJump`, `tangentialDispJump`,
  `tangentialSlipIncrement`, `IsInterfaceForceBalanced`, `IsNonpenetrating`, `shearDilationGap`,
  `IsCoulombFriction`, `fractureVolAperture`, `fractureHydAperture`, `intersectionVolAperture`,
  `intersectionHydAperture`, `IsInternalFluxContinuous`, `IsInternalDispContinuous`,
  `IsImmersedTipZeroFlux`.
- Augmented Lagrangian solvers: `normalComplFun`, `frictionBound`, `noContactChar`,
  `tangentialComplFun`, `fullSystemResidual`, `trialNormalTraction`, `trialTangentialTraction`,
  `normalReturnMap`, `tangentialReturnMap`, `contactReturnMap`, `normalReturnMapMax`,
  `tangentialReturnMapMax`, `regNormalComplFun`, `regTangentialComplFun`,
  `regularizedSystemResidual`, `IsGNMStep`, `IsSolverConvergedAt`, `IsIRMStep`, `IsGNMRMStep`.

## Source correspondence

- `Manuscript_Revised.tex`:
  - `\label{sec:mixed_geometry}`, `\label{eq:specific_volume}`: `specificVolume`,
    `interfaceSpecificVolume`, `fractureNormal`, `normalComp`, `tangentialComp`, `normalCompCLM`,
    `tangentialCompCLM`.
  - `\label{matrix_eqns}`, `\label{body_force}`: `fluidDensity`,
    `matrixPermeability`, `fracturePermeability`, `intersectionPermeability`,
    `interfacePermeability`, `darcyFluxField`, `interfaceDarcyFlux`, `upstreamFluidDensity`,
    `poroelasticStressTensor`, `poroelasticStressField`, `matrixPorosity`, `poroelasticBodyForce`,
    `interfaceMassTransferTerm`, `fluidMassBalanceResidual`, `momentumBalanceResidual`.
  - `\label{fracture_contact}`,
    `\label{initial_bc}`: `displacementJump`, `normalDispJump`, `tangentialDispJump`,
    `tangentialSlipIncrement`, `IsInterfaceForceBalanced`, `IsNonpenetrating`, `shearDilationGap`,
    `IsCoulombFriction`, `fractureVolAperture`, `fractureHydAperture`, `intersectionVolAperture`,
    `intersectionHydAperture`, `IsInternalFluxContinuous`, `IsInternalDispContinuous`,
    `IsImmersedTipZeroFlux`.
  - `\label{sec:nonlinear_solvers}`,
    `\label{newton_return_map}`: `normalComplFun`, `frictionBound`, `noContactChar`,
    `tangentialComplFun`, `fullSystemResidual`, `trialNormalTraction`, `trialTangentialTraction`,
    `normalReturnMap`, `tangentialReturnMap`, `contactReturnMap`, `normalReturnMapMax`,
    `tangentialReturnMapMax`, `regNormalComplFun`, `regTangentialComplFun`,
    `regularizedSystemResidual`, `IsGNMStep`, `IsSolverConvergedAt`, `IsIRMStep`, `IsGNMRMStep`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_11508

open InnerProductSpace Matrix
open scoped InnerProductSpace Matrix

private lemma toEuclideanLin_smul_one {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = c • v := by
  ext i
  change ((c • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec v.ofLp) i = (c • v) i
  simp [Matrix.smul_mulVec]

/-! ### 1. Mixed-Dimensional Geometry -/

section MixedGeometry

/-- Specific volume $\mathcal{V}_i = a^{D - d}$ accounting for dimension reduction from ambient
dimension $D$ to subdomain dimension $d$. -/
def specificVolume (D d : ℕ) (a : ℝ) : ℝ := a ^ (D - d)
theorem specificVolume_def (D d : ℕ) (a : ℝ) : specificVolume D d a = a ^ (D - d) := rfl
@[simp, grind =] theorem specificVolume_self (D : ℕ) (a : ℝ) : specificVolume D D a = 1 := by
  rw [specificVolume_def, Nat.sub_self, pow_zero]
/-- Whenever $D \le d$, `specificVolume D d a = 1`. -/
theorem specificVolume_of_le {D d : ℕ} (h : D ≤ d) (a : ℝ) : specificVolume D d a = 1 := by
  rw [specificVolume_def, Nat.sub_eq_zero_of_le h, pow_zero]
/-- For a codimension-one fracture ($d = D - 1$ with $D > 0$), `specificVolume D (D - 1) a = a`. -/
theorem specificVolume_pred {D : ℕ} (hD : 0 < D) (a : ℝ) : specificVolume D (D - 1) a = a := by
  have hexp : D - (D - 1) = 1 := by omega
  rw [specificVolume_def, hexp, pow_one]
/-- For a codimension-two intersection ($d = D - 2$, $D \ge 2$), `specificVolume` equals $a^2$. -/
theorem specificVolume_sub_two {D : ℕ} (hD : 2 ≤ D) (a : ℝ) :
    specificVolume D (D - 2) a = a ^ 2 := by
  have hexp : D - (D - 2) = 2 := by omega
  rw [specificVolume_def, hexp]
@[simp, grind =] theorem specificVolume_zero_dim (D : ℕ) (a : ℝ) :
    specificVolume D 0 a = a ^ D := by rw [specificVolume_def, Nat.sub_zero]
@[simp, grind =] theorem specificVolume_one (D d : ℕ) : specificVolume D d 1 = 1 := by
  rw [specificVolume_def, one_pow]
/-- Strict positivity of `specificVolume D d a` for $a > 0$. -/
theorem specificVolume_pos {D d : ℕ} {a : ℝ} (ha : 0 < a) : 0 < specificVolume D d a :=
  pow_pos ha (D - d)
/-- Nonnegativity of `specificVolume D d a` for $a \ge 0$. -/
theorem specificVolume_nonneg {D d : ℕ} {a : ℝ} (ha : 0 ≤ a) : 0 ≤ specificVolume D d a :=
  pow_nonneg ha (D - d)

/-- Interface specific volume $\mathcal{V}_j = \Pi_j^i \mathcal{V}_i$ obtained by projecting the
subdomain specific volume field via a linear trace/projection operator. -/
def interfaceSpecificVolume {d_i d_j : ℕ} (D : ℕ)
    (Pi_j : (EuclideanSpace ℝ (Fin d_i) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d_j) → ℝ))
    (a : EuclideanSpace ℝ (Fin d_i) → ℝ) : EuclideanSpace ℝ (Fin d_j) → ℝ :=
  Pi_j (fun x ↦ specificVolume D d_i (a x))
theorem interfaceSpecificVolume_def {d_i d_j : ℕ} (D : ℕ)
    (Pi_j : (EuclideanSpace ℝ (Fin d_i) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d_j) → ℝ))
    (a : EuclideanSpace ℝ (Fin d_i) → ℝ) :
    interfaceSpecificVolume D Pi_j a = Pi_j (fun x ↦ specificVolume D d_i (a x)) := rfl
@[simp, grind =] theorem interfaceSpecificVolume_apply {d_i d_j : ℕ} (D : ℕ)
    (Pi_j : (EuclideanSpace ℝ (Fin d_i) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d_j) → ℝ))
    (a : EuclideanSpace ℝ (Fin d_i) → ℝ) (y : EuclideanSpace ℝ (Fin d_j)) :
    interfaceSpecificVolume D Pi_j a y = Pi_j (fun x ↦ specificVolume D d_i (a x)) y := rfl
/-- On the $D$-dimensional rock matrix, the projected specific volume equals $\Pi_j(1)$. -/
theorem interfaceSpecificVolume_self {d_j : ℕ} (D : ℕ)
    (Pi_j : (EuclideanSpace ℝ (Fin D) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d_j) → ℝ))
    (a : EuclideanSpace ℝ (Fin D) → ℝ) : interfaceSpecificVolume D Pi_j a = Pi_j 1 := by
  rw [interfaceSpecificVolume_def]; congr 1; ext x; exact specificVolume_self D (a x)
/-- On a codimension-one fracture ($d_i = D - 1$ with $D > 0$), `interfaceSpecificVolume` coincides
with the projected aperture $\Pi_j a$. -/
theorem interfaceSpecificVolume_pred {D d_j : ℕ} (hD : 0 < D)
    (Pi_j : (EuclideanSpace ℝ (Fin (D - 1)) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d_j) → ℝ))
    (a : EuclideanSpace ℝ (Fin (D - 1)) → ℝ) : interfaceSpecificVolume D Pi_j a = Pi_j a := by
  rw [interfaceSpecificVolume_def]; congr 1; ext x; exact specificVolume_pred hD (a x)

section FractureNormal
variable {D d_h d_j d_l : ℕ}
  (Pi_j : (EuclideanSpace ℝ (Fin d_h) → EuclideanSpace ℝ (Fin D)) →ₗ[ℝ]
    (EuclideanSpace ℝ (Fin d_j) → EuclideanSpace ℝ (Fin D)))
  (Xi_j : (EuclideanSpace ℝ (Fin d_j) → EuclideanSpace ℝ (Fin D)) →ₗ[ℝ]
    (EuclideanSpace ℝ (Fin d_l) → EuclideanSpace ℝ (Fin D)))
  (n_h : EuclideanSpace ℝ (Fin d_h) → EuclideanSpace ℝ (Fin D))

/-- Fracture normal vector field $\bm{n}_l = \Xi_j^l \Pi_j^h \bm{n}_h$ reconstructed on a
lower-dimensional fracture from the outward normal of the higher-dimensional neighbor on side $j$.
-/
def fractureNormal : EuclideanSpace ℝ (Fin d_l) → EuclideanSpace ℝ (Fin D) := Xi_j (Pi_j n_h)
theorem fractureNormal_def : fractureNormal Pi_j Xi_j n_h = Xi_j (Pi_j n_h) := rfl
@[simp, grind =] theorem fractureNormal_apply (x : EuclideanSpace ℝ (Fin d_l)) :
    fractureNormal Pi_j Xi_j n_h x = Xi_j (Pi_j n_h) x := rfl
@[simp, grind =] theorem fractureNormal_zero : fractureNormal Pi_j Xi_j 0 = 0 := by
  rw [fractureNormal_def, map_zero, map_zero]
@[simp, grind =] theorem fractureNormal_neg :
    fractureNormal Pi_j Xi_j (-n_h) = -fractureNormal Pi_j Xi_j n_h := by
  rw [fractureNormal_def, fractureNormal_def, map_neg, map_neg]
end FractureNormal

end MixedGeometry

section NormalTangentialDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar normal component $v_n = \langle v, n \rangle_{\mathbb{R}}$ of a vector $v$ along $n$. -/
def normalComp (n v : E) : ℝ := ⟪v, n⟫_ℝ
theorem normalComp_def (n v : E) : normalComp n v = ⟪v, n⟫_ℝ := rfl
@[simp, grind =] theorem normalComp_zero_right (n : E) : normalComp n 0 = 0 := inner_zero_left n
@[simp, grind =] theorem normalComp_zero_left (v : E) : normalComp 0 v = 0 := inner_zero_right v
@[simp, grind =] theorem normalComp_add (n u v : E) :
    normalComp n (u + v) = normalComp n u + normalComp n v := inner_add_left u v n
@[simp, grind =] theorem normalComp_sub (n u v : E) :
    normalComp n (u - v) = normalComp n u - normalComp n v := inner_sub_left u v n
@[simp, grind =] theorem normalComp_neg (n v : E) :
    normalComp n (-v) = -normalComp n v := inner_neg_left v n
@[simp, grind =] theorem normalComp_neg_normal (n v : E) :
    normalComp (-n) v = -normalComp n v := inner_neg_right v n
@[simp, grind =] theorem normalComp_smul (n : E) (c : ℝ) (v : E) :
    normalComp n (c • v) = c * normalComp n v := real_inner_smul_left v n c
/-- `normalComp n n` equals $\|n\|^2$. -/
theorem normalComp_self_eq_norm_sq (n : E) : normalComp n n = ‖n‖ ^ 2 :=
  real_inner_self_eq_norm_sq n
/-- For a unit normal $\|n\| = 1$, `normalComp n n = 1`. -/
@[simp, grind =] theorem normalComp_self {n : E} (hn : ‖n‖ = 1) : normalComp n n = 1 := by
  rw [normalComp_self_eq_norm_sq, hn, one_pow]
/-- Cauchy–Schwarz bound $|v_n| \le \|v\| \|n\|$. -/
theorem abs_normalComp_le (n v : E) : |normalComp n v| ≤ ‖v‖ * ‖n‖ := abs_real_inner_le_norm v n

/-- Tangential vector component $v_\tau = v - \langle v, n \rangle_{\mathbb{R}} n$. -/
def tangentialComp (n v : E) : E := v - ⟪v, n⟫_ℝ • n
theorem tangentialComp_def (n v : E) : tangentialComp n v = v - ⟪v, n⟫_ℝ • n := rfl
/-- Expresses `tangentialComp n v` in terms of `normalComp n v`. -/
theorem tangentialComp_eq_sub_normalComp_smul (n v : E) :
    tangentialComp n v = v - normalComp n v • n := rfl
@[simp, grind =] theorem tangentialComp_zero_right (n : E) : tangentialComp n 0 = 0 := by
  rw [tangentialComp_def, inner_zero_left, zero_smul, sub_zero]
@[simp, grind =] theorem tangentialComp_zero_left (v : E) : tangentialComp 0 v = v := by
  rw [tangentialComp_def, smul_zero, sub_zero]
@[simp, grind =] theorem tangentialComp_add (n u v : E) :
    tangentialComp n (u + v) = tangentialComp n u + tangentialComp n v := by
  rw [tangentialComp_def, tangentialComp_def, tangentialComp_def, inner_add_left, add_smul]; abel
@[simp, grind =] theorem tangentialComp_sub (n u v : E) :
    tangentialComp n (u - v) = tangentialComp n u - tangentialComp n v := by
  rw [tangentialComp_def, tangentialComp_def, tangentialComp_def, inner_sub_left, sub_smul]; abel
@[simp, grind =] theorem tangentialComp_neg (n v : E) :
    tangentialComp n (-v) = -tangentialComp n v := by
  rw [tangentialComp_def, tangentialComp_def, inner_neg_left, neg_smul]; abel
@[simp, grind =] theorem tangentialComp_neg_normal (n v : E) :
    tangentialComp (-n) v = tangentialComp n v := by
  rw [tangentialComp_def, tangentialComp_def, inner_neg_right, smul_neg, neg_smul, neg_neg]
@[simp, grind =] theorem tangentialComp_smul (n : E) (c : ℝ) (v : E) :
    tangentialComp n (c • v) = c • tangentialComp n v := by
  rw [tangentialComp_def, tangentialComp_def, real_inner_smul_left, mul_smul, smul_sub]
/-- For a unit normal $\|n\| = 1$, the tangential component of $n$ itself vanishes. -/
@[simp, grind =] theorem tangentialComp_self_of_norm_eq_one {n : E} (hn : ‖n‖ = 1) :
    tangentialComp n n = 0 := by
  rw [tangentialComp_eq_sub_normalComp_smul, normalComp_self hn, one_smul, sub_self]
/-- Normal-tangential reconstruction identity $v_n n + v_\tau = v$. -/
@[simp, grind =] theorem normalComp_smul_add_tangentialComp (n v : E) :
    normalComp n v • n + tangentialComp n v = v := add_sub_cancel (normalComp n v • n) v
/-- For a unit normal $\|n\| = 1$, `tangentialComp n v` is orthogonal to `n`. -/
theorem inner_tangentialComp_normal_of_norm_eq_one {n : E} (hn : ‖n‖ = 1) (v : E) :
    ⟪tangentialComp n v, n⟫_ℝ = 0 := by
  rw [tangentialComp_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one, sub_self]
/-- For a unit normal $\|n\| = 1$, the normal component of `tangentialComp n v` vanishes. -/
@[simp, grind =] theorem normalComp_tangentialComp_of_norm_eq_one {n : E} (hn : ‖n‖ = 1) (v : E) :
    normalComp n (tangentialComp n v) = 0 := inner_tangentialComp_normal_of_norm_eq_one hn v
/-- For a unit normal $\|n\| = 1$, `tangentialComp n` is idempotent. -/
@[simp, grind =] theorem tangentialComp_idem_of_norm_eq_one {n : E} (hn : ‖n‖ = 1) (v : E) :
    tangentialComp n (tangentialComp n v) = tangentialComp n v := by
  rw [tangentialComp_eq_sub_normalComp_smul, normalComp_tangentialComp_of_norm_eq_one hn,
    zero_smul, sub_zero]
/-- Any vector orthogonal to $n$ equals its own tangential component. -/
theorem tangentialComp_eq_self_of_inner_eq_zero {n v : E} (h : ⟪v, n⟫_ℝ = 0) :
    tangentialComp n v = v := by rw [tangentialComp_def, h, zero_smul, sub_zero]
/-- Pythagorean decomposition $\|v\|^2 = v_n^2 + \|v_\tau\|^2$ for a unit normal $\|n\| = 1$. -/
theorem norm_sq_eq_normalComp_sq_add_norm_tangentialComp_sq {n : E} (hn : ‖n‖ = 1) (v : E) :
    ‖v‖ ^ 2 = normalComp n v ^ 2 + ‖tangentialComp n v‖ ^ 2 := by
  have horth : ⟪normalComp n v • n, tangentialComp n v⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm (tangentialComp n v) n,
      inner_tangentialComp_normal_of_norm_eq_one hn, mul_zero]
  have hnorm : ‖normalComp n v • n‖ ^ 2 = normalComp n v ^ 2 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  calc
    ‖v‖ ^ 2 = ‖normalComp n v • n + tangentialComp n v‖ ^ 2 := by
      rw [normalComp_smul_add_tangentialComp]
    _ = ‖normalComp n v • n‖ ^ 2 + 2 * ⟪normalComp n v • n, tangentialComp n v⟫_ℝ +
          ‖tangentialComp n v‖ ^ 2 := norm_add_sq_real _ _
    _ = normalComp n v ^ 2 + ‖tangentialComp n v‖ ^ 2 := by rw [horth, hnorm]; ring
/-- Orthogonal projection contraction bound $\|v_\tau\| \le \|v\|$ for a unit normal $\|n\| = 1$. -/
theorem norm_tangentialComp_le {n : E} (hn : ‖n‖ = 1) (v : E) : ‖tangentialComp n v‖ ≤ ‖v‖ := by
  have hsq : ‖tangentialComp n v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_normalComp_sq_add_norm_tangentialComp_sq hn v]
    linarith [sq_nonneg (normalComp n v)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2

/-- Continuous linear map $v \mapsto \langle v, n \rangle_{\mathbb{R}}$ computing `normalComp n`. -/
def normalCompCLM (n : E) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := normalComp n, map_add' := normalComp_add n,
      map_smul' := fun c v ↦ by simp [normalComp_smul] }
    ‖n‖ (fun v ↦ by rw [Real.norm_eq_abs, mul_comm]; exact abs_normalComp_le n v)
@[simp, grind =] theorem normalCompCLM_apply (n v : E) : normalCompCLM n v = normalComp n v := rfl

/-- Continuous linear map $v \mapsto v - \langle v, n \rangle_{\mathbb{R}} n$ computing
`tangentialComp n`. -/
def tangentialCompCLM (n : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (normalCompCLM n).smulRight n
@[simp, grind =] theorem tangentialCompCLM_apply (n v : E) :
    tangentialCompCLM n v = tangentialComp n v := rfl

end NormalTangentialDecomposition

/-! ### 2. Conservation Laws and Constitutive Relations -/

section ConstitutiveAndConservation

/-- Slightly compressible fluid density
$\rho^f(p) = \rho_{\mathrm{ref}}^f \exp(\gamma (p - p_{\mathrm{ref}}))$. -/
def fluidDensity (ρRef γ pRef p : ℝ) : ℝ := ρRef * Real.exp (γ * (p - pRef))
theorem fluidDensity_def (ρRef γ pRef p : ℝ) :
    fluidDensity ρRef γ pRef p = ρRef * Real.exp (γ * (p - pRef)) := rfl
@[simp, grind =] theorem fluidDensity_self (ρRef γ pRef : ℝ) :
    fluidDensity ρRef γ pRef pRef = ρRef := by
  rw [fluidDensity_def, sub_self, mul_zero, Real.exp_zero, mul_one]
@[simp, grind =] theorem fluidDensity_zero_compressibility (ρRef pRef p : ℝ) :
    fluidDensity ρRef 0 pRef p = ρRef := by
  rw [fluidDensity_def, zero_mul, Real.exp_zero, mul_one]
/-- Strict positivity of `fluidDensity` whenever $\rho_{\mathrm{ref}}^f > 0$. -/
theorem fluidDensity_pos {ρRef : ℝ} (hρ : 0 < ρRef) (γ pRef p : ℝ) :
    0 < fluidDensity ρRef γ pRef p := mul_pos hρ (Real.exp_pos _)
/-- Nonnegativity of `fluidDensity` whenever $\rho_{\mathrm{ref}}^f \ge 0$. -/
theorem fluidDensity_nonneg {ρRef : ℝ} (hρ : 0 ≤ ρRef) (γ pRef p : ℝ) :
    0 ≤ fluidDensity ρRef γ pRef p := mul_nonneg hρ (Real.exp_pos _).le
/-- Strict monotonicity of `fluidDensity` in pressure for $\rho_{\mathrm{ref}}^f > 0$, $\gamma > 0$.
-/
theorem strictMono_fluidDensity {ρRef γ : ℝ} (hρ : 0 < ρRef) (hγ : 0 < γ) (pRef : ℝ) :
    StrictMono (fluidDensity ρRef γ pRef) := fun _ _ hp ↦ by
  rw [fluidDensity_def, fluidDensity_def]
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hp _) hγ)) hρ
/-- Exact pressure derivative $\frac{\mathrm{d}\rho^f}{\mathrm{d}p} = \gamma \rho^f(p)$. -/
theorem hasDerivAt_fluidDensity (ρRef γ pRef p : ℝ) :
    HasDerivAt (fluidDensity ρRef γ pRef) (γ * fluidDensity ρRef γ pRef p) p := by
  have hexp : HasDerivAt (fun q ↦ Real.exp (γ * (q - pRef)))
      (Real.exp (γ * (p - pRef)) * (γ * 1)) p :=
    (((hasDerivAt_id p).sub_const pRef).const_mul γ).exp
  have hmul : HasDerivAt (fluidDensity ρRef γ pRef)
      (ρRef * (Real.exp (γ * (p - pRef)) * (γ * 1))) p := hexp.const_mul ρRef
  have hval : ρRef * (Real.exp (γ * (p - pRef)) * (γ * 1)) =
      γ * fluidDensity ρRef γ pRef p := by rw [fluidDensity_def]; ring
  rwa [hval] at hmul

/-- Spatially homogeneous isotropic matrix permeability tensor $\bm{\mathcal{K}} = k I_D$. -/
def matrixPermeability (D : ℕ) (k : ℝ) : Matrix (Fin D) (Fin D) ℝ := k • 1
theorem matrixPermeability_def (D : ℕ) (k : ℝ) :
    matrixPermeability D k = k • (1 : Matrix (Fin D) (Fin D) ℝ) := rfl
@[simp, grind =] theorem matrixPermeability_apply (D : ℕ) (k : ℝ) (i j : Fin D) :
    matrixPermeability D k i j = k * (1 : Matrix (Fin D) (Fin D) ℝ) i j := rfl
@[simp, grind =] theorem matrixPermeability_zero (D : ℕ) : matrixPermeability D 0 = 0 :=
  zero_smul ℝ 1
/-- Symmetry of `matrixPermeability D k`. -/
theorem isSymm_matrixPermeability (D : ℕ) (k : ℝ) : (matrixPermeability D k).IsSymm :=
  isSymm_one.smul k
/-- Quadratic form nonnegativity of `matrixPermeability` for $k \ge 0$. -/
theorem inner_matrixPermeability_nonneg {D : ℕ} {k : ℝ} (hk : 0 ≤ k)
    (v : EuclideanSpace ℝ (Fin D)) : 0 ≤ ⟪(matrixPermeability D k).toEuclideanLin v, v⟫_ℝ := by
  rw [matrixPermeability_def, toEuclideanLin_smul_one, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  exact mul_nonneg hk (sq_nonneg ‖v‖)
/-- Strict positive definiteness of `matrixPermeability` for $k > 0$. -/
theorem inner_matrixPermeability_pos {D : ℕ} {k : ℝ} (hk : 0 < k)
    {v : EuclideanSpace ℝ (Fin D)} (hv : v ≠ 0) :
    0 < ⟪(matrixPermeability D k).toEuclideanLin v, v⟫_ℝ := by
  rw [matrixPermeability_def, toEuclideanLin_smul_one, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  exact mul_pos hk (pow_pos (norm_pos_iff.mpr hv) 2)

/-- Cubic-law tangential fracture permeability tensor
$\bm{\mathcal{K}}_i = (\mathcal{A}_i^2 / 12) I_d$. -/
def fracturePermeability (d : ℕ) (hydAperture : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (hydAperture ^ 2 / 12) • 1
theorem fracturePermeability_def (d : ℕ) (hydAperture : ℝ) :
    fracturePermeability d hydAperture = (hydAperture ^ 2 / 12) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  rfl
@[simp, grind =] theorem fracturePermeability_apply (d : ℕ) (hydAperture : ℝ) (i j : Fin d) :
    fracturePermeability d hydAperture i j =
      (hydAperture ^ 2 / 12) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl
@[simp, grind =] theorem fracturePermeability_zero (d : ℕ) : fracturePermeability d 0 = 0 := by
  rw [fracturePermeability_def]; norm_num
/-- Symmetry of `fracturePermeability d hydAperture`. -/
theorem isSymm_fracturePermeability (d : ℕ) (hydAperture : ℝ) :
    (fracturePermeability d hydAperture).IsSymm := isSymm_one.smul (hydAperture ^ 2 / 12)
/-- Quadratic form nonnegativity of `fracturePermeability`. -/
theorem inner_fracturePermeability_nonneg (d : ℕ) (hydAperture : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪(fracturePermeability d hydAperture).toEuclideanLin v, v⟫_ℝ := by
  rw [fracturePermeability_def, toEuclideanLin_smul_one, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  positivity
/-- Strict positive definiteness of `fracturePermeability` whenever $\mathcal{A} \ne 0$. -/
theorem inner_fracturePermeability_pos {d : ℕ} {hydAperture : ℝ} (hA : hydAperture ≠ 0)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪(fracturePermeability d hydAperture).toEuclideanLin v, v⟫_ℝ := by
  rw [fracturePermeability_def, toEuclideanLin_smul_one, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  exact mul_pos (div_pos (sq_pos_of_ne_zero hA) (by norm_num)) (pow_pos (norm_pos_iff.mpr hv) 2)

/-- Intersection permeability given by the arithmetic average over intersecting fractures. -/
def intersectionPermeability {ι : Type*} (S : Finset ι) (K : ι → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ j ∈ S, K j
theorem intersectionPermeability_def {ι : Type*} (S : Finset ι) (K : ι → ℝ) :
    intersectionPermeability S K = (S.card : ℝ)⁻¹ * ∑ j ∈ S, K j := rfl
@[simp, grind =] theorem intersectionPermeability_empty {ι : Type*} (K : ι → ℝ) :
    intersectionPermeability (∅ : Finset ι) K = 0 := by
  rw [intersectionPermeability_def, Finset.sum_empty, mul_zero]
@[simp, grind =] theorem intersectionPermeability_singleton {ι : Type*} (i : ι) (K : ι → ℝ) :
    intersectionPermeability {i} K = K i := by
  rw [intersectionPermeability_def, Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
    Finset.sum_singleton]
/-- Nonnegativity of `intersectionPermeability` for nonnegative intersecting permeabilities. -/
theorem intersectionPermeability_nonneg {ι : Type*} {S : Finset ι} {K : ι → ℝ}
    (hK : ∀ j ∈ S, 0 ≤ K j) : 0 ≤ intersectionPermeability S K :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S.card)) (Finset.sum_nonneg hK)
/-- Strict positivity of `intersectionPermeability` over a nonempty set of positive permeabilities.
-/
theorem intersectionPermeability_pos {ι : Type*} {S : Finset ι} {K : ι → ℝ} (hS : S.Nonempty)
    (hK : ∀ j ∈ S, 0 < K j) : 0 < intersectionPermeability S K :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hS.card_pos)) (Finset.sum_pos hK hS)

/-- Cubic-law interface normal permeability $\mathcal{K}_j = (\Pi_j^l \mathcal{A}_l)^2 / 12$. -/
def interfacePermeability (hydApertureProj : ℝ) : ℝ := hydApertureProj ^ 2 / 12
theorem interfacePermeability_def (hydApertureProj : ℝ) :
    interfacePermeability hydApertureProj = hydApertureProj ^ 2 / 12 := rfl
@[simp, grind =] theorem interfacePermeability_zero : interfacePermeability 0 = 0 := by
  rw [interfacePermeability_def]; norm_num
@[simp, grind =] theorem interfacePermeability_neg (a : ℝ) :
    interfacePermeability (-a) = interfacePermeability a := by
  rw [interfacePermeability_def, interfacePermeability_def, neg_sq]
/-- `fracturePermeability` equals `interfacePermeability` times the identity matrix. -/
theorem fracturePermeability_eq_interfacePermeability_smul (d : ℕ) (hydAperture : ℝ) :
    fracturePermeability d hydAperture =
      interfacePermeability hydAperture • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl
/-- Nonnegativity of `interfacePermeability`. -/
theorem interfacePermeability_nonneg (a : ℝ) : 0 ≤ interfacePermeability a := by
  rw [interfacePermeability_def]; positivity
/-- Strict positivity of `interfacePermeability` for nonzero projected hydraulic aperture. -/
theorem interfacePermeability_pos {a : ℝ} (ha : a ≠ 0) : 0 < interfacePermeability a :=
  div_pos (sq_pos_of_ne_zero ha) (by norm_num)

/-- Darcy volumetric fluid flux field
$\bm{v}_i(x) = -\eta^{-1} \bm{\mathcal{K}}_i(x) (\nabla p_i(x) - \rho_i^f(x) \bm{g})$. -/
def darcyFluxField {d : ℕ} (η : ℝ) (K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p ρf : EuclideanSpace ℝ (Fin d) → ℝ) (gVec x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(1 / η) • (K x).toEuclideanLin (PaperLib.Analysis.PDE.spatialGrad p x - ρf x • gVec)
theorem darcyFluxField_def {d : ℕ} (η : ℝ)
    (K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p ρf : EuclideanSpace ℝ (Fin d) → ℝ) (gVec x : EuclideanSpace ℝ (Fin d)) :
    darcyFluxField η K p ρf gVec x =
      -(1 / η) • (K x).toEuclideanLin (PaperLib.Analysis.PDE.spatialGrad p x - ρf x • gVec) := rfl
/-- Isotropic zero-gravity specialization of `darcyFluxField` coinciding identically with
`Elasticity.darcyVelocity`. -/
theorem darcyFluxField_matrix_zero_gravity {d : ℕ} (k η : ℝ)
    (p ρf : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    darcyFluxField η (fun _ ↦ matrixPermeability d k) p ρf 0 x =
      Elasticity.darcyVelocity k η p x := by
  rw [darcyFluxField_def, matrixPermeability_def, smul_zero, sub_zero, toEuclideanLin_smul_one,
    smul_smul, Elasticity.darcyVelocity_def, Elasticity.hydraulicMobility_def]
  congr 1; ring

/-- Averaged interface Darcy volumetric flux
$v_j = -(\mathcal{K}_j / \eta) ((2 / \Pi_j^l a_l)(\Pi_j^l p_l - \Pi_j^h p_h) -
\rho_j^f \langle \bm{g}, \Pi_j^h \bm{n}_h \rangle)$. -/
def interfaceDarcyFlux {D : ℕ} (η Kj aLowProj pLowProj pHighProj ρj : ℝ)
    (gVec nHighProj : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -(Kj / η) * ((2 / aLowProj) * (pLowProj - pHighProj) - ρj * ⟪gVec, nHighProj⟫_ℝ)
theorem interfaceDarcyFlux_def {D : ℕ} (η Kj aLowProj pLowProj pHighProj ρj : ℝ)
    (gVec nHighProj : EuclideanSpace ℝ (Fin D)) :
    interfaceDarcyFlux η Kj aLowProj pLowProj pHighProj ρj gVec nHighProj =
      -(Kj / η) * ((2 / aLowProj) * (pLowProj - pHighProj) - ρj * ⟪gVec, nHighProj⟫_ℝ) := rfl
@[simp, grind =] theorem interfaceDarcyFlux_zero_perm {D : ℕ}
    (η aLowProj pLowProj pHighProj ρj : ℝ) (gVec nHighProj : EuclideanSpace ℝ (Fin D)) :
    interfaceDarcyFlux η 0 aLowProj pLowProj pHighProj ρj gVec nHighProj = 0 := by
  rw [interfaceDarcyFlux_def, zero_div, neg_zero, zero_mul]

/-- Upstream-weighted interface fluid density selecting $\Pi_j^h \rho_h^f$ when $v_j > 0$ and
$\Pi_j^l \rho_l^f$ when $v_j \le 0$. -/
def upstreamFluidDensity (vj ρHighProj ρLowProj : ℝ) : ℝ :=
  if 0 < vj then ρHighProj else ρLowProj
theorem upstreamFluidDensity_def (vj ρHighProj ρLowProj : ℝ) :
    upstreamFluidDensity vj ρHighProj ρLowProj = if 0 < vj then ρHighProj else ρLowProj := rfl
@[simp, grind =] theorem upstreamFluidDensity_of_pos {vj : ℝ} (h : 0 < vj)
    (ρHighProj ρLowProj : ℝ) : upstreamFluidDensity vj ρHighProj ρLowProj = ρHighProj := by
  rw [upstreamFluidDensity_def]; split_ifs; rfl
@[simp, grind =] theorem upstreamFluidDensity_of_nonpos {vj : ℝ} (h : vj ≤ 0)
    (ρHighProj ρLowProj : ℝ) : upstreamFluidDensity vj ρHighProj ρLowProj = ρLowProj := by
  rw [upstreamFluidDensity_def]; split_ifs with hv; exacts [absurd hv (not_lt.mpr h), rfl]
@[simp, grind =] theorem upstreamFluidDensity_self (vj ρ : ℝ) :
    upstreamFluidDensity vj ρ ρ = ρ := by rw [upstreamFluidDensity_def]; split_ifs <;> rfl
/-- Strict positivity of `upstreamFluidDensity` when both adjacent densities are positive. -/
theorem upstreamFluidDensity_pos {ρHighProj ρLowProj : ℝ} (vj : ℝ)
    (hH : 0 < ρHighProj) (hL : 0 < ρLowProj) : 0 < upstreamFluidDensity vj ρHighProj ρLowProj := by
  rw [upstreamFluidDensity_def]; split_ifs; exacts [hH, hL]
/-- Nonnegativity of `upstreamFluidDensity` when both adjacent densities are nonnegative. -/
theorem upstreamFluidDensity_nonneg {ρHighProj ρLowProj : ℝ} (vj : ℝ)
    (hH : 0 ≤ ρHighProj) (hL : 0 ≤ ρLowProj) : 0 ≤ upstreamFluidDensity vj ρHighProj ρLowProj := by
  rw [upstreamFluidDensity_def]; split_ifs; exacts [hH, hL]
/-- Lower bound `min ρHighProj ρLowProj ≤ upstreamFluidDensity vj ρHighProj ρLowProj`. -/
theorem min_le_upstreamFluidDensity (vj ρHighProj ρLowProj : ℝ) :
    min ρHighProj ρLowProj ≤ upstreamFluidDensity vj ρHighProj ρLowProj := by
  rw [upstreamFluidDensity_def]; split_ifs; exacts [min_le_left _ _, min_le_right _ _]
/-- Upper bound `upstreamFluidDensity vj ρHighProj ρLowProj ≤ max ρHighProj ρLowProj`. -/
theorem upstreamFluidDensity_le_max (vj ρHighProj ρLowProj : ℝ) :
    upstreamFluidDensity vj ρHighProj ρLowProj ≤ max ρHighProj ρLowProj := by
  rw [upstreamFluidDensity_def]; split_ifs; exacts [le_max_left _ _, le_max_right _ _]

/-- Algebraic extended Hooke–Biot poroelastic total stress tensor
$\bm{\sigma} = G (\nabla \bm{u} + (\nabla \bm{u})^\mathsf{T}) +
\lambda_{\mathrm{Lam\acute{e}}} \mathrm{tr}(\nabla \bm{u}) I_D - \alpha p I_D$. -/
def poroelasticStressTensor {D : ℕ} (G lam α : ℝ)
    (gradU : Matrix (Fin D) (Fin D) ℝ) (p : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  G • (gradU + gradUᵀ) + (lam * gradU.trace) • 1 - (α * p) • 1
theorem poroelasticStressTensor_def {D : ℕ} (G lam α : ℝ)
    (gradU : Matrix (Fin D) (Fin D) ℝ) (p : ℝ) :
    poroelasticStressTensor G lam α gradU p =
      G • (gradU + gradUᵀ) + (lam * gradU.trace) • 1 - (α * p) • 1 := rfl
@[simp, grind =] theorem poroelasticStressTensor_apply {D : ℕ} (G lam α : ℝ)
    (gradU : Matrix (Fin D) (Fin D) ℝ) (p : ℝ) (i j : Fin D) :
    poroelasticStressTensor G lam α gradU p i j =
      G * (gradU i j + gradU j i) + (lam * gradU.trace) * (1 : Matrix (Fin D) (Fin D) ℝ) i j -
        (α * p) * (1 : Matrix (Fin D) (Fin D) ℝ) i j := rfl
/-- Exact bridge from `poroelasticStressTensor` to `Elasticity.biotStress` on infinitesimal strain.
-/
theorem poroelasticStressTensor_eq_biotStress {D : ℕ} (G lam α : ℝ)
    (gradU : Matrix (Fin D) (Fin D) ℝ) (p : ℝ) :
    poroelasticStressTensor G lam α gradU p =
      Elasticity.biotStress lam G α (Matrix.infinitesimalStrain gradU) p := by
  ext i j
  rw [poroelasticStressTensor_apply, Elasticity.biotStress_apply, Elasticity.hookeStress_apply,
    Matrix.infinitesimalStrain_apply, Matrix.trace_infinitesimalStrain]
  ring
/-- Symmetry of `poroelasticStressTensor`. -/
theorem isSymm_poroelasticStressTensor {D : ℕ} (G lam α : ℝ)
    (gradU : Matrix (Fin D) (Fin D) ℝ) (p : ℝ) :
    (poroelasticStressTensor G lam α gradU p).IsSymm := by
  rw [poroelasticStressTensor_eq_biotStress]
  exact Elasticity.isSymm_biotStress (Matrix.isSymm_infinitesimalStrain gradU) p

/-- Spatial poroelastic total stress field evaluated on displacement $u$ and pore pressure $p$. -/
def poroelasticStressField {D : ℕ} (G lam α : ℝ)
    (u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (p : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin D) (Fin D) ℝ :=
  poroelasticStressTensor G lam α (PaperLib.Analysis.PDE.gradMatrix u x) (p x)
theorem poroelasticStressField_def {D : ℕ} (G lam α : ℝ)
    (u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (p : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    poroelasticStressField G lam α u p x =
      poroelasticStressTensor G lam α (PaperLib.Analysis.PDE.gradMatrix u x) (p x) := rfl
/-- Exact equality between `poroelasticStressField` and `Elasticity.biotStressField`. -/
theorem poroelasticStressField_eq_biotStressField {D : ℕ} (G lam α : ℝ)
    (u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (p : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    poroelasticStressField G lam α u p x = Elasticity.biotStressField lam G α u p x := by
  rw [poroelasticStressField_def, poroelasticStressTensor_eq_biotStress,
    Elasticity.biotStressField_def, PaperLib.Analysis.PDE.symmGrad_def]
/-- Symmetry of `poroelasticStressField`. -/
theorem isSymm_poroelasticStressField {D : ℕ} (G lam α : ℝ)
    (u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (p : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    (poroelasticStressField G lam α u p x).IsSymm := by
  rw [poroelasticStressField_eq_biotStressField]
  exact Elasticity.isSymm_biotStressField lam G α u p x

/-- Linear poroelastic matrix porosity constitutive relation
$\phi = \phi_{\mathrm{ref}} + \frac{(\alpha - \phi_{\mathrm{ref}})(1 - \alpha)}{\lambda +
\frac{2}{3} G} (p - p_{\mathrm{ref}}) + \alpha (\nabla \cdot \bm{u})$. -/
def matrixPorosity {D : ℕ} (φRef α lam G pRef : ℝ)
    (u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (p : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  φRef + (α - φRef) * (1 - α) / (lam + (2 / 3 : ℝ) * G) * (p x - pRef) +
    α * PaperLib.Analysis.PDE.spatialDiv u x
theorem matrixPorosity_def {D : ℕ} (φRef α lam G pRef : ℝ)
    (u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (p : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    matrixPorosity φRef α lam G pRef u p x =
      φRef + (α - φRef) * (1 - α) / (lam + (2 / 3 : ℝ) * G) * (p x - pRef) +
        α * PaperLib.Analysis.PDE.spatialDiv u x := rfl
@[simp, grind =] theorem matrixPorosity_ref_zero_disp {D : ℕ} (φRef α lam G pRef : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    matrixPorosity φRef α lam G pRef 0 (fun _ ↦ pRef) x = φRef := by
  rw [matrixPorosity_def, sub_self, mul_zero, add_zero, PaperLib.Analysis.PDE.spatialDiv_apply]
  have hdiv : (∑ i : Fin D, PaperLib.Analysis.PDE.partialDeriv i
      (fun y : EuclideanSpace ℝ (Fin D) ↦
        ((0 : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) y) i) x) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ PaperLib.Analysis.PDE.partialDeriv_zero i x
  rw [hdiv, mul_zero, add_zero]
/-- In the incompressible-grain Biot limit $\alpha = 1$, `matrixPorosity` reduces to
$\phi_{\mathrm{ref}} + \nabla \cdot \bm{u}$. -/
theorem matrixPorosity_biot_one {D : ℕ} (φRef lam G pRef : ℝ)
    (u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (p : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    matrixPorosity φRef 1 lam G pRef u p x = φRef + PaperLib.Analysis.PDE.spatialDiv u x := by
  rw [matrixPorosity_def]; ring

/-- Combined solid–fluid gravitational body force
$\bm{F} = (\phi \rho^f + (1 - \phi) \rho^s) \bm{g}$. -/
def poroelasticBodyForce {D : ℕ} (φ ρf ρs : ℝ)
    (gVec : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (φ * ρf + (1 - φ) * ρs) • gVec
theorem poroelasticBodyForce_def {D : ℕ} (φ ρf ρs : ℝ) (gVec : EuclideanSpace ℝ (Fin D)) :
    poroelasticBodyForce φ ρf ρs gVec = (φ * ρf + (1 - φ) * ρs) • gVec := rfl
@[simp, grind =] theorem poroelasticBodyForce_zero_gravity {D : ℕ} (φ ρf ρs : ℝ) :
    poroelasticBodyForce φ ρf ρs (0 : EuclideanSpace ℝ (Fin D)) = 0 := smul_zero _
@[simp, grind =] theorem poroelasticBodyForce_equal_density {D : ℕ} (φ ρ : ℝ)
    (gVec : EuclideanSpace ℝ (Fin D)) : poroelasticBodyForce φ ρ ρ gVec = ρ • gVec := by
  rw [poroelasticBodyForce_def]; congr 1; ring

/-- Reconstructed interface mass-transfer term $\Xi_j^i(\mathcal{V}_j \rho_j^f v_j)$ entering the
mixed-dimensional fluid mass conservation law. -/
def interfaceMassTransferTerm {d_j d_i : ℕ}
    (Xi_j : (EuclideanSpace ℝ (Fin d_j) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d_i) → ℝ))
    (𝒱j ρj vj : EuclideanSpace ℝ (Fin d_j) → ℝ) : EuclideanSpace ℝ (Fin d_i) → ℝ :=
  Xi_j (fun y ↦ 𝒱j y * ρj y * vj y)
theorem interfaceMassTransferTerm_def {d_j d_i : ℕ}
    (Xi_j : (EuclideanSpace ℝ (Fin d_j) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d_i) → ℝ))
    (𝒱j ρj vj : EuclideanSpace ℝ (Fin d_j) → ℝ) :
    interfaceMassTransferTerm Xi_j 𝒱j ρj vj = Xi_j (fun y ↦ 𝒱j y * ρj y * vj y) := rfl
@[simp, grind =] theorem interfaceMassTransferTerm_apply {d_j d_i : ℕ}
    (Xi_j : (EuclideanSpace ℝ (Fin d_j) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d_i) → ℝ))
    (𝒱j ρj vj : EuclideanSpace ℝ (Fin d_j) → ℝ) (x : EuclideanSpace ℝ (Fin d_i)) :
    interfaceMassTransferTerm Xi_j 𝒱j ρj vj x = Xi_j (fun y ↦ 𝒱j y * ρj y * vj y) x := rfl
@[simp, grind =] theorem interfaceMassTransferTerm_zero_flux {d_j d_i : ℕ}
    (Xi_j : (EuclideanSpace ℝ (Fin d_j) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d_i) → ℝ))
    (𝒱j ρj : EuclideanSpace ℝ (Fin d_j) → ℝ) : interfaceMassTransferTerm Xi_j 𝒱j ρj 0 = 0 := by
  rw [interfaceMassTransferTerm_def]
  have hzero : (fun y ↦ 𝒱j y * ρj y * (0 : EuclideanSpace ℝ (Fin d_j) → ℝ) y) = 0 := by
    ext y; simp
  rw [hzero, map_zero]

/-- Pointwise residual of the mixed-dimensional fluid mass conservation law
$\partial_t(\mathcal{V}_i \rho_i^f \phi_i) + \nabla \cdot (\mathcal{V}_i \rho_i^f \bm{v}_i) -
\sum_{j \in \hat{S}_i} \Xi_j^i(\mathcal{V}_j \rho_j^f v_j) - \psi_i$. -/
def fluidMassBalanceResidual {d : ℕ} {ι : Type*} (S : Finset ι)
    (𝒱 ρf φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Xi : ι → (EuclideanSpace ℝ (Fin d) → ℝ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun τ ↦ 𝒱 τ x * ρf τ x * φ τ x) t +
    PaperLib.Analysis.PDE.spatialDiv (fun y ↦ (𝒱 t y * ρf t y) • v t y) x -
      (∑ j ∈ S, Xi j x) - ψ t x
theorem fluidMassBalanceResidual_def {d : ℕ} {ι : Type*} (S : Finset ι)
    (𝒱 ρf φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Xi : ι → (EuclideanSpace ℝ (Fin d) → ℝ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fluidMassBalanceResidual S 𝒱 ρf φ ψ v Xi t x =
      deriv (fun τ ↦ 𝒱 τ x * ρf τ x * φ τ x) t +
        PaperLib.Analysis.PDE.spatialDiv (fun y ↦ (𝒱 t y * ρf t y) • v t y) x -
        (∑ j ∈ S, Xi j x) - ψ t x := rfl
/-- Zero-residual characterization of the mixed-dimensional fluid mass balance equation. -/
theorem fluidMassBalanceResidual_eq_zero_iff {d : ℕ} {ι : Type*} (S : Finset ι)
    (𝒱 ρf φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Xi : ι → (EuclideanSpace ℝ (Fin d) → ℝ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fluidMassBalanceResidual S 𝒱 ρf φ ψ v Xi t x = 0 ↔
      deriv (fun τ ↦ 𝒱 τ x * ρf τ x * φ τ x) t +
        PaperLib.Analysis.PDE.spatialDiv (fun y ↦ (𝒱 t y * ρf t y) • v t y) x -
        (∑ j ∈ S, Xi j x) = ψ t x := sub_eq_zero
private lemma spatialDiv_fin_zero
    (w : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) (x : EuclideanSpace ℝ (Fin 0)) :
    PaperLib.Analysis.PDE.spatialDiv w x = 0 := by
  rw [PaperLib.Analysis.PDE.spatialDiv_apply]; simp
/-- On zero-dimensional intersection subdomains ($d = 0$), the spatial mass-flux divergence
$\nabla \cdot (\mathcal{V} \rho^f \bm{v})$ vanishes identically. -/
theorem spatialDiv_massFlux_zero_dim (𝒱 ρf : ℝ → EuclideanSpace ℝ (Fin 0) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    PaperLib.Analysis.PDE.spatialDiv (fun y ↦ (𝒱 t y * ρf t y) • v t y) x = 0 :=
  spatialDiv_fin_zero _ x
/-- On zero-dimensional intersection subdomains ($d = 0$), `fluidMassBalanceResidual` reduces to
storage rate minus interface mass transfer and source terms. -/
theorem fluidMassBalanceResidual_zero_dim {ι : Type*} (S : Finset ι)
    (𝒱 ρf φ ψ : ℝ → EuclideanSpace ℝ (Fin 0) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
    (Xi : ι → (EuclideanSpace ℝ (Fin 0) → ℝ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    fluidMassBalanceResidual S 𝒱 ρf φ ψ v Xi t x =
      deriv (fun τ ↦ 𝒱 τ x * ρf τ x * φ τ x) t - (∑ j ∈ S, Xi j x) - ψ t x := by
  rw [fluidMassBalanceResidual_def, spatialDiv_fin_zero, add_zero]
/-- On the $D$-dimensional rock matrix ($\hat{S}_i = \emptyset$, no higher-dimensional neighbors),
the interface transfer sum in `fluidMassBalanceResidual` vanishes identically. -/
@[simp, grind =] theorem fluidMassBalanceResidual_empty {d : ℕ} {ι : Type*}
    (𝒱 ρf φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Xi : ι → (EuclideanSpace ℝ (Fin d) → ℝ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fluidMassBalanceResidual (∅ : Finset ι) 𝒱 ρf φ ψ v Xi t x =
      deriv (fun τ ↦ 𝒱 τ x * ρf τ x * φ τ x) t +
        PaperLib.Analysis.PDE.spatialDiv (fun y ↦ (𝒱 t y * ρf t y) • v t y) x - ψ t x := by
  rw [fluidMassBalanceResidual_def, Finset.sum_empty, sub_zero]

/-- Quasi-static matrix momentum balance residual $-\nabla \cdot \bm{\sigma} - \bm{F}$. -/
def momentumBalanceResidual {D : ℕ} (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  -PaperLib.Analysis.PDE.divMatrix σ x - F x
theorem momentumBalanceResidual_def {D : ℕ}
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (x : EuclideanSpace ℝ (Fin D)) :
    momentumBalanceResidual σ F x = -PaperLib.Analysis.PDE.divMatrix σ x - F x := rfl
@[simp, grind =] theorem momentumBalanceResidual_apply {D : ℕ}
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    momentumBalanceResidual σ F x i = -PaperLib.Analysis.PDE.divMatrix σ x i - F x i := rfl
/-- Zero-residual equivalence $-\nabla \cdot \bm{\sigma}(x) = \bm{F}(x)$ for momentum balance. -/
theorem momentumBalanceResidual_eq_zero_iff {D : ℕ}
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (x : EuclideanSpace ℝ (Fin D)) :
    momentumBalanceResidual σ F x = 0 ↔ -PaperLib.Analysis.PDE.divMatrix σ x = F x := sub_eq_zero

end ConstitutiveAndConservation

/-! ### 3. Fracture Contact Mechanics, Apertures, and Boundary Conditions -/

section FractureContactAndBC

/-- Interface displacement jump $[[\bm{u}]] = \Xi_k^l \bm{u}_k - \Xi_j^l \bm{u}_j$. -/
def displacementJump {E : Type*} [AddCommGroup E] (u_k_ext u_j_ext : E) : E := u_k_ext - u_j_ext
theorem displacementJump_def {E : Type*} [AddCommGroup E] (u_k_ext u_j_ext : E) :
    displacementJump u_k_ext u_j_ext = u_k_ext - u_j_ext := rfl
@[simp, grind =] theorem displacementJump_self {E : Type*} [AddCommGroup E] (u : E) :
    displacementJump u u = 0 := sub_self u
/-- Antisymmetry of `displacementJump` under swapping the two fracture interfaces. -/
theorem displacementJump_swap {E : Type*} [AddCommGroup E] (u_k_ext u_j_ext : E) :
    displacementJump u_j_ext u_k_ext = -displacementJump u_k_ext u_j_ext :=
  (neg_sub u_k_ext u_j_ext).symm

/-- Normal displacement jump $[[\bm{u}]]_n = \langle [[\bm{u}]], \bm{n}_l \rangle_{\mathbb{R}}$. -/
def normalDispJump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n u_k_ext u_j_ext : E) : ℝ := normalComp n (displacementJump u_k_ext u_j_ext)
theorem normalDispJump_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n u_k_ext u_j_ext : E) :
    normalDispJump n u_k_ext u_j_ext = normalComp n (displacementJump u_k_ext u_j_ext) := rfl
@[simp, grind =] theorem normalDispJump_self {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n u : E) : normalDispJump n u u = 0 := by
  rw [normalDispJump_def, displacementJump_self, normalComp_zero_right]

/-- Tangential displacement jump $[[\bm{u}]]_\tau = [[\bm{u}]] - [[\bm{u}]]_n \bm{n}_l$. -/
def tangentialDispJump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n u_k_ext u_j_ext : E) : E := tangentialComp n (displacementJump u_k_ext u_j_ext)
theorem tangentialDispJump_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n u_k_ext u_j_ext : E) :
    tangentialDispJump n u_k_ext u_j_ext = tangentialComp n (displacementJump u_k_ext u_j_ext) :=
  rfl
@[simp, grind =] theorem tangentialDispJump_self {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n u : E) : tangentialDispJump n u u = 0 := by
  rw [tangentialDispJump_def, displacementJump_self, tangentialComp_zero_right]
/-- Normal-tangential reconstruction of the displacement jump across a fracture. -/
@[simp, grind =] theorem normalDispJump_smul_add_tangentialDispJump {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n u_k_ext u_j_ext : E) :
    normalDispJump n u_k_ext u_j_ext • n + tangentialDispJump n u_k_ext u_j_ext =
      displacementJump u_k_ext u_j_ext :=
  normalComp_smul_add_tangentialComp n (displacementJump u_k_ext u_j_ext)

/-- Implicit-Euler time-discretized tangential slip increment
$[[\dot{\bm{u}}]]_\tau = [[\bm{u}]]_\tau - [[\bm{u}]]_\tau^{\mathrm{prev}}$. -/
def tangentialSlipIncrement {E : Type*} [AddCommGroup E] (uJumpTau uJumpTauPrev : E) : E :=
  uJumpTau - uJumpTauPrev
theorem tangentialSlipIncrement_def {E : Type*} [AddCommGroup E] (uJumpTau uJumpTauPrev : E) :
    tangentialSlipIncrement uJumpTau uJumpTauPrev = uJumpTau - uJumpTauPrev := rfl
@[simp, grind =] theorem tangentialSlipIncrement_self {E : Type*} [AddCommGroup E] (uJumpTau : E) :
    tangentialSlipIncrement uJumpTau uJumpTau = 0 := sub_self uJumpTau
@[simp, grind =] theorem tangentialSlipIncrement_zero_right {E : Type*} [AddCommGroup E]
    (uJumpTau : E) : tangentialSlipIncrement uJumpTau 0 = uJumpTau := sub_zero uJumpTau

section InterfaceForceBalance
variable {D : ℕ}
  (lamTractionProjJ lamTractionProjK : EuclideanSpace ℝ (Fin D)) (pLowProjJ pLowProjK : ℝ)
  (nLowProjJ nLowProjK nHighJ nHighK : EuclideanSpace ℝ (Fin D))
  (σHighJ σHighK : Matrix (Fin D) (Fin D) ℝ)

/-- Force balance across the two matrix–fracture interfaces $\Gamma_j$ and $\Gamma_k$:
$\Pi_j^l(\bm{\lambda} - p_l \bm{n}_l) = \Pi_j^h \bm{\sigma}_h \bm{n}_h$ on $\Gamma_j$ and
$\Pi_k^l(\bm{\lambda} - p_l \bm{n}_l) = -\Pi_k^h \bm{\sigma}_h \bm{n}_h$ on $\Gamma_k$. -/
def IsInterfaceForceBalanced : Prop :=
  lamTractionProjJ - pLowProjJ • nLowProjJ = σHighJ.toEuclideanLin nHighJ ∧
    lamTractionProjK - pLowProjK • nLowProjK = -(σHighK.toEuclideanLin nHighK)
theorem isInterfaceForceBalanced_def :
    IsInterfaceForceBalanced lamTractionProjJ lamTractionProjK pLowProjJ pLowProjK
      nLowProjJ nLowProjK nHighJ nHighK σHighJ σHighK =
      (lamTractionProjJ - pLowProjJ • nLowProjJ = σHighJ.toEuclideanLin nHighJ ∧
        lamTractionProjK - pLowProjK • nLowProjK = -(σHighK.toEuclideanLin nHighK)) := rfl
@[simp, grind =] theorem isInterfaceForceBalanced_iff :
    IsInterfaceForceBalanced lamTractionProjJ lamTractionProjK pLowProjJ pLowProjK
      nLowProjJ nLowProjK nHighJ nHighK σHighJ σHighK ↔
      lamTractionProjJ - pLowProjJ • nLowProjJ = σHighJ.toEuclideanLin nHighJ ∧
        lamTractionProjK - pLowProjK • nLowProjK = -(σHighK.toEuclideanLin nHighK) := Iff.rfl
end InterfaceForceBalance

/-- Newton's third law across coinciding fracture walls: when the projected fracture contact
tractions, pressures, and normals agree on $\Gamma_j$ and $\Gamma_k$, the outward matrix wall
tractions sum to zero. -/
theorem IsInterfaceForceBalanced.traction_sum_eq_zero {D : ℕ}
    {lamTractionProjJ lamTractionProjK : EuclideanSpace ℝ (Fin D)} {pLowProjJ pLowProjK : ℝ}
    {nLowProjJ nLowProjK nHighJ nHighK : EuclideanSpace ℝ (Fin D)}
    {σHighJ σHighK : Matrix (Fin D) (Fin D) ℝ}
    (h : IsInterfaceForceBalanced lamTractionProjJ lamTractionProjK pLowProjJ pLowProjK
      nLowProjJ nLowProjK nHighJ nHighK σHighJ σHighK)
    (hlam : lamTractionProjJ = lamTractionProjK) (hp : pLowProjJ = pLowProjK)
    (hn : nLowProjJ = nLowProjK) :
    σHighJ.toEuclideanLin nHighJ + σHighK.toEuclideanLin nHighK = 0 := by
  have heq : σHighJ.toEuclideanLin nHighJ = -(σHighK.toEuclideanLin nHighK) := by
    rw [← h.1, hlam, hp, hn, h.2]
  rw [heq, neg_add_cancel]

/-- When in addition $\bm{n}_k = -\bm{n}_j$, the stress tensors on the two fracture walls exert
equal normal tractions along $\bm{n}_j$. -/
theorem IsInterfaceForceBalanced.traction_sub_eq_zero_of_neg_normal {D : ℕ}
    {lamTractionProjJ lamTractionProjK : EuclideanSpace ℝ (Fin D)} {pLowProjJ pLowProjK : ℝ}
    {nLowProjJ nLowProjK nHighJ nHighK : EuclideanSpace ℝ (Fin D)}
    {σHighJ σHighK : Matrix (Fin D) (Fin D) ℝ}
    (h : IsInterfaceForceBalanced lamTractionProjJ lamTractionProjK pLowProjJ pLowProjK
      nLowProjJ nLowProjK nHighJ nHighK σHighJ σHighK)
    (hlam : lamTractionProjJ = lamTractionProjK) (hp : pLowProjJ = pLowProjK)
    (hn : nLowProjJ = nLowProjK) (hnHigh : nHighK = -nHighJ) :
    σHighJ.toEuclideanLin nHighJ - σHighK.toEuclideanLin nHighJ = 0 := by
  have hsum := h.traction_sum_eq_zero hlam hp hn
  rw [hnHigh, map_neg, ← sub_eq_add_neg] at hsum; exact hsum

/-- Signorini nonpenetration complementarity conditions
$[[\bm{u}]]_n - g \ge 0$, $\lambda_n \le 0$, and $\lambda_n ([[\bm{u}]]_n - g) = 0$. -/
def IsNonpenetrating (d_n gVal lam_n : ℝ) : Prop :=
  0 ≤ d_n - gVal ∧ lam_n ≤ 0 ∧ lam_n * (d_n - gVal) = 0
theorem isNonpenetrating_def (d_n gVal lam_n : ℝ) :
    IsNonpenetrating d_n gVal lam_n = (0 ≤ d_n - gVal ∧ lam_n ≤ 0 ∧ lam_n * (d_n - gVal) = 0) :=
  rfl
@[simp, grind =] theorem isNonpenetrating_iff (d_n gVal lam_n : ℝ) :
    IsNonpenetrating d_n gVal lam_n ↔ 0 ≤ d_n - gVal ∧ lam_n ≤ 0 ∧ lam_n * (d_n - gVal) = 0 :=
  Iff.rfl
/-- Active compressive contact ($\lambda_n < 0$) implies mechanical closure $d_n = g$. -/
theorem IsNonpenetrating.eq_of_neg {d_n gVal lam_n : ℝ}
    (h : IsNonpenetrating d_n gVal lam_n) (hlam : lam_n < 0) : d_n = gVal := by
  rcases mul_eq_zero.mp h.2.2 with h0 | hgap; exacts [absurd h0 hlam.ne, sub_eq_zero.mp hgap]
/-- Mechanically open state ($d_n > g$) implies vanishing normal contact traction $\lambda_n = 0$.
-/
theorem IsNonpenetrating.eq_zero_of_gt {d_n gVal lam_n : ℝ}
    (h : IsNonpenetrating d_n gVal lam_n) (hd : gVal < d_n) : lam_n = 0 := by
  rcases mul_eq_zero.mp h.2.2 with h0 | hgap
  exacts [h0, absurd (sub_eq_zero.mp hgap) hd.ne']

/-- Shear-dilation fracture gap function $g(\bm{u}) = \tan(\psi) \|[[\bm{u}]]_\tau\|$ parameterized
by the dilation angle $\psi$. -/
def shearDilationGap {E : Type*} [SeminormedAddCommGroup E] (ψ : ℝ) (uJumpTau : E) : ℝ :=
  Real.tan ψ * ‖uJumpTau‖
theorem shearDilationGap_def {E : Type*} [SeminormedAddCommGroup E] (ψ : ℝ) (uJumpTau : E) :
    shearDilationGap ψ uJumpTau = Real.tan ψ * ‖uJumpTau‖ := rfl
@[simp, grind =] theorem shearDilationGap_zero {E : Type*} [SeminormedAddCommGroup E] (ψ : ℝ) :
    shearDilationGap ψ (0 : E) = 0 := by rw [shearDilationGap_def, norm_zero, mul_zero]
@[simp, grind =] theorem shearDilationGap_zero_angle {E : Type*} [SeminormedAddCommGroup E]
    (uJumpTau : E) : shearDilationGap 0 uJumpTau = 0 := by
  rw [shearDilationGap_def, Real.tan_zero, zero_mul]
/-- Nonnegativity of `shearDilationGap ψ uJumpTau` for dilation angles $0 \le \psi < \pi / 2$. -/
theorem shearDilationGap_nonneg {E : Type*} [SeminormedAddCommGroup E] {ψ : ℝ}
    (hψ₀ : 0 ≤ ψ) (hψ₁ : ψ < Real.pi / 2) (uJumpTau : E) : 0 ≤ shearDilationGap ψ uJumpTau := by
  rw [shearDilationGap_def, Real.tan_eq_sin_div_cos]
  have hsin : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ₀ (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ₁⟩
  exact mul_nonneg (div_nonneg hsin hcos.le) (norm_nonneg uJumpTau)
/-- Strict positivity of `shearDilationGap ψ uJumpTau` for $0 < \psi < \pi / 2$ and nonzero
tangential displacement jump. -/
theorem shearDilationGap_pos {E : Type*} [NormedAddCommGroup E] {ψ : ℝ} {uJumpTau : E}
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) (hu : uJumpTau ≠ 0) :
    0 < shearDilationGap ψ uJumpTau := by
  rw [shearDilationGap_def, Real.tan_eq_sin_div_cos]
  have hsin : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ₁⟩
  exact mul_pos (div_pos hsin hcos) (norm_pos_iff.mpr hu)

/-- Coulomb friction law governing tangential contact traction $\bm{\lambda}_\tau$ and tangential
slip rate/increment $\bm{v}_\tau$ under friction coefficient $\mu$ and normal traction
$\lambda_n$. -/
def IsCoulombFriction {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ lam_n : ℝ) (lam_tau v_tau : E) : Prop :=
  (lam_n = 0 → lam_tau = 0) ∧
    (lam_n ≠ 0 → ‖lam_tau‖ ≤ -μ * lam_n ∧ (‖lam_tau‖ < -μ * lam_n → v_tau = 0) ∧
      (‖lam_tau‖ = -μ * lam_n → ∃ ζ : ℝ, 0 ≤ ζ ∧ v_tau = ζ • lam_tau))
theorem isCoulombFriction_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ lam_n : ℝ) (lam_tau v_tau : E) :
    IsCoulombFriction μ lam_n lam_tau v_tau =
      ((lam_n = 0 → lam_tau = 0) ∧
        (lam_n ≠ 0 → ‖lam_tau‖ ≤ -μ * lam_n ∧ (‖lam_tau‖ < -μ * lam_n → v_tau = 0) ∧
          (‖lam_tau‖ = -μ * lam_n → ∃ ζ : ℝ, 0 ≤ ζ ∧ v_tau = ζ • lam_tau))) := rfl
theorem isCoulombFriction_iff {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ lam_n : ℝ) (lam_tau v_tau : E) :
    IsCoulombFriction μ lam_n lam_tau v_tau ↔
      (lam_n = 0 → lam_tau = 0) ∧
        (lam_n ≠ 0 → ‖lam_tau‖ ≤ -μ * lam_n ∧ (‖lam_tau‖ < -μ * lam_n → v_tau = 0) ∧
          (‖lam_tau‖ = -μ * lam_n → ∃ ζ : ℝ, 0 ≤ ζ ∧ v_tau = ζ • lam_tau)) := Iff.rfl
@[simp, grind =] theorem isCoulombFriction_zero_normal_iff {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (μ : ℝ) (lam_tau v_tau : E) :
    IsCoulombFriction μ 0 lam_tau v_tau ↔ lam_tau = 0 := by
  rw [isCoulombFriction_iff]
  exact ⟨fun h ↦ h.1 rfl, fun h ↦ ⟨fun _ ↦ h, fun hne ↦ absurd rfl hne⟩⟩
/-- Every state satisfying `IsCoulombFriction` obeys the Coulomb cone bound
$\|\bm{\lambda}_\tau\| \le -\mu \lambda_n$. -/
theorem norm_le_of_isCoulombFriction {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {μ lam_n : ℝ} {lam_tau v_tau : E} (h : IsCoulombFriction μ lam_n lam_tau v_tau) :
    ‖lam_tau‖ ≤ -μ * lam_n := by
  by_cases h0 : lam_n = 0
  · rw [h.1 h0, h0, norm_zero, mul_zero]
  · exact (h.2 h0).1
/-- Non-negative frictional dissipation $\langle \bm{\lambda}_\tau, \bm{v}_\tau \rangle \ge 0$ for
every state satisfying `IsCoulombFriction`. -/
theorem inner_nonneg_of_isCoulombFriction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ lam_n : ℝ} {lam_tau v_tau : E}
    (h : IsCoulombFriction μ lam_n lam_tau v_tau) : 0 ≤ ⟪lam_tau, v_tau⟫_ℝ := by
  by_cases h0 : lam_n = 0
  · rw [h.1 h0, inner_zero_left]
  · obtain ⟨hle, hstick, hslip⟩ := h.2 h0
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [hstick hlt, inner_zero_right]
    · obtain ⟨ζ, hζ, rfl⟩ := hslip heq
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_nonneg hζ (sq_nonneg ‖lam_tau‖)

/-- Fracture volumetric aperture $a_i = a_{\mathrm{ref}} + [[\bm{u}]]_n$. -/
def fractureVolAperture (aRef d_n : ℝ) : ℝ := aRef + d_n
theorem fractureVolAperture_def (aRef d_n : ℝ) : fractureVolAperture aRef d_n = aRef + d_n := rfl
@[simp, grind =] theorem fractureVolAperture_zero_jump (aRef : ℝ) :
    fractureVolAperture aRef 0 = aRef := add_zero aRef
/-- Under nonpenetration with $a_{\mathrm{ref}} > 0$ and $g \ge 0$, the fracture volumetric aperture
is strictly positive. -/
theorem fractureVolAperture_pos_of_isNonpenetrating {aRef d_n gVal lam_n : ℝ}
    (ha : 0 < aRef) (hg : 0 ≤ gVal) (h : IsNonpenetrating d_n gVal lam_n) :
    0 < fractureVolAperture aRef d_n := by rw [fractureVolAperture_def]; linarith [h.1]

/-- Fracture hydraulic aperture $\mathcal{A}_i = \mathcal{A}_{\mathrm{ref}} + [[\bm{u}]]_n$. -/
def fractureHydAperture (ARef d_n : ℝ) : ℝ := ARef + d_n
theorem fractureHydAperture_def (ARef d_n : ℝ) : fractureHydAperture ARef d_n = ARef + d_n := rfl
@[simp, grind =] theorem fractureHydAperture_zero_jump (ARef : ℝ) :
    fractureHydAperture ARef 0 = ARef := add_zero ARef
/-- Under nonpenetration with $\mathcal{A}_{\mathrm{ref}} > 0$ and $g \ge 0$, the fracture hydraulic
aperture is strictly positive. -/
theorem fractureHydAperture_pos_of_isNonpenetrating {ARef d_n gVal lam_n : ℝ}
    (hA : 0 < ARef) (hg : 0 ≤ gVal) (h : IsNonpenetrating d_n gVal lam_n) :
    0 < fractureHydAperture ARef d_n := by rw [fractureHydAperture_def]; linarith [h.1]

/-- Intersection volumetric aperture given by the average volumetric aperture of intersecting
fractures. -/
def intersectionVolAperture {ι : Type*} (S : Finset ι) (aHigh : ι → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ j ∈ S, aHigh j
theorem intersectionVolAperture_def {ι : Type*} (S : Finset ι) (aHigh : ι → ℝ) :
    intersectionVolAperture S aHigh = (S.card : ℝ)⁻¹ * ∑ j ∈ S, aHigh j := rfl
@[simp, grind =] theorem intersectionVolAperture_empty {ι : Type*} (aHigh : ι → ℝ) :
    intersectionVolAperture (∅ : Finset ι) aHigh = 0 := by
  rw [intersectionVolAperture_def, Finset.sum_empty, mul_zero]
/-- Strict positivity of `intersectionVolAperture` over a nonempty set of positive apertures. -/
theorem intersectionVolAperture_pos {ι : Type*} {S : Finset ι} {aHigh : ι → ℝ}
    (hS : S.Nonempty) (ha : ∀ j ∈ S, 0 < aHigh j) : 0 < intersectionVolAperture S aHigh :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hS.card_pos)) (Finset.sum_pos ha hS)

/-- Intersection hydraulic aperture given by the average hydraulic aperture of intersecting
fractures. -/
def intersectionHydAperture {ι : Type*} (S : Finset ι) (AHigh : ι → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ j ∈ S, AHigh j
theorem intersectionHydAperture_def {ι : Type*} (S : Finset ι) (AHigh : ι → ℝ) :
    intersectionHydAperture S AHigh = (S.card : ℝ)⁻¹ * ∑ j ∈ S, AHigh j := rfl
@[simp, grind =] theorem intersectionHydAperture_empty {ι : Type*} (AHigh : ι → ℝ) :
    intersectionHydAperture (∅ : Finset ι) AHigh = 0 := by
  rw [intersectionHydAperture_def, Finset.sum_empty, mul_zero]
/-- Strict positivity of `intersectionHydAperture` over a nonempty set of positive apertures. -/
theorem intersectionHydAperture_pos {ι : Type*} {S : Finset ι} {AHigh : ι → ℝ}
    (hS : S.Nonempty) (hA : ∀ j ∈ S, 0 < AHigh j) : 0 < intersectionHydAperture S AHigh :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hS.card_pos)) (Finset.sum_pos hA hS)

/-- Internal boundary continuity of normal fluid mass flux
$\mathcal{V}_i \rho_i^f \langle \bm{v}_i, \bm{n}_i \rangle = \Xi_j^i(\mathcal{V}_j \rho_j^f v_j)$.
-/
def IsInternalFluxContinuous {d : ℕ} (𝒱i ρi : ℝ) (vi ni : EuclideanSpace ℝ (Fin d))
    (fluxExtJ : ℝ) : Prop := 𝒱i * ρi * ⟪vi, ni⟫_ℝ = fluxExtJ
theorem isInternalFluxContinuous_def {d : ℕ} (𝒱i ρi : ℝ) (vi ni : EuclideanSpace ℝ (Fin d))
    (fluxExtJ : ℝ) :
    IsInternalFluxContinuous 𝒱i ρi vi ni fluxExtJ = (𝒱i * ρi * ⟪vi, ni⟫_ℝ = fluxExtJ) := rfl
@[simp, grind =] theorem isInternalFluxContinuous_iff {d : ℕ} (𝒱i ρi : ℝ)
    (vi ni : EuclideanSpace ℝ (Fin d)) (fluxExtJ : ℝ) :
    IsInternalFluxContinuous 𝒱i ρi vi ni fluxExtJ ↔ 𝒱i * ρi * ⟪vi, ni⟫_ℝ = fluxExtJ := Iff.rfl

/-- Internal boundary continuity of displacement $\bm{u}_i = \Xi_j^i \bm{u}_j$. -/
def IsInternalDispContinuous {D : ℕ} (ui ujExt : EuclideanSpace ℝ (Fin D)) : Prop := ui = ujExt
theorem isInternalDispContinuous_def {D : ℕ} (ui ujExt : EuclideanSpace ℝ (Fin D)) :
    IsInternalDispContinuous ui ujExt = (ui = ujExt) := rfl
@[simp, grind =] theorem isInternalDispContinuous_iff {D : ℕ}
    (ui ujExt : EuclideanSpace ℝ (Fin D)) : IsInternalDispContinuous ui ujExt ↔ ui = ujExt :=
  Iff.rfl

/-- Zero normal fluid mass-flux condition $\mathcal{V}_i \rho_i^f \langle \bm{v}_i, \bm{n}_i \rangle
= 0$ at an immersed fracture tip. -/
def IsImmersedTipZeroFlux {d : ℕ} (𝒱i ρi : ℝ) (vi ni : EuclideanSpace ℝ (Fin d)) : Prop :=
  𝒱i * ρi * ⟪vi, ni⟫_ℝ = 0
theorem isImmersedTipZeroFlux_def {d : ℕ} (𝒱i ρi : ℝ) (vi ni : EuclideanSpace ℝ (Fin d)) :
    IsImmersedTipZeroFlux 𝒱i ρi vi ni = (𝒱i * ρi * ⟪vi, ni⟫_ℝ = 0) := rfl
@[simp, grind =] theorem isImmersedTipZeroFlux_iff {d : ℕ} (𝒱i ρi : ℝ)
    (vi ni : EuclideanSpace ℝ (Fin d)) :
    IsImmersedTipZeroFlux 𝒱i ρi vi ni ↔ 𝒱i * ρi * ⟪vi, ni⟫_ℝ = 0 := Iff.rfl

end FractureContactAndBC

/-! ### 4. Complementarity Functions, Return Maps, Regularized Systems, and Solver Steps -/

section AugmentedLagrangianSolvers

/-- Hüeber normal complementarity function
$\mathcal{C}_n = \lambda_n + \max(0, -\lambda_n - c(d_n - g))$. -/
def normalComplFun (c d_n gVal lam_n : ℝ) : ℝ := lam_n + max 0 (-lam_n - c * (d_n - gVal))
theorem normalComplFun_def (c d_n gVal lam_n : ℝ) :
    normalComplFun c d_n gVal lam_n = lam_n + max 0 (-lam_n - c * (d_n - gVal)) := rfl
@[simp, grind =] theorem normalComplFun_zero_all (c : ℝ) : normalComplFun c 0 0 0 = 0 := by
  rw [normalComplFun_def]; simp

/-- Coulomb friction bound $b = -\mu \lambda_n$. -/
def frictionBound (μ lam_n : ℝ) : ℝ := -μ * lam_n
theorem frictionBound_def (μ lam_n : ℝ) : frictionBound μ lam_n = -μ * lam_n := rfl
@[simp, grind =] theorem frictionBound_zero_right (μ : ℝ) : frictionBound μ 0 = 0 := by
  rw [frictionBound_def, mul_zero]
@[simp, grind =] theorem frictionBound_zero_left (lam_n : ℝ) : frictionBound 0 lam_n = 0 := by
  rw [frictionBound_def, neg_zero, zero_mul]
/-- Nonnegativity of `frictionBound μ lam_n` for $\mu \ge 0$ and $\lambda_n \le 0$. -/
theorem frictionBound_nonneg {μ lam_n : ℝ} (hμ : 0 ≤ μ) (hlam : lam_n ≤ 0) :
    0 ≤ frictionBound μ lam_n := by rw [frictionBound_def]; nlinarith
/-- Strict positivity of `frictionBound μ lam_n` for $\mu > 0$ and $\lambda_n < 0$. -/
theorem frictionBound_pos {μ lam_n : ℝ} (hμ : 0 < μ) (hlam : lam_n < 0) :
    0 < frictionBound μ lam_n := by rw [frictionBound_def]; nlinarith

/-- Characteristic indicator $\chi(b)$ equal to $1$ when $|b| \le 0$ ($b = 0$) and $0$ when
$|b| > 0$. -/
def noContactChar (b : ℝ) : ℝ := if |b| ≤ 0 then 1 else 0
theorem noContactChar_def (b : ℝ) : noContactChar b = if |b| ≤ 0 then 1 else 0 := rfl
/-- Characterization of `noContactChar` via equality with $0$. -/
theorem noContactChar_eq_ite_eq_zero (b : ℝ) : noContactChar b = if b = 0 then 1 else 0 := by
  rw [noContactChar_def]; simp [abs_nonpos_iff]
@[simp, grind =] theorem noContactChar_zero : noContactChar 0 = 1 := by
  rw [noContactChar_eq_ite_eq_zero]; simp
@[simp, grind =] theorem noContactChar_of_ne_zero {b : ℝ} (hb : b ≠ 0) : noContactChar b = 0 := by
  rw [noContactChar_eq_ite_eq_zero]; split_ifs with h; exacts [absurd h hb, rfl]
/-- For strictly positive friction bound $b > 0$, `noContactChar b = 0`. -/
theorem noContactChar_of_pos {b : ℝ} (hb : 0 < b) : noContactChar b = 0 :=
  noContactChar_of_ne_zero hb.ne'

/-- Hüeber tangential complementarity function
$\mathcal{C}_\tau = \chi \bm{\lambda}_\tau + (1 - \chi)[b(\bm{\lambda}_\tau + c \bm{v}_\tau) -
\max(b, \|\bm{\lambda}_\tau + c \bm{v}_\tau\|) \bm{\lambda}_\tau]$. -/
def tangentialComplFun {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ c lam_n : ℝ) (lam_tau v_tau : E) : E :=
  let b := frictionBound μ lam_n
  let χ := noContactChar b
  χ • lam_tau + (1 - χ) • (b • (lam_tau + c • v_tau) - max b ‖lam_tau + c • v_tau‖ • lam_tau)
theorem tangentialComplFun_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ c lam_n : ℝ) (lam_tau v_tau : E) :
    tangentialComplFun μ c lam_n lam_tau v_tau =
      let b := frictionBound μ lam_n
      let χ := noContactChar b
      χ • lam_tau +
        (1 - χ) • (b • (lam_tau + c • v_tau) - max b ‖lam_tau + c • v_tau‖ • lam_tau) := rfl
/-- When the friction bound vanishes ($b = 0$), `tangentialComplFun` reduces to $\bm{\lambda}_\tau$.
-/
theorem tangentialComplFun_of_frictionBound_eq_zero {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {μ lam_n : ℝ} (hb : frictionBound μ lam_n = 0)
    (c : ℝ) (lam_tau v_tau : E) : tangentialComplFun μ c lam_n lam_tau v_tau = lam_tau := by
  rw [tangentialComplFun_def]; simp [hb]
@[simp, grind =] theorem tangentialComplFun_zero_normal {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (μ c : ℝ) (lam_tau v_tau : E) :
    tangentialComplFun μ c 0 lam_tau v_tau = lam_tau :=
  tangentialComplFun_of_frictionBound_eq_zero (frictionBound_zero_right μ) c lam_tau v_tau
/-- When $b \ne 0$, `tangentialComplFun` reduces to its active frictional branch. -/
theorem tangentialComplFun_of_frictionBound_ne_zero {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {μ lam_n : ℝ} (hb : frictionBound μ lam_n ≠ 0)
    (c : ℝ) (lam_tau v_tau : E) :
    tangentialComplFun μ c lam_n lam_tau v_tau =
      frictionBound μ lam_n • (lam_tau + c • v_tau) -
        max (frictionBound μ lam_n) ‖lam_tau + c • v_tau‖ • lam_tau := by
  rw [tangentialComplFun_def]; simp [noContactChar_of_ne_zero hb]
@[simp, grind =] theorem tangentialComplFun_zero_traction_slip {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (μ c lam_n : ℝ) :
    tangentialComplFun μ c lam_n (0 : E) (0 : E) = 0 := by rw [tangentialComplFun_def]; simp

section FullSystemResidual
variable {X GOut E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
  (G : X → GOut) (d_n gVal lam_n : X → ℝ) (lam_tau v_tau : X → E) (μ c : ℝ) (x : X)

/-- Full semi-discrete residual map $F(x) = (G(x), \mathcal{C}_n(x), \mathcal{C}_\tau(x))$
assembling bulk/interface conservation laws with normal and tangential contact complementarity. -/
def fullSystemResidual : GOut × ℝ × E :=
  (G x, normalComplFun c (d_n x) (gVal x) (lam_n x),
    tangentialComplFun μ c (lam_n x) (lam_tau x) (v_tau x))
theorem fullSystemResidual_def :
    fullSystemResidual G d_n gVal lam_n lam_tau v_tau μ c x =
      (G x, normalComplFun c (d_n x) (gVal x) (lam_n x),
        tangentialComplFun μ c (lam_n x) (lam_tau x) (v_tau x)) := rfl
@[simp, grind =] theorem fullSystemResidual_fst :
    (fullSystemResidual G d_n gVal lam_n lam_tau v_tau μ c x).1 = G x := rfl
@[simp, grind =] theorem fullSystemResidual_snd_fst :
    (fullSystemResidual G d_n gVal lam_n lam_tau v_tau μ c x).2.1 =
      normalComplFun c (d_n x) (gVal x) (lam_n x) := rfl
@[simp, grind =] theorem fullSystemResidual_snd_snd :
    (fullSystemResidual G d_n gVal lam_n lam_tau v_tau μ c x).2.2 =
      tangentialComplFun μ c (lam_n x) (lam_tau x) (v_tau x) := rfl
end FullSystemResidual

/-- Componentwise zero-residual characterization of `fullSystemResidual`. -/
theorem fullSystemResidual_eq_zero_iff {X GOut E : Type*} [Zero GOut]
    [SeminormedAddCommGroup E] [Module ℝ E]
    (G : X → GOut) (d_n gVal lam_n : X → ℝ) (lam_tau v_tau : X → E) (μ c : ℝ) (x : X) :
    fullSystemResidual G d_n gVal lam_n lam_tau v_tau μ c x = 0 ↔
      G x = 0 ∧ normalComplFun c (d_n x) (gVal x) (lam_n x) = 0 ∧
        tangentialComplFun μ c (lam_n x) (lam_tau x) (v_tau x) = 0 := by
  simp [fullSystemResidual_def, Prod.ext_iff]

/-- Augmented Lagrangian trial normal contact traction
$\lambda_n^{\mathrm{trial}} = \lambda_n^{(k)} + c^{(k)} (d_n - g)$. -/
def trialNormalTraction (c d_n gVal lam_n_prev : ℝ) : ℝ := lam_n_prev + c * (d_n - gVal)
theorem trialNormalTraction_def (c d_n gVal lam_n_prev : ℝ) :
    trialNormalTraction c d_n gVal lam_n_prev = lam_n_prev + c * (d_n - gVal) := rfl
@[simp, grind =] theorem trialNormalTraction_zero_aug (d_n gVal lam_n_prev : ℝ) :
    trialNormalTraction 0 d_n gVal lam_n_prev = lam_n_prev := by
  rw [trialNormalTraction_def, zero_mul, add_zero]
@[simp, grind =] theorem trialNormalTraction_eq_gap (c gVal lam_n_prev : ℝ) :
    trialNormalTraction c gVal gVal lam_n_prev = lam_n_prev := by
  rw [trialNormalTraction_def, sub_self, mul_zero, add_zero]

/-- Augmented Lagrangian trial tangential contact traction
$\bm{\lambda}_\tau^{\mathrm{trial}} = \bm{\lambda}_\tau^{(k)} + c^{(k)} \bm{v}_\tau$. -/
def trialTangentialTraction {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (lam_tau_prev v_tau : E) : E := lam_tau_prev + c • v_tau
theorem trialTangentialTraction_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (lam_tau_prev v_tau : E) :
    trialTangentialTraction c lam_tau_prev v_tau = lam_tau_prev + c • v_tau := rfl
@[simp, grind =] theorem trialTangentialTraction_zero_aug {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam_tau_prev v_tau : E) : trialTangentialTraction 0 lam_tau_prev v_tau = lam_tau_prev := by
  rw [trialTangentialTraction_def, zero_smul, add_zero]
@[simp, grind =] theorem trialTangentialTraction_zero_slip {E : Type*}
    [AddCommGroup E] [Module ℝ E] (c : ℝ) (lam_tau_prev : E) :
    trialTangentialTraction c lam_tau_prev 0 = lam_tau_prev := by
  rw [trialTangentialTraction_def, smul_zero, add_zero]

/-- Simo–Laursen normal return map projecting $\lambda_n^{\mathrm{trial}}$ onto $(-\infty, 0]$. -/
def normalReturnMap (lam_n_trial : ℝ) : ℝ := if lam_n_trial ≤ 0 then lam_n_trial else 0
theorem normalReturnMap_def (lam_n_trial : ℝ) :
    normalReturnMap lam_n_trial = if lam_n_trial ≤ 0 then lam_n_trial else 0 := rfl
@[simp, grind =] theorem normalReturnMap_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    normalReturnMap x = x := by rw [normalReturnMap_def]; split_ifs; rfl
@[simp, grind =] theorem normalReturnMap_of_pos {x : ℝ} (hx : 0 < x) :
    normalReturnMap x = 0 := by
  rw [normalReturnMap_def]; split_ifs with h; exacts [absurd hx (not_lt.mpr h), rfl]
/-- `normalReturnMap` always produces a nonpositive normal contact traction. -/
theorem normalReturnMap_nonpos (x : ℝ) : normalReturnMap x ≤ 0 := by
  rw [normalReturnMap_def]; split_ifs with h; exacts [h, le_rfl]
/-- `normalReturnMap` coincides with $\min(\lambda_n^{\mathrm{trial}}, 0)$. -/
theorem normalReturnMap_eq_min_zero (x : ℝ) : normalReturnMap x = min x 0 := by
  rw [normalReturnMap_def]; split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm
@[simp, grind =] theorem normalReturnMap_idem (x : ℝ) :
    normalReturnMap (normalReturnMap x) = normalReturnMap x :=
  normalReturnMap_of_nonpos (normalReturnMap_nonpos x)

/-- Simo–Laursen tangential return map radially projecting $\bm{\lambda}_\tau^{\mathrm{trial}}$
onto the closed ball of radius $b$. -/
def tangentialReturnMap {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (b : ℝ) (lam_tau_trial : E) : E :=
  if ‖lam_tau_trial‖ ≤ b then lam_tau_trial else (b / ‖lam_tau_trial‖) • lam_tau_trial
theorem tangentialReturnMap_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (b : ℝ) (lam_tau_trial : E) :
    tangentialReturnMap b lam_tau_trial =
      if ‖lam_tau_trial‖ ≤ b then lam_tau_trial else (b / ‖lam_tau_trial‖) • lam_tau_trial := rfl
@[simp, grind =] theorem tangentialReturnMap_of_norm_le {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {b : ℝ} {v : E} (h : ‖v‖ ≤ b) :
    tangentialReturnMap b v = v := by rw [tangentialReturnMap_def]; split_ifs; rfl
/-- Outside the closed ball of radius $b$, `tangentialReturnMap` scales $v$ radially to norm $b$. -/
theorem tangentialReturnMap_of_lt_norm {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {b : ℝ} {v : E} (h : b < ‖v‖) : tangentialReturnMap b v = (b / ‖v‖) • v := by
  rw [tangentialReturnMap_def]; split_ifs with hle; exacts [absurd h (not_lt.mpr hle), rfl]
@[simp, grind =] theorem tangentialReturnMap_zero_right {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (b : ℝ) :
    tangentialReturnMap b (0 : E) = 0 := by
  rw [tangentialReturnMap_def]; split_ifs <;> simp
@[simp, grind =] theorem tangentialReturnMap_zero_bound {E : Type*}
    [NormedAddCommGroup E] [Module ℝ E] (v : E) : tangentialReturnMap 0 v = 0 := by
  rw [tangentialReturnMap_def]; split_ifs with h; exacts [norm_le_zero_iff.mp h, by simp]
/-- For $b \ge 0$, `tangentialReturnMap b v` has norm at most $b$. -/
theorem norm_tangentialReturnMap_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} (hb : 0 ≤ b) (v : E) : ‖tangentialReturnMap b v‖ ≤ b := by
  rw [tangentialReturnMap_def]; split_ifs with h
  · exact h
  · have hv : 0 < ‖v‖ := lt_of_le_of_lt hb (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb hv.le), div_mul_cancel₀ b hv.ne']
@[simp, grind =] theorem tangentialReturnMap_idem {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ} (hb : 0 ≤ b) (v : E) :
    tangentialReturnMap b (tangentialReturnMap b v) = tangentialReturnMap b v :=
  tangentialReturnMap_of_norm_le (norm_tangentialReturnMap_le hb v)

/-- Coupled Simo–Laursen frictional contact return map updating normal traction first and then
projecting tangential traction onto the updated Coulomb disk of radius
$-\mu \lambda_n^{\mathrm{next}}$. -/
def contactReturnMap {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ : ℝ) (lam_trial : ℝ × E) : ℝ × E :=
  let lam_n_next := normalReturnMap lam_trial.1
  (lam_n_next, tangentialReturnMap (frictionBound μ lam_n_next) lam_trial.2)
theorem contactReturnMap_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ : ℝ) (lam_trial : ℝ × E) :
    contactReturnMap μ lam_trial =
      (normalReturnMap lam_trial.1,
        tangentialReturnMap (frictionBound μ (normalReturnMap lam_trial.1)) lam_trial.2) := rfl
@[simp, grind =] theorem contactReturnMap_fst {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ : ℝ) (lam_trial : ℝ × E) : (contactReturnMap μ lam_trial).1 = normalReturnMap lam_trial.1 :=
  rfl
@[simp, grind =] theorem contactReturnMap_snd {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ : ℝ) (lam_trial : ℝ × E) :
    (contactReturnMap μ lam_trial).2 =
      tangentialReturnMap (frictionBound μ (normalReturnMap lam_trial.1)) lam_trial.2 := rfl
/-- Idempotence of `contactReturnMap` for $\mu \ge 0$. -/
@[simp, grind =] theorem contactReturnMap_idem {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 ≤ μ) (lam_trial : ℝ × E) :
    contactReturnMap μ (contactReturnMap μ lam_trial) = contactReturnMap μ lam_trial := by
  ext
  · exact normalReturnMap_idem lam_trial.1
  · simp only [contactReturnMap_snd, contactReturnMap_fst, normalReturnMap_idem]
    exact tangentialReturnMap_idem
      (frictionBound_nonneg hμ (normalReturnMap_nonpos lam_trial.1)) lam_trial.2

/-- Max-function reformulation $-\max(0, -\lambda_n^{\mathrm{trial}})$ of the normal return map. -/
def normalReturnMapMax (lam_n_trial : ℝ) : ℝ := -max 0 (-lam_n_trial)
theorem normalReturnMapMax_def (lam_n_trial : ℝ) :
    normalReturnMapMax lam_n_trial = -max 0 (-lam_n_trial) := rfl
/-- Exact equivalence between `normalReturnMapMax` and `normalReturnMap`. -/
theorem normalReturnMapMax_eq_normalReturnMap (lam_n_trial : ℝ) :
    normalReturnMapMax lam_n_trial = normalReturnMap lam_n_trial := by
  rw [normalReturnMapMax_def, normalReturnMap_def]; split_ifs with h
  · rw [max_eq_right (neg_nonneg.mpr h), neg_neg]
  · have hneg : -lam_n_trial ≤ 0 := by linarith
    rw [max_eq_left hneg, neg_zero]

/-- Max-function reformulation
$\frac{(\chi - 1) b}{(\chi - 1) \max(b, \|\bm{\lambda}_\tau^{\mathrm{trial}}\|) + \chi}
\bm{\lambda}_\tau^{\mathrm{trial}}$ of the tangential return map avoiding division by zero at
$b = 0$. -/
def tangentialReturnMapMax {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (b : ℝ) (lam_tau_trial : E) : E :=
  let χ := noContactChar b
  (((χ - 1) * b) / ((χ - 1) * max b ‖lam_tau_trial‖ + χ)) • lam_tau_trial
theorem tangentialReturnMapMax_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (b : ℝ) (lam_tau_trial : E) :
    tangentialReturnMapMax b lam_tau_trial =
      let χ := noContactChar b
      (((χ - 1) * b) / ((χ - 1) * max b ‖lam_tau_trial‖ + χ)) • lam_tau_trial := rfl
/-- Exact equivalence between `tangentialReturnMapMax` and `tangentialReturnMap` for $b \ge 0$. -/
theorem tangentialReturnMapMax_eq_tangentialReturnMap {E : Type*}
    [NormedAddCommGroup E] [Module ℝ E] {b : ℝ} (hb : 0 ≤ b) (lam_tau_trial : E) :
    tangentialReturnMapMax b lam_tau_trial = tangentialReturnMap b lam_tau_trial := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [tangentialReturnMapMax_def, tangentialReturnMap_zero_bound]; simp
  · rw [tangentialReturnMapMax_def, noContactChar_of_pos hb_pos, tangentialReturnMap_def]
    dsimp only
    have hfrac : ((0 : ℝ) - 1) * b / (((0 : ℝ) - 1) * max b ‖lam_tau_trial‖ + 0) =
        b / max b ‖lam_tau_trial‖ := by
      rw [zero_sub, neg_one_mul, neg_one_mul, add_zero, neg_div_neg_eq]
    rw [hfrac]; split_ifs with hle
    · rw [max_eq_left hle, div_self hb_pos.ne', one_smul]
    · rw [max_eq_right (le_of_not_ge hle)]

/-- Regularized normal complementarity function
$\mathcal{C}_n^{(k)} = \lambda_n + \max(0, -\lambda_n^{(k)} - c(d_n - g))$ at fixed previous normal
traction $\lambda_n^{(k)}$. -/
def regNormalComplFun (c lam_n_prev d_n gVal lam_n : ℝ) : ℝ :=
  lam_n + max 0 (-lam_n_prev - c * (d_n - gVal))
theorem regNormalComplFun_def (c lam_n_prev d_n gVal lam_n : ℝ) :
    regNormalComplFun c lam_n_prev d_n gVal lam_n =
      lam_n + max 0 (-lam_n_prev - c * (d_n - gVal)) := rfl
@[simp, grind =] theorem regNormalComplFun_self (c d_n gVal lam_n : ℝ) :
    regNormalComplFun c lam_n d_n gVal lam_n = normalComplFun c d_n gVal lam_n := rfl
/-- `regNormalComplFun` expressed via `normalReturnMapMax` and `trialNormalTraction`. -/
theorem regNormalComplFun_eq_sub_normalReturnMapMax (c lam_n_prev d_n gVal lam_n : ℝ) :
    regNormalComplFun c lam_n_prev d_n gVal lam_n =
      lam_n - normalReturnMapMax (trialNormalTraction c d_n gVal lam_n_prev) := by
  rw [regNormalComplFun_def, normalReturnMapMax_def, trialNormalTraction_def]
  have harg : -(lam_n_prev + c * (d_n - gVal)) = -lam_n_prev - c * (d_n - gVal) := by ring
  rw [harg, sub_neg_eq_add]

/-- Regularized tangential complementarity function
$\mathcal{C}_\tau^{(k)} = \chi \bm{\lambda}_\tau + (1 - \chi)[b(\bm{\lambda}_\tau^{(k)} +
c \bm{v}_\tau) - \max(b, \|\bm{\lambda}_\tau^{(k)} + c \bm{v}_\tau\|) \bm{\lambda}_\tau]$ at fixed
previous tangential traction $\bm{\lambda}_\tau^{(k)}$. -/
def regTangentialComplFun {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ c : ℝ) (lam_tau_prev : E) (lam_n : ℝ) (lam_tau v_tau : E) : E :=
  let b := frictionBound μ lam_n
  let χ := noContactChar b
  χ • lam_tau +
    (1 - χ) • (b • (lam_tau_prev + c • v_tau) - max b ‖lam_tau_prev + c • v_tau‖ • lam_tau)
theorem regTangentialComplFun_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ c : ℝ) (lam_tau_prev : E) (lam_n : ℝ) (lam_tau v_tau : E) :
    regTangentialComplFun μ c lam_tau_prev lam_n lam_tau v_tau =
      let b := frictionBound μ lam_n
      let χ := noContactChar b
      χ • lam_tau + (1 - χ) •
        (b • (lam_tau_prev + c • v_tau) - max b ‖lam_tau_prev + c • v_tau‖ • lam_tau) := rfl
@[simp, grind =] theorem regTangentialComplFun_self {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (μ c lam_n : ℝ) (lam_tau v_tau : E) :
    regTangentialComplFun μ c lam_tau lam_n lam_tau v_tau =
      tangentialComplFun μ c lam_n lam_tau v_tau := rfl

section RegularizedResidual
variable {R GOut E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
  (G : R → ℝ × E → GOut) (d_n gVal : R → ℝ) (v_tau : R → E)
  (μ c : ℝ) (lam_prev : ℝ × E) (x : R × (ℝ × E))

/-- Regularized nonlinear residual system
$(G(r, \lambda), \mathcal{C}_n^{(k)}, \mathcal{C}_\tau^{(k)})$ solved at outer iteration $k$ of the
Implicit Return Map Method. -/
def regularizedSystemResidual : GOut × ℝ × E :=
  (G x.1 x.2, regNormalComplFun c lam_prev.1 (d_n x.1) (gVal x.1) x.2.1,
    regTangentialComplFun μ c lam_prev.2 x.2.1 x.2.2 (v_tau x.1))
theorem regularizedSystemResidual_def :
    regularizedSystemResidual G d_n gVal v_tau μ c lam_prev x =
      (G x.1 x.2, regNormalComplFun c lam_prev.1 (d_n x.1) (gVal x.1) x.2.1,
        regTangentialComplFun μ c lam_prev.2 x.2.1 x.2.2 (v_tau x.1)) := rfl
@[simp, grind =] theorem regularizedSystemResidual_fst :
    (regularizedSystemResidual G d_n gVal v_tau μ c lam_prev x).1 = G x.1 x.2 := rfl
@[simp, grind =] theorem regularizedSystemResidual_snd_fst :
    (regularizedSystemResidual G d_n gVal v_tau μ c lam_prev x).2.1 =
      regNormalComplFun c lam_prev.1 (d_n x.1) (gVal x.1) x.2.1 := rfl
@[simp, grind =] theorem regularizedSystemResidual_snd_snd :
    (regularizedSystemResidual G d_n gVal v_tau μ c lam_prev x).2.2 =
      regTangentialComplFun μ c lam_prev.2 x.2.1 x.2.2 (v_tau x.1) := rfl
@[simp, grind =] theorem regularizedSystemResidual_self :
    regularizedSystemResidual G d_n gVal v_tau μ c x.2 x =
      fullSystemResidual (fun y : R × (ℝ × E) ↦ G y.1 y.2) (fun y ↦ d_n y.1)
        (fun y ↦ gVal y.1) (fun y ↦ y.2.1) (fun y ↦ y.2.2) (fun y ↦ v_tau y.1) μ c x := rfl
end RegularizedResidual

/-- Componentwise zero-residual characterization of `regularizedSystemResidual`. -/
theorem regularizedSystemResidual_eq_zero_iff {R GOut E : Type*} [Zero GOut]
    [SeminormedAddCommGroup E] [Module ℝ E]
    (G : R → ℝ × E → GOut) (d_n gVal : R → ℝ) (v_tau : R → E)
    (μ c : ℝ) (lam_prev : ℝ × E) (x : R × (ℝ × E)) :
    regularizedSystemResidual G d_n gVal v_tau μ c lam_prev x = 0 ↔
      G x.1 x.2 = 0 ∧ regNormalComplFun c lam_prev.1 (d_n x.1) (gVal x.1) x.2.1 = 0 ∧
        regTangentialComplFun μ c lam_prev.2 x.2.1 x.2.2 (v_tau x.1) = 0 := by
  simp [regularizedSystemResidual_def, Prod.ext_iff]

/-- Single Generalized Newton Method (GNM) step relation
$V (x_{\mathrm{next}} - x_{\mathrm{curr}}) = -F(x_{\mathrm{curr}})$ for some Clarke generalized
Jacobian $V \in \partial F(x_{\mathrm{curr}})$. -/
def IsGNMStep {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Y) (x_curr x_next : X) : Prop :=
  ∃ V ∈ VariationalAnalysis.clarkeJacobian F x_curr, V (x_next - x_curr) = -F x_curr
theorem isGNMStep_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Y) (x_curr x_next : X) :
    IsGNMStep F x_curr x_next =
      (∃ V ∈ VariationalAnalysis.clarkeJacobian F x_curr, V (x_next - x_curr) = -F x_curr) := rfl
@[simp, grind =] theorem isGNMStep_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Y) (x_curr x_next : X) :
    IsGNMStep F x_curr x_next ↔
      ∃ V ∈ VariationalAnalysis.clarkeJacobian F x_curr, V (x_next - x_curr) = -F x_curr := Iff.rfl
/-- At a root $F(x) = 0$ with nonempty Clarke Jacobian, $x_{\mathrm{next}} = x$ is a valid GNM step.
-/
theorem IsGNMStep.of_root {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {x : X}
    (hroot : F x = 0) (hne : (VariationalAnalysis.clarkeJacobian F x).Nonempty) :
    IsGNMStep F x x :=
  let ⟨V, hV⟩ := hne
  ⟨V, hV, by rw [sub_self, map_zero, hroot, neg_zero]⟩

/-- Combined step-norm and residual-norm stopping criterion
$\|x_{\mathrm{curr}} - x_{\mathrm{prev}}\| < \mathrm{tol}_1$ and
$\|F(x_{\mathrm{curr}})\| < \mathrm{tol}_2$ shared by GNM, IRM, and GNM-RM. -/
def IsSolverConvergedAt {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y) (tol1 tol2 : ℝ) (x_prev x_curr : X) : Prop :=
  ‖x_curr - x_prev‖ < tol1 ∧ ‖F x_curr‖ < tol2
theorem isSolverConvergedAt_def {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y) (tol1 tol2 : ℝ) (x_prev x_curr : X) :
    IsSolverConvergedAt F tol1 tol2 x_prev x_curr =
      (‖x_curr - x_prev‖ < tol1 ∧ ‖F x_curr‖ < tol2) := rfl
@[simp, grind =] theorem isSolverConvergedAt_iff {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y) (tol1 tol2 : ℝ) (x_prev x_curr : X) :
    IsSolverConvergedAt F tol1 tol2 x_prev x_curr ↔
      ‖x_curr - x_prev‖ < tol1 ∧ ‖F x_curr‖ < tol2 := Iff.rfl

section IRMStep
variable {R GOut E : Type*} [Zero GOut] [SeminormedAddCommGroup E] [Module ℝ E]

/-- Single outer step of the Implicit Return Map Method (IRM / Simo–Laursen implicit Uzawa),
requiring simultaneous satisfaction of $G(r^{(k+1)}, \lambda^{(k+1)}) = 0$ and the implicit return
map update from $\lambda^{(k)}$. -/
def IsIRMStep (G : R → ℝ × E → GOut) (d_n gVal : R → ℝ) (v_tau : R → E)
    (μ c : ℝ) (lam_prev : ℝ × E) (x_next : R × (ℝ × E)) : Prop :=
  G x_next.1 x_next.2 = 0 ∧
    x_next.2 = contactReturnMap μ
      (trialNormalTraction c (d_n x_next.1) (gVal x_next.1) lam_prev.1,
        trialTangentialTraction c lam_prev.2 (v_tau x_next.1))
theorem isIRMStep_def (G : R → ℝ × E → GOut) (d_n gVal : R → ℝ) (v_tau : R → E)
    (μ c : ℝ) (lam_prev : ℝ × E) (x_next : R × (ℝ × E)) :
    IsIRMStep G d_n gVal v_tau μ c lam_prev x_next =
      (G x_next.1 x_next.2 = 0 ∧
        x_next.2 = contactReturnMap μ
          (trialNormalTraction c (d_n x_next.1) (gVal x_next.1) lam_prev.1,
            trialTangentialTraction c lam_prev.2 (v_tau x_next.1))) := rfl
@[simp, grind =] theorem isIRMStep_iff (G : R → ℝ × E → GOut) (d_n gVal : R → ℝ) (v_tau : R → E)
    (μ c : ℝ) (lam_prev : ℝ × E) (x_next : R × (ℝ × E)) :
    IsIRMStep G d_n gVal v_tau μ c lam_prev x_next ↔
      G x_next.1 x_next.2 = 0 ∧
        x_next.2 = contactReturnMap μ
          (trialNormalTraction c (d_n x_next.1) (gVal x_next.1) lam_prev.1,
            trialTangentialTraction c lam_prev.2 (v_tau x_next.1)) := Iff.rfl
/-- Every IRM iterate maintains a nonpositive normal contact traction $\lambda_n^{(k+1)} \le 0$. -/
theorem IsIRMStep.normal_nonpos {G : R → ℝ × E → GOut} {d_n gVal : R → ℝ} {v_tau : R → E}
    {μ c : ℝ} {lam_prev : ℝ × E} {x_next : R × (ℝ × E)}
    (h : IsIRMStep G d_n gVal v_tau μ c lam_prev x_next) : x_next.2.1 ≤ 0 := by
  have h1 : x_next.2.1 =
      normalReturnMap (trialNormalTraction c (d_n x_next.1) (gVal x_next.1) lam_prev.1) :=
    congrArg Prod.fst h.2
  rw [h1]; exact normalReturnMap_nonpos _
end IRMStep

section GNMRMStep
variable {R E Y : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (F : WithLp 2 (R × WithLp 2 (ℝ × E)) → Y) (μ tol1 tol2 : ℝ)
  (x_curr x_next : WithLp 2 (R × WithLp 2 (ℝ × E)))

/-- Single step of the Generalized Newton Method with Return Map (GNM-RM): a GNM trial step
$x_{\mathrm{trial}}$ is accepted directly if converged, or else its contact traction block is
explicitly projected via `contactReturnMap` while preserving the bulk/interface state $r^{(k+1)}$.
-/
def IsGNMRMStep : Prop :=
  ∃ x_trial : WithLp 2 (R × WithLp 2 (ℝ × E)),
    IsGNMStep F x_curr x_trial ∧
      (IsSolverConvergedAt F tol1 tol2 x_curr x_trial ∧ x_next = x_trial ∨
        ¬IsSolverConvergedAt F tol1 tol2 x_curr x_trial ∧
          (WithLp.ofLp x_next).1 = (WithLp.ofLp x_trial).1 ∧
          WithLp.ofLp (WithLp.ofLp x_next).2 =
            contactReturnMap μ (WithLp.ofLp (WithLp.ofLp x_trial).2))
theorem isGNMRMStep_def :
    IsGNMRMStep F μ tol1 tol2 x_curr x_next =
      (∃ x_trial : WithLp 2 (R × WithLp 2 (ℝ × E)),
        IsGNMStep F x_curr x_trial ∧
          (IsSolverConvergedAt F tol1 tol2 x_curr x_trial ∧ x_next = x_trial ∨
            ¬IsSolverConvergedAt F tol1 tol2 x_curr x_trial ∧
              (WithLp.ofLp x_next).1 = (WithLp.ofLp x_trial).1 ∧
              WithLp.ofLp (WithLp.ofLp x_next).2 =
                contactReturnMap μ (WithLp.ofLp (WithLp.ofLp x_trial).2))) := rfl
@[simp, grind =] theorem isGNMRMStep_iff :
    IsGNMRMStep F μ tol1 tol2 x_curr x_next ↔
      ∃ x_trial : WithLp 2 (R × WithLp 2 (ℝ × E)),
        IsGNMStep F x_curr x_trial ∧
          (IsSolverConvergedAt F tol1 tol2 x_curr x_trial ∧ x_next = x_trial ∨
            ¬IsSolverConvergedAt F tol1 tol2 x_curr x_trial ∧
              (WithLp.ofLp x_next).1 = (WithLp.ofLp x_trial).1 ∧
              WithLp.ofLp (WithLp.ofLp x_next).2 =
                contactReturnMap μ (WithLp.ofLp (WithLp.ofLp x_trial).2)) := Iff.rfl
end GNMRMStep

end AugmentedLagrangianSolvers

end Papers.arxiv_2508_11508
