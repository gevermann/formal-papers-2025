module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa,
"An Efficient Implementation of Edge-Based Discretization without Forming Dual Control Volumes",
arXiv:2502.00778 (v1), https://arxiv.org/abs/2502.00778v1. Original paper copyright (c) 2025
Hiroaki Nishikawa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.SimplicialDual.TetrahedralMesh
public import PaperLib.NumericalAnalysis.FiniteVolume.SimplicialDual.TriangularMesh

/-!
# Node-Centered Edge-Based Discretization, Upwind Fluxes, and Linear-Flux Exactness

Semi-discrete conservation-law formulation, midpoint upwind numerical fluxes, edge-loop residual
assembly, and exact divergence recovery for linearly varying vector and multi-component system
fluxes on conforming two-dimensional triangular and three-dimensional tetrahedral grids,
formalizing Section 2 of Hiroaki Nishikawa, *An Efficient Implementation of Edge-Based
Discretization without Forming Dual Control Volumes* (`arXiv:2502.00778v1`).

As specified on line 340 of `arXiv:2502.00778v1`, at boundary nodes the residual is closed with
weak boundary flux quadrature: for any linearly varying flux $\mathcal{F}$ at a node $j$ with
$V_j \ne 0$, the pure edge-midpoint divided balance equals $(\mathrm{div}\,\mathcal{F})_j$ at every
interior node (`dividedMidpointFluxBalance2D_eq_divLinear2D`,
`dividedMidpointFluxBalance3D_eq_divLinear3D`), closing with `bdryLinearQuadFlux` gives exact
equality at every node (`closedDividedFluxBalance2D_eq_divLinear2D`,
`closedDividedFluxBalance3D_eq_divLinear3D`), and omitting boundary closure at a boundary node
strictly fails even for constant nonzero fluxes
(`dividedMidpointFluxBalance2D_boundary_ne_divLinear2D`).

## Main declarations

* **Unit directed normal and midpoint upwind numerical flux**:
  `Papers.arxiv_2502_00778.unitDirectedNormal`, `norm_unitDirectedNormal`,
  `norm_smul_unitDirectedNormal`, `unitDirectedNormal_neg`, `upwindNumericalFlux`,
  `upwindNumericalFlux_same`, `norm_smul_upwindNumericalFlux_same`, `upwindNumericalFlux_rev`,
  `norm_smul_upwindNumericalFlux_midpoint_state`, `norm_smul_upwindNumericalFlux_midpoint_affine`,
  `integratedEdgeFlux`, `integratedEdgeFlux_same`, `integratedEdgeFlux_rev`,
  `integratedEdgeFlux_swap`, `integratedEdgeFlux_midpoint_affine`.
* **Edge-loop residual assembly and semi-discrete conservation**:
  `Papers.arxiv_2502_00778.edgeLoopResidual`, `edgeLoopResidual_eq_sub_sums`,
  `sum_edgeLoopResidual_eq_zero`, `edgeLoopResidual_eq_sum_of_antisymm`, `semiDiscreteResidual`,
  `semiDiscreteBalance`, `semiDiscreteBalance_iff_edgeLoopResidual`, `semiDiscreteBalance_sum_eq`,
  `semiDiscreteBalance_dudt_eq_zero`.
* **2D and 3D divided flux-balance exactness and sharpness**:
  `Papers.arxiv_2502_00778.divLinear2D`, `dividedMidpointFluxBalance2D`,
  `dividedMidpointFluxBalance2D_eq_divLinear2D`, `closedDividedFluxBalance2D`,
  `closedDividedFluxBalance2D_eq_divLinear2D`, `systemDivLinear2D`, `systemMidpointFluxBalance2D`,
  `systemMidpointFluxBalance2D_eq_systemDivLinear2D`, `systemClosedDividedFluxBalance2D`,
  `systemClosedDividedFluxBalance2D_eq_systemDivLinear2D`, `semiDiscreteBalance_dudt_eq_zero_2D`,
  `divLinear3D`, `dividedMidpointFluxBalance3D`, `dividedMidpointFluxBalance3D_eq_divLinear3D`,
  `closedDividedFluxBalance3D`, `closedDividedFluxBalance3D_eq_divLinear3D`, `systemDivLinear3D`,
  `systemMidpointFluxBalance3D`, `systemMidpointFluxBalance3D_eq_systemDivLinear3D`,
  `systemClosedDividedFluxBalance3D`, `systemClosedDividedFluxBalance3D_eq_systemDivLinear3D`,
  `semiDiscreteBalance_dudt_eq_zero_3D`, `dividedFluxBalanceWitnessMesh2D`,
  `dividedMidpointFluxBalance2D_boundary_ne_divLinear2D`.

## Source correspondence

* `arXiv:2502.00778v1` (`eb_njk_vj_3.tex`, Section 2):
  - Differential and semi-discrete node-centered conservation law (`\label{diff_form}`, Eq. (2.2)):
    `semiDiscreteResidual`, `semiDiscreteBalance`, `semiDiscreteBalance_sum_eq`.
  - Unit directed-area normal and midpoint upwind numerical flux (`\label{upwind_flux}`,
    Eq. (2.3)): `unitDirectedNormal`, `norm_unitDirectedNormal`, `norm_smul_unitDirectedNormal`,
    `upwindNumericalFlux`, `upwindNumericalFlux_same`, `norm_smul_upwindNumericalFlux_same`,
    `upwindNumericalFlux_rev`, `integratedEdgeFlux`, `integratedEdgeFlux_midpoint_affine`.
  - Oriented edge-loop residual accumulation (Eq. (2.4)):
    `edgeLoopResidual`, `sum_edgeLoopResidual_eq_zero`, `edgeLoopResidual_eq_sum_of_antisymm`,
    `semiDiscreteBalance_iff_edgeLoopResidual`.
  - Exactness of divided flux balance $\sum_{k \in \{k_j\}} \Phi_{jk} |\mathbf{n}_{jk}| / V_j
    = (\mathrm{div}\,\mathcal{F})_j$ for linearly varying fluxes on simplex grids (lines 340–344):
    `dividedMidpointFluxBalance2D_eq_divLinear2D`, `closedDividedFluxBalance2D_eq_divLinear2D`,
    `systemMidpointFluxBalance2D_eq_systemDivLinear2D`,
    `dividedMidpointFluxBalance3D_eq_divLinear3D`, `closedDividedFluxBalance3D_eq_divLinear3D`,
    `systemMidpointFluxBalance3D_eq_systemDivLinear3D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_00778

open scoped RealInnerProductSpace
open NumericalAnalysis.SimplicialDual

/-! ### 1. Unit Directed Normal and Midpoint Upwind Numerical Flux -/

section UpwindFlux

/-- Unit normal vector $\hat{\mathbf{n}} = \mathbf{n} / \|\mathbf{n}\|$ associated with a
directed-area vector $\mathbf{n} \in \mathbb{R}^D$ (taking value $0$ when $\mathbf{n} = 0$). -/
noncomputable def unitDirectedNormal {D : ℕ} (n : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) := ‖n‖⁻¹ • n
theorem unitDirectedNormal_def {D : ℕ} (n : EuclideanSpace ℝ (Fin D)) :
    unitDirectedNormal n = ‖n‖⁻¹ • n := by rfl
@[simp, grind =] theorem unitDirectedNormal_zero (D : ℕ) :
    unitDirectedNormal (0 : EuclideanSpace ℝ (Fin D)) = 0 := by
  rw [unitDirectedNormal_def, smul_zero]

/-- For every nonzero directed-area vector $\mathbf{n} \ne 0$, `unitDirectedNormal n` has unit
Euclidean norm. -/
theorem norm_unitDirectedNormal {D : ℕ} {n : EuclideanSpace ℝ (Fin D)} (hn : n ≠ 0) :
    ‖unitDirectedNormal n‖ = 1 := by
  rw [unitDirectedNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

/-- Scaling `unitDirectedNormal n` by `‖n‖` recovers `n` unconditionally (including `n = 0`). -/
@[simp, grind =] theorem norm_smul_unitDirectedNormal {D : ℕ} (n : EuclideanSpace ℝ (Fin D)) :
    ‖n‖ • unitDirectedNormal n = n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [unitDirectedNormal_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul]

/-- Negating a directed-area vector negates its unit normal vector. -/
@[simp, grind =] theorem unitDirectedNormal_neg {D : ℕ} (n : EuclideanSpace ℝ (Fin D)) :
    unitDirectedNormal (-n) = -unitDirectedNormal n := by
  rw [unitDirectedNormal_def, unitDirectedNormal_def, norm_neg, smul_neg]

private lemma half_smul_self_add {U : Type*} [AddCommGroup U] [Module ℝ U] (u : U) :
    (2 : ℝ)⁻¹ • (u + u) = u := by rw [← two_smul ℝ u, smul_smul]; norm_num

private lemma eq_zero_of_eq_neg {U : Type*} [AddCommGroup U] [Module ℝ U] {u : U}
    (hu : u = -u) : u = 0 := by
  have htwo : (2 : ℝ) • u = 0 := by rw [two_smul]; nth_rw 2 [hu]; exact add_neg_cancel u
  calc u = (2 : ℝ)⁻¹ • (2 : ℝ) • u := by rw [smul_smul]; norm_num
    _ = 0 := by rw [htwo, smul_zero]

section NumericalFlux

variable {D : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Upwind numerical flux $\Phi(\mathbf{u}_L, \mathbf{u}_R, \hat{\mathbf{n}}) =
\frac{1}{2}\bigl(\mathbf{f}(\mathbf{u}_L, \hat{\mathbf{n}}) +
\mathbf{f}(\mathbf{u}_R, \hat{\mathbf{n}})\bigr) -
\frac{1}{2}|\partial \mathbf{f} / \partial \mathbf{u}|(\hat{\mathbf{n}})(\mathbf{u}_R -
\mathbf{u}_L)$, where `fluxProj u` is the normal-linear projected physical flux and `diss nHat` is
the linear upwind dissipation operator in direction `nHat`. -/
noncomputable def upwindNumericalFlux (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U))
    (uL uR : U) (nHat : EuclideanSpace ℝ (Fin D)) : U :=
  (2 : ℝ)⁻¹ • (fluxProj uL nHat + fluxProj uR nHat) - (2 : ℝ)⁻¹ • diss nHat (uR - uL)
theorem upwindNumericalFlux_def (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U)) (uL uR : U) (nHat : EuclideanSpace ℝ (Fin D)) :
    upwindNumericalFlux fluxProj diss uL uR nHat =
      (2 : ℝ)⁻¹ • (fluxProj uL nHat + fluxProj uR nHat) - (2 : ℝ)⁻¹ • diss nHat (uR - uL) := by rfl

/-- **Upwind flux consistency**: when `uL = uR = u`, the jump `uR - uL` vanishes and
`upwindNumericalFlux` reduces to the physical projected flux `fluxProj u nHat`. -/
@[simp, grind =] theorem upwindNumericalFlux_same
    (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U)) (u : U) (nHat : EuclideanSpace ℝ (Fin D)) :
    upwindNumericalFlux fluxProj diss u u nHat = fluxProj u nHat := by
  rw [upwindNumericalFlux_def, sub_self, map_zero, smul_zero, sub_zero, half_smul_self_add]

/-- **Integrated upwind flux consistency**: multiplying the consistent upwind flux in direction
`unitDirectedNormal n` by `‖n‖` recovers `fluxProj u n` for every `n` (including `n = 0`). -/
theorem norm_smul_upwindNumericalFlux_same (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U)) (u : U) (n : EuclideanSpace ℝ (Fin D)) :
    ‖n‖ • upwindNumericalFlux fluxProj diss u u (unitDirectedNormal n) = fluxProj u n := by
  rw [upwindNumericalFlux_same, ← LinearMap.map_smul, norm_smul_unitDirectedNormal]

/-- **Directional antisymmetry (conservation) of the upwind numerical flux**: if the dissipation
operator is invariant under normal reversal (`diss (-nHat) = diss nHat`), swapping `(uL, uR)` and
negating `nHat` negates `upwindNumericalFlux`. -/
theorem upwindNumericalFlux_rev (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U))
    (uL uR : U) {nHat : EuclideanSpace ℝ (Fin D)} (hdiss : diss (-nHat) = diss nHat) :
    upwindNumericalFlux fluxProj diss uR uL (-nHat) =
      -upwindNumericalFlux fluxProj diss uL uR nHat := by
  have hsum : fluxProj uR (-nHat) + fluxProj uL (-nHat) =
      -(fluxProj uL nHat + fluxProj uR nHat) := by
    rw [map_neg, map_neg, neg_add_rev, add_comm]
  have hdiff : diss (-nHat) (uL - uR) = -diss nHat (uR - uL) := by
    rw [hdiss, ← neg_sub uR uL, map_neg]
  rw [upwindNumericalFlux_def, upwindNumericalFlux_def, hsum, hdiff, smul_neg, smul_neg,
    neg_sub_neg, neg_sub]

/-- Integrated edge numerical flux $\Psi(\mathbf{u}_L, \mathbf{u}_R, \mathbf{n}) =
\|\mathbf{n}\|\,\Phi(\mathbf{u}_L, \mathbf{u}_R, \hat{\mathbf{n}})$ weighted by the directed-area
magnitude $\|\mathbf{n}\|$. -/
noncomputable def integratedEdgeFlux (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U))
    (uL uR : U) (n : EuclideanSpace ℝ (Fin D)) : U :=
  ‖n‖ • upwindNumericalFlux fluxProj diss uL uR (unitDirectedNormal n)
theorem integratedEdgeFlux_def (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U)) (uL uR : U) (n : EuclideanSpace ℝ (Fin D)) :
    integratedEdgeFlux fluxProj diss uL uR n =
      ‖n‖ • upwindNumericalFlux fluxProj diss uL uR (unitDirectedNormal n) := by rfl
@[simp, grind =] theorem integratedEdgeFlux_zero (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U)) (uL uR : U) :
    integratedEdgeFlux fluxProj diss uL uR 0 = 0 := by
  rw [integratedEdgeFlux_def, norm_zero, zero_smul]
@[simp, grind =] theorem integratedEdgeFlux_same (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U)) (u : U) (n : EuclideanSpace ℝ (Fin D)) :
    integratedEdgeFlux fluxProj diss u u n = fluxProj u n :=
  norm_smul_upwindNumericalFlux_same fluxProj diss u n

/-- Reversing the directed-area vector `n ↦ -n` and swapping `(uL, uR)` negates
`integratedEdgeFlux` whenever `diss` is symmetric under negating `unitDirectedNormal n`. -/
theorem integratedEdgeFlux_rev (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U)) (uL uR : U) {n : EuclideanSpace ℝ (Fin D)}
    (hdiss : diss (-unitDirectedNormal n) = diss (unitDirectedNormal n)) :
    integratedEdgeFlux fluxProj diss uR uL (-n) = -integratedEdgeFlux fluxProj diss uL uR n := by
  rw [integratedEdgeFlux_def, integratedEdgeFlux_def, norm_neg, unitDirectedNormal_neg,
    upwindNumericalFlux_rev fluxProj diss uL uR hdiss, smul_neg]

/-- **Edge-reversal conservation for reconstructed nodal states**: on any edge pair `(j, k)` with
antisymmetric lumped normals `n k j = -n j k`, symmetric dissipation, and reversed left/right
reconstructions `uL k j = uR j k`, `uR k j = uL j k`, the integrated edge flux is antisymmetric. -/
theorem integratedEdgeFlux_swap {V : Type*} (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U))
    (uL uR : V → V → U) (n : V → V → EuclideanSpace ℝ (Fin D)) (j k : V)
    (hn : n k j = -n j k) (huL : uL k j = uR j k) (huR : uR k j = uL j k)
    (hdiss : diss (-unitDirectedNormal (n j k)) = diss (unitDirectedNormal (n j k))) :
    integratedEdgeFlux fluxProj diss (uL k j) (uR k j) (n k j) =
      -integratedEdgeFlux fluxProj diss (uL j k) (uR j k) (n j k) := by
  rw [hn, huL, huR]; exact integratedEdgeFlux_rev fluxProj diss (uL j k) (uR j k) hdiss

private lemma affine_midpoint_eq_avg (u₀ : U) (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (xj xk : EuclideanSpace ℝ (Fin D)) :
    u₀ + L ((2 : ℝ)⁻¹ • (xj + xk)) = (2 : ℝ)⁻¹ • ((u₀ + L xj) + (u₀ + L xk)) := by
  have hrearr : (u₀ + u₀) + (L xj + L xk) = (u₀ + L xj) + (u₀ + L xk) := by
    rw [add_assoc, add_assoc, ← add_assoc u₀ (L xj), add_comm u₀ (L xj), add_assoc]
  calc u₀ + L ((2 : ℝ)⁻¹ • (xj + xk))
      = u₀ + (2 : ℝ)⁻¹ • (L xj + L xk) := by rw [map_smul, map_add]
    _ = (2 : ℝ)⁻¹ • (u₀ + u₀) + (2 : ℝ)⁻¹ • (L xj + L xk) := by rw [half_smul_self_add]
    _ = (2 : ℝ)⁻¹ • ((u₀ + u₀) + (L xj + L xk)) := (smul_add _ _ _).symm
    _ = (2 : ℝ)⁻¹ • ((u₀ + L xj) + (u₀ + L xk)) := by rw [hrearr]

/-- **Zero-jump midpoint reconstruction for affine states**: for any physical flux projection
`fluxProj` (possibly nonlinear in the state variable) and affine state field `u x = u₀ + L x`,
exact linear reconstruction from both sides at `xm = (2 : ℝ)⁻¹ • (xj + xk)` eliminates the
dissipation jump and evaluates `fluxProj` at the arithmetic mean of the endpoint states. -/
theorem norm_smul_upwindNumericalFlux_midpoint_state
    (fluxProj : U → EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U))
    (u₀ : U) (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U) (xj xk n : EuclideanSpace ℝ (Fin D)) :
    ‖n‖ • upwindNumericalFlux fluxProj diss
        (u₀ + L ((2 : ℝ)⁻¹ • (xj + xk))) (u₀ + L ((2 : ℝ)⁻¹ • (xj + xk)))
        (unitDirectedNormal n) =
      fluxProj ((2 : ℝ)⁻¹ • ((u₀ + L xj) + (u₀ + L xk))) n := by
  rw [norm_smul_upwindNumericalFlux_same, affine_midpoint_eq_avg]

/-- **Exact midpoint reconstruction for affine states and linear fluxes**: when `fluxProjLin` is
linear in the state variable and `u x = u₀ + L x` is reconstructed at `xm = (2 : ℝ)⁻¹ • (xj + xk)`,
the integrated upwind flux equals `(2 : ℝ)⁻¹ • (fluxProjLin (u xj) n + fluxProjLin (u xk) n)`. -/
theorem norm_smul_upwindNumericalFlux_midpoint_affine
    (fluxProjLin : U →ₗ[ℝ] EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U))
    (u₀ : U) (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U) (xj xk n : EuclideanSpace ℝ (Fin D)) :
    ‖n‖ • upwindNumericalFlux (fun u ↦ fluxProjLin u) diss
        (u₀ + L ((2 : ℝ)⁻¹ • (xj + xk))) (u₀ + L ((2 : ℝ)⁻¹ • (xj + xk)))
        (unitDirectedNormal n) =
      (2 : ℝ)⁻¹ • (fluxProjLin (u₀ + L xj) n + fluxProjLin (u₀ + L xk) n) := by
  rw [norm_smul_upwindNumericalFlux_midpoint_state, map_smul, map_add, LinearMap.smul_apply,
    LinearMap.add_apply]

/-- `integratedEdgeFlux` form of exact midpoint reconstruction for an affine state field
`u x = u₀ + L x` and state-linear flux projection `fluxProjLin`. -/
theorem integratedEdgeFlux_midpoint_affine (fluxProjLin : U →ₗ[ℝ] EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U)
    (diss : EuclideanSpace ℝ (Fin D) → (U →ₗ[ℝ] U))
    (u₀ : U) (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] U) (xj xk n : EuclideanSpace ℝ (Fin D)) :
    integratedEdgeFlux (fun u ↦ fluxProjLin u) diss
        (u₀ + L ((2 : ℝ)⁻¹ • (xj + xk))) (u₀ + L ((2 : ℝ)⁻¹ • (xj + xk))) n =
      (2 : ℝ)⁻¹ • (fluxProjLin (u₀ + L xj) n + fluxProjLin (u₀ + L xk) n) :=
  norm_smul_upwindNumericalFlux_midpoint_affine fluxProjLin diss u₀ L xj xk n

end NumericalFlux

end UpwindFlux

/-! ### 2. Edge-Loop Residual Assembly and Semi-Discrete Global Conservation -/

section EdgeLoopConservation

/-- Nodal residual assembled by a single loop over oriented edges `a < c`, adding the oriented edge
flux `Ψ a c` to the left node `a` and subtracting `Ψ a c` from the right node `c`. -/
def edgeLoopResidual {V : Type*} [Fintype V] [LinearOrder V] {U : Type*} [AddCommGroup U]
    (Ψ : V → V → U) (j : V) : U :=
  ∑ a : V, ∑ c : V,
    if a < c then (if a = j then Ψ a c else 0) - (if c = j then Ψ a c else 0) else 0
theorem edgeLoopResidual_def {V : Type*} [Fintype V] [LinearOrder V] {U : Type*} [AddCommGroup U]
    (Ψ : V → V → U) (j : V) : edgeLoopResidual Ψ j = ∑ a : V, ∑ c : V,
      if a < c then (if a = j then Ψ a c else 0) - (if c = j then Ψ a c else 0) else 0 := by rfl
@[simp, grind =] theorem edgeLoopResidual_zero {V : Type*} [Fintype V] [LinearOrder V]
    {U : Type*} [AddCommGroup U] (j : V) :
    edgeLoopResidual (fun _ _ : V ↦ (0 : U)) j = 0 := by simp [edgeLoopResidual_def]

/-- Decomposition of `edgeLoopResidual Ψ j` into outgoing fluxes toward larger-numbered neighbors
minus incoming fluxes from smaller-numbered neighbors. -/
theorem edgeLoopResidual_eq_sub_sums {V : Type*} [Fintype V] [LinearOrder V]
    {U : Type*} [AddCommGroup U] (Ψ : V → V → U) (j : V) :
    edgeLoopResidual Ψ j =
      (∑ c : V, if j < c then Ψ j c else 0) - (∑ a : V, if a < j then Ψ a j else 0) := by
  have hsplit : ∀ a c : V,
      (if a < c then (if a = j then Ψ a c else 0) - (if c = j then Ψ a c else 0) else 0) =
        (if a = j then (if a < c then Ψ a c else 0) else 0) -
          (if c = j then (if a < c then Ψ a c else 0) else 0) := fun _ _ ↦ by
    split_ifs <;> simp only [sub_zero]
  simp_rw [edgeLoopResidual_def, hsplit, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro a _ haj; simp [haj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp
    · intro c _ hcj; simp [hcj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- **Exact discrete conservation of edge-loop residual assembly**: summing `edgeLoopResidual Ψ j`
over all nodes `j : V` vanishes identically for any edge-flux array `Ψ : V → V → U`, even without
assuming antisymmetry of `Ψ`. -/
theorem sum_edgeLoopResidual_eq_zero {V : Type*} [Fintype V] [LinearOrder V]
    {U : Type*} [AddCommGroup U] (Ψ : V → V → U) : ∑ j : V, edgeLoopResidual Ψ j = 0 := by
  simp_rw [edgeLoopResidual_def]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hac : a < c
  · simp only [hac, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      sub_self]
  · simp [hac]

/-- **Equivalence of edge-loop assembly and node-wise neighbor summation**: in an `ℝ`-module `U`,
if `Ψ` is antisymmetric (`∀ a c, Ψ c a = -Ψ a c`), then `edgeLoopResidual Ψ j` equals the full
node-wise sum `∑ k : V, Ψ j k` at every node `j : V`. -/
theorem edgeLoopResidual_eq_sum_of_antisymm {V : Type*} [Fintype V] [LinearOrder V]
    {U : Type*} [AddCommGroup U] [Module ℝ U] {Ψ : V → V → U}
    (hanti : ∀ a c : V, Ψ c a = -Ψ a c) (j : V) : edgeLoopResidual Ψ j = ∑ k : V, Ψ j k := by
  rw [edgeLoopResidual_eq_sub_sums, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · simp [hlt, lt_asymm hlt]
  · simp [eq_zero_of_eq_neg (hanti j j)]
  · simp [hgt, lt_asymm hgt, hanti j k]

/-- Node-wise spatial flux residual `∑ k : V, Ψ j k` around node `j`. -/
def semiDiscreteResidual {V : Type*} [Fintype V] {U : Type*} [AddCommGroup U]
    (Ψ : V → V → U) (j : V) : U := ∑ k : V, Ψ j k
theorem semiDiscreteResidual_def {V : Type*} [Fintype V] {U : Type*} [AddCommGroup U]
    (Ψ : V → V → U) (j : V) : semiDiscreteResidual Ψ j = ∑ k : V, Ψ j k := by rfl
@[simp, grind =] theorem semiDiscreteResidual_apply {V : Type*} [Fintype V]
    {U : Type*} [AddCommGroup U] (Ψ : V → V → U) (j : V) :
    semiDiscreteResidual Ψ j = ∑ k : V, Ψ j k := by rfl

section SemiDiscreteModule

variable {V : Type*} [Fintype V] {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- In an `ℝ`-module `U`, the global sum of node-wise residuals vanishes whenever `Ψ` is
antisymmetric (`∀ j k, Ψ k j = -Ψ j k`). -/
theorem sum_semiDiscreteResidual_eq_zero_of_antisymm {Ψ : V → V → U}
    (hanti : ∀ j k : V, Ψ k j = -Ψ j k) : ∑ j : V, ∑ k : V, Ψ j k = 0 := by
  refine eq_zero_of_eq_neg ?_
  calc ∑ j : V, ∑ k : V, Ψ j k = ∑ k : V, ∑ j : V, Ψ j k := Finset.sum_comm
    _ = ∑ k : V, ∑ j : V, (-Ψ k j) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hanti k j
    _ = -(∑ k : V, ∑ j : V, Ψ k j) := by simp [Finset.sum_neg_distrib]

/-- Semi-discrete node-centered finite-volume conservation law at node `j`:
$V_j \frac{d\mathbf{u}_j}{dt} + \sum_{k \in V} \Psi_{jk} = V_j \mathbf{s}_j$. -/
def semiDiscreteBalance (vol : V → ℝ) (dudt source : V → U) (Ψ : V → V → U) (j : V) : Prop :=
  vol j • dudt j + ∑ k : V, Ψ j k = vol j • source j
theorem semiDiscreteBalance_def (vol : V → ℝ) (dudt source : V → U) (Ψ : V → V → U) (j : V) :
    semiDiscreteBalance vol dudt source Ψ j =
      (vol j • dudt j + ∑ k : V, Ψ j k = vol j • source j) := by rfl
@[simp, grind =] theorem semiDiscreteBalance_iff
    (vol : V → ℝ) (dudt source : V → U) (Ψ : V → V → U) (j : V) :
    semiDiscreteBalance vol dudt source Ψ j ↔
      vol j • dudt j + ∑ k : V, Ψ j k = vol j • source j := Iff.rfl

/-- **Global semi-discrete conservation**: if `Ψ` is antisymmetric (`∀ j k, Ψ k j = -Ψ j k`) and
`semiDiscreteBalance` holds at every node `j : V`, then
$\sum_{j \in V} V_j \frac{d\mathbf{u}_j}{dt} = \sum_{j \in V} V_j \mathbf{s}_j$. -/
theorem semiDiscreteBalance_sum_eq {vol : V → ℝ} {dudt source : V → U} {Ψ : V → V → U}
    (hanti : ∀ j k : V, Ψ k j = -Ψ j k)
    (hbal : ∀ j : V, semiDiscreteBalance vol dudt source Ψ j) :
    ∑ j : V, vol j • dudt j = ∑ j : V, vol j • source j := by
  have hsum : ∑ j : V, (vol j • dudt j + ∑ k : V, Ψ j k) = ∑ j : V, vol j • source j :=
    Finset.sum_congr rfl fun j _ ↦ hbal j
  rw [Finset.sum_add_distrib, sum_semiDiscreteResidual_eq_zero_of_antisymm hanti, add_zero] at hsum
  exact hsum

/-- Explicit divided time-derivative update at any node `j` with `vol j ≠ 0`. -/
theorem semiDiscreteBalance_dudt_eq {vol : V → ℝ} {dudt source : V → U} {Ψ : V → V → U} {j : V}
    (hvol : vol j ≠ 0) (hbal : semiDiscreteBalance vol dudt source Ψ j) :
    dudt j = source j - (vol j)⁻¹ • ∑ k : V, Ψ j k := by
  have hsub : vol j • dudt j = vol j • source j - ∑ k : V, Ψ j k :=
    eq_sub_of_add_eq (semiDiscreteBalance_iff _ _ _ _ _ |>.mp hbal)
  calc dudt j = (vol j)⁻¹ • (vol j • dudt j) := by rw [smul_smul, inv_mul_cancel₀ hvol, one_smul]
    _ = (vol j)⁻¹ • (vol j • source j - ∑ k : V, Ψ j k) := by rw [hsub]
    _ = source j - (vol j)⁻¹ • ∑ k : V, Ψ j k := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hvol, one_smul]

/-- **Steady-state exactness**: if `vol j ≠ 0`, `semiDiscreteBalance` holds at `j`, and the divided
flux balance `(vol j)⁻¹ • ∑ k, Ψ j k` matches `source j`, then `dudt j = 0`. -/
theorem semiDiscreteBalance_dudt_eq_zero {vol : V → ℝ} {dudt source : V → U} {Ψ : V → V → U}
    {j : V} (hvol : vol j ≠ 0) (hbal : semiDiscreteBalance vol dudt source Ψ j)
    (hdiv : (vol j)⁻¹ • ∑ k : V, Ψ j k = source j) : dudt j = 0 := by
  rw [semiDiscreteBalance_dudt_eq hvol hbal, hdiv, sub_self]

end SemiDiscreteModule

/-- For antisymmetric edge fluxes on a linearly ordered vertex set, `semiDiscreteBalance` is
equivalent to `vol j • dudt j + edgeLoopResidual Ψ j = vol j • source j`. -/
theorem semiDiscreteBalance_iff_edgeLoopResidual {V : Type*} [Fintype V] [LinearOrder V]
    {U : Type*} [AddCommGroup U] [Module ℝ U] (vol : V → ℝ) (dudt source : V → U) {Ψ : V → V → U}
    (hanti : ∀ a c : V, Ψ c a = -Ψ a c) (j : V) :
    semiDiscreteBalance vol dudt source Ψ j ↔
      vol j • dudt j + edgeLoopResidual Ψ j = vol j • source j := by
  rw [semiDiscreteBalance_iff, edgeLoopResidual_eq_sum_of_antisymm hanti]

end EdgeLoopConservation

/-! ### 3. Divided Flux-Balance Exactness on Conforming 2D Triangular Grids -/

section FluxExactness2D

/-- Exact divergence $\mathrm{div}(F_0 + A x) = \mathrm{tr}(A) = A_{00} + A_{11}$ of an affine
vector field on $\mathbb{R}^2$. -/
noncomputable def divLinear2D
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ :=
  A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1
theorem divLinear2D_def (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    divLinear2D A = A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1 := by rfl
@[simp, grind =] theorem divLinear2D_zero : divLinear2D 0 = 0 := by simp [divLinear2D_def]
@[simp, grind =] theorem divLinear2D_add
    (A B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    divLinear2D (A + B) = divLinear2D A + divLinear2D B := by
  simp only [divLinear2D_def, LinearMap.add_apply, PiLp.add_apply]; ring
@[simp, grind =] theorem divLinear2D_neg
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    divLinear2D (-A) = -divLinear2D A := by
  simp only [divLinear2D_def, LinearMap.neg_apply, PiLp.neg_apply]; ring
@[simp, grind =] theorem divLinear2D_smul (c : ℝ)
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    divLinear2D (c • A) = c * divLinear2D A := by
  simp only [divLinear2D_def, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring
@[simp, grind =] theorem divLinear2D_id : divLinear2D LinearMap.id = 2 := by
  simp only [divLinear2D_def, LinearMap.id_coe, id_eq, Fin.isValue, PiLp.single_apply,
    ↓reduceIte]; norm_num

/-- Componentwise divergence vector $(\mathrm{div}\,F_c)_{c \in \mathrm{Fin}\,m}$ of an
`m`-component linearly varying 2D system flux tensor $\mathcal{F}_c(x) = F_{0,c} + A_c x$. -/
noncomputable def systemDivLinear2D {m : ℕ}
    (A : Fin m → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) : Fin m → ℝ :=
  fun c ↦ divLinear2D (A c)
theorem systemDivLinear2D_def {m : ℕ}
    (A : Fin m → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) :
    systemDivLinear2D A = fun c ↦ divLinear2D (A c) := by rfl
@[simp, grind =] theorem systemDivLinear2D_apply {m : ℕ}
    (A : Fin m → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : Fin m) :
    systemDivLinear2D A c = divLinear2D (A c) := by rfl

section ScalarMesh2D

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [DecidableEq V]
  (M : TriangularMesh2D V E B) (F₀ : EuclideanSpace ℝ (Fin 2))
  (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

/-- Divided interior edge-midpoint flux balance
$V_j^{-1} \sum_{k \in V} \langle \frac{1}{2}(F(x_j) + F(x_k)), \mathbf{n}_{jk}^{\mathrm{trad}}
\rangle$ for an affine 2D flux vector field $F(x) = F_0 + A x$ at vertex `j`. -/
noncomputable def dividedMidpointFluxBalance2D (j : V) : ℝ :=
  (M.dualVolumeEdge j)⁻¹ *
    ∑ k : V, ⟪(2 : ℝ)⁻¹ • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))), M.lumpedNormalTrad j k⟫
theorem dividedMidpointFluxBalance2D_def (j : V) :
    dividedMidpointFluxBalance2D M F₀ A j = (M.dualVolumeEdge j)⁻¹ *
      ∑ k : V, ⟪(2 : ℝ)⁻¹ • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))),
        M.lumpedNormalTrad j k⟫ := by rfl

/-- **Exact 2D divided flux balance at interior nodes**: at any interior node `j` of a conforming
2D triangular mesh with nonzero median-dual area `M.dualVolumeEdge j ≠ 0`, the divided edge-midpoint
flux balance of $F(x) = F_0 + A x$ equals `divLinear2D A`. -/
theorem dividedMidpointFluxBalance2D_eq_divLinear2D {j : V} (hint : M.IsInteriorNode j)
    (hvol : M.dualVolumeEdge j ≠ 0) : dividedMidpointFluxBalance2D M F₀ A j = divLinear2D A := by
  rw [dividedMidpointFluxBalance2D_def,
    M.midpointFluxBalance_affine_eq_trace_mul_dualVolume F₀ A hint, ← divLinear2D_def,
    mul_comm (divLinear2D A), inv_mul_cancel_left₀ hvol]

/-- Boundary-closed divided flux balance on a conforming 2D triangular mesh, combining the
edge-midpoint sum with `M.bdryLinearQuadFlux` and dividing by `M.dualVolumeEdge j`. -/
noncomputable def closedDividedFluxBalance2D (j : V) : ℝ :=
  ((∑ k : V, ⟪(2 : ℝ)⁻¹ • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))), M.lumpedNormalTrad j k⟫) +
    M.bdryLinearQuadFlux (fun x ↦ F₀ + A x) j) / M.dualVolumeEdge j
theorem closedDividedFluxBalance2D_def (j : V) :
    closedDividedFluxBalance2D M F₀ A j =
      ((∑ k : V, ⟪(2 : ℝ)⁻¹ • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))),
          M.lumpedNormalTrad j k⟫) +
        M.bdryLinearQuadFlux (fun x ↦ F₀ + A x) j) / M.dualVolumeEdge j := by rfl

/-- At an interior node `j`, `closedDividedFluxBalance2D` reduces to
`dividedMidpointFluxBalance2D`. -/
theorem closedDividedFluxBalance2D_eq_dividedMidpointFluxBalance2D_of_interior {j : V}
    (hint : M.IsInteriorNode j) :
    closedDividedFluxBalance2D M F₀ A j = dividedMidpointFluxBalance2D M F₀ A j := by
  rw [closedDividedFluxBalance2D_def, dividedMidpointFluxBalance2D_def,
    M.bdryLinearQuadFlux_eq_zero_of_interior (fun x ↦ F₀ + A x) hint, add_zero, div_eq_inv_mul]

/-- **Exact 2D boundary-closed divided flux balance at every node**: at any node `j` (interior or
boundary) with `M.dualVolumeEdge j ≠ 0`, closing the edge-midpoint residual with
`M.bdryLinearQuadFlux` and dividing by `M.dualVolumeEdge j` recovers `divLinear2D A`. -/
theorem closedDividedFluxBalance2D_eq_divLinear2D {j : V} (hvol : M.dualVolumeEdge j ≠ 0) :
    closedDividedFluxBalance2D M F₀ A j = divLinear2D A := by
  rw [closedDividedFluxBalance2D_def, M.closedFluxBalance_affine_eq_trace_mul_dualVolume F₀ A j,
    ← divLinear2D_def, mul_div_cancel_right₀ _ hvol]

end ScalarMesh2D

section SystemMesh2D

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [DecidableEq V]
  (M : TriangularMesh2D V E B) {m : ℕ} (F₀ : Fin m → EuclideanSpace ℝ (Fin 2))
  (A : Fin m → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))

/-- Multi-component integrated midpoint edge flux $\Psi_{jk} \in \mathbb{R}^m$ on a 2D triangular
mesh for a linearly varying system flux tensor $\mathcal{F}_c(x) = F_{0,c} + A_c x$. -/
noncomputable def systemMidpointEdgeFlux2D (j k : V) : Fin m → ℝ :=
  fun c ↦ ⟪(2 : ℝ)⁻¹ • ((F₀ c + A c (M.coord j)) + (F₀ c + A c (M.coord k))),
    M.lumpedNormalTrad j k⟫
theorem systemMidpointEdgeFlux2D_def (j k : V) :
    systemMidpointEdgeFlux2D M F₀ A j k =
      fun c ↦ ⟪(2 : ℝ)⁻¹ • ((F₀ c + A c (M.coord j)) + (F₀ c + A c (M.coord k))),
        M.lumpedNormalTrad j k⟫ := by rfl
@[simp, grind =] theorem systemMidpointEdgeFlux2D_apply (j k : V) (c : Fin m) :
    systemMidpointEdgeFlux2D M F₀ A j k c =
      ⟪(2 : ℝ)⁻¹ • ((F₀ c + A c (M.coord j)) + (F₀ c + A c (M.coord k))),
        M.lumpedNormalTrad j k⟫ := by rfl
@[simp, grind =] theorem systemMidpointEdgeFlux2D_self (j : V) :
    systemMidpointEdgeFlux2D M F₀ A j j = 0 := by ext c; simp

/-- Antisymmetry of the 2D multi-component midpoint edge flux under reversing `(j, k)`. -/
theorem systemMidpointEdgeFlux2D_rev (j k : V) :
    systemMidpointEdgeFlux2D M F₀ A k j = -systemMidpointEdgeFlux2D M F₀ A j k := by
  ext c; simp only [systemMidpointEdgeFlux2D_apply, Pi.neg_apply, M.lumpedNormalTrad_rev j k,
    inner_neg_right, add_comm (F₀ c + A c (M.coord k))]

/-- Divided multi-component midpoint flux balance on a 2D triangular mesh. -/
noncomputable def systemMidpointFluxBalance2D (j : V) : Fin m → ℝ :=
  (M.dualVolumeEdge j)⁻¹ • ∑ k : V, systemMidpointEdgeFlux2D M F₀ A j k
theorem systemMidpointFluxBalance2D_def (j : V) :
    systemMidpointFluxBalance2D M F₀ A j =
      (M.dualVolumeEdge j)⁻¹ • ∑ k : V, systemMidpointEdgeFlux2D M F₀ A j k := by rfl
@[simp, grind =] theorem systemMidpointFluxBalance2D_apply (j : V) (c : Fin m) :
    systemMidpointFluxBalance2D M F₀ A j c = dividedMidpointFluxBalance2D M (F₀ c) (A c) j := by
  simp [systemMidpointFluxBalance2D_def, dividedMidpointFluxBalance2D_def]

/-- **Multi-component 2D divided flux-balance exactness at interior nodes**: for `m` conservation
laws with linearly varying fluxes, `systemMidpointFluxBalance2D` equals `systemDivLinear2D A` at
every interior node `j` with `M.dualVolumeEdge j ≠ 0`. -/
theorem systemMidpointFluxBalance2D_eq_systemDivLinear2D {j : V} (hint : M.IsInteriorNode j)
    (hvol : M.dualVolumeEdge j ≠ 0) :
    systemMidpointFluxBalance2D M F₀ A j = systemDivLinear2D A := by
  ext c; rw [systemMidpointFluxBalance2D_apply, systemDivLinear2D_apply,
    dividedMidpointFluxBalance2D_eq_divLinear2D M (F₀ c) (A c) hint hvol]

/-- Boundary-closed multi-component divided flux balance on a 2D triangular mesh. -/
noncomputable def systemClosedDividedFluxBalance2D (j : V) : Fin m → ℝ :=
  (M.dualVolumeEdge j)⁻¹ • ((∑ k : V, systemMidpointEdgeFlux2D M F₀ A j k) +
    fun c ↦ M.bdryLinearQuadFlux (fun x ↦ F₀ c + A c x) j)
theorem systemClosedDividedFluxBalance2D_def (j : V) :
    systemClosedDividedFluxBalance2D M F₀ A j =
      (M.dualVolumeEdge j)⁻¹ • ((∑ k : V, systemMidpointEdgeFlux2D M F₀ A j k) +
        fun c ↦ M.bdryLinearQuadFlux (fun x ↦ F₀ c + A c x) j) := by rfl
@[simp, grind =] theorem systemClosedDividedFluxBalance2D_apply (j : V) (c : Fin m) :
    systemClosedDividedFluxBalance2D M F₀ A j c = closedDividedFluxBalance2D M (F₀ c) (A c) j := by
  simp [systemClosedDividedFluxBalance2D_def, closedDividedFluxBalance2D_def, div_eq_inv_mul]

/-- **Multi-component 2D boundary-closed divided flux-balance exactness at all nodes**: at every
node `j` (interior or boundary) with `M.dualVolumeEdge j ≠ 0`, `systemClosedDividedFluxBalance2D`
recovers `systemDivLinear2D A`. -/
theorem systemClosedDividedFluxBalance2D_eq_systemDivLinear2D {j : V}
    (hvol : M.dualVolumeEdge j ≠ 0) :
    systemClosedDividedFluxBalance2D M F₀ A j = systemDivLinear2D A := by
  ext c; rw [systemClosedDividedFluxBalance2D_apply, systemDivLinear2D_apply,
    closedDividedFluxBalance2D_eq_divLinear2D M (F₀ c) (A c) hvol]

/-- **2D semi-discrete steady-state preservation for linearly varying system fluxes**: at any
interior node `j` with `M.dualVolumeEdge j ≠ 0` and exact source `source j = systemDivLinear2D A`,
`semiDiscreteBalance` forces `dudt j = 0`. -/
theorem semiDiscreteBalance_dudt_eq_zero_2D {dudt source : V → Fin m → ℝ} {j : V}
    (hint : M.IsInteriorNode j) (hvol : M.dualVolumeEdge j ≠ 0)
    (hsrc : source j = systemDivLinear2D A)
    (hbal : semiDiscreteBalance M.dualVolumeEdge dudt source
      (systemMidpointEdgeFlux2D M F₀ A) j) : dudt j = 0 := by
  refine semiDiscreteBalance_dudt_eq_zero hvol hbal ?_
  rw [← systemMidpointFluxBalance2D_def,
    systemMidpointFluxBalance2D_eq_systemDivLinear2D M F₀ A hint hvol, hsrc]

end SystemMesh2D

/-- On a 2D triangular mesh with linearly ordered vertices, the edge-loop residual of
`systemMidpointEdgeFlux2D` coincides with the node-wise sum at every node. -/
theorem edgeLoopResidual_systemMidpointEdgeFlux2D
    {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [LinearOrder V]
    (M : TriangularMesh2D V E B) {m : ℕ} (F₀ : Fin m → EuclideanSpace ℝ (Fin 2))
    (A : Fin m → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) (j : V) :
    edgeLoopResidual (systemMidpointEdgeFlux2D M F₀ A) j =
      ∑ k : V, systemMidpointEdgeFlux2D M F₀ A j k :=
  edgeLoopResidual_eq_sum_of_antisymm (systemMidpointEdgeFlux2D_rev M F₀ A) j

end FluxExactness2D

/-! ### 4. Divided Flux-Balance Exactness on Conforming 3D Tetrahedral Grids -/

section FluxExactness3D

/-- Exact divergence $\mathrm{div}(F_0 + A x) = \mathrm{tr}(A) = A_{00} + A_{11} + A_{22}$ of an
affine vector field on $\mathbb{R}^3$. -/
noncomputable def divLinear3D
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) : ℝ :=
  A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1 +
    A (EuclideanSpace.single 2 1) 2
theorem divLinear3D_def (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    divLinear3D A = A (EuclideanSpace.single 0 1) 0 + A (EuclideanSpace.single 1 1) 1 +
      A (EuclideanSpace.single 2 1) 2 := by rfl
@[simp, grind =] theorem divLinear3D_zero : divLinear3D 0 = 0 := by simp [divLinear3D_def]
@[simp, grind =] theorem divLinear3D_add
    (A B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    divLinear3D (A + B) = divLinear3D A + divLinear3D B := by
  simp only [divLinear3D_def, LinearMap.add_apply, PiLp.add_apply]; ring
@[simp, grind =] theorem divLinear3D_neg
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    divLinear3D (-A) = -divLinear3D A := by
  simp only [divLinear3D_def, LinearMap.neg_apply, PiLp.neg_apply]; ring
@[simp, grind =] theorem divLinear3D_smul (c : ℝ)
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    divLinear3D (c • A) = c * divLinear3D A := by
  simp only [divLinear3D_def, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring
@[simp, grind =] theorem divLinear3D_id : divLinear3D LinearMap.id = 3 := by
  simp only [divLinear3D_def, LinearMap.id_coe, id_eq, Fin.isValue, PiLp.single_apply,
    ↓reduceIte]; norm_num

/-- Componentwise divergence vector $(\mathrm{div}\,F_c)_{c \in \mathrm{Fin}\,m}$ of an
`m`-component linearly varying 3D system flux tensor $\mathcal{F}_c(x) = F_{0,c} + A_c x$. -/
noncomputable def systemDivLinear3D {m : ℕ}
    (A : Fin m → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) : Fin m → ℝ :=
  fun c ↦ divLinear3D (A c)
theorem systemDivLinear3D_def {m : ℕ}
    (A : Fin m → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) :
    systemDivLinear3D A = fun c ↦ divLinear3D (A c) := by rfl
@[simp, grind =] theorem systemDivLinear3D_apply {m : ℕ}
    (A : Fin m → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (c : Fin m) :
    systemDivLinear3D A c = divLinear3D (A c) := by rfl

section ScalarMesh3D

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [DecidableEq V]
  (M : TetrahedralMesh3D V E B) (F₀ : EuclideanSpace ℝ (Fin 3))
  (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))

/-- Divided interior edge-midpoint flux balance
$V_j^{-1} \sum_{k \in V} \langle \frac{1}{2}(F(x_j) + F(x_k)), \mathbf{n}_{jk}^{\mathrm{trad}}
\rangle$ for an affine 3D flux vector field $F(x) = F_0 + A x$ at vertex `j`. -/
noncomputable def dividedMidpointFluxBalance3D (j : V) : ℝ :=
  (M.dualVolumeEdge j)⁻¹ *
    ∑ k : V, ⟪(2 : ℝ)⁻¹ • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))), M.lumpedNormalTrad j k⟫
theorem dividedMidpointFluxBalance3D_def (j : V) :
    dividedMidpointFluxBalance3D M F₀ A j = (M.dualVolumeEdge j)⁻¹ *
      ∑ k : V, ⟪(2 : ℝ)⁻¹ • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))),
        M.lumpedNormalTrad j k⟫ := by rfl

/-- **Exact 3D divided flux balance at interior nodes**: at any interior node `j` of a conforming
3D tetrahedral mesh with nonzero median-dual volume `M.dualVolumeEdge j ≠ 0`, the divided
edge-midpoint flux balance of $F(x) = F_0 + A x$ equals `divLinear3D A`. -/
theorem dividedMidpointFluxBalance3D_eq_divLinear3D {j : V} (hint : M.IsInteriorNode j)
    (hvol : M.dualVolumeEdge j ≠ 0) : dividedMidpointFluxBalance3D M F₀ A j = divLinear3D A := by
  rw [dividedMidpointFluxBalance3D_def,
    M.midpointFluxBalance_affine_eq_trace_mul_dualVolume F₀ A hint, ← divLinear3D_def,
    mul_comm (divLinear3D A), inv_mul_cancel_left₀ hvol]

/-- Boundary-closed divided flux balance on a conforming 3D tetrahedral mesh, combining the
edge-midpoint sum with `M.bdryLinearQuadFlux` and dividing by `M.dualVolumeEdge j`. -/
noncomputable def closedDividedFluxBalance3D (j : V) : ℝ :=
  ((∑ k : V, ⟪(2 : ℝ)⁻¹ • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))), M.lumpedNormalTrad j k⟫) +
    M.bdryLinearQuadFlux (fun x ↦ F₀ + A x) j) / M.dualVolumeEdge j
theorem closedDividedFluxBalance3D_def (j : V) :
    closedDividedFluxBalance3D M F₀ A j =
      ((∑ k : V, ⟪(2 : ℝ)⁻¹ • ((F₀ + A (M.coord j)) + (F₀ + A (M.coord k))),
          M.lumpedNormalTrad j k⟫) +
        M.bdryLinearQuadFlux (fun x ↦ F₀ + A x) j) / M.dualVolumeEdge j := by rfl

/-- At an interior node `j`, `closedDividedFluxBalance3D` reduces to
`dividedMidpointFluxBalance3D`. -/
theorem closedDividedFluxBalance3D_eq_dividedMidpointFluxBalance3D_of_interior {j : V}
    (hint : M.IsInteriorNode j) :
    closedDividedFluxBalance3D M F₀ A j = dividedMidpointFluxBalance3D M F₀ A j := by
  rw [closedDividedFluxBalance3D_def, dividedMidpointFluxBalance3D_def,
    M.bdryLinearQuadFlux_eq_zero_of_interior (fun x ↦ F₀ + A x) hint, add_zero, div_eq_inv_mul]

/-- **Exact 3D boundary-closed divided flux balance at every node**: at any node `j` (interior or
boundary) with `M.dualVolumeEdge j ≠ 0`, closing the edge-midpoint residual with
`M.bdryLinearQuadFlux` and dividing by `M.dualVolumeEdge j` recovers `divLinear3D A`. -/
theorem closedDividedFluxBalance3D_eq_divLinear3D {j : V} (hvol : M.dualVolumeEdge j ≠ 0) :
    closedDividedFluxBalance3D M F₀ A j = divLinear3D A := by
  rw [closedDividedFluxBalance3D_def, M.closedFluxBalance_affine_eq_trace_mul_dualVolume F₀ A j,
    ← divLinear3D_def, mul_div_cancel_right₀ _ hvol]

end ScalarMesh3D

section SystemMesh3D

variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [DecidableEq V]
  (M : TetrahedralMesh3D V E B) {m : ℕ} (F₀ : Fin m → EuclideanSpace ℝ (Fin 3))
  (A : Fin m → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))

/-- Multi-component integrated midpoint edge flux $\Psi_{jk} \in \mathbb{R}^m$ on a 3D tetrahedral
mesh for a linearly varying system flux tensor $\mathcal{F}_c(x) = F_{0,c} + A_c x$. -/
noncomputable def systemMidpointEdgeFlux3D (j k : V) : Fin m → ℝ :=
  fun c ↦ ⟪(2 : ℝ)⁻¹ • ((F₀ c + A c (M.coord j)) + (F₀ c + A c (M.coord k))),
    M.lumpedNormalTrad j k⟫
theorem systemMidpointEdgeFlux3D_def (j k : V) :
    systemMidpointEdgeFlux3D M F₀ A j k =
      fun c ↦ ⟪(2 : ℝ)⁻¹ • ((F₀ c + A c (M.coord j)) + (F₀ c + A c (M.coord k))),
        M.lumpedNormalTrad j k⟫ := by rfl
@[simp, grind =] theorem systemMidpointEdgeFlux3D_apply (j k : V) (c : Fin m) :
    systemMidpointEdgeFlux3D M F₀ A j k c =
      ⟪(2 : ℝ)⁻¹ • ((F₀ c + A c (M.coord j)) + (F₀ c + A c (M.coord k))),
        M.lumpedNormalTrad j k⟫ := by rfl
@[simp, grind =] theorem systemMidpointEdgeFlux3D_self (j : V) :
    systemMidpointEdgeFlux3D M F₀ A j j = 0 := by ext c; simp

/-- Antisymmetry of the 3D multi-component midpoint edge flux under reversing `(j, k)`. -/
theorem systemMidpointEdgeFlux3D_rev (j k : V) :
    systemMidpointEdgeFlux3D M F₀ A k j = -systemMidpointEdgeFlux3D M F₀ A j k := by
  ext c; simp only [systemMidpointEdgeFlux3D_apply, Pi.neg_apply, M.lumpedNormalTrad_rev j k,
    inner_neg_right, add_comm (F₀ c + A c (M.coord k))]

/-- Divided multi-component midpoint flux balance on a 3D tetrahedral mesh. -/
noncomputable def systemMidpointFluxBalance3D (j : V) : Fin m → ℝ :=
  (M.dualVolumeEdge j)⁻¹ • ∑ k : V, systemMidpointEdgeFlux3D M F₀ A j k
theorem systemMidpointFluxBalance3D_def (j : V) :
    systemMidpointFluxBalance3D M F₀ A j =
      (M.dualVolumeEdge j)⁻¹ • ∑ k : V, systemMidpointEdgeFlux3D M F₀ A j k := by rfl
@[simp, grind =] theorem systemMidpointFluxBalance3D_apply (j : V) (c : Fin m) :
    systemMidpointFluxBalance3D M F₀ A j c = dividedMidpointFluxBalance3D M (F₀ c) (A c) j := by
  simp [systemMidpointFluxBalance3D_def, dividedMidpointFluxBalance3D_def]

/-- **Multi-component 3D divided flux-balance exactness at interior nodes**: for `m` conservation
laws with linearly varying fluxes, `systemMidpointFluxBalance3D` equals `systemDivLinear3D A` at
every interior node `j` with `M.dualVolumeEdge j ≠ 0`. -/
theorem systemMidpointFluxBalance3D_eq_systemDivLinear3D {j : V} (hint : M.IsInteriorNode j)
    (hvol : M.dualVolumeEdge j ≠ 0) :
    systemMidpointFluxBalance3D M F₀ A j = systemDivLinear3D A := by
  ext c; rw [systemMidpointFluxBalance3D_apply, systemDivLinear3D_apply,
    dividedMidpointFluxBalance3D_eq_divLinear3D M (F₀ c) (A c) hint hvol]

/-- Boundary-closed multi-component divided flux balance on a 3D tetrahedral mesh. -/
noncomputable def systemClosedDividedFluxBalance3D (j : V) : Fin m → ℝ :=
  (M.dualVolumeEdge j)⁻¹ • ((∑ k : V, systemMidpointEdgeFlux3D M F₀ A j k) +
    fun c ↦ M.bdryLinearQuadFlux (fun x ↦ F₀ c + A c x) j)
theorem systemClosedDividedFluxBalance3D_def (j : V) :
    systemClosedDividedFluxBalance3D M F₀ A j =
      (M.dualVolumeEdge j)⁻¹ • ((∑ k : V, systemMidpointEdgeFlux3D M F₀ A j k) +
        fun c ↦ M.bdryLinearQuadFlux (fun x ↦ F₀ c + A c x) j) := by rfl
@[simp, grind =] theorem systemClosedDividedFluxBalance3D_apply (j : V) (c : Fin m) :
    systemClosedDividedFluxBalance3D M F₀ A j c = closedDividedFluxBalance3D M (F₀ c) (A c) j := by
  simp [systemClosedDividedFluxBalance3D_def, closedDividedFluxBalance3D_def, div_eq_inv_mul]

/-- **Multi-component 3D boundary-closed divided flux-balance exactness at all nodes**: at every
node `j` (interior or boundary) with `M.dualVolumeEdge j ≠ 0`, `systemClosedDividedFluxBalance3D`
recovers `systemDivLinear3D A`. -/
theorem systemClosedDividedFluxBalance3D_eq_systemDivLinear3D {j : V}
    (hvol : M.dualVolumeEdge j ≠ 0) :
    systemClosedDividedFluxBalance3D M F₀ A j = systemDivLinear3D A := by
  ext c; rw [systemClosedDividedFluxBalance3D_apply, systemDivLinear3D_apply,
    closedDividedFluxBalance3D_eq_divLinear3D M (F₀ c) (A c) hvol]

/-- **3D semi-discrete steady-state preservation for linearly varying system fluxes**: at any
interior node `j` with `M.dualVolumeEdge j ≠ 0` and exact source `source j = systemDivLinear3D A`,
`semiDiscreteBalance` forces `dudt j = 0`. -/
theorem semiDiscreteBalance_dudt_eq_zero_3D {dudt source : V → Fin m → ℝ} {j : V}
    (hint : M.IsInteriorNode j) (hvol : M.dualVolumeEdge j ≠ 0)
    (hsrc : source j = systemDivLinear3D A)
    (hbal : semiDiscreteBalance M.dualVolumeEdge dudt source
      (systemMidpointEdgeFlux3D M F₀ A) j) : dudt j = 0 := by
  refine semiDiscreteBalance_dudt_eq_zero hvol hbal ?_
  rw [← systemMidpointFluxBalance3D_def,
    systemMidpointFluxBalance3D_eq_systemDivLinear3D M F₀ A hint hvol, hsrc]

end SystemMesh3D

/-- On a 3D tetrahedral mesh with linearly ordered vertices, the edge-loop residual of
`systemMidpointEdgeFlux3D` coincides with the node-wise sum at every node. -/
theorem edgeLoopResidual_systemMidpointEdgeFlux3D
    {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [LinearOrder V]
    (M : TetrahedralMesh3D V E B) {m : ℕ} (F₀ : Fin m → EuclideanSpace ℝ (Fin 3))
    (A : Fin m → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (j : V) :
    edgeLoopResidual (systemMidpointEdgeFlux3D M F₀ A) j =
      ∑ k : V, systemMidpointEdgeFlux3D M F₀ A j k :=
  edgeLoopResidual_eq_sum_of_antisymm (systemMidpointEdgeFlux3D_rev M F₀ A) j

end FluxExactness3D

/-! ### 5. Concrete Non-Degenerate Mesh Witness and Hypothesis Sharpness -/

section SharpnessWitness

/-- Conforming single-triangle 2D mesh on the unit right triangle `unitTriangle2D` with vertices
`(0, 0), (1, 0), (0, 1)` and three counterclockwise boundary edges `1 → 2`, `2 → 0`, `0 → 1`. -/
noncomputable def dividedFluxBalanceWitnessMesh2D : TriangularMesh2D (Fin 3) Unit (Fin 3) where
  coord := unitTriangle2D
  elem _ i := i
  elem_injective _ := Function.injective_id
  bdry b s := if s = 0 then b + 1 else b + 2
  bdry_ne b := by fin_cases b <;> decide
  conforming _ _ _ := by
    rw [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    fin_cases b <;> simp

/-- At vertex `0` of `dividedFluxBalanceWitnessMesh2D`, the nodal median-dual area equals
`1 / 6 > 0`, confirming non-vacuity of the `M.dualVolumeEdge j ≠ 0` domain guard. -/
theorem dividedFluxBalanceWitnessMesh2D_dualVolume_zero :
    dividedFluxBalanceWitnessMesh2D.dualVolumeEdge 0 = 1 / 6 := by
  rw [dividedFluxBalanceWitnessMesh2D.dualVolumeEdge_eq_elm, TriangularMesh2D.dualVolumeElm_def,
    Fintype.sum_unique, Fin.sum_univ_three]
  have harea : dividedFluxBalanceWitnessMesh2D.elemArea () = 1 / 2 := by
    rw [TriangularMesh2D.elemArea_def, TriangularMesh2D.elemCoords_def]
    exact signedArea2D_unitTriangle2D
  have helem : ∀ a : Fin 3, dividedFluxBalanceWitnessMesh2D.elem () a = a := fun _ ↦ rfl
  simp only [helem, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, harea]; norm_num

/-- **Sharpness of `IsInteriorNode` in `dividedMidpointFluxBalance2D_eq_divLinear2D`**:
at boundary vertex `0` of `dividedFluxBalanceWitnessMesh2D` (where `dualVolumeEdge 0 = 1 / 6 ≠ 0`),
for the constant nonzero flux $F(x) = (1, 0)$ (`A = 0`), `closedDividedFluxBalance2D` equals
`divLinear2D 0 = 0`, whereas the unclosed `dividedMidpointFluxBalance2D` equals `3 ≠ 0`. -/
theorem dividedMidpointFluxBalance2D_boundary_ne_divLinear2D :
    dividedFluxBalanceWitnessMesh2D.dualVolumeEdge 0 ≠ 0 ∧
      closedDividedFluxBalance2D dividedFluxBalanceWitnessMesh2D (EuclideanSpace.single 0 1) 0 0 =
        divLinear2D 0 ∧
      dividedMidpointFluxBalance2D dividedFluxBalanceWitnessMesh2D (EuclideanSpace.single 0 1) 0 0 ≠
        divLinear2D 0 := by
  have hvol_eq : dividedFluxBalanceWitnessMesh2D.dualVolumeEdge 0 = 1 / 6 :=
    dividedFluxBalanceWitnessMesh2D_dualVolume_zero
  have hvol : dividedFluxBalanceWitnessMesh2D.dualVolumeEdge 0 ≠ 0 := by rw [hvol_eq]; norm_num
  refine ⟨hvol, closedDividedFluxBalance2D_eq_divLinear2D _ _ _ hvol, ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hclosed :=
    dividedFluxBalanceWitnessMesh2D.closedFluxBalance_affine_eq_trace_mul_dualVolume e₀ 0 0
  have hbdry : dividedFluxBalanceWitnessMesh2D.bdryLinearQuadFlux (fun _ ↦ e₀) 0 = -(1 / 2) := by
    rw [TriangularMesh2D.bdryLinearQuadFlux_def, Fin.sum_univ_three]
    have hb : ∀ b s, dividedFluxBalanceWitnessMesh2D.bdry b s = if s = 0 then b + 1 else b + 2 :=
      fun _ _ ↦ rfl
    have hc : dividedFluxBalanceWitnessMesh2D.coord = unitTriangle2D := rfl
    simp only [e₀, TriangularMesh2D.bdryNormal_def, hb, hc, unitTriangle2D_def, Fin.isValue,
      Fin.reduceAdd, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, PiLp.inner_apply,
      Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, edgeNormal2D_apply_zero,
      edgeNormal2D_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      PiLp.single_apply, RCLike.inner_apply, conj_trivial]
    norm_num
  simp only [LinearMap.zero_apply, PiLp.zero_apply, add_zero, zero_mul] at hclosed
  have hmid : (∑ k : Fin 3, ⟪(2 : ℝ)⁻¹ • (e₀ + e₀),
      dividedFluxBalanceWitnessMesh2D.lumpedNormalTrad 0 k⟫) = 1 / 2 := by linarith
  rw [dividedMidpointFluxBalance2D_def, divLinear2D_zero]
  simp only [LinearMap.zero_apply, add_zero]
  rw [hmid, hvol_eq]; norm_num

end SharpnessWitness

end Papers.arxiv_2502_00778
