module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Nicole Aretz, Marco
   Tezzele, Thomas Richter, Peter Benner, Karen E. Willcox, "Non-intrusive reduced-order
   modeling for dynamical systems with spatially localized features", arXiv:2501.04400,
   https://arxiv.org/abs/2501.04400, DOI: https://doi.org/10.1016/j.cma.2025.118115. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2501_04400.ComputationalCost
public import Papers.arxiv_2501_04400.CoupledInference

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Pine Island Glacier Ice Thickness Dynamics, Basal Melt Localization, and Surrogate Error Metrics

Subsection 5.2 of Gkimisis, Aretz, Tezzele, Richter, Benner, and Willcox, *Non-intrusive
reduced-order modeling for dynamical systems with spatially localized features*
(`arXiv:2501.04400`), formalized in `namespace Papers.«arxiv-2501.04400»`:
1. **2D spatial operators and floating-ice hydrostatics**: `Papers.«arxiv-2501.04400».Plane2D`,
   `Papers.«arxiv-2501.04400».grad2D`, `Papers.«arxiv-2501.04400».div2D`,
   `Papers.«arxiv-2501.04400».diffusiveFlux2D`,
   `Papers.«arxiv-2501.04400».floatingHeight`, and `Papers.«arxiv-2501.04400».IsFloatingIce`.
2. **Basal melt constitutive law and displayed indicator discrepancy**: printed `>` formula
   `Papers.«arxiv-2501.04400».basalMeltLiteral` vs. floating-ice `<` law
   `Papers.«arxiv-2501.04400».basalMelt`, nonzero-rate
   characterizations, and a smooth 2D counterexample under physical parameters.
3. **Ice thickness PDE residual, grounded `α`-independence, and coupled ROM-sFOM bridge**:
   `Papers.«arxiv-2501.04400».iceThicknessResidual`,
   `Papers.«arxiv-2501.04400».IsHomogeneousNeumannOn`,
   `Papers.«arxiv-2501.04400».IsIceThicknessSolutionOn`, grounded affine-linearity and
   `α`-independence, and
   Galerkin projection connecting grounded OpInf and floating sFOM subdomains.
4. **Total ice mass and surrogate error metrics**: `Papers.«arxiv-2501.04400».totalIceMass`,
   `Papers.«arxiv-2501.04400».totalIceMassRelError`, `Papers.«arxiv-2501.04400».meanIceThickness`,
   `Papers.«arxiv-2501.04400».nodalNormalizedThicknessError`,
   `Papers.«arxiv-2501.04400».falseFloatingCount`, and
   `Papers.«arxiv-2501.04400».falseFloatingRate`.

## Main declarations

`Papers.«arxiv-2501.04400».Plane2D`, `Papers.«arxiv-2501.04400».grad2D`,
`Papers.«arxiv-2501.04400».div2D`,
`Papers.«arxiv-2501.04400».div2D_smul_field`, `Papers.«arxiv-2501.04400».diffusiveFlux2D`,
`Papers.«arxiv-2501.04400».inner_grad2D_diffusiveFlux2D_pos`,
`Papers.«arxiv-2501.04400».floatingHeight`,
`Papers.«arxiv-2501.04400».floatingHeight_pos_of_bedrock_neg`,
`Papers.«arxiv-2501.04400».abs_bedrock_lt_floatingHeight`,
`Papers.«arxiv-2501.04400».IsFloatingIce`, `Papers.«arxiv-2501.04400».basalMeltLiteral`,
`Papers.«arxiv-2501.04400».basalMelt`,
`Papers.«arxiv-2501.04400».basalMelt_eq_iff_isFloatingIce`,
`Papers.«arxiv-2501.04400».basalMelt_eq_zero_iff_not_isFloatingIce`,
`Papers.«arxiv-2501.04400».basalMeltLiteral_ne_basalMelt_of_ne`,
`Papers.«arxiv-2501.04400».exists_pineIsland_basalMeltLiteral_discrepancy`,
`Papers.«arxiv-2501.04400».iceThicknessResidual`,
`Papers.«arxiv-2501.04400».IsHomogeneousNeumannOn`,
`Papers.«arxiv-2501.04400».IsIceThicknessSolutionOn`,
`Papers.«arxiv-2501.04400».exists_isIceThicknessSolutionOn_twenty_years`,
`Papers.«arxiv-2501.04400».iceAdvectionDiffusionOp`,
`Papers.«arxiv-2501.04400».iceAdvectionDiffusionOp_linear`,
`Papers.«arxiv-2501.04400».grounded_spatialOp_affine`,
`Papers.«arxiv-2501.04400».iceThicknessResidual_eq_on_grounded_subdomain`,
`Papers.«arxiv-2501.04400».discreteBasalMelt`,
`Papers.«arxiv-2501.04400».semiDiscreteIceField`,
`Papers.«arxiv-2501.04400».coupledBasis_transpose_mulVec_semiDiscreteIceField`,
`Papers.«arxiv-2501.04400».coupledLinearRomField_interface_restrictVec`,
`Papers.«arxiv-2501.04400».hasDerivAt_coupled_ice_galerkin_of_grounded`,
`Papers.«arxiv-2501.04400».pineIslandGlacier_coupled_dimensions_and_speedups`,
`Papers.«arxiv-2501.04400».totalIceMass`,
`Papers.«arxiv-2501.04400».totalIceMassRelError`, `Papers.«arxiv-2501.04400».meanIceThickness`,
`Papers.«arxiv-2501.04400».nodalNormalizedThicknessError`,
`Papers.«arxiv-2501.04400».falseFloatingCount`,
`Papers.«arxiv-2501.04400».falseFloatingRate`, `Papers.«arxiv-2501.04400».falseFloatingRate_le_one`,
`Papers.«arxiv-2501.04400».falseFloatingRate_eq_zero_iff`,
`Papers.«arxiv-2501.04400».falseFloatingRate_comm`,
`Papers.«arxiv-2501.04400».falseFloatingRate_triangle`,
`Papers.«arxiv-2501.04400».falseFloatingRate_splitState_of_grounded`.

## Source correspondence

- `sfom_opinf.tex` (`arXiv:2501.04400`, Subsection 5.2):
  - `\label{diffusion}`: `Papers.«arxiv-2501.04400».Plane2D`, `Papers.«arxiv-2501.04400».grad2D`,
    `Papers.«arxiv-2501.04400».div2D`,
    `Papers.«arxiv-2501.04400».div2D_smul_field`, `Papers.«arxiv-2501.04400».diffusiveFlux2D`,
    `Papers.«arxiv-2501.04400».inner_grad2D_diffusiveFlux2D_pos`,
    `Papers.«arxiv-2501.04400».iceThicknessResidual`,
    `Papers.«arxiv-2501.04400».IsHomogeneousNeumannOn`,
    `Papers.«arxiv-2501.04400».IsIceThicknessSolutionOn`,
    `Papers.«arxiv-2501.04400».iceAdvectionDiffusionOp`.
  - `\label{eq:floating-condition}`: `Papers.«arxiv-2501.04400».floatingHeight`,
    `Papers.«arxiv-2501.04400».floatingHeight_pos_of_bedrock_neg`,
    `Papers.«arxiv-2501.04400».abs_bedrock_lt_floatingHeight`,
    `Papers.«arxiv-2501.04400».IsFloatingIce`.
  - `\label{basal_melt}`: `Papers.«arxiv-2501.04400».basalMeltLiteral`,
    `Papers.«arxiv-2501.04400».basalMelt`,
    `Papers.«arxiv-2501.04400».basalMelt_eq_iff_isFloatingIce`,
    `Papers.«arxiv-2501.04400».basalMelt_eq_zero_iff_not_isFloatingIce`,
    `Papers.«arxiv-2501.04400».basalMeltLiteral_ne_basalMelt_of_ne`,
    `Papers.«arxiv-2501.04400».exists_pineIsland_basalMeltLiteral_discrepancy`,
    `Papers.«arxiv-2501.04400».iceThicknessResidual_eq_on_grounded_subdomain`.
  - `\label{fig:ice1}`, `\label{tab:hyp_ice}`, `\label{fig:50_states}`:
    `Papers.«arxiv-2501.04400».discreteBasalMelt`, `Papers.«arxiv-2501.04400».semiDiscreteIceField`,
    `Papers.«arxiv-2501.04400».coupledBasis_transpose_mulVec_semiDiscreteIceField`,
    `Papers.«arxiv-2501.04400».coupledLinearRomField_interface_restrictVec`,
    `Papers.«arxiv-2501.04400».hasDerivAt_coupled_ice_galerkin_of_grounded`,
    `Papers.«arxiv-2501.04400».pineIslandGlacier_coupled_dimensions_and_speedups`.
  - `\label{fig:ice_err_time}`, `\label{fig:ice_mass}`, `\label{fig:false_floating}`,
    `\label{fig:0_states}`: `Papers.«arxiv-2501.04400».totalIceMass`,
    `Papers.«arxiv-2501.04400».totalIceMassRelError`,
    `Papers.«arxiv-2501.04400».meanIceThickness`,
    `Papers.«arxiv-2501.04400».nodalNormalizedThicknessError`,
    `Papers.«arxiv-2501.04400».falseFloatingCount`, `Papers.«arxiv-2501.04400».falseFloatingRate`,
    `Papers.«arxiv-2501.04400».falseFloatingRate_le_one`,
    `Papers.«arxiv-2501.04400».falseFloatingRate_eq_zero_iff`,
    `Papers.«arxiv-2501.04400».falseFloatingRate_comm`,
    `Papers.«arxiv-2501.04400».falseFloatingRate_triangle`,
    `Papers.«arxiv-2501.04400».falseFloatingRate_splitState_of_grounded`.

## Formalization notes

- **Reversed indicator inequality in `\label{basal_melt}`** (`arXiv:2501.04400`,
  `sfom_opinf.tex`, Subsection 5.2.1): `\label{eq:floating-condition}` defines floating ice by
  $h(z) < h_f(z) := -(\rho_{\mathrm{water}} / \rho_{\mathrm{ice}}) b(z)$, and the prose states that
  $m_b(h, \alpha)$ applies melt rate $\alpha$ at these positions while no melting occurs when
  `\label{eq:floating-condition}` fails (grounded ice). The displayed equation `\label{basal_melt}`
  prints $m_b(h, \alpha) = \alpha \mathds{1}_{\{h(z) > h_f(z)\}}$ with $>$ instead of $<$. Both
  `Papers.«arxiv-2501.04400».basalMeltLiteral` and `Papers.«arxiv-2501.04400».basalMelt` are
  formalized here, together with
  `Papers.«arxiv-2501.04400».exists_pineIsland_basalMeltLiteral_discrepancy`; downstream PDE and
  coupled ROM-sFOM
  theorems use `Papers.«arxiv-2501.04400».basalMelt`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ContDiff InnerProductSpace

namespace Papers.arxiv_2501_04400

/-! ### 1. 2D spatial differential operators, diffusive flux, and floating-ice hydrostatics -/

section SpatialOperatorsAndFloating

/-- Two-dimensional Euclidean spatial plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Two-dimensional spatial gradient `∇h(z) ∈ Plane2D` of `h : Plane2D → ℝ` at `z`. -/
noncomputable def grad2D (h : Plane2D → ℝ) (z : Plane2D) : Plane2D :=
  WithLp.toLp 2 fun j : Fin 2 ↦ fderiv ℝ h z (EuclideanSpace.single j 1)
/-- Definitional expansion of `Papers.«arxiv-2501.04400».grad2D`. -/
theorem grad2D_def (h : Plane2D → ℝ) (z : Plane2D) :
    grad2D h z = WithLp.toLp 2 fun j : Fin 2 ↦ fderiv ℝ h z (EuclideanSpace.single j 1) := rfl
@[simp, grind =] theorem grad2D_ofLp_apply (h : Plane2D → ℝ) (z : Plane2D) (j : Fin 2) :
    (grad2D h z).ofLp j = fderiv ℝ h z (EuclideanSpace.single j 1) := rfl
@[simp, grind =] theorem grad2D_zero (z : Plane2D) : grad2D (0 : Plane2D → ℝ) z = 0 := by
  ext j; simp [grad2D_def]
/-- Gradient of a constant scalar field vanishes. -/
theorem grad2D_const (c : ℝ) (z : Plane2D) : grad2D (fun _ ↦ c) z = 0 := by ext j; simp [grad2D_def]
/-- Gradient of a sum of scalar fields differentiable at `z`. -/
theorem grad2D_add {h₁ h₂ : Plane2D → ℝ} {z : Plane2D}
    (hh₁ : DifferentiableAt ℝ h₁ z) (hh₂ : DifferentiableAt ℝ h₂ z) :
    grad2D (h₁ + h₂) z = grad2D h₁ z + grad2D h₂ z := by
  ext j; simp [grad2D_def, fderiv_add hh₁ hh₂]
/-- Gradient commutes with scalar multiplication for a field differentiable at `z`. -/
theorem grad2D_smul {h : Plane2D → ℝ} {z : Plane2D} (c : ℝ) (hh : DifferentiableAt ℝ h z) :
    grad2D (c • h) z = c • grad2D h z := by ext j; simp [grad2D_def, fderiv_const_smul hh]
/-- Riesz representation identity: `⟪grad2D h z, w⟫_ℝ = fderiv ℝ h z w` for every `w : Plane2D`. -/
theorem inner_grad2D_eq_fderiv (h : Plane2D → ℝ) (z w : Plane2D) :
    ⟪grad2D h z, w⟫_ℝ = fderiv ℝ h z w := by
  have hw : w = ∑ j : Fin 2, w.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two]
  conv_rhs => rw [hw]
  rw [map_sum]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, grad2D_ofLp_apply]
/-- If `w : Plane2D → ℝ` is `C²`, then `grad2D w` is differentiable at every `z : Plane2D`. -/
theorem differentiableAt_grad2D_of_contDiff {w : Plane2D → ℝ} (hw : ContDiff ℝ (2 : ℕ) w)
    (z : Plane2D) : DifferentiableAt ℝ (grad2D w) z := by
  have hcoord : DifferentiableAt ℝ
      (fun y : Plane2D ↦ fun j : Fin 2 ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) z := by
    rw [differentiableAt_pi]; intro j
    have hj : ContDiff ℝ (1 : ℕ) (fun y : Plane2D ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) :=
      (hw.contDiff_fderiv_apply (m := (1 : ℕ)) (by norm_num)).comp
        (contDiff_id.prodMk contDiff_const)
    exact (hj.differentiable one_ne_zero) z
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.differentiableAt.comp z hcoord

/-- Two-dimensional spatial divergence `∇ · F(z) = ∑_{j=0}^1 ∂F_j/∂z_j(z)` of `F` at `z`. -/
noncomputable def div2D (F : Plane2D → Plane2D) (z : Plane2D) : ℝ :=
  ∑ j : Fin 2, (fderiv ℝ F z (EuclideanSpace.single j 1)).ofLp j
/-- Definitional expansion of `Papers.«arxiv-2501.04400».div2D`. -/
theorem div2D_def (F : Plane2D → Plane2D) (z : Plane2D) :
    div2D F z = ∑ j : Fin 2, (fderiv ℝ F z (EuclideanSpace.single j 1)).ofLp j := rfl
@[simp, grind =] theorem div2D_zero (z : Plane2D) : div2D (0 : Plane2D → Plane2D) z = 0 := by
  simp [div2D_def]
/-- Divergence of a constant vector field vanishes. -/
theorem div2D_const (v₀ : Plane2D) (z : Plane2D) : div2D (fun _ ↦ v₀) z = 0 := by simp [div2D_def]
/-- Divergence of a sum of vector fields differentiable at `z`. -/
theorem div2D_add {F G : Plane2D → Plane2D} {z : Plane2D}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    div2D (F + G) z = div2D F z + div2D G z := by
  simp only [div2D_def, fderiv_add hF hG, add_apply, WithLp.ofLp_add, Pi.add_apply,
    Finset.sum_add_distrib]
/-- Divergence commutes with constant scalar multiplication for `F` differentiable at `z`. -/
theorem div2D_smul {F : Plane2D → Plane2D} {z : Plane2D} (c : ℝ) (hF : DifferentiableAt ℝ F z) :
    div2D (c • F) z = c * div2D F z := by
  simp only [div2D_def, fderiv_const_smul hF, smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ← Finset.mul_sum]
/-- **Advective divergence product rule**: for `h` and `v` differentiable at `z`,
`div2D (fun y ↦ h y • v y) z = ⟪grad2D h z, v z⟫_ℝ + h z * div2D v z`. -/
theorem div2D_smul_field {h : Plane2D → ℝ} {v : Plane2D → Plane2D} {z : Plane2D}
    (hh : DifferentiableAt ℝ h z) (hv : DifferentiableAt ℝ v z) :
    div2D (fun y ↦ h y • v y) z = ⟪grad2D h z, v z⟫_ℝ + h z * div2D v z := by
  have hf := (hh.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  change div2D (h • v) z = ⟪grad2D h z, v z⟫_ℝ + h z * div2D v z; rw [div2D_def, hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [add_comm]; congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, grad2D_ofLp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Stabilizing diffusive vector flux `D ∇h(z) ∈ Plane2D` for `D : Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def diffusiveFlux2D (D : Matrix (Fin 2) (Fin 2) ℝ) (h : Plane2D → ℝ)
    (z : Plane2D) : Plane2D := WithLp.toLp 2 (D *ᵥ (grad2D h z).ofLp)
/-- Definitional expansion of `Papers.«arxiv-2501.04400».diffusiveFlux2D`. -/
theorem diffusiveFlux2D_def (D : Matrix (Fin 2) (Fin 2) ℝ) (h : Plane2D → ℝ) (z : Plane2D) :
    diffusiveFlux2D D h z = WithLp.toLp 2 (D *ᵥ (grad2D h z).ofLp) := rfl
@[simp, grind =] theorem diffusiveFlux2D_ofLp_apply (D : Matrix (Fin 2) (Fin 2) ℝ)
    (h : Plane2D → ℝ) (z : Plane2D) (j : Fin 2) :
    (diffusiveFlux2D D h z).ofLp j = (D *ᵥ (grad2D h z).ofLp) j := rfl
@[simp, grind =] theorem diffusiveFlux2D_zero_left (h : Plane2D → ℝ) (z : Plane2D) :
    diffusiveFlux2D 0 h z = 0 := by ext j; simp [diffusiveFlux2D_def]
@[simp, grind =] theorem diffusiveFlux2D_zero_right (D : Matrix (Fin 2) (Fin 2) ℝ) (z : Plane2D) :
    diffusiveFlux2D D 0 z = 0 := by ext j; simp [diffusiveFlux2D_def]
/-- Diffusive flux of a constant scalar field vanishes. -/
theorem diffusiveFlux2D_const (D : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (z : Plane2D) :
    diffusiveFlux2D D (fun _ ↦ c) z = 0 := by ext j; simp [diffusiveFlux2D_def, grad2D_const]
/-- Diffusive flux preserves addition of scalar fields differentiable at `z`. -/
theorem diffusiveFlux2D_add (D : Matrix (Fin 2) (Fin 2) ℝ) {h₁ h₂ : Plane2D → ℝ} {z : Plane2D}
    (hh₁ : DifferentiableAt ℝ h₁ z) (hh₂ : DifferentiableAt ℝ h₂ z) :
    diffusiveFlux2D D (h₁ + h₂) z = diffusiveFlux2D D h₁ z + diffusiveFlux2D D h₂ z := by
  ext j; simp [diffusiveFlux2D_def, grad2D_add hh₁ hh₂, Matrix.mulVec_add]
/-- Diffusive flux commutes with scalar multiplication for a field differentiable at `z`. -/
theorem diffusiveFlux2D_smul (D : Matrix (Fin 2) (Fin 2) ℝ) {h : Plane2D → ℝ} {z : Plane2D}
    (c : ℝ) (hh : DifferentiableAt ℝ h z) :
    diffusiveFlux2D D (c • h) z = c • diffusiveFlux2D D h z := by
  ext j; simp [diffusiveFlux2D_def, grad2D_smul c hh, Matrix.mulVec_smul]
/-- For any `C²` scalar field `w : Plane2D → ℝ`, `diffusiveFlux2D D w` is differentiable at `z`. -/
theorem differentiableAt_diffusiveFlux2D_of_contDiff (D : Matrix (Fin 2) (Fin 2) ℝ)
    {w : Plane2D → ℝ} (hw : ContDiff ℝ (2 : ℕ) w) (z : Plane2D) :
    DifferentiableAt ℝ (diffusiveFlux2D D w) z := by
  let eLp := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hg : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ (grad2D w y).ofLp k) z := fun k ↦ by
    have hd := eLp.differentiableAt.comp z (differentiableAt_grad2D_of_contDiff hw z)
    exact differentiableAt_pi.mp hd k
  have hcoord : DifferentiableAt ℝ (fun y : Plane2D ↦ D *ᵥ (grad2D w y).ofLp) z := by
    rw [differentiableAt_pi]; intro j; simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hg k).const_mul (D j k)
  exact eLp.symm.differentiableAt.comp z hcoord
/-- Symmetry of `⟪grad2D h₁ z, diffusiveFlux2D D h₂ z⟫_ℝ` when `D` is symmetric. -/
theorem inner_grad2D_diffusiveFlux2D_comm {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsSymm)
    (h₁ h₂ : Plane2D → ℝ) (z : Plane2D) :
    ⟪grad2D h₁ z, diffusiveFlux2D D h₂ z⟫_ℝ = ⟪diffusiveFlux2D D h₁ z, grad2D h₂ z⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, diffusiveFlux2D_def]
  change D *ᵥ (grad2D h₂ z).ofLp ⬝ᵥ (grad2D h₁ z).ofLp =
    (grad2D h₂ z).ofLp ⬝ᵥ (D *ᵥ (grad2D h₁ z).ofLp)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hD.eq, Matrix.vecMul_transpose, hD.eq,
    dotProduct_comm]
/-- **Strict positive-definite diffusive dissipation**: when `D.PosDef` and `grad2D h z ≠ 0`,
`0 < ⟪grad2D h z, diffusiveFlux2D D h z⟫_ℝ`. -/
theorem inner_grad2D_diffusiveFlux2D_pos {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.PosDef)
    {h : Plane2D → ℝ} {z : Plane2D} (hgrad : grad2D h z ≠ 0) :
    0 < ⟪grad2D h z, diffusiveFlux2D D h z⟫_ℝ := by
  have hne : (grad2D h z).ofLp ≠ 0 := fun h0 ↦ hgrad (by ext j; exact congrFun h0 j)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, diffusiveFlux2D_def]
  rw [dotProduct_comm]; simpa using hD.dotProduct_mulVec_pos hne

/-- Hydrostatic floating-ice threshold thickness `h_f(z) = -(ρWater / ρIce) * b(z)`. -/
noncomputable def floatingHeight (ρWater ρIce : ℝ) (b : Plane2D → ℝ) (z : Plane2D) : ℝ :=
  -(ρWater / ρIce) * b z
/-- Definitional expansion of `Papers.«arxiv-2501.04400».floatingHeight`. -/
theorem floatingHeight_def (ρWater ρIce : ℝ) (b : Plane2D → ℝ) (z : Plane2D) :
    floatingHeight ρWater ρIce b z = -(ρWater / ρIce) * b z := rfl
@[simp, grind =] theorem floatingHeight_zero_bedrock (ρWater ρIce : ℝ) (z : Plane2D) :
    floatingHeight ρWater ρIce 0 z = 0 := by simp [floatingHeight_def]
/-- Over submarine bedrock (`b z < 0`) with `0 < ρWater` and `0 < ρIce`, `floatingHeight > 0`. -/
theorem floatingHeight_pos_of_bedrock_neg {ρWater ρIce : ℝ} {b : Plane2D → ℝ} {z : Plane2D}
    (hWater : 0 < ρWater) (hIce : 0 < ρIce) (hb : b z < 0) :
    0 < floatingHeight ρWater ρIce b z := by
  have heq : floatingHeight ρWater ρIce b z = (ρWater / ρIce) * (-b z) := by
    rw [floatingHeight_def]; ring
  rw [heq]; exact mul_pos (div_pos hWater hIce) (neg_pos.mpr hb)
/-- Because `0 < ρIce < ρWater`, over submarine bedrock (`b z < 0`) `|b z| < floatingHeight`. -/
theorem abs_bedrock_lt_floatingHeight {ρWater ρIce : ℝ} {b : Plane2D → ℝ} {z : Plane2D}
    (hIce : 0 < ρIce) (hDensity : ρIce < ρWater) (hb : b z < 0) :
    |b z| < floatingHeight ρWater ρIce b z := by
  have heq : floatingHeight ρWater ρIce b z = (ρWater / ρIce) * (-b z) := by
    rw [floatingHeight_def]; ring
  rw [abs_of_neg hb, heq]
  simpa using mul_lt_mul_of_pos_right ((one_lt_div hIce).mpr hDensity) (neg_pos.mpr hb)

/-- Pointwise floating-ice condition `h(z) < hf(z)` indicating that ice floats on ocean water. -/
def IsFloatingIce (h hf : Plane2D → ℝ) (z : Plane2D) : Prop := h z < hf z
@[simp, grind =] theorem isFloatingIce_iff (h hf : Plane2D → ℝ) (z : Plane2D) :
    IsFloatingIce h hf z ↔ h z < hf z := Iff.rfl
/-- Ice thinning preserves the floating state. -/
theorem IsFloatingIce.of_le_left {h₁ h₂ hf : Plane2D → ℝ} {z : Plane2D}
    (hle : h₂ z ≤ h₁ z) (hfloat : IsFloatingIce h₁ hf z) : IsFloatingIce h₂ hf z :=
  lt_of_le_of_lt hle hfloat
/-- Nonnegative ice thickness over non-submarine bedrock (`0 ≤ b z`) is always grounded. -/
theorem not_isFloatingIce_of_bedrock_nonneg {ρWater ρIce : ℝ} {h b : Plane2D → ℝ} {z : Plane2D}
    (hWater : 0 ≤ ρWater) (hIce : 0 < ρIce) (hh : 0 ≤ h z) (hb : 0 ≤ b z) :
    ¬ IsFloatingIce h (floatingHeight ρWater ρIce b) z := by
  rw [isFloatingIce_iff, not_lt, floatingHeight_def, neg_mul]
  exact le_trans (neg_nonpos.mpr (mul_nonneg (div_nonneg hWater hIce.le) hb)) hh

end SpatialOperatorsAndFloating

/-! ### 2. Basal melt constitutive law and displayed indicator inequality discrepancy -/

section BasalMeltAndDiscrepancy

/-- Literal basal-melt expression `α * 1_{h(z) > hf(z)}` printed in the displayed equation. -/
noncomputable def basalMeltLiteral (h hf : Plane2D → ℝ) (α : ℝ) (z : Plane2D) : ℝ :=
  if h z > hf z then α else 0
/-- Definitional expansion of `Papers.«arxiv-2501.04400».basalMeltLiteral`. -/
theorem basalMeltLiteral_def (h hf : Plane2D → ℝ) (α : ℝ) (z : Plane2D) :
    basalMeltLiteral h hf α z = if h z > hf z then α else 0 := rfl
@[simp, grind =] theorem basalMeltLiteral_zero_rate (h hf : Plane2D → ℝ) (z : Plane2D) :
    basalMeltLiteral h hf 0 z = 0 := by simp [basalMeltLiteral_def]

/-- Physical floating-ice basal melt rate `m_b(h, α)(z) = α * 1_{h(z) < hf(z)}`. -/
noncomputable def basalMelt (h hf : Plane2D → ℝ) (α : ℝ) (z : Plane2D) : ℝ :=
  if h z < hf z then α else 0
/-- Definitional expansion of `Papers.«arxiv-2501.04400».basalMelt`. -/
theorem basalMelt_def (h hf : Plane2D → ℝ) (α : ℝ) (z : Plane2D) :
    basalMelt h hf α z = if h z < hf z then α else 0 := rfl
@[simp, grind =] theorem basalMelt_zero_rate (h hf : Plane2D → ℝ) (z : Plane2D) :
    basalMelt h hf 0 z = 0 := by simp [basalMelt_def]
/-- At floating-ice positions (`IsFloatingIce h hf z`), `basalMelt h hf α z` equals `α`. -/
theorem basalMelt_of_isFloatingIce {h hf : Plane2D → ℝ} {z : Plane2D} (α : ℝ)
    (hfloat : IsFloatingIce h hf z) : basalMelt h hf α z = α := by
  have hlt : h z < hf z := hfloat; simp [basalMelt_def, hlt]
/-- At grounded-ice positions (`¬ IsFloatingIce h hf z`), `basalMelt h hf α z` vanishes. -/
theorem basalMelt_of_not_isFloatingIce {h hf : Plane2D → ℝ} {z : Plane2D} (α : ℝ)
    (hground : ¬ IsFloatingIce h hf z) : basalMelt h hf α z = 0 := by
  have hnlt : ¬ h z < hf z := hground; simp [basalMelt_def, hnlt]
/-- Nonnegativity and upper bound `0 ≤ basalMelt h hf α z ≤ α` for `0 ≤ α`. -/
theorem basalMelt_bounds (h hf : Plane2D → ℝ) {α : ℝ} (hα : 0 ≤ α) (z : Plane2D) :
    0 ≤ basalMelt h hf α z ∧ basalMelt h hf α z ≤ α := by
  rw [basalMelt_def]; split_ifs <;> exact ⟨by linarith, by linarith⟩
/-- **Exact nonzero-rate floating characterization**: for `α ≠ 0`, `basalMelt h hf α z = α` iff
`IsFloatingIce h hf z`. -/
theorem basalMelt_eq_iff_isFloatingIce {h hf : Plane2D → ℝ} {α : ℝ} {z : Plane2D} (hα : α ≠ 0) :
    basalMelt h hf α z = α ↔ IsFloatingIce h hf z := by
  rw [basalMelt_def, isFloatingIce_iff]; split_ifs with hlt
  · exact iff_of_true rfl hlt
  · exact iff_of_false hα.symm hlt
/-- **Exact nonzero-rate grounded characterization**: for `α ≠ 0`, `basalMelt h hf α z = 0` iff
`¬ IsFloatingIce h hf z`. -/
theorem basalMelt_eq_zero_iff_not_isFloatingIce {h hf : Plane2D → ℝ} {α : ℝ} {z : Plane2D}
    (hα : α ≠ 0) : basalMelt h hf α z = 0 ↔ ¬ IsFloatingIce h hf z := by
  rw [basalMelt_def, isFloatingIce_iff]; split_ifs with hlt
  · exact iff_of_false hα (not_not.mpr hlt)
  · exact iff_of_true rfl hlt
/-- Whenever `α ≠ 0` and `h z ≠ hf z`, `basalMeltLiteral` disagrees strictly with `basalMelt`,
returning `0` on floating ice and `α` on grounded ice. -/
theorem basalMeltLiteral_ne_basalMelt_of_ne {h hf : Plane2D → ℝ} {α : ℝ} {z : Plane2D}
    (hα : α ≠ 0) (hne : h z ≠ hf z) :
    basalMeltLiteral h hf α z ≠ basalMelt h hf α z ∧
      (IsFloatingIce h hf z → basalMeltLiteral h hf α z = 0) ∧
      (¬ IsFloatingIce h hf z → basalMeltLiteral h hf α z = α) := by
  rw [basalMeltLiteral_def, basalMelt_def, isFloatingIce_iff]
  rcases lt_trichotomy (h z) (hf z) with hlt | heq | hgt
  · simp [hlt, not_lt_of_gt hlt, hα.symm]
  · exact absurd heq hne
  · have hgt' : h z > hf z := hgt; simp [hgt', not_lt_of_gt hgt, hα]

/-- **Standing-assumption discrepancy witness on `Plane2D`**: for `ρWater = 1023`, `ρIce = 917`,
`α = 50 ∈ [0, 100]`, bounded open `Ω = Metric.ball 0 1`, smooth submarine bedrock `b < 0`, smooth
positive thickness `h > 0`, and `hf = floatingHeight 1023 917 b`, interior points
`zFloat, zGround ∈ Ω` witness opposite values of `basalMeltLiteral` and `basalMelt`. -/
theorem exists_pineIsland_basalMeltLiteral_discrepancy :
    let ρWater : ℝ := 1023; let ρIce : ℝ := 917; let α : ℝ := 50
    ∃ (Ω : Set Plane2D) (b h : Plane2D → ℝ) (zFloat zGround : Plane2D),
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ 0 < ρIce ∧ ρIce < ρWater ∧ α ∈ Set.Icc (0 : ℝ) 100 ∧
      α ≠ 0 ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧
      (∀ z ∈ Ω, b z < 0) ∧ (∀ z ∈ Ω, 0 < h z) ∧ zFloat ∈ Ω ∧ zGround ∈ Ω ∧
      let hf := floatingHeight ρWater ρIce b
      (IsFloatingIce h hf zFloat ∧ basalMeltLiteral h hf α zFloat = 0 ∧
        basalMeltLiteral h hf α zFloat ≠ α ∧ basalMelt h hf α zFloat = α) ∧
      (¬ IsFloatingIce h hf zGround ∧ basalMeltLiteral h hf α zGround = α ∧
        basalMeltLiteral h hf α zGround ≠ 0 ∧ basalMelt h hf α zGround = 0) := by
  dsimp only
  let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let p0 : Plane2D →L[ℝ] ℝ := (ContinuousLinearMap.proj (0 : Fin 2)).comp eLp
  let p1 : Plane2D →L[ℝ] ℝ := (ContinuousLinearMap.proj (1 : Fin 2)).comp eLp
  let b : Plane2D → ℝ := fun z ↦ -917 * (1 + (p1 z) ^ 2)
  let h : Plane2D → ℝ := fun z ↦ 1000 + 200 * p0 z
  let zFloat : Plane2D := EuclideanSpace.single (0 : Fin 2) (-1 / 2 : ℝ)
  let zGround : Plane2D := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
  refine ⟨Metric.ball (0 : Plane2D) 1, b, h, zFloat, zGround, Metric.isOpen_ball,
    Metric.isBounded_ball, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    contDiff_const.mul (contDiff_const.add (p1.contDiff.pow 2)),
    contDiff_const.add (contDiff_const.mul p0.contDiff),
    fun z _ ↦ by linarith [sq_nonneg (p1 z)], ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hc0 : |z.ofLp 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    change 0 < 1000 + 200 * z.ofLp 0; linarith [abs_lt.mp (lt_of_le_of_lt hc0 hnorm)]
  · rw [Metric.mem_ball, dist_zero_right,
      PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (-1 / 2 : ℝ), Real.norm_eq_abs]; norm_num
  · rw [Metric.mem_ball, dist_zero_right,
      PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) (1 / 2 : ℝ), Real.norm_eq_abs]; norm_num
  · have hhf : floatingHeight 1023 917 b zFloat = 1023 := by
      simp [floatingHeight_def, b, p1, eLp, zFloat]
    have hh : h zFloat = 900 := by simp [h, p0, eLp, zFloat]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp [isFloatingIce_iff, basalMeltLiteral_def, basalMelt_def, hh, hhf]; norm_num
  · have hhf : floatingHeight 1023 917 b zGround = 1023 := by
      simp [floatingHeight_def, b, p1, eLp, zGround]
    have hh : h zGround = 1100 := by simp [h, p0, eLp, zGround]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp [isFloatingIce_iff, basalMeltLiteral_def, basalMelt_def, hh, hhf]; norm_num

end BasalMeltAndDiscrepancy

/-! ### 3. Ice thickness PDE residual, grounded `α`-independence, and coupled ROM-sFOM bridge -/

section IceThicknessPde

/-- Pointwise residual `∂_t h - (-∇ · (h v) + ∇ · (D ∇h) + m_s - m_b(h, α))` of the 2D PDE. -/
noncomputable def iceThicknessResidual (D : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Plane2D → Plane2D) (ms hf : Plane2D → ℝ) (α : ℝ) (h : ℝ → Plane2D → ℝ)
    (t : ℝ) (z : Plane2D) : ℝ :=
  deriv (fun s ↦ h s z) t - (-div2D (fun y ↦ h t y • v y) z +
    div2D (diffusiveFlux2D D (h t)) z + ms z - basalMelt (h t) hf α z)
/-- Definitional expansion of `Papers.«arxiv-2501.04400».iceThicknessResidual`. -/
theorem iceThicknessResidual_def (D : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane2D → Plane2D)
    (ms hf : Plane2D → ℝ) (α : ℝ) (h : ℝ → Plane2D → ℝ) (t : ℝ) (z : Plane2D) :
    iceThicknessResidual D v ms hf α h t z =
      deriv (fun s ↦ h s z) t - (-div2D (fun y ↦ h t y • v y) z +
        div2D (diffusiveFlux2D D (h t)) z + ms z - basalMelt (h t) hf α z) := rfl

/-- Homogeneous Neumann boundary condition `∇h(z) · n(z) = 0` along `Γ ⊆ Plane2D`. -/
def IsHomogeneousNeumannOn (h : Plane2D → ℝ) (nVec : Plane2D → Plane2D) (Γ : Set Plane2D) : Prop :=
  ∀ z ∈ Γ, ⟪grad2D h z, nVec z⟫_ℝ = 0
@[simp, grind =] theorem isHomogeneousNeumannOn_iff (h : Plane2D → ℝ) (nVec : Plane2D → Plane2D)
    (Γ : Set Plane2D) : IsHomogeneousNeumannOn h nVec Γ ↔ ∀ z ∈ Γ, ⟪grad2D h z, nVec z⟫_ℝ = 0 :=
  Iff.rfl
/-- Constant thickness fields satisfy homogeneous Neumann boundary conditions along any `Γ`. -/
theorem isHomogeneousNeumannOn_const (c : ℝ) (nVec : Plane2D → Plane2D) (Γ : Set Plane2D) :
    IsHomogeneousNeumannOn (fun _ ↦ c) nVec Γ := fun z _ ↦ by simp [grad2D_const]
/-- Homogeneous Neumann boundary conditions are closed under linear combinations of differentiable
fields. -/
theorem IsHomogeneousNeumannOn.linear_comb {h₁ h₂ : Plane2D → ℝ} {nVec : Plane2D → Plane2D}
    {Γ : Set Plane2D} (c₁ c₂ : ℝ) (hh₁ : ∀ z ∈ Γ, DifferentiableAt ℝ h₁ z)
    (hh₂ : ∀ z ∈ Γ, DifferentiableAt ℝ h₂ z)
    (hBC₁ : IsHomogeneousNeumannOn h₁ nVec Γ) (hBC₂ : IsHomogeneousNeumannOn h₂ nVec Γ) :
    IsHomogeneousNeumannOn (c₁ • h₁ + c₂ • h₂) nVec Γ := fun z hz ↦ by
  rw [grad2D_add ((hh₁ z hz).const_smul c₁) ((hh₂ z hz).const_smul c₂), grad2D_smul c₁ (hh₁ z hz),
    grad2D_smul c₂ (hh₂ z hz), inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hBC₁ z hz, hBC₂ z hz]
  ring

/-- Classical solution predicate for the 2D ice thickness PDE on `T`, `Ω`, and boundary `Γ`. -/
def IsIceThicknessSolutionOn (D : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane2D → Plane2D)
    (ms hf : Plane2D → ℝ) (α : ℝ) (nVec : Plane2D → Plane2D) (h : ℝ → Plane2D → ℝ)
    (T : Set ℝ) (Ω Γ : Set Plane2D) : Prop :=
  (∀ t ∈ T, ContDiff ℝ (2 : ℕ) (h t)) ∧ (∀ t ∈ T, ∀ z ∈ Ω, DifferentiableAt ℝ (fun s ↦ h s z) t) ∧
    (∀ t ∈ T, ∀ z ∈ Ω, iceThicknessResidual D v ms hf α h t z = 0) ∧
    (∀ t ∈ T, IsHomogeneousNeumannOn (h t) nVec Γ)
/-- Definitional unfolding of `Papers.«arxiv-2501.04400».IsIceThicknessSolutionOn`. -/
theorem isIceThicknessSolutionOn_def (D : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane2D → Plane2D)
    (ms hf : Plane2D → ℝ) (α : ℝ) (nVec : Plane2D → Plane2D) (h : ℝ → Plane2D → ℝ)
    (T : Set ℝ) (Ω Γ : Set Plane2D) :
    IsIceThicknessSolutionOn D v ms hf α nVec h T Ω Γ ↔
      (∀ t ∈ T, ContDiff ℝ (2 : ℕ) (h t)) ∧
        (∀ t ∈ T, ∀ z ∈ Ω, DifferentiableAt ℝ (fun s ↦ h s z) t) ∧
        (∀ t ∈ T, ∀ z ∈ Ω, iceThicknessResidual D v ms hf α h t z = 0) ∧
        (∀ t ∈ T, IsHomogeneousNeumannOn (h t) nVec Γ) := Iff.rfl

/-- **Non-vacuity of classical ice-sheet PDE solutions on `[0, 20]`**: positive-definite `D`,
positive melt rate `α = 5`, submarine bedrock `b < 0`, and positive floating trajectory `h`. -/
theorem exists_isIceThicknessSolutionOn_twenty_years :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane2D → Plane2D) (ms b : Plane2D → ℝ)
      (α : ℝ) (h : ℝ → Plane2D → ℝ),
      D.PosDef ∧ 0 < α ∧ (∀ z ∈ Metric.ball (0 : Plane2D) 1, b z < 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 20, ∀ z ∈ Metric.ball (0 : Plane2D) 1,
        0 < h t z ∧ IsFloatingIce (h t) (floatingHeight 1023 917 b) z) ∧
      IsIceThicknessSolutionOn D v ms (floatingHeight 1023 917 b) α id h
        (Set.Icc (0 : ℝ) 20) (Metric.ball (0 : Plane2D) 1) (Metric.sphere (0 : Plane2D) 1) := by
  let b : Plane2D → ℝ := fun _ ↦ -917
  let h : ℝ → Plane2D → ℝ := fun t _ ↦ 900 - 4 * t
  refine ⟨1, 0, fun _ ↦ 1, b, 5, h, Matrix.PosDef.one, by norm_num, fun _ _ ↦ by norm_num [b],
    ?_, ?_⟩
  · rintro t ⟨ht0, ht20⟩ z _
    have hhf : floatingHeight 1023 917 b z = 1023 := by simp [floatingHeight_def, b]
    rw [isFloatingIce_iff, hhf]; constructor <;> dsimp [h] <;> linarith
  · refine ⟨fun _ _ ↦ contDiff_const, fun t _ _ _ ↦
      ((hasDerivAt_const t (900 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 4)).differentiableAt,
      ?_, fun _ _ ↦ isHomogeneousNeumannOn_const _ _ _⟩
    rintro t ⟨ht0, ht20⟩ z _
    have hderiv : deriv (fun s : ℝ ↦ 900 - 4 * s) t = 0 - (4 : ℝ) * 1 :=
      ((hasDerivAt_const t (900 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 4)).deriv
    have hhf : floatingHeight 1023 917 b z = 1023 := by simp [floatingHeight_def, b]
    have hlt : IsFloatingIce (h t) (floatingHeight 1023 917 b) z := by
      rw [isFloatingIce_iff, hhf]; dsimp [h]; linarith
    have hsmul : (fun y : Plane2D ↦ h t y • (0 : Plane2D → Plane2D) y) = 0 := by ext y j; simp
    have hflux : diffusiveFlux2D 1 (h t) = 0 := by ext y j; simp [h, diffusiveFlux2D_const]
    rw [iceThicknessResidual_def, basalMelt_of_isFloatingIce 5 hlt, hsmul, hflux, div2D_zero]
    change deriv (fun s : ℝ ↦ 900 - 4 * s) t - (-0 + 0 + 1 - 5) = 0
    rw [hderiv]; norm_num

/-- Homogeneous linear advection-diffusion spatial operator `-∇ · (w v) + ∇ · (D ∇w)`. -/
noncomputable def iceAdvectionDiffusionOp (D : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Plane2D → Plane2D) (w : Plane2D → ℝ) (z : Plane2D) : ℝ :=
  -div2D (fun y ↦ w y • v y) z + div2D (diffusiveFlux2D D w) z
/-- Definitional expansion of `Papers.«arxiv-2501.04400».iceAdvectionDiffusionOp`. -/
theorem iceAdvectionDiffusionOp_def (D : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane2D → Plane2D)
    (w : Plane2D → ℝ) (z : Plane2D) :
    iceAdvectionDiffusionOp D v w z =
      -div2D (fun y ↦ w y • v y) z + div2D (diffusiveFlux2D D w) z := rfl
@[simp, grind =] theorem iceAdvectionDiffusionOp_zero (D : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Plane2D → Plane2D) (z : Plane2D) : iceAdvectionDiffusionOp D v 0 z = 0 := by
  have hsmul : (fun y : Plane2D ↦ (0 : Plane2D → ℝ) y • v y) = 0 := by ext y j; simp
  have hflux : diffusiveFlux2D D (0 : Plane2D → ℝ) = 0 := by ext y j; simp
  rw [iceAdvectionDiffusionOp_def, hsmul, hflux, div2D_zero, neg_zero, zero_add]
/-- **Linearity of the advection-diffusion spatial operator** for `C²` fields `w₁, w₂`. -/
theorem iceAdvectionDiffusionOp_linear (D : Matrix (Fin 2) (Fin 2) ℝ)
    {v : Plane2D → Plane2D} {w₁ w₂ : Plane2D → ℝ} {z : Plane2D} (c₁ c₂ : ℝ)
    (hw₁ : ContDiff ℝ (2 : ℕ) w₁) (hw₂ : ContDiff ℝ (2 : ℕ) w₂) (hv : DifferentiableAt ℝ v z) :
    iceAdvectionDiffusionOp D v (c₁ • w₁ + c₂ • w₂) z =
      c₁ * iceAdvectionDiffusionOp D v w₁ z + c₂ * iceAdvectionDiffusionOp D v w₂ z := by
  have hdw₁ : Differentiable ℝ w₁ := hw₁.differentiable (by norm_num)
  have hdw₂ : Differentiable ℝ w₂ := hw₂.differentiable (by norm_num)
  have hadv_eq : (fun y : Plane2D ↦ (c₁ • w₁ + c₂ • w₂) y • v y) =
      c₁ • (fun y ↦ w₁ y • v y) + c₂ • (fun y ↦ w₂ y • v y) := by
    ext y j; simp [Pi.add_apply, Pi.smul_apply, add_mul, mul_assoc]
  have hflux_eq : diffusiveFlux2D D (c₁ • w₁ + c₂ • w₂) =
      c₁ • diffusiveFlux2D D w₁ + c₂ • diffusiveFlux2D D w₂ := by
    ext y j
    have hy := diffusiveFlux2D_add D ((hdw₁ y).const_smul c₁) ((hdw₂ y).const_smul c₂)
    rw [diffusiveFlux2D_smul D c₁ (hdw₁ y), diffusiveFlux2D_smul D c₂ (hdw₂ y)] at hy
    exact congrArg (fun u : Plane2D ↦ u.ofLp j) hy
  have hadv₁ : DifferentiableAt ℝ (fun y ↦ w₁ y • v y) z := (hdw₁ z).smul hv
  have hadv₂ : DifferentiableAt ℝ (fun y ↦ w₂ y • v y) z := (hdw₂ z).smul hv
  have hdf₁ := differentiableAt_diffusiveFlux2D_of_contDiff D hw₁ z
  have hdf₂ := differentiableAt_diffusiveFlux2D_of_contDiff D hw₂ z
  rw [iceAdvectionDiffusionOp_def, iceAdvectionDiffusionOp_def, iceAdvectionDiffusionOp_def,
    hadv_eq, hflux_eq, div2D_add (hadv₁.const_smul c₁) (hadv₂.const_smul c₂),
    div2D_smul c₁ hadv₁, div2D_smul c₂ hadv₂,
    div2D_add (hdf₁.const_smul c₁) (hdf₂.const_smul c₂), div2D_smul c₁ hdf₁, div2D_smul c₂ hdf₂]
  ring
/-- **Affine-linearity of the grounded spatial operator** for `C²` fields `w₁, w₂` and
`c₁ + c₂ = 1`. -/
theorem grounded_spatialOp_affine (D : Matrix (Fin 2) (Fin 2) ℝ) {v : Plane2D → Plane2D}
    (ms : Plane2D → ℝ) {w₁ w₂ : Plane2D → ℝ} {z : Plane2D} {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1)
    (hw₁ : ContDiff ℝ (2 : ℕ) w₁) (hw₂ : ContDiff ℝ (2 : ℕ) w₂) (hv : DifferentiableAt ℝ v z) :
    (-div2D (fun y ↦ (c₁ • w₁ + c₂ • w₂) y • v y) z +
        div2D (diffusiveFlux2D D (c₁ • w₁ + c₂ • w₂)) z + ms z) =
      c₁ * (-div2D (fun y ↦ w₁ y • v y) z + div2D (diffusiveFlux2D D w₁) z + ms z) +
        c₂ * (-div2D (fun y ↦ w₂ y • v y) z + div2D (diffusiveFlux2D D w₂) z + ms z) := by
  have hlin := iceAdvectionDiffusionOp_linear D c₁ c₂ hw₁ hw₂ hv
  rw [iceAdvectionDiffusionOp_def, iceAdvectionDiffusionOp_def, iceAdvectionDiffusionOp_def] at hlin
  have hm : (c₁ + c₂) * ms z = ms z := by rw [hc, one_mul]
  linarith
/-- **Grounded-subdomain localization and `α`-independence**: when ice is grounded across `ΩR` at
time `t`, `basalMelt` vanishes on `ΩR` and `iceThicknessResidual` is independent of `α`. -/
theorem iceThicknessResidual_eq_on_grounded_subdomain (D : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Plane2D → Plane2D) (ms hf : Plane2D → ℝ) (h : ℝ → Plane2D → ℝ)
    {ΩR : Set Plane2D} {t : ℝ} (hground : ∀ z ∈ ΩR, ¬ IsFloatingIce (h t) hf z)
    {z : Plane2D} (hz : z ∈ ΩR) (α₁ α₂ : ℝ) :
    basalMelt (h t) hf α₁ z = 0 ∧
      iceThicknessResidual D v ms hf α₁ h t z =
        deriv (fun s ↦ h s z) t - (iceAdvectionDiffusionOp D v (h t) z + ms z) ∧
      iceThicknessResidual D v ms hf α₁ h t z = iceThicknessResidual D v ms hf α₂ h t z := by
  have hb₁ : basalMelt (h t) hf α₁ z = 0 := basalMelt_of_not_isFloatingIce α₁ (hground z hz)
  have hb₂ : basalMelt (h t) hf α₂ z = 0 := basalMelt_of_not_isFloatingIce α₂ (hground z hz)
  exact ⟨hb₁, by rw [iceThicknessResidual_def, iceAdvectionDiffusionOp_def, hb₁, sub_zero],
    by rw [iceThicknessResidual_def, iceThicknessResidual_def, hb₁, hb₂]⟩

end IceThicknessPde

section CoupledIceGalerkin

/-- Nodal discrete basal-melt vector `i ↦ if x i < hf i then α else 0` over finite-element DOFs. -/
noncomputable def discreteBasalMelt {ι : Type*} (x hf : ι → ℝ) (α : ℝ) : ι → ℝ :=
  fun i ↦ if x i < hf i then α else 0
/-- Definitional expansion of `Papers.«arxiv-2501.04400».discreteBasalMelt`. -/
theorem discreteBasalMelt_def {ι : Type*} (x hf : ι → ℝ) (α : ℝ) :
    discreteBasalMelt x hf α = fun i ↦ if x i < hf i then α else 0 := rfl
@[simp, grind =] theorem discreteBasalMelt_apply {ι : Type*} (x hf : ι → ℝ) (α : ℝ) (i : ι) :
    discreteBasalMelt x hf α i = if x i < hf i then α else 0 := rfl
@[simp, grind =] theorem discreteBasalMelt_zero_rate {ι : Type*} (x hf : ι → ℝ) :
    discreteBasalMelt x hf 0 = 0 := by ext i; simp
/-- Grounded `nR` nodes localize `discreteBasalMelt` strictly onto the `nF` block. -/
theorem discreteBasalMelt_splitState_of_grounded {nR nF : Type*} {xR hfR : nR → ℝ}
    (xF hfF : nF → ℝ) (α : ℝ) (hground : ∀ i : nR, hfR i ≤ xR i) :
    discreteBasalMelt (splitState xR xF) (splitState hfR hfF) α =
      splitState 0 (discreteBasalMelt xF hfF α) := by
  ext idx; rcases idx with i | j
  · simp [discreteBasalMelt_apply, splitState_inl, not_lt_of_ge (hground i)]
  · by_cases hj : xF j < hfF j <;> simp [discreteBasalMelt_apply, splitState_inr, hj]

/-- Semi-discrete full-order right-hand side `A *ᵥ x + ms - discreteBasalMelt x hf α`. -/
noncomputable def semiDiscreteIceField {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (ms hf : n → ℝ) (α : ℝ) (x : n → ℝ) : n → ℝ :=
  A *ᵥ x + ms - discreteBasalMelt x hf α
/-- Definitional expansion of `Papers.«arxiv-2501.04400».semiDiscreteIceField`. -/
theorem semiDiscreteIceField_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (ms hf : n → ℝ)
    (α : ℝ) (x : n → ℝ) :
    semiDiscreteIceField A ms hf α x = A *ᵥ x + ms - discreteBasalMelt x hf α := rfl
@[simp, grind =] theorem semiDiscreteIceField_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (ms hf : n → ℝ) (α : ℝ) (x : n → ℝ) (i : n) :
    semiDiscreteIceField A ms hf α x i =
      (A *ᵥ x) i + ms i - discreteBasalMelt x hf α i := rfl

private lemma coupledBasis_transpose_mulVec_splitState {nR r nF : Type*} [Fintype nR] [Fintype nF]
    [DecidableEq nF] (VR : Matrix nR r ℝ) (u : nR → ℝ) (v : nF → ℝ) :
    (coupledBasis VR)ᵀ *ᵥ splitState u v = splitState (VRᵀ *ᵥ u) v := by
  rw [coupledBasis_transpose, splitState_def, Matrix.fromBlocks_mulVec]
  ext idx; rcases idx with j | i <;> simp

variable {nR r nF : Type*} [Fintype nR] [Fintype r] [Fintype nF]

/-- **Algebraic semi-discrete ROM-sFOM Galerkin bridge**: when all OpInf-subdomain nodes satisfy
`hfR i ≤ (VR *ᵥ xHatR) i`, projecting `semiDiscreteIceField` along `coupledBasis VR` yields the
`α`-independent affine-linear ROM vector field coupled two-way to the `α`-dependent nonlinear sFOM
vector field. -/
theorem coupledBasis_transpose_mulVec_semiDiscreteIceField [DecidableEq nF] (VR : Matrix nR r ℝ)
    (A₁₁ : Matrix nR nR ℝ) (A₁₂ : Matrix nR nF ℝ) (A₂₁ : Matrix nF nR ℝ) (A₂₂ : Matrix nF nF ℝ)
    (msR hfR : nR → ℝ) (msF hfF : nF → ℝ) (α : ℝ) (xHatR : r → ℝ) (xF : nF → ℝ)
    (hground : ∀ i : nR, hfR i ≤ (VR *ᵥ xHatR) i) :
    (coupledBasis VR)ᵀ *ᵥ
        semiDiscreteIceField (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (splitState msR msF)
          (splitState hfR hfF) α (coupledLift VR xHatR xF) =
      splitState
        (coupledLinearRomField (VRᵀ * A₁₁ * VR) (VRᵀ * A₁₂) xHatR xF + VRᵀ *ᵥ msR)
        (A₂₂ *ᵥ xF + (A₂₁ * VR) *ᵥ xHatR + msF - discreteBasalMelt xF hfF α) := by
  have hmelt : discreteBasalMelt (coupledLift VR xHatR xF) (splitState hfR hfF) α =
      splitState 0 (discreteBasalMelt xF hfF α) := by
    rw [coupledLift_def]; exact discreteBasalMelt_splitState_of_grounded xF hfF α hground
  have hlin : (coupledBasis VR)ᵀ *ᵥ
      (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ coupledLift VR xHatR xF) =
      splitState (coupledLinearRomField (VRᵀ * A₁₁ * VR) (VRᵀ * A₁₂) xHatR xF)
        (A₂₂ *ᵥ xF + (A₂₁ * VR) *ᵥ xHatR) := by
    rw [coupledLift_eq_coupledBasis_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      coupledBasis_galerkin_fromBlocks, fromBlocks_mulVec_splitState, coupledLinearFomField_def]
  rw [semiDiscreteIceField_def, hmelt, Matrix.mulVec_sub, Matrix.mulVec_add, hlin,
    coupledBasis_transpose_mulVec_splitState, coupledBasis_transpose_mulVec_splitState,
    Matrix.mulVec_zero, ← splitState_add, ← splitState_sub, sub_zero]

/-- **Interface-restricted affine-linear ROM dynamics**: when `A₁₂` is supported on `I : Finset nF`,
the grounded ROM vector field depends on `xF` exclusively through `restrictVec I xF`. -/
theorem coupledLinearRomField_interface_restrictVec (VR : Matrix nR r ℝ) (A₁₁ : Matrix nR nR ℝ)
    (A₁₂ : Matrix nR nF ℝ) (msR : nR → ℝ) (I : Finset nF) (hA₁₂ : ∀ i j, j ∉ I → A₁₂ i j = 0)
    (xHatR : r → ℝ) (xF : nF → ℝ) :
    coupledLinearRomField (VRᵀ * A₁₁ * VR) (VRᵀ * A₁₂) xHatR xF + VRᵀ *ᵥ msR =
      (VRᵀ * A₁₁ * VR) *ᵥ xHatR +
        (VRᵀ * A₁₂).submatrix id Subtype.val *ᵥ restrictVec I xF + VRᵀ *ᵥ msR := by
  have hsupp : ∀ j k, k ∉ I → (VRᵀ * A₁₂) j k = 0 := fun j k hk ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hA₁₂ i k hk, mul_zero]
  rw [coupledLinearRomField_def, mulVec_eq_submatrix_mulVec_restrictVec I (VRᵀ * A₁₂) xF hsupp]

/-- **Continuous-time coupled ROM-sFOM Galerkin trajectory reduction**: under `VR.IsUnitaryCols`
and grounded `nR` nodes, `xHatR` evolves by the `α`-independent affine-linear ROM ODE coupled
two-way to the `α`-dependent nonlinear sFOM ODE for `xF`. -/
theorem hasDerivAt_coupled_ice_galerkin_of_grounded [DecidableEq r] (VR : Matrix nR r ℝ)
    (hVR : VR.IsUnitaryCols) (A₁₁ : Matrix nR nR ℝ) (A₁₂ : Matrix nR nF ℝ)
    (A₂₁ : Matrix nF nR ℝ) (A₂₂ : Matrix nF nF ℝ) (msR hfR : nR → ℝ) (msF hfF : nF → ℝ) (α : ℝ)
    {xHatR : ℝ → r → ℝ} {xF : ℝ → nF → ℝ} {S : Set ℝ}
    (hground : ∀ t ∈ S, ∀ i : nR, hfR i ≤ (VR *ᵥ xHatR t) i)
    (htraj : ∀ t ∈ S, ∀ k : nR ⊕ nF,
      HasDerivAt (fun s ↦ coupledLift VR (xHatR s) (xF s) k)
        (semiDiscreteIceField (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (splitState msR msF)
          (splitState hfR hfF) α (coupledLift VR (xHatR t) (xF t)) k) t) :
    (∀ t ∈ S, ∀ j : r, HasDerivAt (fun s ↦ xHatR s j)
      ((coupledLinearRomField (VRᵀ * A₁₁ * VR) (VRᵀ * A₁₂) (xHatR t) (xF t) + VRᵀ *ᵥ msR) j) t) ∧
    (∀ t ∈ S, ∀ i : nF, HasDerivAt (fun s ↦ xF s i)
      ((A₂₂ *ᵥ xF t + (A₂₁ * VR) *ᵥ xHatR t + msF - discreteBasalMelt (xF t) hfF α) i) t) := by
  classical
  have hUT : (coupledBasis (nF := nF) VR)ᵀ * coupledBasis (nF := nF) VR = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp ((isUnitaryCols_coupledBasis_iff VR).mpr hVR)
  have hproj : ∀ t ∈ S, ∀ idx : r ⊕ nF, HasDerivAt (fun s ↦ splitState (xHatR s) (xF s) idx)
      (((coupledBasis VR)ᵀ *ᵥ semiDiscreteIceField (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
        (splitState msR msF) (splitState hfR hfF) α (coupledLift VR (xHatR t) (xF t))) idx) t := by
    intro t ht idx
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (htraj t ht k).const_mul (coupledBasis VR k idx)
    have hfun : (fun s ↦ ∑ k : nR ⊕ nF, coupledBasis VR k idx * coupledLift VR (xHatR s) (xF s) k) =
        fun s ↦ splitState (xHatR s) (xF s) idx := by
      ext s
      have hmul : ((coupledBasis VR)ᵀ *ᵥ (coupledBasis VR *ᵥ splitState (xHatR s) (xF s))) idx =
          splitState (xHatR s) (xF s) idx := by rw [Matrix.mulVec_mulVec, hUT, Matrix.one_mulVec]
      simpa [coupledLift_eq_coupledBasis_mulVec, Matrix.mulVec, dotProduct] using hmul
    rw [hfun] at hsum; simpa [Matrix.mulVec, dotProduct] using hsum
  refine ⟨fun t ht j ↦ ?_, fun t ht i ↦ ?_⟩
  · have hj := hproj t ht (Sum.inl j)
    rw [coupledBasis_transpose_mulVec_semiDiscreteIceField VR A₁₁ A₁₂ A₂₁ A₂₂ msR hfR msF hfF α
      (xHatR t) (xF t) (hground t ht)] at hj; simpa [splitState_inl] using hj
  · have hi := hproj t ht (Sum.inr i)
    rw [coupledBasis_transpose_mulVec_semiDiscreteIceField VR A₁₁ A₁₂ A₂₁ A₂₂ msR hfR msF hfF α
      (xHatR t) (xF t) (hground t ht)] at hi; simpa [splitState_inr] using hi

/-- **Pine Island Glacier domain-decomposition dimensions and speedup summary**: `12494` full-order
DOFs (`7909` OpInf + `4585` sFOM), `4595` coupled DOFs (`r = 10`), and speedup bounds on the
`3 × 3` stencil (`s = 9`, `nI = 76`, `k = 1`). -/
theorem pineIslandGlacier_coupled_dimensions_and_speedups {nt nT : ℝ}
    (hnt : 0 < nt) (hnT : 0 < nT) :
    Fintype.card (Fin 7909 ⊕ Fin 4585) = 12494 ∧ Fintype.card (Fin 10 ⊕ Fin 4585) = 4595 ∧
      (2.669 : ℝ) < onlineCostFom 12494 9 nt 1 / onlineCostCoupled 4585 10 76 9 nt 1 ∧
      onlineCostFom 12494 9 nt 1 / onlineCostCoupled 4585 10 76 9 nt 1 < (2.67 : ℝ) ∧
      (2.272 : ℝ) < offlineCostGlobalSfom 12494 9 nT 1 / offlineCostCoupled 4585 10 76 9 nT 1 ∧
      offlineCostGlobalSfom 12494 9 nT 1 / offlineCostCoupled 4585 10 76 9 nT 1 < (2.273 : ℝ) ∧
      (13 : ℝ) < offlineCostCoupled 4585 10 76 9 nT 1 / offlineCostGlobalOpInf 32 nT 1 ∧
      offlineCostCoupled 4585 10 76 9 nT 1 / offlineCostGlobalOpInf 32 nT 1 < (14 : ℝ) := by
  have hsp := pineIslandGlacier_stencilNine_speedup_bounds hnt hnT
  have hglob := pineIslandGlacier_stencilNine_globalOpInf_ratio_bounds hnT
  exact ⟨by simp, by simp, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2, hglob.2.1, hglob.2.2⟩

end CoupledIceGalerkin

/-! ### 4. Total ice mass functional, normalized state error, and false floating/grounded rate -/

section MassFunctional

/-- Domain-integrated ice thickness `∫ z in Ω, h z` measuring total ice volume over `Ω`. -/
noncomputable def totalIceMass (Ω : Set Plane2D) (h : Plane2D → ℝ) : ℝ := ∫ z in Ω, h z
/-- Definitional expansion of `Papers.«arxiv-2501.04400».totalIceMass`. -/
theorem totalIceMass_def (Ω : Set Plane2D) (h : Plane2D → ℝ) :
    totalIceMass Ω h = ∫ z in Ω, h z := rfl
@[simp, grind =] theorem totalIceMass_zero (Ω : Set Plane2D) : totalIceMass Ω 0 = 0 := by
  simp [totalIceMass_def]
@[simp, grind =] theorem totalIceMass_empty (h : Plane2D → ℝ) : totalIceMass ∅ h = 0 := by
  simp [totalIceMass_def]
/-- Nonnegativity of `totalIceMass Ω h` on a measurable domain `Ω` when `0 ≤ h z` on `Ω`. -/
theorem totalIceMass_nonneg {Ω : Set Plane2D} {h : Plane2D → ℝ} (hΩ : MeasurableSet Ω)
    (hh : ∀ z ∈ Ω, 0 ≤ h z) : 0 ≤ totalIceMass Ω h := setIntegral_nonneg hΩ hh
/-- Linearity of `totalIceMass` on linear combinations of integrable fields on `Ω`. -/
theorem totalIceMass_linear {Ω : Set Plane2D} {h₁ h₂ : Plane2D → ℝ} (c₁ c₂ : ℝ)
    (hh₁ : IntegrableOn h₁ Ω volume) (hh₂ : IntegrableOn h₂ Ω volume) :
    totalIceMass Ω (c₁ • h₁ + c₂ • h₂) = c₁ * totalIceMass Ω h₁ + c₂ * totalIceMass Ω h₂ := by
  simp only [totalIceMass_def, Pi.add_apply]
  rw [integral_add (hh₁.smul c₁) (hh₂.smul c₂)]
  simp [Pi.smul_apply, smul_eq_mul, integral_const_mul]
/-- Monotonicity of `totalIceMass` on a measurable domain `Ω` for integrable thickness fields. -/
theorem totalIceMass_mono {Ω : Set Plane2D} {h₁ h₂ : Plane2D → ℝ} (hΩ : MeasurableSet Ω)
    (hh₁ : IntegrableOn h₁ Ω volume) (hh₂ : IntegrableOn h₂ Ω volume)
    (hle : ∀ z ∈ Ω, h₁ z ≤ h₂ z) : totalIceMass Ω h₁ ≤ totalIceMass Ω h₂ :=
  setIntegral_mono_on hh₁ hh₂ hΩ hle
/-- Disjoint domain-decomposition additivity `totalIceMass (ΩR ∪ ΩF) h = totalIceMass ΩR h +
totalIceMass ΩF h`. -/
theorem totalIceMass_union {ΩR ΩF : Set Plane2D} {h : Plane2D → ℝ}
    (hdisj : Disjoint ΩR ΩF) (hΩF : MeasurableSet ΩF)
    (hhR : IntegrableOn h ΩR volume) (hhF : IntegrableOn h ΩF volume) :
    totalIceMass (ΩR ∪ ΩF) h = totalIceMass ΩR h + totalIceMass ΩF h :=
  setIntegral_union hdisj hΩF hhR hhF

/-- Relative error in predicted total ice mass `|totalIceMass Ω hTrue - totalIceMass Ω hPred| /
|totalIceMass Ω hTrue|`. -/
noncomputable def totalIceMassRelError (Ω : Set Plane2D) (hTrue hPred : Plane2D → ℝ) : ℝ :=
  |totalIceMass Ω hTrue - totalIceMass Ω hPred| / |totalIceMass Ω hTrue|
/-- Definitional expansion of `Papers.«arxiv-2501.04400».totalIceMassRelError`. -/
theorem totalIceMassRelError_def (Ω : Set Plane2D) (hTrue hPred : Plane2D → ℝ) :
    totalIceMassRelError Ω hTrue hPred =
      |totalIceMass Ω hTrue - totalIceMass Ω hPred| / |totalIceMass Ω hTrue| := rfl
@[simp, grind =] theorem totalIceMassRelError_self (Ω : Set Plane2D) (h : Plane2D → ℝ) :
    totalIceMassRelError Ω h h = 0 := by simp [totalIceMassRelError_def]
/-- `L¹` upper bound on the absolute total ice mass discrepancy for integrable fields on `Ω`. -/
theorem abs_totalIceMass_sub_le_integral_abs {Ω : Set Plane2D} {hTrue hPred : Plane2D → ℝ}
    (hTrueInt : IntegrableOn hTrue Ω volume) (hPredInt : IntegrableOn hPred Ω volume) :
    |totalIceMass Ω hTrue - totalIceMass Ω hPred| ≤ ∫ z in Ω, |hTrue z - hPred z| := by
  rw [totalIceMass_def, totalIceMass_def, ← integral_sub hTrueInt hPredInt, ← Real.norm_eq_abs]
  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z ↦ hTrue z - hPred z)

end MassFunctional

section MeshErrorMetrics

variable {ι : Type*} [Fintype ι]

/-- Discrete spatial mean ice thickness `(∑ i, h i) / card ι` over a finite mesh `ι`. -/
noncomputable def meanIceThickness (h : ι → ℝ) : ℝ := (∑ i : ι, h i) / (Fintype.card ι : ℝ)
/-- Definitional expansion of `Papers.«arxiv-2501.04400».meanIceThickness`. -/
theorem meanIceThickness_def (h : ι → ℝ) :
    meanIceThickness h = (∑ i : ι, h i) / (Fintype.card ι : ℝ) := rfl
/-- Strict positivity of `meanIceThickness h` on a nonempty mesh when `0 < h i` at every DOF. -/
theorem meanIceThickness_pos [Nonempty ι] {h : ι → ℝ} (hh : ∀ i : ι, 0 < h i) :
    0 < meanIceThickness h :=
  div_pos (Finset.sum_pos (fun i _ ↦ hh i) Finset.univ_nonempty) (Nat.cast_pos.mpr Fintype.card_pos)
/-- Nodal state prediction error `|hTrue i - hPred i| / meanIceThickness hTrue` at mesh node `i`. -/
noncomputable def nodalNormalizedThicknessError (hTrue hPred : ι → ℝ) (i : ι) : ℝ :=
  |hTrue i - hPred i| / meanIceThickness hTrue
/-- Definitional expansion of `Papers.«arxiv-2501.04400».nodalNormalizedThicknessError`. -/
theorem nodalNormalizedThicknessError_def (hTrue hPred : ι → ℝ) (i : ι) :
    nodalNormalizedThicknessError hTrue hPred i =
      |hTrue i - hPred i| / meanIceThickness hTrue := rfl
@[simp, grind =] theorem nodalNormalizedThicknessError_self (h : ι → ℝ) (i : ι) :
    nodalNormalizedThicknessError h h i = 0 := by simp [nodalNormalizedThicknessError_def]
/-- Exact zero-error characterization for `nodalNormalizedThicknessError`. -/
theorem nodalNormalizedThicknessError_eq_zero_iff {hTrue hPred : ι → ℝ} {i : ι}
    (hmean : 0 < meanIceThickness hTrue) :
    nodalNormalizedThicknessError hTrue hPred i = 0 ↔ hTrue i = hPred i := by
  rw [nodalNormalizedThicknessError_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero]
  exact or_iff_left hmean.ne'
/-- Scale invariance of `nodalNormalizedThicknessError` under positive rescaling `0 < c`. -/
theorem nodalNormalizedThicknessError_scale_invariant (hTrue hPred : ι → ℝ) (i : ι) {c : ℝ}
    (hc : 0 < c) :
    nodalNormalizedThicknessError (c • hTrue) (c • hPred) i =
      nodalNormalizedThicknessError hTrue hPred i := by
  have hmean : meanIceThickness (c • hTrue) = c * meanIceThickness hTrue := by
    simp only [meanIceThickness_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
  have hnum : |(c • hTrue) i - (c • hPred) i| = c * |hTrue i - hPred i| := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc]
  rw [nodalNormalizedThicknessError_def, nodalNormalizedThicknessError_def, hmean, hnum,
    mul_div_mul_left _ _ hc.ne']
/-- Averaging `nodalNormalizedThicknessError` across a nonempty mesh recovers the normalized
discrete `L¹` state error `(∑ i, |hTrue i - hPred i|) / (∑ i, hTrue i)`. -/
theorem sum_nodalNormalizedThicknessError_div_card [Nonempty ι] {hTrue : ι → ℝ} (hPred : ι → ℝ)
    (hsum : 0 < ∑ i : ι, hTrue i) :
    (∑ i : ι, nodalNormalizedThicknessError hTrue hPred i) / (Fintype.card ι : ℝ) =
      (∑ i : ι, |hTrue i - hPred i|) / (∑ i : ι, hTrue i) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum0 : (∑ i : ι, hTrue i) ≠ 0 := hsum.ne'
  simp only [nodalNormalizedThicknessError_def, meanIceThickness_def, ← Finset.sum_div]; field_simp

/-- Count of mesh DOFs where `hTrue` and `hPred` disagree on floating classification
`h i < hf i`. -/
noncomputable def falseFloatingCount (hTrue hPred hf : ι → ℝ) : ℕ :=
  by classical exact (Finset.univ.filter fun i : ι ↦ ¬ (hTrue i < hf i ↔ hPred i < hf i)).card
/-- Definitional expansion of `Papers.«arxiv-2501.04400».falseFloatingCount`. -/
theorem falseFloatingCount_def (hTrue hPred hf : ι → ℝ) :
    falseFloatingCount hTrue hPred hf = by
      classical exact
        (Finset.univ.filter fun i : ι ↦ ¬ (hTrue i < hf i ↔ hPred i < hf i)).card := rfl
/-- Fraction of total mesh degrees of freedom falsely classified as floating or grounded. -/
noncomputable def falseFloatingRate (hTrue hPred hf : ι → ℝ) : ℝ :=
  (falseFloatingCount hTrue hPred hf : ℝ) / (Fintype.card ι : ℝ)
/-- Definitional expansion of `Papers.«arxiv-2501.04400».falseFloatingRate`. -/
theorem falseFloatingRate_def (hTrue hPred hf : ι → ℝ) :
    falseFloatingRate hTrue hPred hf =
      (falseFloatingCount hTrue hPred hf : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- Nonnegativity `0 ≤ falseFloatingRate hTrue hPred hf`. -/
theorem falseFloatingRate_nonneg (hTrue hPred hf : ι → ℝ) :
    0 ≤ falseFloatingRate hTrue hPred hf := by rw [falseFloatingRate_def]; positivity
/-- Upper bound `falseFloatingRate hTrue hPred hf ≤ 1` on any nonempty mesh `[Nonempty ι]`. -/
theorem falseFloatingRate_le_one [Nonempty ι] (hTrue hPred hf : ι → ℝ) :
    falseFloatingRate hTrue hPred hf ≤ 1 := by
  classical
  rw [falseFloatingRate_def, div_le_one (Nat.cast_pos.mpr Fintype.card_pos), falseFloatingCount_def]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
@[simp, grind =] theorem falseFloatingCount_self (h hf : ι → ℝ) :
    falseFloatingCount h h hf = 0 := by classical simp [falseFloatingCount_def]
@[simp, grind =] theorem falseFloatingRate_self (h hf : ι → ℝ) :
    falseFloatingRate h h hf = 0 := by simp [falseFloatingRate_def]
/-- Evaluating `falseFloatingRate h hf hf` against `hf` equals the true floating-DOF fraction. -/
theorem falseFloatingRate_threshold_right (h hf : ι → ℝ) :
    falseFloatingRate h hf hf =
      ((by classical exact (Finset.univ.filter fun i : ι ↦ h i < hf i).card : ℕ) : ℝ) /
        (Fintype.card ι : ℝ) := by classical simp [falseFloatingRate_def, falseFloatingCount_def]
/-- **Exact zero-rate characterization**: on a nonempty mesh `[Nonempty ι]`,
`falseFloatingRate hTrue hPred hf = 0` iff `hTrue i < hf i ↔ hPred i < hf i` for all `i : ι`. -/
theorem falseFloatingRate_eq_zero_iff [Nonempty ι] (hTrue hPred hf : ι → ℝ) :
    falseFloatingRate hTrue hPred hf = 0 ↔ ∀ i : ι, (hTrue i < hf i ↔ hPred i < hf i) := by
  classical
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [falseFloatingRate_def, div_eq_zero_iff, or_iff_left hcard, Nat.cast_eq_zero,
    falseFloatingCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp
/-- **Symmetry of `falseFloatingRate`** in `hTrue` and `hPred`. -/
theorem falseFloatingRate_comm (hTrue hPred hf : ι → ℝ) :
    falseFloatingRate hTrue hPred hf = falseFloatingRate hPred hTrue hf := by
  classical
  have hcnt : falseFloatingCount hTrue hPred hf = falseFloatingCount hPred hTrue hf := by
    rw [falseFloatingCount_def, falseFloatingCount_def]; congr 1; ext i; simp [Iff.comm]
  rw [falseFloatingRate_def, falseFloatingRate_def, hcnt]
/-- Triangle inequality for `falseFloatingCount`. -/
theorem falseFloatingCount_triangle (h₁ h₂ h₃ hf : ι → ℝ) :
    falseFloatingCount h₁ h₃ hf ≤ falseFloatingCount h₁ h₂ hf + falseFloatingCount h₂ h₃ hf := by
  classical
  rw [falseFloatingCount_def, falseFloatingCount_def, falseFloatingCount_def]
  let s₁₃ := Finset.univ.filter fun i : ι ↦ ¬ (h₁ i < hf i ↔ h₃ i < hf i)
  let s₁₂ := Finset.univ.filter fun i : ι ↦ ¬ (h₁ i < hf i ↔ h₂ i < hf i)
  let s₂₃ := Finset.univ.filter fun i : ι ↦ ¬ (h₂ i < hf i ↔ h₃ i < hf i)
  have hsub : s₁₃ ⊆ s₁₂ ∪ s₂₃ := fun i hi ↦ by
    simp only [s₁₃, s₁₂, s₂₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at hi ⊢; tauto
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le s₁₂ s₂₃)
/-- **Pseudometric triangle inequality for `falseFloatingRate`**. -/
theorem falseFloatingRate_triangle (h₁ h₂ h₃ hf : ι → ℝ) :
    falseFloatingRate h₁ h₃ hf ≤ falseFloatingRate h₁ h₂ hf + falseFloatingRate h₂ h₃ hf := by
  rw [falseFloatingRate_def, falseFloatingRate_def, falseFloatingRate_def, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast falseFloatingCount_triangle h₁ h₂ h₃ hf)
    (Nat.cast_nonneg _)

end MeshErrorMetrics

section GroundedSubdomainClassification

/-- On `nR ⊕ nF`, when both `hTrueR` and `hPredR` are grounded across `nR`, all misclassifications
lie inside `nF`, so the global `falseFloatingRate` equals the `nF` `falseFloatingRate` scaled by
`card nF / (card nR + card nF)`. -/
theorem falseFloatingRate_splitState_of_grounded {nR nF : Type*} [Fintype nR] [Fintype nF]
    [Nonempty nF] {hTrueR hPredR hfR : nR → ℝ} (hTrueF hPredF hfF : nF → ℝ)
    (hTrueG : ∀ i : nR, hfR i ≤ hTrueR i) (hPredG : ∀ i : nR, hfR i ≤ hPredR i) :
    falseFloatingRate (splitState hTrueR hTrueF) (splitState hPredR hPredF)
        (splitState hfR hfF) =
      falseFloatingRate hTrueF hPredF hfF *
        ((Fintype.card nF : ℝ) / ((Fintype.card nR + Fintype.card nF : ℕ) : ℝ)) := by
  classical
  have hcnt : falseFloatingCount (splitState hTrueR hTrueF) (splitState hPredR hPredF)
      (splitState hfR hfF) = falseFloatingCount hTrueF hPredF hfF := by
    rw [falseFloatingCount_def, falseFloatingCount_def]
    have heq : (Finset.univ.filter fun idx : nR ⊕ nF ↦
        ¬ (splitState hTrueR hTrueF idx < splitState hfR hfF idx ↔
          splitState hPredR hPredF idx < splitState hfR hfF idx)) =
        (Finset.univ.filter fun j : nF ↦ ¬ (hTrueF j < hfF j ↔ hPredF j < hfF j)).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext idx; rcases idx with i | j
      · simp [splitState_inl, not_lt_of_ge (hTrueG i), not_lt_of_ge (hPredG i)]
      · simp [splitState_inr]
    rw [heq, Finset.card_map]
  have hnF : (Fintype.card nF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [falseFloatingRate_def, falseFloatingRate_def, hcnt, Fintype.card_sum]
  field_simp

end GroundedSubdomainClassification

end Papers.arxiv_2501_04400
