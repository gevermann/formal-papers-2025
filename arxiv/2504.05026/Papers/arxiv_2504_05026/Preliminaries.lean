module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# P1 Finite Element Space, Bilinear Forms, and Spectral Bounds

This module formalizes Section 2 of Martin Eigel, Cosmas Heiß, and
Janina E. Schütte, *Multi-level Neural Networks for high-dimensional parametric obstacle problems*
(`arXiv:2504.05026v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **P1 finite element space, energy norm, and dual pairing**:
  * Nodal basis expansion `feExpand`, Galerkin stiffness matrix `stiffnessMatrix`, Gram mass
    matrix `massMatrix`, function-space energy norm `energyNorm`, and discrete coefficient energy
    norm `discreteEnergyNorm`.
  * Quadratic form energy norm identity (`energyNorm_feExpand_sq`, `energyNorm_feExpand`) and
    Cauchy–Schwarz inequality for symmetric positive semidefinite bilinear forms
    (`abs_bilinear_le_energyNorm_mul`).
  * Dual $H^{-1}$ pairing bound `abs_dual_apply_le` for continuous linear functionals
    `f : StrongDual ℝ V_h`.
  * Equivalence between the $H^1$-norm and the $A_{\mathbf{y}}$-energy norm from uniform
    ellipticity and the Poincaré inequality (`norm_H1_le_of_elliptic_poincare`,
    `le_norm_H1_of_elliptic`, `exists_norm_equivalence_constants`).
  * Reverse Poincaré inequality (`IsReversePoincare`), uniform triangulation scaling
    $C_{V_h} = C h^{-1}$ (`reversePoincare_uniform_mesh`), 2D grid scaling
    $C_{V_h} = C(\sqrt{N} - 1)$ (`reversePoincare_uniform_grid_2d`), positive definiteness of the
    stiffness matrix (`posDef_stiffnessMatrix`), and maximal eigenvalue upper bounds
    $\sigma_{\max}(A_{\mathbf{y}}) \le \mathfrak{C} C_{V_h}^2 \sigma_{\max}(M)$
    (`maxEigenvalue_stiffnessMatrix_le`, `maxEigenvalue_stiffnessMatrix_le_of_mass_le_one`).
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2504_05026

/-! ### Section 2: P1 Finite Element Space, Bilinear Forms, and Spectral Bounds -/

section FiniteElementSpace

variable {N : ℕ} {V_h H_L2 G_h : Type*}

/-- Expansion `∑ i, v_vec i • basis i` of a coefficient vector `v_vec : Fin N → ℝ` in a finite
element nodal basis `basis : Module.Basis (Fin N) ℝ V_h`. -/
noncomputable def feExpand [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h) (v_vec : Fin N → ℝ) : V_h :=
  ∑ i : Fin N, v_vec i • basis i

/-- Definitional unfolding of `feExpand`. -/
theorem feExpand_def [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h) (v_vec : Fin N → ℝ) :
    feExpand basis v_vec = ∑ i : Fin N, v_vec i • basis i :=
  rfl

/-- Nodal coordinate evaluation of a finite element expansion recovers the `i`-th coefficient. -/
theorem coord_feExpand [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h) (v_vec : Fin N → ℝ) (i : Fin N) :
    basis.coord i (feExpand basis v_vec) = v_vec i := by
  simp [feExpand_def, map_sum, map_smul, Module.Basis.coord_apply, Finsupp.single_apply]

/-- Every element `v : V_h` expands in terms of its nodal basis coordinates. -/
theorem feExpand_coord [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h) (v : V_h) :
    feExpand basis (fun i ↦ basis.coord i v) = v := by
  simp [feExpand_def, Module.Basis.coord_apply]

/-- The finite element basis expansion map `feExpand basis` is injective. -/
theorem feExpand_injective [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h) :
    Function.Injective (feExpand basis) := by
  intro u v huv
  ext i
  have hi := congrArg (basis.coord i) huv
  simpa only [coord_feExpand] using hi

/-- Linearity of `feExpand` under vector addition. -/
theorem feExpand_add [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h) (u v : Fin N → ℝ) :
    feExpand basis (u + v) = feExpand basis u + feExpand basis v := by
  simp [feExpand_def, add_smul, Finset.sum_add_distrib]

/-- Linearity of `feExpand` under vector subtraction. -/
theorem feExpand_sub [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h) (u v : Fin N → ℝ) :
    feExpand basis (u - v) = feExpand basis u - feExpand basis v := by
  simp [feExpand_def, sub_smul, Finset.sum_sub_distrib]

/-- Linearity of `feExpand` under scalar multiplication. -/
theorem feExpand_smul [AddCommGroup V_h] [Module ℝ V_h]
    (basis : Module.Basis (Fin N) ℝ V_h) (c : ℝ) (v : Fin N → ℝ) :
    feExpand basis (c • v) = c • feExpand basis v := by
  simp [feExpand_def, smul_smul, Finset.smul_sum]

/-- Galerkin stiffness matrix `(A_y)_{ij} = a_y(basis j, basis i)` associated with a bilinear form
`a_y` and finite element basis `basis`. -/
noncomputable def stiffnessMatrix [AddCommGroup V_h] [Module ℝ V_h]
    (a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ) (basis : Module.Basis (Fin N) ℝ V_h) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.galerkinStiffness a_y basis

/-- Definitional unfolding of `stiffnessMatrix`. -/
theorem stiffnessMatrix_def [AddCommGroup V_h] [Module ℝ V_h]
    (a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ) (basis : Module.Basis (Fin N) ℝ V_h) :
    stiffnessMatrix a_y basis = Matrix.galerkinStiffness a_y basis :=
  rfl

/-- Entrywise evaluation of `stiffnessMatrix`. -/
@[simp, grind =]
theorem stiffnessMatrix_apply [AddCommGroup V_h] [Module ℝ V_h]
    (a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ) (basis : Module.Basis (Fin N) ℝ V_h) (i j : Fin N) :
    stiffnessMatrix a_y basis i j = a_y (basis j) (basis i) :=
  rfl

/-- Symmetry of `stiffnessMatrix` for any symmetric bilinear form `a_y`. -/
theorem isSymm_stiffnessMatrix [AddCommGroup V_h] [Module ℝ V_h]
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} (basis : Module.Basis (Fin N) ℝ V_h)
    (hsym : ∀ u v, a_y u v = a_y v u) :
    (stiffnessMatrix a_y basis).IsSymm :=
  Matrix.isSymm_galerkinStiffness basis hsym

/-- Gram mass matrix `M_{ij} = ⟪ι_L2(basis j), ι_L2(basis i)⟫_{L^2}` associated with the
$L^2$-embedding `ι_L2 : V_h →ₗ[ℝ] H_L2` and basis `basis`. -/
noncomputable def massMatrix [AddCommGroup V_h] [Module ℝ V_h]
    [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
    (ι_L2 : V_h →ₗ[ℝ] H_L2) (basis : Module.Basis (Fin N) ℝ V_h) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gramMass ι_L2 basis

/-- Definitional unfolding of `massMatrix`. -/
theorem massMatrix_def [AddCommGroup V_h] [Module ℝ V_h]
    [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
    (ι_L2 : V_h →ₗ[ℝ] H_L2) (basis : Module.Basis (Fin N) ℝ V_h) :
    massMatrix ι_L2 basis = Matrix.gramMass ι_L2 basis :=
  rfl

/-- Energy norm `‖v‖_{A_y} = √(a_y(v, v))` on the finite element space `V_h`. -/
noncomputable def energyNorm [AddCommGroup V_h] [Module ℝ V_h]
    (a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ) (v : V_h) : ℝ :=
  Real.sqrt (a_y v v)

/-- Definitional unfolding of `energyNorm`. -/
theorem energyNorm_def [AddCommGroup V_h] [Module ℝ V_h]
    (a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ) (v : V_h) :
    energyNorm a_y v = Real.sqrt (a_y v v) :=
  rfl

/-- Nonnegativity of `energyNorm`. -/
theorem energyNorm_nonneg [AddCommGroup V_h] [Module ℝ V_h]
    (a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ) (v : V_h) :
    0 ≤ energyNorm a_y v :=
  Real.sqrt_nonneg _

/-- Discrete energy norm `‖v_vec‖_{A_y} = √(v_vec ⬝ᵥ (A_y *ᵥ v_vec))` on coefficient vectors. -/
noncomputable def discreteEnergyNorm {I : Type*} [Fintype I]
    (A_y : Matrix I I ℝ) (v_vec : I → ℝ) : ℝ :=
  Real.sqrt (dotProduct v_vec (A_y *ᵥ v_vec))

/-- Definitional unfolding of `discreteEnergyNorm`. -/
theorem discreteEnergyNorm_def {I : Type*} [Fintype I]
    (A_y : Matrix I I ℝ) (v_vec : I → ℝ) :
    discreteEnergyNorm A_y v_vec = Real.sqrt (dotProduct v_vec (A_y *ᵥ v_vec)) :=
  rfl

/-- Nonnegativity of `discreteEnergyNorm`. -/
theorem discreteEnergyNorm_nonneg {I : Type*} [Fintype I]
    (A_y : Matrix I I ℝ) (v_vec : I → ℝ) :
    0 ≤ discreteEnergyNorm A_y v_vec :=
  Real.sqrt_nonneg _

/-- Squared discrete energy norm when `0 ≤ v_vec ⬝ᵥ (A_y *ᵥ v_vec)`. -/
theorem discreteEnergyNorm_sq {I : Type*} [Fintype I]
    {A_y : Matrix I I ℝ} {v_vec : I → ℝ} (hv : 0 ≤ dotProduct v_vec (A_y *ᵥ v_vec)) :
    discreteEnergyNorm A_y v_vec ^ 2 = dotProduct v_vec (A_y *ᵥ v_vec) :=
  Real.sq_sqrt hv

/-- Squared function-space energy norm when `0 ≤ a_y v v`. -/
theorem energyNorm_sq [AddCommGroup V_h] [Module ℝ V_h]
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} {v : V_h} (hv : 0 ≤ a_y v v) :
    energyNorm a_y v ^ 2 = a_y v v :=
  Real.sq_sqrt hv

/-- Exact identification between the function-space energy norm of `feExpand basis v_vec` and the
discrete matrix energy norm of `v_vec`. -/
theorem energyNorm_feExpand [AddCommGroup V_h] [Module ℝ V_h]
    (a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ) (basis : Module.Basis (Fin N) ℝ V_h)
    (v_vec : Fin N → ℝ) :
    energyNorm a_y (feExpand basis v_vec) =
      discreteEnergyNorm (stiffnessMatrix a_y basis) v_vec := by
  rw [energyNorm_def, discreteEnergyNorm_def, stiffnessMatrix_def,
    Matrix.dotProduct_mulVec_galerkinStiffness, feExpand_def]

/-- Quadratic-form identity `‖∑_i v_i basis_i‖_{A_y}^2 = v ⬝ᵥ (A_y *ᵥ v)`. -/
theorem energyNorm_feExpand_sq [AddCommGroup V_h] [Module ℝ V_h]
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} (basis : Module.Basis (Fin N) ℝ V_h)
    {v_vec : Fin N → ℝ} (hv : 0 ≤ a_y (feExpand basis v_vec) (feExpand basis v_vec)) :
    energyNorm a_y (feExpand basis v_vec) ^ 2 =
      dotProduct v_vec (stiffnessMatrix a_y basis *ᵥ v_vec) := by
  rw [energyNorm_sq hv, stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness,
    feExpand_def]

/-- Cauchy–Schwarz inequality `|a_y u v| ≤ ‖u‖_{A_y} ‖v‖_{A_y}` for any symmetric positive
semidefinite bilinear form `a_y`. -/
theorem abs_bilinear_le_energyNorm_mul [AddCommGroup V_h] [Module ℝ V_h]
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} (hsym : ∀ u v, a_y u v = a_y v u)
    (hnonneg : ∀ w, 0 ≤ a_y w w) (u v : V_h) :
    |a_y u v| ≤ energyNorm a_y u * energyNorm a_y v := by
  have hquad : ∀ t : ℝ, 0 ≤ a_y u u + 2 * t * a_y u v + t ^ 2 * a_y v v := by
    intro t
    have h0 := hnonneg (u + t • v)
    have hexp : a_y (u + t • v) (u + t • v) =
        a_y u u + 2 * t * a_y u v + t ^ 2 * a_y v v := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsym v u]
      ring
    linarith
  have hsq : a_y u v ^ 2 ≤ a_y u u * a_y v v := by
    rcases eq_or_lt_of_le (hnonneg v) with hv0 | hvpos
    · rw [← hv0, mul_zero]
      have h0 : a_y u v = 0 := by
        by_contra hne
        have h1 := hquad (-(a_y u u + 1) / (2 * a_y u v))
        rw [← hv0, mul_zero, add_zero] at h1
        have h2 : 2 * (-(a_y u u + 1) / (2 * a_y u v)) * a_y u v = -(a_y u u + 1) := by
          field_simp [hne]
        linarith
      simp [h0]
    · have h1 := hquad (-a_y u v / a_y v v)
      have hvne : a_y v v ≠ 0 := hvpos.ne'
      have h2 : 2 * (-a_y u v / a_y v v) * a_y u v + (-a_y u v / a_y v v) ^ 2 * a_y v v =
          -(a_y u v ^ 2 / a_y v v) := by
        field_simp [hvne]
        ring
      rw [add_assoc, h2, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ hvpos] at h1
      linarith
  have hprod_nonneg : 0 ≤ energyNorm a_y u * energyNorm a_y v :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← abs_of_nonneg hprod_nonneg]
  refine sq_le_sq.mp ?_
  rw [mul_pow, energyNorm_sq (hnonneg u), energyNorm_sq (hnonneg v)]
  exact hsq

/-- Dual $H^{-1}$ operator norm `‖f‖_{H^{-1}}` of a continuous linear functional
`f : StrongDual ℝ V_h`. -/
noncomputable def dualHminus1Norm [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    (f : StrongDual ℝ V_h) : ℝ :=
  ‖f‖

/-- Definitional unfolding of `dualHminus1Norm`. -/
theorem dualHminus1Norm_def [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    (f : StrongDual ℝ V_h) :
    dualHminus1Norm f = ‖f‖ :=
  rfl

/-- Dual $H^{-1}$ pairing inequality `|f(v)| ≤ ‖f‖_{H^{-1}} ‖v‖_{H^1}`. -/
theorem abs_dual_apply_le [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    (f : StrongDual ℝ V_h) (v : V_h) :
    |f v| ≤ dualHminus1Norm f * ‖v‖ := by
  simpa only [dualHminus1Norm_def, Real.norm_eq_abs] using f.le_opNorm v

/-- Upper $H^1$-to-energy norm equivalence bound derived from uniform ellipticity
`c_ell * ‖grad v‖_{L^2}^2 ≤ a_y(v, v)` and the Poincaré inequality
`‖ι_L2 v‖_{L^2} ≤ C_P ‖grad v‖_{L^2}`. -/
theorem norm_H1_le_of_elliptic_poincare [NormedAddCommGroup V_h] [InnerProductSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [InnerProductSpace ℝ G_h]
    {ι_L2 : V_h →ₗ[ℝ] H_L2} {grad : V_h →ₗ[ℝ] G_h}
    (h_H1 : ∀ v : V_h, ‖v‖ ^ 2 = ‖ι_L2 v‖ ^ 2 + ‖grad v‖ ^ 2)
    {C_P c_ell : ℝ} (hcell : 0 < c_ell)
    (hpoinc : ∀ v : V_h, ‖ι_L2 v‖ ≤ C_P * ‖grad v‖)
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ}
    (hellip_lo : ∀ v : V_h, c_ell * ‖grad v‖ ^ 2 ≤ a_y v v) (v : V_h) :
    ‖v‖ ≤ Real.sqrt ((C_P ^ 2 + 1) / c_ell) * energyNorm a_y v := by
  have ha_nonneg : 0 ≤ a_y v v :=
    le_trans (mul_nonneg hcell.le (sq_nonneg _)) (hellip_lo v)
  have hpoinc_sq : ‖ι_L2 v‖ ^ 2 ≤ C_P ^ 2 * ‖grad v‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpoinc v) 2
    rwa [mul_pow] at h1
  have hH1_grad : ‖v‖ ^ 2 ≤ (C_P ^ 2 + 1) * ‖grad v‖ ^ 2 := by
    rw [h_H1 v]
    linarith
  have hgrad_a : ‖grad v‖ ^ 2 ≤ a_y v v / c_ell := (le_div_iff₀' hcell).mpr (hellip_lo v)
  have hH1_a : ‖v‖ ^ 2 ≤ ((C_P ^ 2 + 1) / c_ell) * a_y v v := by
    have hconst : 0 ≤ C_P ^ 2 + 1 := by positivity
    calc ‖v‖ ^ 2 ≤ (C_P ^ 2 + 1) * ‖grad v‖ ^ 2 := hH1_grad
      _ ≤ (C_P ^ 2 + 1) * (a_y v v / c_ell) := mul_le_mul_of_nonneg_left hgrad_a hconst
      _ = ((C_P ^ 2 + 1) / c_ell) * a_y v v := by ring
  have hrhs_nonneg : 0 ≤ Real.sqrt ((C_P ^ 2 + 1) / c_ell) * energyNorm a_y v :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hratio_nonneg : 0 ≤ (C_P ^ 2 + 1) / c_ell := by positivity
  rw [← abs_of_nonneg (norm_nonneg v), ← abs_of_nonneg hrhs_nonneg]
  refine sq_le_sq.mp ?_
  rw [mul_pow, Real.sq_sqrt hratio_nonneg, energyNorm_sq ha_nonneg]
  exact hH1_a

/-- Lower energy-to-$H^1$ norm equivalence bound `(1 / √C_ell) ‖v‖_{A_y} ≤ ‖v‖_{H^1}` derived
from the upper ellipticity bound `a_y(v, v) ≤ C_ell ‖grad v‖_{L^2}^2`. -/
theorem le_norm_H1_of_elliptic [NormedAddCommGroup V_h] [InnerProductSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [InnerProductSpace ℝ G_h]
    {ι_L2 : V_h →ₗ[ℝ] H_L2} {grad : V_h →ₗ[ℝ] G_h}
    (h_H1 : ∀ v : V_h, ‖v‖ ^ 2 = ‖ι_L2 v‖ ^ 2 + ‖grad v‖ ^ 2)
    {C_ell : ℝ} (hCell : 0 < C_ell)
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ}
    (hellip_hi : ∀ v : V_h, a_y v v ≤ C_ell * ‖grad v‖ ^ 2) (v : V_h) :
    (1 / Real.sqrt C_ell) * energyNorm a_y v ≤ ‖v‖ := by
  have ha_le : a_y v v ≤ C_ell * ‖v‖ ^ 2 := by
    have hgrad_le : ‖grad v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [h_H1 v]
      linarith [sq_nonneg ‖ι_L2 v‖]
    exact (hellip_hi v).trans (mul_le_mul_of_nonneg_left hgrad_le hCell.le)
  have hsqrt_le : energyNorm a_y v ≤ Real.sqrt C_ell * ‖v‖ := by
    rw [energyNorm_def, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hCell.le]
    exact Real.sqrt_le_sqrt ha_le
  rw [one_div_mul_eq_div, div_le_iff₀' (Real.sqrt_pos.mpr hCell)]
  exact hsqrt_le

/-- Existence of parameter-independent norm equivalence constants `c_{H^1}, C_{H^1} > 0`
satisfying `c_{H^1} ‖v‖_{A_y} ≤ ‖v‖_{H^1} ≤ C_{H^1} ‖v‖_{A_y}` for all `v ∈ V_h`. -/
theorem exists_norm_equivalence_constants [NormedAddCommGroup V_h] [InnerProductSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [InnerProductSpace ℝ G_h]
    {ι_L2 : V_h →ₗ[ℝ] H_L2} {grad : V_h →ₗ[ℝ] G_h}
    (h_H1 : ∀ v : V_h, ‖v‖ ^ 2 = ‖ι_L2 v‖ ^ 2 + ‖grad v‖ ^ 2)
    {C_P c_ell C_ell : ℝ} (hcell : 0 < c_ell) (hCell : 0 < C_ell)
    (hpoinc : ∀ v : V_h, ‖ι_L2 v‖ ≤ C_P * ‖grad v‖)
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ}
    (hellip_lo : ∀ v : V_h, c_ell * ‖grad v‖ ^ 2 ≤ a_y v v)
    (hellip_hi : ∀ v : V_h, a_y v v ≤ C_ell * ‖grad v‖ ^ 2) :
    ∃ c_H1 C_H1 : ℝ, 0 < c_H1 ∧ 0 < C_H1 ∧
      ∀ v : V_h, c_H1 * energyNorm a_y v ≤ ‖v‖ ∧ ‖v‖ ≤ C_H1 * energyNorm a_y v := by
  refine ⟨1 / Real.sqrt C_ell, Real.sqrt ((C_P ^ 2 + 1) / c_ell),
    one_div_pos.mpr (Real.sqrt_pos.mpr hCell), Real.sqrt_pos.mpr (by positivity), fun v ↦ ?_⟩
  exact ⟨le_norm_H1_of_elliptic h_H1 hCell hellip_hi v,
    norm_H1_le_of_elliptic_poincare h_H1 hcell hpoinc hellip_lo v⟩

/-- Reverse (inverse) Poincaré inequality `‖grad v‖_{L^2} ≤ C_{V_h} ‖ι_L2 v‖_{L^2}` on `V_h`. -/
def IsReversePoincare [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [NormedSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [NormedSpace ℝ G_h]
    (ι_L2 : V_h →ₗ[ℝ] H_L2) (grad : V_h →ₗ[ℝ] G_h) (C_Vh : ℝ) : Prop :=
  ∀ v : V_h, ‖grad v‖ ≤ C_Vh * ‖ι_L2 v‖

/-- Definitional unfolding of `IsReversePoincare`. -/
theorem isReversePoincare_def [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [NormedSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [NormedSpace ℝ G_h]
    (ι_L2 : V_h →ₗ[ℝ] H_L2) (grad : V_h →ₗ[ℝ] G_h) (C_Vh : ℝ) :
    IsReversePoincare ι_L2 grad C_Vh ↔ ∀ v : V_h, ‖grad v‖ ≤ C_Vh * ‖ι_L2 v‖ :=
  Iff.rfl

/-- Equivalence characterization of `IsReversePoincare`. -/
@[simp, grind =]
theorem isReversePoincare_iff [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [NormedSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [NormedSpace ℝ G_h]
    (ι_L2 : V_h →ₗ[ℝ] H_L2) (grad : V_h →ₗ[ℝ] G_h) (C_Vh : ℝ) :
    IsReversePoincare ι_L2 grad C_Vh ↔ ∀ v : V_h, ‖grad v‖ ≤ C_Vh * ‖ι_L2 v‖ :=
  Iff.rfl

/-- Uniform-mesh inverse inequality scaling `C_{V_h} = C_inv * h⁻¹` for mesh width `h > 0`. -/
theorem reversePoincare_uniform_mesh [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [NormedSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [NormedSpace ℝ G_h]
    {ι_L2 : V_h →ₗ[ℝ] H_L2} {grad : V_h →ₗ[ℝ] G_h} {C_inv h : ℝ}
    (hinv : ∀ v : V_h, h * ‖grad v‖ ≤ C_inv * ‖ι_L2 v‖) (hh : 0 < h) :
    IsReversePoincare ι_L2 grad (C_inv * h⁻¹) := by
  intro v
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀' hh]
  exact hinv v

/-- Two-dimensional uniform-grid inverse scaling: when `h = (√N - 1)⁻¹`, the inverse constant
satisfies `C_inv * h⁻¹ = C_inv * (√N - 1)`. -/
theorem reversePoincare_uniform_grid_2d [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [NormedSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [NormedSpace ℝ G_h]
    {ι_L2 : V_h →ₗ[ℝ] H_L2} {grad : V_h →ₗ[ℝ] G_h} {C_inv h : ℝ}
    (hinv : IsReversePoincare ι_L2 grad (C_inv * h⁻¹))
    (hh_eq : h = (Real.sqrt (N : ℝ) - 1)⁻¹) :
    IsReversePoincare ι_L2 grad (C_inv * (Real.sqrt (N : ℝ) - 1)) := by
  intro v
  have h1 := hinv v
  rwa [hh_eq, inv_inv] at h1

/-- Symmetric positive definiteness of the Galerkin stiffness matrix `A_y` for a symmetric,
$H^1$-coercive bilinear form `a_y` and finite element basis `basis`. -/
theorem posDef_stiffnessMatrix [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} (basis : Module.Basis (Fin N) ℝ V_h)
    (hsym : ∀ u v, a_y u v = a_y v u)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V_h, α * ‖v‖ ^ 2 ≤ a_y v v) :
    (stiffnessMatrix a_y basis).PosDef :=
  Matrix.posDef_galerkinStiffness basis.linearIndependent
    (fun u _ v _ ↦ hsym u v) hα (fun w _ ↦ hcoer w)

/-- Maximal eigenvalue bound `σ_max(A_y) ≤ C_ell * C_{V_h}^2 * σ_max(M)` derived from upper
ellipticity `a_y(v, v) ≤ C_ell ‖grad v‖_{L^2}^2` and the reverse Poincaré inequality
`‖grad v‖_{L^2} ≤ C_{V_h} ‖ι_L2 v‖_{L^2}`. -/
theorem maxEigenvalue_stiffnessMatrix_le [NeZero N]
    [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [NormedSpace ℝ G_h]
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} {ι_L2 : V_h →ₗ[ℝ] H_L2} {grad : V_h →ₗ[ℝ] G_h}
    (basis : Module.Basis (Fin N) ℝ V_h)
    (hsym : ∀ u v, a_y u v = a_y v u)
    {C_ell C_Vh : ℝ} (hCell : 0 ≤ C_ell)
    (hellip_hi : ∀ v : V_h, a_y v v ≤ C_ell * ‖grad v‖ ^ 2)
    (hrev : IsReversePoincare ι_L2 grad C_Vh) :
    (isSymm_stiffnessMatrix basis hsym).maxEigenvalue ≤
      C_ell * C_Vh ^ 2 * (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue := by
  have hinv_sq : ∀ w ∈ Submodule.span ℝ (Set.range basis),
      ‖grad w‖ ^ 2 ≤ C_Vh ^ 2 * ‖ι_L2 w‖ ^ 2 := by
    intro w _
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hrev w) 2
    rwa [mul_pow] at h1
  have hriesz_hi : ∀ c : Fin N → ℝ,
      ‖ι_L2 (∑ i, c i • basis i)‖ ^ 2 ≤
        (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue * dotProduct c c := by
    intro c
    rw [← Matrix.dotProduct_mulVec_gramMass_self]
    exact (Matrix.isSymm_gramMass ι_L2 basis).dotProduct_mulVec_le_maxEigenvalue_mul c
  have hrayleigh : ∀ c : Fin N → ℝ,
      dotProduct c (stiffnessMatrix a_y basis *ᵥ c) ≤
        C_ell * C_Vh ^ 2 * (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue * dotProduct c c := by
    intro c
    rw [stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness]
    set w := ∑ i : Fin N, c i • basis i
    have hw : w ∈ Submodule.span ℝ (Set.range basis) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    calc a_y w w ≤ C_ell * ‖grad w‖ ^ 2 := hellip_hi w
      _ ≤ C_ell * (C_Vh ^ 2 * ‖ι_L2 w‖ ^ 2) := mul_le_mul_of_nonneg_left (hinv_sq w hw) hCell
      _ ≤ C_ell *
            (C_Vh ^ 2 * ((Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue * dotProduct c c)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hriesz_hi c) (sq_nonneg _)) hCell
      _ = C_ell * C_Vh ^ 2 * (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue *
            dotProduct c c := by
          ring
  exact (isSymm_stiffnessMatrix basis hsym).maxEigenvalue_le_of_forall_le_dotProduct hrayleigh

/-- Specialization `σ_max(A_y) ≤ C_ell * C_{V_h}^2` when `σ_max(M) ≤ 1`. -/
theorem maxEigenvalue_stiffnessMatrix_le_of_mass_le_one [NeZero N]
    [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [NormedSpace ℝ G_h]
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} {ι_L2 : V_h →ₗ[ℝ] H_L2} {grad : V_h →ₗ[ℝ] G_h}
    (basis : Module.Basis (Fin N) ℝ V_h)
    (hsym : ∀ u v, a_y u v = a_y v u)
    {C_ell C_Vh : ℝ} (hCell : 0 ≤ C_ell)
    (hellip_hi : ∀ v : V_h, a_y v v ≤ C_ell * ‖grad v‖ ^ 2)
    (hrev : IsReversePoincare ι_L2 grad C_Vh)
    (hmass : (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue ≤ 1) :
    (isSymm_stiffnessMatrix basis hsym).maxEigenvalue ≤ C_ell * C_Vh ^ 2 := by
  have h1 := maxEigenvalue_stiffnessMatrix_le basis hsym hCell hellip_hi hrev
  have h2 : C_ell * C_Vh ^ 2 * (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue ≤
      C_ell * C_Vh ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hmass (by positivity)
  linarith

end FiniteElementSpace

end Papers.arxiv_2504_05026
