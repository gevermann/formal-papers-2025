module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Boldeanu and Mircea Neagu,
   "Lagrange-Hamilton geometry applied to a Lotka-Volterra dynamical system",
   arXiv:2510.09843 (v1), https://arxiv.org/abs/2510.09843.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Geometry.Finsler.LagrangeHamilton.Lagrange
public import Papers.arxiv_2510_09843.LagrangeGeometry

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Cartan d-Torsions, Yang–Mills Energy, and Constant-Level Quadrics

This module formalizes the canonical Cartan `d`-torsions, Lagrangian Yang–Mills
electromagnetic-like energy, and constant-level energy quadric surfaces $\Sigma_\rho$ of the
three-species competitive Lotka–Volterra dynamical system from Sections 2 and 4 of Boldeanu and
Neagu (`arXiv:2510.09843v1`), building on the canonical nonlinear connection
`Papers.arxiv_2510_09843.lvNonlinearConn` and `Papers.arxiv_2510_09843.lvNonlinearConnMatrix`
from `Papers.arxiv_2510_09843.LagrangeGeometry`.

Given an interaction matrix `a : Matrix (Fin 3) (Fin 3) ℝ` and intrinsic growth vector
`b : Fin 3 → ℝ`, we evaluate the canonical Cartan `d`-torsion tensor
`Papers.arxiv_2510_09843.lvDTorsionTensor a b` and the coordinate partial-derivative torsion
matrices `Papers.arxiv_2510_09843.lvDTorsionMatrix a b x k = ∂N(x)/∂x^k` (`k = 0, 1, 2`),
establish their contravariant-index slice identification and explicit constant matrix formulas,
construct the electromagnetic-like matrix `Papers.arxiv_2510_09843.lvElectromagneticMatrix a b x`
and Yang–Mills energy
`Papers.arxiv_2510_09843.lvYangMillsEnergy a b x = (1 / 2) * tr(F(x) * F(x)ᵀ)`, prove its
exact homogeneous quadratic expansion in pairwise competition imbalances, and classify the
constant-level quadric surfaces `Papers.arxiv_2510_09843.lvEnergyLevelSurface a b ρ` into
compact quadrics versus unbounded cylindrical quadrics according to whether
$a_{12} a_{23} a_{31} \neq a_{21} a_{32} a_{13}$ or
$a_{12} a_{23} a_{31} = a_{21} a_{32} a_{13}$.

## Main declarations

- **Canonical Cartan `d`-torsions**:
  - `Papers.arxiv_2510_09843.lvDTorsionTensor`,
    `Papers.arxiv_2510_09843.lvDTorsionTensor_eq_horizDeriv`,
    `Papers.arxiv_2510_09843.lvDTorsionTensor_apply`,
    `Papers.arxiv_2510_09843.lvDTorsionTensor_swap`,
    `Papers.arxiv_2510_09843.lvDTorsionTensor_self`,
    `Papers.arxiv_2510_09843.lvDTorsionTensor_indep`.
  - `Papers.arxiv_2510_09843.lvDTorsionMatrix`,
    `Papers.arxiv_2510_09843.lvDTorsionMatrix_eq_contravariant_slice`,
    `Papers.arxiv_2510_09843.lvDTorsionMatrix_apply`,
    `Papers.arxiv_2510_09843.transpose_lvDTorsionMatrix`,
    `Papers.arxiv_2510_09843.lvDTorsionMatrix_diag`,
    `Papers.arxiv_2510_09843.lvDTorsionMatrix_indep_state`,
    `Papers.arxiv_2510_09843.lvDTorsionMatrix_ne_zero`,
    `Papers.arxiv_2510_09843.lvDTorsionMatrix_zero`,
    `Papers.arxiv_2510_09843.lvDTorsionMatrix_one`,
    `Papers.arxiv_2510_09843.lvDTorsionMatrix_two`.
  - `Papers.arxiv_2510_09843.lvDTorsionTensor_third_slice_not_skewSymm`,
    `Papers.arxiv_2510_09843.lvDTorsionTensor_third_slice_ne_lvDTorsionMatrix`,
    `Papers.arxiv_2510_09843.lvDTorsionMatrix_zero_zero_one_ne_paper_sign`,
    `Papers.arxiv_2510_09843.exists_pos_lvDTorsion_counterexample`.
- **Electromagnetic-like matrix and Yang–Mills energy**:
  - `Papers.arxiv_2510_09843.lvElectromagneticMatrix`,
    `Papers.arxiv_2510_09843.lvElectromagneticMatrix_eq_neg`,
    `Papers.arxiv_2510_09843.lvElectromagneticMatrix_apply`.
  - `Papers.arxiv_2510_09843.lvYangMillsEnergy`,
    `Papers.arxiv_2510_09843.yangMillsEnergy_lvNonlinearConn_eq`,
    `Papers.arxiv_2510_09843.lvYangMillsEnergy_eq_half_trace`,
    `Papers.arxiv_2510_09843.lvYangMillsEnergy_eq_quarter_sum_sq`,
    `Papers.arxiv_2510_09843.lvYangMillsEnergy_nonneg`,
    `Papers.arxiv_2510_09843.lvYangMillsEnergy_zero`,
    `Papers.arxiv_2510_09843.continuous_lvYangMillsEnergy`,
    `Papers.arxiv_2510_09843.lvYangMillsEnergy_eq_zero_iff`.
- **Constant-level energy quadric surfaces $\Sigma_\rho$**:
  - `Papers.arxiv_2510_09843.lvEnergyLevelSurface`,
    `Papers.arxiv_2510_09843.mem_lvEnergyLevelSurface_iff_energy`,
    `Papers.arxiv_2510_09843.mem_lvEnergyLevelSurface_iff`,
    `Papers.arxiv_2510_09843.isClosed_lvEnergyLevelSurface`,
    `Papers.arxiv_2510_09843.nonneg_of_mem_lvEnergyLevelSurface`,
    `Papers.arxiv_2510_09843.lvEnergyLevelSurface_nonempty_iff`.
  - `Papers.arxiv_2510_09843.lvEnergyLevelSurface_zero_eq_singleton_of_cyclic_ne`,
    `Papers.arxiv_2510_09843.isBounded_lvEnergyLevelSurface_of_cyclic_ne`,
    `Papers.arxiv_2510_09843.isCompact_lvEnergyLevelSurface_of_cyclic_ne`,
    `Papers.arxiv_2510_09843.lvZeroEnergyRayDir`,
    `Papers.arxiv_2510_09843.lvZeroEnergyRayDir_mem_posOctant`,
    `Papers.arxiv_2510_09843.lvYangMillsEnergy_add_smul_lvZeroEnergyRayDir`,
    `Papers.arxiv_2510_09843.mem_lvEnergyLevelSurface_zero_and_posOctant_of_cyclic_eq`,
    `Papers.arxiv_2510_09843.not_isBounded_lvEnergyLevelSurface_of_cyclic_eq`,
    `Papers.arxiv_2510_09843.lvEnergyLevelSurface_trichotomy`,
    `Papers.arxiv_2510_09843.lvEnergyLevelSurface_asymmMatrix_compact`,
    `Papers.arxiv_2510_09843.lvEnergyLevelSurface_symmMatrix_unbounded`.

## Source correspondence

- Source paper: Ana-Maria Boldeanu and Mircea Neagu, *"Lagrange-Hamilton geometry applied to a
  Lotka-Volterra dynamical system"*, `arXiv:2510.09843v1`
  (`Lotka-Volterra_dynamical_system.tex`).
- Section 2, Proposition 3 (canonical Cartan `d`-torsions $R_1, R_2, R_3$, lines 222–267):
  `Papers.arxiv_2510_09843.lvDTorsionTensor`,
  `Papers.arxiv_2510_09843.lvDTorsionTensor_apply`,
  `Papers.arxiv_2510_09843.lvDTorsionMatrix`,
  `Papers.arxiv_2510_09843.lvDTorsionMatrix_eq_contravariant_slice`,
  `Papers.arxiv_2510_09843.lvDTorsionMatrix_zero`,
  `Papers.arxiv_2510_09843.lvDTorsionMatrix_one`,
  `Papers.arxiv_2510_09843.lvDTorsionMatrix_two`.
- Section 2, Proposition 4 (Lagrangian Yang–Mills electromagnetic-like energy $\mathcal{EYM}$,
  lines 269–279):
  `Papers.arxiv_2510_09843.lvElectromagneticMatrix`,
  `Papers.arxiv_2510_09843.lvYangMillsEnergy`,
  `Papers.arxiv_2510_09843.lvYangMillsEnergy_eq_half_trace`,
  `Papers.arxiv_2510_09843.lvYangMillsEnergy_eq_quarter_sum_sq`.
- Section 4, Constant-level quadric surfaces $\Sigma_\rho$ (lines 417–434):
  `Papers.arxiv_2510_09843.lvEnergyLevelSurface`,
  `Papers.arxiv_2510_09843.mem_lvEnergyLevelSurface_iff`,
  `Papers.arxiv_2510_09843.lvEnergyLevelSurface_nonempty_iff`,
  `Papers.arxiv_2510_09843.isCompact_lvEnergyLevelSurface_of_cyclic_ne`,
  `Papers.arxiv_2510_09843.not_isBounded_lvEnergyLevelSurface_of_cyclic_eq`,
  `Papers.arxiv_2510_09843.lvEnergyLevelSurface_trichotomy`,
  `Papers.arxiv_2510_09843.lvEnergyLevelSurface_asymmMatrix_compact`,
  `Papers.arxiv_2510_09843.lvEnergyLevelSurface_symmMatrix_unbounded`.

## Formalization Notes

- **Section 2, index slicing and sign in the Cartan `d`-torsion matrices (`arXiv:2510.09843v1`,
  lines 225–236 & Proposition 3, lines 239–267)**:
  In $R^i_{jk} = \delta N^i_j / \delta x^k - \delta N^i_k / \delta x^j$, skew-symmetry holds in the
  lower index pair $(j, k)$, whereas fixing the third index $k$ yields a matrix $(R^i_{jk})_{i,j}$
  whose $k$-th column vanishes identically (`lvDTorsionTensor_third_slice_not_skewSymm`) and thus
  cannot equal $\partial N / \partial x^k$ (`lvDTorsionTensor_third_slice_ne_lvDTorsionMatrix`);
  instead $\partial N / \partial x^k$ equals the contravariant-indexed slice
  $(R^k_{ji})_{i,j}$ (`lvDTorsionMatrix_eq_contravariant_slice`). Moreover, because Proposition 2's
  nonlinear connection $N$ carries $+\frac{1}{2}$ on upper-triangular entries, differentiating
  with respect to $x^k$ yields $+\frac{1}{2}$ in place of $-\frac{1}{2}$ in $R_1, R_2, R_3$
  (`lvDTorsionMatrix_zero_zero_one_ne_paper_sign` and `exists_pos_lvDTorsion_counterexample`).
  Proposition 4 and the constant-level quadric equation in Section 4 are unaffected because
  $F F^{\mathsf{T}} = (-N)(-N)^{\mathsf{T}}$ is invariant under reversing the sign of $N$.
-/

public section

namespace Papers.arxiv_2510_09843

open Matrix MeasureTheory Set PaperLib
open scoped ContDiff Topology

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h₀, h₁, h₂⟩ i ↦ match i with
    | ⟨0, _⟩ => h₀ | ⟨1, _⟩ => h₁ | ⟨2, _⟩ => h₂⟩

/-! ### 1. Lagrangian Canonical Cartan `d`-Torsions -/

section CartanDTorsions

/-- Canonical Cartan `d`-torsion tensor `R^i_{jk}(x, y) = δN^i_j / δx^k - δN^i_k / δx^j` generated
by `Papers.arxiv_2510_09843.lvNonlinearConn a b`. -/
noncomputable def lvDTorsionTensor (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) : ℝ :=
  LagrangeHamilton.lagrangianDTorsion (lvNonlinearConn a b) x y i j k

/-- Definitional formula for `Papers.arxiv_2510_09843.lvDTorsionTensor`. -/
theorem lvDTorsionTensor_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvDTorsionTensor a b x y i j k =
      LagrangeHamilton.lagrangianDTorsion (lvNonlinearConn a b) x y i j k := by
  rfl

/-- Adapted horizontal-derivative representation `δN^i_j / δx^k - δN^i_k / δx^j` of
`Papers.arxiv_2510_09843.lvDTorsionTensor`. -/
theorem lvDTorsionTensor_eq_horizDeriv (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvDTorsionTensor a b x y i j k =
      LagrangeHamilton.horizDeriv (lvNonlinearConn a b)
          (fun p ↦ lvNonlinearConn a b p.1 p.2 i j) x y k -
        LagrangeHamilton.horizDeriv (lvNonlinearConn a b)
          (fun p ↦ lvNonlinearConn a b p.1 p.2 i k) x y j := by
  rw [lvDTorsionTensor_def, LagrangeHamilton.lagrangianDTorsion_apply]

/-- Closed-form constant evaluation of `Papers.arxiv_2510_09843.lvDTorsionTensor a b x y i j k`
in terms of the interaction matrix `a`. -/
@[simp, grind =]
theorem lvDTorsionTensor_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvDTorsionTensor a b x y i j k =
      (1 / 2 : ℝ) * ((if k = i then a k j else 0) - (if j = i then a j k else 0)) := by
  rw [lvDTorsionTensor_def, lvNonlinearConn_def, lvSemispray_def, lvLagrangian_def,
    LagrangeHamilton.lagrangianDTorsion_leastSquaresLagrangian
      (contDiffAt_lotkaVolterraField a b x) y i j k,
    partialDeriv2_lotkaVolterraField, partialDeriv2_lotkaVolterraField]
  by_cases hki : k = i <;> by_cases hji : j = i
  · subst hki; subst hji; simp
  · subst hki; simp [hji, Ne.symm hji]
  · subst hji; simp [hki, Ne.symm hki]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hji, hkj, Ne.symm hkj]

/-- Skew-symmetry of `Papers.arxiv_2510_09843.lvDTorsionTensor` in the lower indices
`(j, k)`. -/
theorem lvDTorsionTensor_swap (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvDTorsionTensor a b x y i k j = -lvDTorsionTensor a b x y i j k := by
  rw [lvDTorsionTensor_def, lvDTorsionTensor_def]
  exact LagrangeHamilton.lagrangianDTorsion_swap (lvNonlinearConn a b) x y i j k

/-- Diagonal vanishing `lvDTorsionTensor a b x y i k k = 0` in the repeated lower index `k`. -/
theorem lvDTorsionTensor_self (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) :
    lvDTorsionTensor a b x y i k k = 0 := by
  rw [lvDTorsionTensor_def]
  exact LagrangeHamilton.lagrangianDTorsion_self (lvNonlinearConn a b) x y i k

/-- `Papers.arxiv_2510_09843.lvDTorsionTensor` is constant across all base states `x` and fiber
velocities `y`. -/
theorem lvDTorsionTensor_indep (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    lvDTorsionTensor a b x₁ y₁ i j k = lvDTorsionTensor a b x₂ y₂ i j k := by
  rw [lvDTorsionTensor_apply, lvDTorsionTensor_apply]

/-- Canonical Cartan `d`-torsion matrix `R_k(x) = ∂N(x) / ∂x^k` of the Lotka–Volterra dynamical
system for `k : Fin 3`. -/
noncomputable def lvDTorsionMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ FinslerGeometry.partialDeriv (fun z ↦ lvNonlinearConnMatrix a b z i j) x k

/-- Definitional formula for `Papers.arxiv_2510_09843.lvDTorsionMatrix`. -/
theorem lvDTorsionMatrix_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    lvDTorsionMatrix a b x k =
      Matrix.of fun i j ↦
        FinslerGeometry.partialDeriv (fun z ↦ lvNonlinearConnMatrix a b z i j) x k := by
  rfl

/-- Coordinate partial-derivative entry formula for
`Papers.arxiv_2510_09843.lvDTorsionMatrix`. -/
theorem lvDTorsionMatrix_def_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k i j : Fin 3) :
    lvDTorsionMatrix a b x k i j =
      FinslerGeometry.partialDeriv (fun z ↦ lvNonlinearConnMatrix a b z i j) x k := by
  rfl

/-- Contravariant-slice identity: `lvDTorsionMatrix a b x k` coincides with the contravariant-index
Cartan `d`-torsion matrix `(i, j) ↦ lvDTorsionTensor a b x y k j i` for every tangent vector `y`. -/
theorem lvDTorsionMatrix_eq_contravariant_slice (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    lvDTorsionMatrix a b x k = Matrix.of fun i j ↦ lvDTorsionTensor a b x y k j i := by
  ext i j
  rw [lvDTorsionMatrix_def_apply, of_apply, lvDTorsionTensor_def]
  have hfn : (fun z ↦ lvNonlinearConnMatrix a b z i j) =
      fun z ↦ LagrangeHamilton.lagrangianNonlinearConn
        (LagrangeHamilton.lagrangianSemispray
          (LagrangeHamilton.leastSquaresLagrangian (lotkaVolterraField a b))) z 0 i j := by
    funext z
    rw [lvNonlinearConnMatrix_def, lvNonlinearConn_def, lvSemispray_def, lvLagrangian_def]
  rw [hfn, lvNonlinearConn_def, lvSemispray_def, lvLagrangian_def]
  exact (LagrangeHamilton.lagrangianDTorsion_leastSquaresLagrangian_eq_partialDeriv
    (contDiffAt_lotkaVolterraField a b x) y i j k).symm

/-- Closed-form constant entrywise formula for
`Papers.arxiv_2510_09843.lvDTorsionMatrix a b x k i j`. -/
@[simp, grind =]
theorem lvDTorsionMatrix_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k i j : Fin 3) :
    lvDTorsionMatrix a b x k i j =
      (1 / 2 : ℝ) * ((if i = k then a i j else 0) - (if j = k then a j i else 0)) := by
  rw [lvDTorsionMatrix_eq_contravariant_slice a b x 0 k, of_apply, lvDTorsionTensor_apply]

/-- Skew-symmetry `(lvDTorsionMatrix a b x k)ᵀ = -lvDTorsionMatrix a b x k` for all `k : Fin 3`. -/
theorem transpose_lvDTorsionMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (lvDTorsionMatrix a b x k)ᵀ = -lvDTorsionMatrix a b x k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, lvDTorsionMatrix_apply]
  ring

/-- Vanishing diagonal entries of `Papers.arxiv_2510_09843.lvDTorsionMatrix a b x k`. -/
theorem lvDTorsionMatrix_diag (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k i : Fin 3) :
    lvDTorsionMatrix a b x k i i = 0 := by
  rw [lvDTorsionMatrix_apply]
  ring

/-- State independence of `Papers.arxiv_2510_09843.lvDTorsionMatrix`: `lvDTorsionMatrix a b x k`
depends only on the interaction matrix `a` and index `k`. -/
theorem lvDTorsionMatrix_indep_state (a : Matrix (Fin 3) (Fin 3) ℝ) (b₁ b₂ : Fin 3 → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    lvDTorsionMatrix a b₁ x₁ k = lvDTorsionMatrix a b₂ x₂ k := by
  ext i j
  rw [lvDTorsionMatrix_apply, lvDTorsionMatrix_apply]

/-- For strictly positive interaction matrices `∀ i j, 0 < a i j`, all three Cartan `d`-torsion
matrices `lvDTorsionMatrix a b x k` (`k = 0, 1, 2`) are nonzero. -/
theorem lvDTorsionMatrix_ne_zero {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    (ha : ∀ i j, 0 < a i j) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    lvDTorsionMatrix a b x k ≠ 0 := by
  revert k
  rw [forall_fin_three]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [lvDTorsionMatrix_apply] at h01
    linarith [ha 0 1]
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    simp [lvDTorsionMatrix_apply] at h10
    linarith [ha 1 0]
  · intro h
    have h20 := congrFun (congrFun h 2) 0
    simp [lvDTorsionMatrix_apply] at h20
    linarith [ha 2 0]

/-- Explicit `3 × 3` matrix formula for the first Cartan `d`-torsion matrix `R₁` (`k = 0`). -/
theorem lvDTorsionMatrix_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvDTorsionMatrix a b x 0 =
      (1 / 2 : ℝ) • Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 0      | ⟨0, _⟩, ⟨1, _⟩ => a 0 1 | ⟨0, _⟩, ⟨2, _⟩ => a 0 2
        | ⟨1, _⟩, ⟨0, _⟩ => -a 0 1 | ⟨1, _⟩, ⟨1, _⟩ => 0     | ⟨1, _⟩, ⟨2, _⟩ => 0
        | ⟨2, _⟩, ⟨0, _⟩ => -a 0 2 | ⟨2, _⟩, ⟨1, _⟩ => 0     | ⟨2, _⟩, ⟨2, _⟩ => 0 := by
  ext i j
  revert i j
  rw [forall_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin_three] <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [lvDTorsionMatrix_apply]

/-- Explicit `3 × 3` matrix formula for the second Cartan `d`-torsion matrix `R₂` (`k = 1`). -/
theorem lvDTorsionMatrix_one (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvDTorsionMatrix a b x 1 =
      (1 / 2 : ℝ) • Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 0     | ⟨0, _⟩, ⟨1, _⟩ => -a 1 0 | ⟨0, _⟩, ⟨2, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => a 1 0 | ⟨1, _⟩, ⟨1, _⟩ => 0      | ⟨1, _⟩, ⟨2, _⟩ => a 1 2
        | ⟨2, _⟩, ⟨0, _⟩ => 0     | ⟨2, _⟩, ⟨1, _⟩ => -a 1 2 | ⟨2, _⟩, ⟨2, _⟩ => 0 := by
  ext i j
  revert i j
  rw [forall_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin_three] <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [lvDTorsionMatrix_apply]

/-- Explicit `3 × 3` matrix formula for the third Cartan `d`-torsion matrix `R₃` (`k = 2`). -/
theorem lvDTorsionMatrix_two (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvDTorsionMatrix a b x 2 =
      (1 / 2 : ℝ) • Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 0     | ⟨0, _⟩, ⟨1, _⟩ => 0     | ⟨0, _⟩, ⟨2, _⟩ => -a 2 0
        | ⟨1, _⟩, ⟨0, _⟩ => 0     | ⟨1, _⟩, ⟨1, _⟩ => 0     | ⟨1, _⟩, ⟨2, _⟩ => -a 2 1
        | ⟨2, _⟩, ⟨0, _⟩ => a 2 0 | ⟨2, _⟩, ⟨1, _⟩ => a 2 1 | ⟨2, _⟩, ⟨2, _⟩ => 0 := by
  ext i j
  revert i j
  rw [forall_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin_three] <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [lvDTorsionMatrix_apply]

/-- Explicit evaluation `lvDTorsionTensor a b x y 0 1 0 = (1 / 2) * a 0 1` vs
`lvDTorsionTensor a b x y 1 0 0 = 0`, showing asymmetry in `(i, j)` at fixed third index `k = 0`. -/
theorem lvDTorsionTensor_zero_slice_entries (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    lvDTorsionTensor a b x y 0 1 0 = (1 / 2 : ℝ) * a 0 1 ∧
      lvDTorsionTensor a b x y 1 0 0 = 0 := by
  simp [lvDTorsionTensor_apply]

/-- For every strictly positive interaction matrix `∀ i j, 0 < a i j`, any `b : Fin 3 → ℝ`, and
every `(x, y)`, the fixed-third-index matrix `(i, j) ↦ lvDTorsionTensor a b x y i j 0` is not
skew-symmetric. -/
theorem lvDTorsionTensor_third_slice_not_skewSymm {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    (ha : ∀ i j, 0 < a i j) (x y : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of fun i j ↦ lvDTorsionTensor a b x y i j 0)ᵀ ≠
      -(Matrix.of fun i j ↦ lvDTorsionTensor a b x y i j 0) := by
  intro hskew
  have h10 := congrFun (congrFun hskew 1) 0
  simp [lvDTorsionTensor_apply] at h10
  linarith [ha 0 1]

/-- For every strictly positive interaction matrix `∀ i j, 0 < a i j`, any `b : Fin 3 → ℝ`, and
every `(x, y)`, the fixed-third-index matrix `(i, j) ↦ lvDTorsionTensor a b x y i j 0` differs
from `lvDTorsionMatrix a b x 0`. -/
theorem lvDTorsionTensor_third_slice_ne_lvDTorsionMatrix {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (ha : ∀ i j, 0 < a i j) (x y : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of fun i j ↦ lvDTorsionTensor a b x y i j 0) ≠ lvDTorsionMatrix a b x 0 := by
  intro heq
  have h10 := congrFun (congrFun heq 1) 0
  simp [lvDTorsionTensor_apply, lvDTorsionMatrix_apply] at h10
  linarith [ha 0 1]

/-- For every strictly positive interaction matrix `∀ i j, 0 < a i j`, any `b : Fin 3 → ℝ`, and
every `x`, `lvDTorsionMatrix a b x 0 0 1 = (1 / 2) * a 0 1` is strictly positive and therefore
distinct from `-(1 / 2) * a 0 1`. -/
theorem lvDTorsionMatrix_zero_zero_one_ne_paper_sign {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (ha : ∀ i j, 0 < a i j) (x : EuclideanSpace ℝ (Fin 3)) :
    lvDTorsionMatrix a b x 0 0 1 = (1 / 2 : ℝ) * a 0 1 ∧
      lvDTorsionMatrix a b x 0 0 1 ≠ -(1 / 2 : ℝ) * a 0 1 := by
  have hval : lvDTorsionMatrix a b x 0 0 1 = (1 / 2 : ℝ) * a 0 1 := by
    simp [lvDTorsionMatrix_apply]
  refine ⟨hval, ?_⟩
  rw [hval]
  intro hneg
  linarith [ha 0 1]

/-- Intended-domain counterexample on `(asymmMatrix, asymmGrowth, coexistencePt)` witnessing
strictly positive Lotka–Volterra parameters `a`, `b` and a strictly positive coexistence
equilibrium `x ∈ posOctant` where the fixed-third-index `d`-torsion slice is neither
skew-symmetric nor equal to `lvDTorsionMatrix a b x 0`, and `lvDTorsionMatrix a b x 0 0 1` differs
from `-(1 / 2) * a 0 1`. -/
theorem exists_pos_lvDTorsion_counterexample :
    ∃ (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (x y : EuclideanSpace ℝ (Fin 3)),
      (∀ i j, 0 < a i j) ∧ (∀ i, 0 < b i) ∧ x ∈ posOctant ∧
      lotkaVolterraField a b x = 0 ∧
      lvDTorsionTensor a b x y 0 1 0 ≠ 0 ∧
      lvDTorsionTensor a b x y 1 0 0 = 0 ∧
      (Matrix.of fun i j ↦ lvDTorsionTensor a b x y i j 0)ᵀ ≠
        -(Matrix.of fun i j ↦ lvDTorsionTensor a b x y i j 0) ∧
      (Matrix.of fun i j ↦ lvDTorsionTensor a b x y i j 0) ≠ lvDTorsionMatrix a b x 0 ∧
      lvDTorsionMatrix a b x 0 0 1 ≠ -(1 / 2 : ℝ) * a 0 1 := by
  refine ⟨asymmMatrix, asymmGrowth, coexistencePt, 0, asymmMatrix_pos, asymmGrowth_pos,
    coexistencePt_mem_posOctant, lotkaVolterraField_asymmMatrix_coexistencePt, ?_, ?_,
    lvDTorsionTensor_third_slice_not_skewSymm asymmGrowth asymmMatrix_pos coexistencePt 0,
    lvDTorsionTensor_third_slice_ne_lvDTorsionMatrix asymmGrowth asymmMatrix_pos coexistencePt 0,
    (lvDTorsionMatrix_zero_zero_one_ne_paper_sign asymmGrowth asymmMatrix_pos coexistencePt).2⟩ <;>
    norm_num

end CartanDTorsions

/-! ### 2. Yang–Mills Electromagnetic-Like Energy and Constant-Level Quadric Surfaces -/

section YangMillsAndQuadrics

/-- Electromagnetic-like skew-symmetric matrix `F(x) = -N(x)` produced by the Lotka–Volterra
canonical nonlinear connection on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lvElectromagneticMatrix (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  LagrangeHamilton.electromagneticMatrix (lvNonlinearConn a b) x 0

/-- Definitional formula for `Papers.arxiv_2510_09843.lvElectromagneticMatrix`. -/
theorem lvElectromagneticMatrix_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvElectromagneticMatrix a b x =
      LagrangeHamilton.electromagneticMatrix (lvNonlinearConn a b) x 0 := by
  rfl

/-- Matrix identity `F(x) = -N(x)` relating `Papers.arxiv_2510_09843.lvElectromagneticMatrix` and
`Papers.arxiv_2510_09843.lvNonlinearConnMatrix`. -/
theorem lvElectromagneticMatrix_eq_neg (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvElectromagneticMatrix a b x = -lvNonlinearConnMatrix a b x := by
  rw [lvElectromagneticMatrix_def, lvNonlinearConnMatrix_def,
    LagrangeHamilton.electromagneticMatrix_def]

@[simp, grind =]
theorem lvElectromagneticMatrix_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    lvElectromagneticMatrix a b x i j = -lvNonlinearConnMatrix a b x i j := by
  rw [lvElectromagneticMatrix_eq_neg, Matrix.neg_apply]

/-- Lagrangian Yang–Mills electromagnetic-like energy `ℰ𝒴ℳ(x)` produced by the Lotka–Volterra
dynamical system on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lvYangMillsEnergy (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  LagrangeHamilton.yangMillsEnergy (lvNonlinearConn a b) x 0

/-- Definitional formula for `Papers.arxiv_2510_09843.lvYangMillsEnergy`. -/
theorem lvYangMillsEnergy_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvYangMillsEnergy a b x = LagrangeHamilton.yangMillsEnergy (lvNonlinearConn a b) x 0 := by
  rfl

/-- Fiber-velocity independence of `LagrangeHamilton.yangMillsEnergy (lvNonlinearConn a b) x y`. -/
theorem yangMillsEnergy_lvNonlinearConn_eq (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    LagrangeHamilton.yangMillsEnergy (lvNonlinearConn a b) x y = lvYangMillsEnergy a b x := by
  rw [lvYangMillsEnergy_def, LagrangeHamilton.yangMillsEnergy_eq_sum_sq,
    LagrangeHamilton.yangMillsEnergy_eq_sum_sq, lvNonlinearConn_eq_lvNonlinearConnMatrix,
    lvNonlinearConn_eq_lvNonlinearConnMatrix]

/-- Trace representation `ℰ𝒴ℳ(x) = (1 / 2) * tr(F(x) * F(x)ᵀ)` of the Lotka–Volterra Lagrangian
Yang–Mills electromagnetic-like energy. -/
theorem lvYangMillsEnergy_eq_half_trace (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvYangMillsEnergy a b x =
      (1 / 2 : ℝ) *
        Matrix.trace (lvElectromagneticMatrix a b x * (lvElectromagneticMatrix a b x)ᵀ) := by
  rw [lvYangMillsEnergy_def, lvElectromagneticMatrix_def, LagrangeHamilton.yangMillsEnergy_apply]

/-- Explicit homogeneous quadratic formula for `Papers.arxiv_2510_09843.lvYangMillsEnergy a b x`
in terms of the pairwise competition imbalances `a_{ij} x_i - a_{ji} x_j`. -/
theorem lvYangMillsEnergy_eq_quarter_sum_sq (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvYangMillsEnergy a b x =
      (1 / 4 : ℝ) *
        ((a 0 1 * x 0 - a 1 0 * x 1) ^ 2 +
          (a 0 2 * x 0 - a 2 0 * x 2) ^ 2 +
          (a 1 2 * x 1 - a 2 1 * x 2) ^ 2) := by
  rw [lvYangMillsEnergy_eq_half_trace, lvElectromagneticMatrix_eq_neg,
    LagrangeHamilton.half_trace_neg_mul_transpose_fin_three (transpose_lvNonlinearConnMatrix a b x),
    lvNonlinearConnMatrix_zero_one, lvNonlinearConnMatrix_zero_two, lvNonlinearConnMatrix_one_two]
  ring

/-- Nonnegativity of `Papers.arxiv_2510_09843.lvYangMillsEnergy a b x` for every `x`. -/
theorem lvYangMillsEnergy_nonneg (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ lvYangMillsEnergy a b x := by
  rw [lvYangMillsEnergy_def]
  exact LagrangeHamilton.yangMillsEnergy_nonneg (lvNonlinearConn a b) x 0

@[simp, grind =]
theorem lvYangMillsEnergy_zero (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    lvYangMillsEnergy a b 0 = 0 := by
  rw [lvYangMillsEnergy_eq_quarter_sum_sq]
  simp

/-- Continuity of `Papers.arxiv_2510_09843.lvYangMillsEnergy a b` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_lvYangMillsEnergy (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    Continuous (lvYangMillsEnergy a b) := by
  have hproj : ∀ i : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hfn : lvYangMillsEnergy a b = fun x ↦
      (1 / 4 : ℝ) *
        ((a 0 1 * x 0 - a 1 0 * x 1) ^ 2 +
          (a 0 2 * x 0 - a 2 0 * x 2) ^ 2 +
          (a 1 2 * x 1 - a 2 1 * x 2) ^ 2) :=
    funext (lvYangMillsEnergy_eq_quarter_sum_sq a b)
  rw [hfn]
  fun_prop

/-- `Papers.arxiv_2510_09843.lvYangMillsEnergy a b x` vanishes if and only if all three pairwise
competition imbalances vanish. -/
theorem lvYangMillsEnergy_eq_zero_iff (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lvYangMillsEnergy a b x = 0 ↔
      a 0 1 * x 0 = a 1 0 * x 1 ∧ a 0 2 * x 0 = a 2 0 * x 2 ∧ a 1 2 * x 1 = a 2 1 * x 2 := by
  rw [lvYangMillsEnergy_eq_quarter_sum_sq]
  constructor
  · intro h
    have h01 : a 0 1 * x 0 - a 1 0 * x 1 = 0 := by
      nlinarith [sq_nonneg (a 0 1 * x 0 - a 1 0 * x 1), sq_nonneg (a 0 2 * x 0 - a 2 0 * x 2),
        sq_nonneg (a 1 2 * x 1 - a 2 1 * x 2)]
    have h02 : a 0 2 * x 0 - a 2 0 * x 2 = 0 := by
      nlinarith [sq_nonneg (a 0 1 * x 0 - a 1 0 * x 1), sq_nonneg (a 0 2 * x 0 - a 2 0 * x 2),
        sq_nonneg (a 1 2 * x 1 - a 2 1 * x 2)]
    have h12 : a 1 2 * x 1 - a 2 1 * x 2 = 0 := by
      nlinarith [sq_nonneg (a 0 1 * x 0 - a 1 0 * x 1), sq_nonneg (a 0 2 * x 0 - a 2 0 * x 2),
        sq_nonneg (a 1 2 * x 1 - a 2 1 * x 2)]
    exact ⟨sub_eq_zero.mp h01, sub_eq_zero.mp h02, sub_eq_zero.mp h12⟩
  · rintro ⟨h01, h02, h12⟩
    rw [h01, h02, h12]
    ring

/-- Constant-level quadric surface `Σ_ρ = {x ∈ ℝ³ | ℰ𝒴ℳ(x) = ρ}` of the Lotka–Volterra Lagrangian
Yang–Mills electromagnetic-like energy. -/
def lvEnergyLevelSurface (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | lvYangMillsEnergy a b x = ρ}

/-- Definitional formula for `Papers.arxiv_2510_09843.lvEnergyLevelSurface`. -/
theorem lvEnergyLevelSurface_def (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (ρ : ℝ) :
    lvEnergyLevelSurface a b ρ = {x | lvYangMillsEnergy a b x = ρ} := by
  rfl

/-- Membership in `Papers.arxiv_2510_09843.lvEnergyLevelSurface a b ρ` in terms of
`lvYangMillsEnergy`. -/
theorem mem_lvEnergyLevelSurface_iff_energy (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ lvEnergyLevelSurface a b ρ ↔ lvYangMillsEnergy a b x = ρ := Iff.rfl

/-- Exact quadric equation `(a₁₂ x₁ - a₂₁ x₂)² + (a₁₃ x₁ - a₃₁ x₃)² + (a₂₃ x₂ - a₃₂ x₃)² = 4ρ`
defining the constant-level surface `Σ_ρ`. -/
@[simp, grind =]
theorem mem_lvEnergyLevelSurface_iff (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ lvEnergyLevelSurface a b ρ ↔
      (a 0 1 * x 0 - a 1 0 * x 1) ^ 2 +
        (a 0 2 * x 0 - a 2 0 * x 2) ^ 2 +
        (a 1 2 * x 1 - a 2 1 * x 2) ^ 2 = 4 * ρ := by
  rw [mem_lvEnergyLevelSurface_iff_energy, lvYangMillsEnergy_eq_quarter_sum_sq]
  constructor <;> intro h <;> linarith

/-- Every constant-level quadric `Papers.arxiv_2510_09843.lvEnergyLevelSurface a b ρ` is closed
in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_lvEnergyLevelSurface (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (ρ : ℝ) :
    IsClosed (lvEnergyLevelSurface a b ρ) :=
  isClosed_singleton.preimage (continuous_lvYangMillsEnergy a b)

/-- Every inhabited constant-level surface `lvEnergyLevelSurface a b ρ` satisfies `0 ≤ ρ`. -/
theorem nonneg_of_mem_lvEnergyLevelSurface {a : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ}
    {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ lvEnergyLevelSurface a b ρ) :
    0 ≤ ρ := by
  rw [mem_lvEnergyLevelSurface_iff] at hx
  nlinarith [sq_nonneg (a 0 1 * x 0 - a 1 0 * x 1), sq_nonneg (a 0 2 * x 0 - a 2 0 * x 2),
    sq_nonneg (a 1 2 * x 1 - a 2 1 * x 2)]

/-- For any strictly positive interaction matrix `∀ i j, 0 < a i j` and any `b : Fin 3 → ℝ`, the
constant-level quadric `lvEnergyLevelSurface a b ρ` is nonempty if and only if `0 ≤ ρ`. -/
theorem lvEnergyLevelSurface_nonempty_iff {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    (ha : ∀ i j, 0 < a i j) (ρ : ℝ) :
    (lvEnergyLevelSurface a b ρ).Nonempty ↔ 0 ≤ ρ := by
  constructor
  · rintro ⟨x, hx⟩
    exact nonneg_of_mem_lvEnergyLevelSurface hx
  · intro hρ
    have hden_pos : 0 < a 0 1 ^ 2 + a 0 2 ^ 2 := by
      have h01 := ha 0 1
      have h02 := ha 0 2
      positivity
    let s : ℝ := Real.sqrt (4 * ρ / (a 0 1 ^ 2 + a 0 2 ^ 2))
    refine ⟨WithLp.toLp 2 ![s, 0, 0], ?_⟩
    rw [mem_lvEnergyLevelSurface_iff]
    have hsq : s ^ 2 = 4 * ρ / (a 0 1 ^ 2 + a 0 2 ^ 2) :=
      Real.sq_sqrt (div_nonneg (by positivity) hden_pos.le)
    change (a 0 1 * s - a 1 0 * 0) ^ 2 + (a 0 2 * s - a 2 0 * 0) ^ 2 +
      (a 1 2 * 0 - a 2 1 * 0) ^ 2 = 4 * ρ
    calc
      (a 0 1 * s - a 1 0 * 0) ^ 2 + (a 0 2 * s - a 2 0 * 0) ^ 2 +
          (a 1 2 * 0 - a 2 1 * 0) ^ 2
        = (a 0 1 ^ 2 + a 0 2 ^ 2) * s ^ 2 := by ring
      _ = (a 0 1 ^ 2 + a 0 2 ^ 2) * (4 * ρ / (a 0 1 ^ 2 + a 0 2 ^ 2)) := by rw [hsq]
      _ = 4 * ρ := mul_div_cancel₀ (4 * ρ) hden_pos.ne'

private lemma cyclic_det_cramer (a : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let Δ := a 0 1 * a 1 2 * a 2 0 - a 1 0 * a 2 1 * a 0 2
    let u₀ := a 0 1 * x 0 - a 1 0 * x 1
    let u₁ := a 0 2 * x 0 - a 2 0 * x 2
    let u₂ := a 1 2 * x 1 - a 2 1 * x 2
    Δ * x 0 = a 1 2 * a 2 0 * u₀ - a 1 0 * a 2 1 * u₁ + a 1 0 * a 2 0 * u₂ ∧
      Δ * x 1 = a 2 1 * a 0 2 * u₀ - a 0 1 * a 2 1 * u₁ + a 0 1 * a 2 0 * u₂ ∧
      Δ * x 2 = a 1 2 * a 0 2 * u₀ - a 0 1 * a 1 2 * u₁ + a 1 0 * a 0 2 * u₂ := by
  exact ⟨by ring, by ring, by ring⟩

private lemma norm_le_two_mul_of_abs_le {x : EuclideanSpace ℝ (Fin 3)} {K : ℝ} (hK : 0 ≤ K)
    (h0 : |x 0| ≤ K) (h1 : |x 1| ≤ K) (h2 : |x 2| ≤ K) : ‖x‖ ≤ 2 * K := by
  have hnorm_sq : ‖x‖ ^ 2 ≤ (2 * K) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h0_sq : (x 0) ^ 2 ≤ K ^ 2 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
    have h1_sq : (x 1) ^ 2 ≤ K ^ 2 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
    have h2_sq : (x 2) ^ 2 ≤ K ^ 2 := by nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
    nlinarith
  nlinarith [norm_nonneg x]

private lemma abs_le_of_mul_cramer {Δ u₀ u₁ u₂ M c₀ c₁ c₂ z : ℝ} (hΔ : 0 < |Δ|)
    (hu₀ : |u₀| ≤ M) (hu₁ : |u₁| ≤ M) (hu₂ : |u₂| ≤ M)
    (hz : Δ * z = c₀ * u₀ - c₁ * u₁ + c₂ * u₂) :
    |z| ≤ (|c₀| + |c₁| + |c₂|) * M / |Δ| := by
  rw [le_div_iff₀ hΔ, mul_comm]
  calc
    |Δ| * |z| = |Δ * z| := (abs_mul Δ z).symm
    _ = |c₀ * u₀ - c₁ * u₁ + c₂ * u₂| := by rw [hz]
    _ ≤ |c₀ * u₀ - c₁ * u₁| + |c₂ * u₂| := abs_add_le _ _
    _ ≤ |c₀ * u₀| + |c₁ * u₁| + |c₂ * u₂| := by linarith [abs_sub (c₀ * u₀) (c₁ * u₁)]
    _ = |c₀| * |u₀| + |c₁| * |u₁| + |c₂| * |u₂| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ |c₀| * M + |c₁| * M + |c₂| * M := by
      nlinarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂]
    _ = (|c₀| + |c₁| + |c₂|) * M := by ring

/-- When the cyclic off-diagonal products satisfy `a 0 1 * a 1 2 * a 2 0 ≠ a 1 0 * a 2 1 * a 0 2`,
the zero-energy level set `lvEnergyLevelSurface a b 0` reduces to `{0}`. -/
theorem lvEnergyLevelSurface_zero_eq_singleton_of_cyclic_ne {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (hcyc : a 0 1 * a 1 2 * a 2 0 ≠ a 1 0 * a 2 1 * a 0 2) :
    lvEnergyLevelSurface a b 0 = {0} := by
  have hΔ : a 0 1 * a 1 2 * a 2 0 - a 1 0 * a 2 1 * a 0 2 ≠ 0 := sub_ne_zero.mpr hcyc
  ext x
  rw [mem_lvEnergyLevelSurface_iff_energy, Set.mem_singleton_iff, lvYangMillsEnergy_eq_zero_iff]
  constructor
  · rintro ⟨h01, h02, h12⟩
    have ⟨hc0, hc1, hc2⟩ := cyclic_det_cramer a x
    simp only [sub_eq_zero.mpr h01, sub_eq_zero.mpr h02, sub_eq_zero.mpr h12, mul_zero, sub_zero,
      add_zero] at hc0 hc1 hc2
    ext i
    revert i
    rw [forall_fin_three]
    exact ⟨(mul_eq_zero.mp hc0).resolve_left hΔ, (mul_eq_zero.mp hc1).resolve_left hΔ,
      (mul_eq_zero.mp hc2).resolve_left hΔ⟩
  · rintro rfl
    simp

/-- When `a 0 1 * a 1 2 * a 2 0 ≠ a 1 0 * a 2 1 * a 0 2`, every constant-level quadric
`lvEnergyLevelSurface a b ρ` is bounded (`Bornology.IsBounded`) in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isBounded_lvEnergyLevelSurface_of_cyclic_ne {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (hcyc : a 0 1 * a 1 2 * a 2 0 ≠ a 1 0 * a 2 1 * a 0 2) (ρ : ℝ) :
    Bornology.IsBounded (lvEnergyLevelSurface a b ρ) := by
  rw [isBounded_iff_forall_norm_le]
  let Δ : ℝ := a 0 1 * a 1 2 * a 2 0 - a 1 0 * a 2 1 * a 0 2
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr (sub_ne_zero.mpr hcyc)
  let M : ℝ := 4 * |ρ| + 1
  let B₀ : ℝ := (|a 1 2 * a 2 0| + |a 1 0 * a 2 1| + |a 1 0 * a 2 0|) * M / |Δ|
  let B₁ : ℝ := (|a 2 1 * a 0 2| + |a 0 1 * a 2 1| + |a 0 1 * a 2 0|) * M / |Δ|
  let B₂ : ℝ := (|a 1 2 * a 0 2| + |a 0 1 * a 1 2| + |a 1 0 * a 0 2|) * M / |Δ|
  let K : ℝ := max B₀ (max B₁ B₂)
  have hK_nonneg : 0 ≤ K := le_trans (by positivity : 0 ≤ B₀) (le_max_left B₀ _)
  refine ⟨2 * K, fun x hx ↦ ?_⟩
  rw [mem_lvEnergyLevelSurface_iff] at hx
  have hu₀ : |a 0 1 * x 0 - a 1 0 * x 1| ≤ M := by
    have hsq : (a 0 1 * x 0 - a 1 0 * x 1) ^ 2 ≤ 4 * |ρ| := by
      nlinarith [le_abs_self ρ, sq_nonneg (a 0 2 * x 0 - a 2 0 * x 2),
        sq_nonneg (a 1 2 * x 1 - a 2 1 * x 2)]
    nlinarith [sq_nonneg (|a 0 1 * x 0 - a 1 0 * x 1| - 1),
      sq_abs (a 0 1 * x 0 - a 1 0 * x 1), abs_nonneg (a 0 1 * x 0 - a 1 0 * x 1)]
  have hu₁ : |a 0 2 * x 0 - a 2 0 * x 2| ≤ M := by
    have hsq : (a 0 2 * x 0 - a 2 0 * x 2) ^ 2 ≤ 4 * |ρ| := by
      nlinarith [le_abs_self ρ, sq_nonneg (a 0 1 * x 0 - a 1 0 * x 1),
        sq_nonneg (a 1 2 * x 1 - a 2 1 * x 2)]
    nlinarith [sq_nonneg (|a 0 2 * x 0 - a 2 0 * x 2| - 1),
      sq_abs (a 0 2 * x 0 - a 2 0 * x 2), abs_nonneg (a 0 2 * x 0 - a 2 0 * x 2)]
  have hu₂ : |a 1 2 * x 1 - a 2 1 * x 2| ≤ M := by
    have hsq : (a 1 2 * x 1 - a 2 1 * x 2) ^ 2 ≤ 4 * |ρ| := by
      nlinarith [le_abs_self ρ, sq_nonneg (a 0 1 * x 0 - a 1 0 * x 1),
        sq_nonneg (a 0 2 * x 0 - a 2 0 * x 2)]
    nlinarith [sq_nonneg (|a 1 2 * x 1 - a 2 1 * x 2| - 1),
      sq_abs (a 1 2 * x 1 - a 2 1 * x 2), abs_nonneg (a 1 2 * x 1 - a 2 1 * x 2)]
  have ⟨hc0, hc1, hc2⟩ := cyclic_det_cramer a x
  have hx0 : |x 0| ≤ K :=
    (abs_le_of_mul_cramer hΔ_pos hu₀ hu₁ hu₂ hc0).trans (le_max_left B₀ _)
  have hx1 : |x 1| ≤ K :=
    (abs_le_of_mul_cramer hΔ_pos hu₀ hu₁ hu₂ hc1).trans
      ((le_max_left B₁ B₂).trans (le_max_right B₀ _))
  have hx2 : |x 2| ≤ K :=
    (abs_le_of_mul_cramer hΔ_pos hu₀ hu₁ hu₂ hc2).trans
      ((le_max_right B₁ B₂).trans (le_max_right B₀ _))
  exact norm_le_two_mul_of_abs_le hK_nonneg hx0 hx1 hx2

/-- When `a 0 1 * a 1 2 * a 2 0 ≠ a 1 0 * a 2 1 * a 0 2`, every constant-level quadric
`lvEnergyLevelSurface a b ρ` is compact (`IsCompact`) in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_lvEnergyLevelSurface_of_cyclic_ne {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (hcyc : a 0 1 * a 1 2 * a 2 0 ≠ a 1 0 * a 2 1 * a 0 2) (ρ : ℝ) :
    IsCompact (lvEnergyLevelSurface a b ρ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_lvEnergyLevelSurface a b ρ)
    (isBounded_lvEnergyLevelSurface_of_cyclic_ne b hcyc ρ)

/-- Strictly positive ray generator `(a₂₁ a₃₁, a₁₂ a₃₁, a₂₁ a₁₃)` spanning the null line of the
Yang–Mills quadratic form whenever `a 0 1 * a 1 2 * a 2 0 = a 1 0 * a 2 1 * a 0 2`. -/
def lvZeroEnergyRayDir (a : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a 1 0 * a 2 0, a 0 1 * a 2 0, a 1 0 * a 0 2]

/-- Definitional formula for `Papers.arxiv_2510_09843.lvZeroEnergyRayDir`. -/
theorem lvZeroEnergyRayDir_def (a : Matrix (Fin 3) (Fin 3) ℝ) :
    lvZeroEnergyRayDir a = WithLp.toLp 2 ![a 1 0 * a 2 0, a 0 1 * a 2 0, a 1 0 * a 0 2] := by
  rfl

@[simp, grind =]
theorem lvZeroEnergyRayDir_apply (a : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    lvZeroEnergyRayDir a i = (![a 1 0 * a 2 0, a 0 1 * a 2 0, a 1 0 * a 0 2] : Fin 3 → ℝ) i := by
  rfl

/-- For strictly positive interaction matrices `∀ i j, 0 < a i j`, `lvZeroEnergyRayDir a` lies in
`Papers.arxiv_2510_09843.posOctant`. -/
theorem lvZeroEnergyRayDir_mem_posOctant {a : Matrix (Fin 3) (Fin 3) ℝ}
    (ha : ∀ i j, 0 < a i j) : lvZeroEnergyRayDir a ∈ posOctant := by
  rw [mem_posOctant_iff, forall_fin_three]
  exact ⟨mul_pos (ha 1 0) (ha 2 0), mul_pos (ha 0 1) (ha 2 0), mul_pos (ha 1 0) (ha 0 2)⟩

/-- Translation invariance of `lvYangMillsEnergy a b` along `lvZeroEnergyRayDir a` whenever
`a 0 1 * a 1 2 * a 2 0 = a 1 0 * a 2 1 * a 0 2`. -/
theorem lvYangMillsEnergy_add_smul_lvZeroEnergyRayDir {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (hcyc : a 0 1 * a 1 2 * a 2 0 = a 1 0 * a 2 1 * a 0 2)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lvYangMillsEnergy a b (x + t • lvZeroEnergyRayDir a) = lvYangMillsEnergy a b x := by
  rw [lvYangMillsEnergy_eq_quarter_sum_sq, lvYangMillsEnergy_eq_quarter_sum_sq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lvZeroEnergyRayDir_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h3 : a 1 2 * (x 1 + t * (a 0 1 * a 2 0)) - a 2 1 * (x 2 + t * (a 1 0 * a 0 2)) =
      (a 1 2 * x 1 - a 2 1 * x 2) +
        t * (a 0 1 * a 1 2 * a 2 0 - a 1 0 * a 2 1 * a 0 2) := by ring
  rw [h3, sub_eq_zero.mpr hcyc]
  ring

/-- When `∀ i j, 0 < a i j` and `a 0 1 * a 1 2 * a 2 0 = a 1 0 * a 2 1 * a 0 2`, the entire open
ray `t • lvZeroEnergyRayDir a` (`0 < t`) lies in `lvEnergyLevelSurface a b 0 ∩ posOctant`. -/
theorem mem_lvEnergyLevelSurface_zero_and_posOctant_of_cyclic_eq {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (ha : ∀ i j, 0 < a i j)
    (hcyc : a 0 1 * a 1 2 * a 2 0 = a 1 0 * a 2 1 * a 0 2) {t : ℝ} (ht : 0 < t) :
    t • lvZeroEnergyRayDir a ∈ lvEnergyLevelSurface a b 0 ∩ posOctant := by
  refine ⟨?_, ?_⟩
  · rw [mem_lvEnergyLevelSurface_iff_energy]
    simpa only [zero_add, lvYangMillsEnergy_zero] using
      lvYangMillsEnergy_add_smul_lvZeroEnergyRayDir b hcyc 0 t
  · refine mem_posOctant_iff.mpr fun i ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_pos ht (mem_posOctant_iff.mp (lvZeroEnergyRayDir_mem_posOctant ha) i)

/-- When `∀ i j, 0 < a i j`, `a 0 1 * a 1 2 * a 2 0 = a 1 0 * a 2 1 * a 0 2`, and `0 ≤ ρ`, the
constant-level quadric cylinder `lvEnergyLevelSurface a b ρ` is unbounded in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isBounded_lvEnergyLevelSurface_of_cyclic_eq {a : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Fin 3 → ℝ) (ha : ∀ i j, 0 < a i j)
    (hcyc : a 0 1 * a 1 2 * a 2 0 = a 1 0 * a 2 1 * a 0 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ¬ Bornology.IsBounded (lvEnergyLevelSurface a b ρ) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨C, hC⟩
  obtain ⟨x₀, hx₀⟩ := (lvEnergyLevelSurface_nonempty_iff b ha ρ).mpr hρ
  have hw0 : 0 < lvZeroEnergyRayDir a 0 :=
    mem_posOctant_iff.mp (lvZeroEnergyRayDir_mem_posOctant ha) 0
  let t : ℝ := (|C| + |x₀ 0| + 1) / lvZeroEnergyRayDir a 0
  have hmem : x₀ + t • lvZeroEnergyRayDir a ∈ lvEnergyLevelSurface a b ρ := by
    rw [mem_lvEnergyLevelSurface_iff_energy] at hx₀ ⊢
    rw [lvYangMillsEnergy_add_smul_lvZeroEnergyRayDir b hcyc x₀ t, hx₀]
  have hbound := hC (x₀ + t • lvZeroEnergyRayDir a) hmem
  have hcoord_le : |(x₀ + t • lvZeroEnergyRayDir a) 0| ≤ ‖x₀ + t • lvZeroEnergyRayDir a‖ := by
    have hsq : ((x₀ + t • lvZeroEnergyRayDir a) 0) ^ 2 ≤
        ‖x₀ + t • lvZeroEnergyRayDir a‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      nlinarith [sq_nonneg ((x₀ + t • lvZeroEnergyRayDir a) 1),
        sq_nonneg ((x₀ + t • lvZeroEnergyRayDir a) 2)]
    nlinarith [sq_abs ((x₀ + t • lvZeroEnergyRayDir a) 0),
      abs_nonneg ((x₀ + t • lvZeroEnergyRayDir a) 0),
      norm_nonneg (x₀ + t • lvZeroEnergyRayDir a)]
  have hval : (x₀ + t • lvZeroEnergyRayDir a) 0 = x₀ 0 + |C| + |x₀ 0| + 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
    rw [div_mul_cancel₀ _ hw0.ne']
    ring
  have h1 : x₀ 0 + |C| + |x₀ 0| + 1 ≤ |(x₀ + t • lvZeroEnergyRayDir a) 0| := by
    rw [hval]
    exact le_abs_self _
  have h2 : -|x₀ 0| ≤ x₀ 0 := neg_abs_le (x₀ 0)
  have h3 : C ≤ |C| := le_abs_self C
  linarith

/-- Geometric dichotomy of the Lotka–Volterra Yang–Mills constant-level quadrics under strict
positivity `∀ i j, 0 < a i j`: either `a 0 1 * a 1 2 * a 2 0 ≠ a 1 0 * a 2 1 * a 0 2` (the zero
level set is `{0}` and every level set `Σ_ρ` is bounded and compact), or
`a 0 1 * a 1 2 * a 2 0 = a 1 0 * a 2 1 * a 0 2` (the zero level set contains the strictly positive
ray `t • lvZeroEnergyRayDir a` in `posOctant` and every nonempty level set `Σ_ρ` is unbounded). -/
theorem lvEnergyLevelSurface_trichotomy {a : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 3 → ℝ)
    (ha : ∀ i j, 0 < a i j) :
    (a 0 1 * a 1 2 * a 2 0 ≠ a 1 0 * a 2 1 * a 0 2 ∧
      lvEnergyLevelSurface a b 0 = {0} ∧
      ∀ ρ : ℝ, Bornology.IsBounded (lvEnergyLevelSurface a b ρ) ∧
        IsCompact (lvEnergyLevelSurface a b ρ)) ∨
    (a 0 1 * a 1 2 * a 2 0 = a 1 0 * a 2 1 * a 0 2 ∧
      (∀ t : ℝ, 0 < t →
        t • lvZeroEnergyRayDir a ∈ lvEnergyLevelSurface a b 0 ∩ posOctant) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ¬ Bornology.IsBounded (lvEnergyLevelSurface a b ρ)) := by
  by_cases hcyc : a 0 1 * a 1 2 * a 2 0 = a 1 0 * a 2 1 * a 0 2
  · exact Or.inr ⟨hcyc, fun t ht ↦ mem_lvEnergyLevelSurface_zero_and_posOctant_of_cyclic_eq b ha
      hcyc ht, fun ρ hρ ↦ not_isBounded_lvEnergyLevelSurface_of_cyclic_eq b ha hcyc hρ⟩
  · exact Or.inl ⟨hcyc, lvEnergyLevelSurface_zero_eq_singleton_of_cyclic_ne b hcyc,
      fun ρ ↦ ⟨isBounded_lvEnergyLevelSurface_of_cyclic_ne b hcyc ρ,
        isCompact_lvEnergyLevelSurface_of_cyclic_ne b hcyc ρ⟩⟩

/-- Concrete non-degenerate benchmark: for `(asymmMatrix, asymmGrowth)`, the zero-energy level set
is `{0}` and every constant-level quadric `lvEnergyLevelSurface asymmMatrix asymmGrowth ρ` is
bounded and compact. -/
theorem lvEnergyLevelSurface_asymmMatrix_compact (ρ : ℝ) :
    lvEnergyLevelSurface asymmMatrix asymmGrowth 0 = {0} ∧
      Bornology.IsBounded (lvEnergyLevelSurface asymmMatrix asymmGrowth ρ) ∧
      IsCompact (lvEnergyLevelSurface asymmMatrix asymmGrowth ρ) :=
  ⟨lvEnergyLevelSurface_zero_eq_singleton_of_cyclic_ne asymmGrowth asymmMatrix_cyclic_prod_ne,
    isBounded_lvEnergyLevelSurface_of_cyclic_ne asymmGrowth asymmMatrix_cyclic_prod_ne ρ,
    isCompact_lvEnergyLevelSurface_of_cyclic_ne asymmGrowth asymmMatrix_cyclic_prod_ne ρ⟩

/-- Concrete degenerate-cylinder benchmark: for `(symmMatrix, symmGrowth)`, the open diagonal ray
`t • coexistencePt` (`0 < t`) lies in `lvEnergyLevelSurface symmMatrix symmGrowth 0 ∩ posOctant`
and `lvEnergyLevelSurface symmMatrix symmGrowth 0` is unbounded. -/
theorem lvEnergyLevelSurface_symmMatrix_unbounded :
    (∀ t : ℝ, 0 < t →
        t • coexistencePt ∈ lvEnergyLevelSurface symmMatrix symmGrowth 0 ∩ posOctant) ∧
      ¬ Bornology.IsBounded (lvEnergyLevelSurface symmMatrix symmGrowth 0) := by
  have hcyc : symmMatrix 0 1 * symmMatrix 1 2 * symmMatrix 2 0 =
      symmMatrix 1 0 * symmMatrix 2 1 * symmMatrix 0 2 := by norm_num
  have hray : lvZeroEnergyRayDir symmMatrix = coexistencePt := by
    ext i
    revert i
    rw [forall_fin_three]
    norm_num [lvZeroEnergyRayDir_apply, coexistencePt_apply, symmMatrix_apply]
  refine ⟨fun t ht ↦ ?_,
    not_isBounded_lvEnergyLevelSurface_of_cyclic_eq symmGrowth symmMatrix_pos hcyc le_rfl⟩
  rw [← hray]
  exact mem_lvEnergyLevelSurface_zero_and_posOctant_of_cyclic_eq symmGrowth symmMatrix_pos hcyc ht

end YangMillsAndQuadrics

end Papers.arxiv_2510_09843
