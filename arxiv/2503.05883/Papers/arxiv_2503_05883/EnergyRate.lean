module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Open Boundary Conditions
   for Nonlinear Initial Boundary Value Problems", arXiv:2503.05883v1,
   https://arxiv.org/abs/2503.05883v1, DOI: https://doi.org/10.1016/j.jcp.2025.113909. Original
   paper copyright (c) 2025 Jan Nordström (retained under CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Nonlinear IBVP Formulation, Coordinate Gauss–Green Identity, and Energy Rates

This module formalizes the continuous skew-symmetric initial-boundary value problem (IBVP)
framework, energy inner-product seminorms and norms, coordinate Euclidean Gauss–Green integration
by parts on bounded Lipschitz domains, Leibniz differentiation of quadratic $P$-energies, and both
strong and weakly lifted continuous energy-rate identities under standard Lean axioms.

Working on genuine Euclidean spatial domains $\Omega \subseteq \mathbb{R}^k$
(`MeasureTheory.IsBoundedLipschitzDomain Ω`) with De Giorgi reduced boundary
`TauCeti.reducedBoundary volume ⊤ Ω`, $(k - 1)$-dimensional Euclidean Hausdorff surface measure
`μHE[k - 1]`, and outward unit normal `TauCeti.outerNormal volume ⊤ Ω`:

1. **Differential operators, quadratic $P$-energy, fluxes, residuals, and surface lifting**:
   defines temporal and spatial directional derivatives (`PDE.partialTime`, `PDE.partialSpace`),
   the $P$-weighted volume energy functional (`PDE.energyNormSq`) with positive-semidefinite
   nonnegativity and positive-definite strict positivity, normal inviscid and viscous boundary
   fluxes (`PDE.normalFluxMatrix`, `PDE.normalViscousFlux`), the skew-symmetric viscous IBVP
   interior residual (`PDE.ibvpResidual`) and nonlinear boundary residual (`PDE.boundaryResidual`),
   the reduced-boundary lifting pairing (`PDE.boundaryLiftFunctional`), and the spatially constant
   boundary lifting realization (`PDE.constBoundaryLift`).
2. **Coordinate Gauss–Green theorem and parametric energy differentiation**: proves the coordinate
   divergence identity `PDE.integral_sum_fderiv_single_eq_reducedBoundary` for globally $C^1$
   fields without compact-support restrictions via smooth compact cutoffs around
   $\overline{\Omega}$, and proves Leibniz differentiation under the volume integral for
   $\frac{1}{2}\|U(\cdot, t)\|_P^2$ (`PDE.hasDerivAt_energyNormSq`,
   `PDE.hasDerivAt_half_energyNormSq`, `PDE.deriv_half_energyNormSq`).
3. **Continuous energy-rate identities and dissipative bounds**: establishes the pointwise
   transpose-cancellation and skew-symmetry identities
   (`PDE.dotProduct_mulVec_sub_transpose_mulVec`,
   `PDE.dotProduct_mulVec_eq_zero_of_add_transpose_eq_zero`), the full Gauss–Green energy-rate
   balance (`PDE.integral_dotProduct_ibvpResidual`, `PDE.energy_rate_eq_volume_rhs`), vanishing of
   volume nonlinearities under $C + C^T = 0$ (`PDE.energy_rate_of_add_transpose_eq_zero`), the
   viscous dissipative upper bound (`PDE.half_deriv_energyNormSq_le_neg_boundary`), and the weakly
   lifted IBVP energy-rate identity (`PDE.lifted_energy_rate_of_add_transpose_eq_zero`), together
   with a two-dimensional unit-ball witness (`PDE.setIntegral_constBoundaryLift_ball_fin_two`).

## Main declarations

* `PDE.partialTime`, `PDE.partialTime_def`, `PDE.partialTime_apply`, `PDE.partialTime_zero`,
  `PDE.partialTime_const`, `PDE.partialSpace`, `PDE.partialSpace_def`, `PDE.partialSpace_apply`,
  `PDE.partialSpace_zero`, `PDE.partialSpace_const`.
* `PDE.energyNormSq`, `PDE.energyNormSq_def`, `PDE.energyNormSq_zero_left`,
  `PDE.energyNormSq_zero_right`, `PDE.energyNormSq_empty`, `PDE.energyNormSq_smul`,
  `PDE.energyNormSq_nonneg`, `PDE.energyNormSq_pos_of_exists_mem`,
  `PDE.energyNormSq_pos_of_continuousOn_closure`.
* `PDE.normalFluxMatrix`, `PDE.normalFluxMatrix_def`, `PDE.normalFluxMatrix_apply`,
  `PDE.normalFluxMatrix_mulVec`, `PDE.normalViscousFlux`, `PDE.normalViscousFlux_def`,
  `PDE.normalViscousFlux_apply`.
* `PDE.ibvpResidual`, `PDE.ibvpResidual_def`, `PDE.ibvpResidual_apply`,
  `PDE.ibvpResidual_eq_zero_iff`, `PDE.boundaryResidual`, `PDE.boundaryResidual_def`,
  `PDE.boundaryResidual_apply`, `PDE.boundaryResidual_eq_zero_iff`.
* `PDE.boundaryLiftFunctional`, `PDE.boundaryLiftFunctional_def`,
  `PDE.constBoundaryLift`, `PDE.constBoundaryLift_def`, `PDE.constBoundaryLift_apply`,
  `PDE.setIntegral_dotProduct_constBoundaryLift`, `PDE.setIntegral_constBoundaryLift_ball_fin_two`.
* `PDE.integral_sum_fderiv_single_eq_reducedBoundary`, `PDE.hasDerivAt_energyNormSq`,
  `PDE.hasDerivAt_half_energyNormSq`, `PDE.deriv_half_energyNormSq`.
* `PDE.dotProduct_mulVec_sub_transpose_mulVec`,
  `PDE.dotProduct_mulVec_eq_zero_of_add_transpose_eq_zero`,
  `PDE.integral_dotProduct_ibvpResidual`, `PDE.energy_rate_eq_volume_rhs`,
  `PDE.energy_rate_of_add_transpose_eq_zero`, `PDE.half_deriv_energyNormSq_le_neg_boundary`,
  `PDE.lifted_energy_rate_of_add_transpose_eq_zero`.

## Source correspondence

* `Note_BC_CFD_V6.tex`:
  * Section 2 (`\label{sec:theory}`):
    * `\label{eq:nonlin}` (equation (2.1)): `PDE.partialTime`, `PDE.partialSpace`,
      `PDE.ibvpResidual`, `PDE.ibvpResidual_eq_zero_iff`.
    * `\label{eq:nonlin_BC}` (equation (2.2)): `PDE.boundaryResidual`,
      `PDE.boundaryResidual_eq_zero_iff`.
    * Energy norm $\|U\|_P^2 = \int_\Omega U^T P U \, d\Omega$ (line 138): `PDE.energyNormSq`,
      `PDE.energyNormSq_nonneg`, `PDE.energyNormSq_pos_of_exists_mem`,
      `PDE.energyNormSq_pos_of_continuousOn_closure`.
  * Subsection 2.1 (`\label{sec:theory_inviscid}`):
    * `\label{eq:boundaryPart1}` (equation (2.3)): `PDE.normalFluxMatrix`,
      `PDE.normalViscousFlux`, `PDE.integral_sum_fderiv_single_eq_reducedBoundary`,
      `PDE.hasDerivAt_half_energyNormSq`, `PDE.deriv_half_energyNormSq`,
      `PDE.energy_rate_eq_volume_rhs`.
    * `\label{lemma:Matrixrelation_complemented}` (Proposition 2.2) and Remark 2.3 (line 180):
      `PDE.dotProduct_mulVec_sub_transpose_mulVec`,
      `PDE.dotProduct_mulVec_eq_zero_of_add_transpose_eq_zero`,
      `PDE.energy_rate_of_add_transpose_eq_zero`,
      `PDE.half_deriv_energyNormSq_le_neg_boundary`.
  * Section 3 (`\label{nonlinear_BC_char}`):
    * `\label{eq:nonlin_lif}` (equation (3.2), lines 247–256): `PDE.boundaryLiftFunctional`,
      `PDE.constBoundaryLift`, `PDE.setIntegral_dotProduct_constBoundaryLift`,
      `PDE.lifted_energy_rate_of_add_transpose_eq_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2503_05883

namespace PDE

/-! ### 1. Differential Operators, Energy Functional, Fluxes, Residuals, and Surface Lifting -/

section Definitions

/-- Componentwise time partial derivative $U_t(x, t)$ of a state vector field
$U : \mathbb{R}^k \times \mathbb{R} \to (\iota \to \mathbb{R})$. -/
def partialTime {k : ℕ} {ι : Type*}
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) : ι → ℝ :=
  fun a ↦ deriv (fun s ↦ U (x, s) a) t

/-- Definitional unfolding of `PDE.partialTime`. -/
theorem partialTime_def {k : ℕ} {ι : Type*}
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    partialTime U x t = fun a ↦ deriv (fun s ↦ U (x, s) a) t := by rfl

@[simp, grind =]
theorem partialTime_apply {k : ℕ} {ι : Type*}
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) (a : ι) :
    partialTime U x t a = deriv (fun s ↦ U (x, s) a) t := by rfl

@[simp, grind =]
theorem partialTime_zero {k : ℕ} {ι : Type*} (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    partialTime (0 : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)) x t = 0 := by ext a; simp

@[simp]
theorem partialTime_const {k : ℕ} {ι : Type*}
    (c : ι → ℝ) (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    partialTime (fun _ ↦ c) x t = 0 := by ext a; simp

/-- Componentwise spatial coordinate partial derivative $V_{x_i}(x)$ along the $i$-th standard
Euclidean basis vector `EuclideanSpace.single i 1`. -/
def partialSpace {k : ℕ} {ι : Type*}
    (V : EuclideanSpace ℝ (Fin k) → (ι → ℝ))
    (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) : ι → ℝ :=
  fun a ↦ fderiv ℝ (fun y ↦ V y a) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `PDE.partialSpace`. -/
theorem partialSpace_def {k : ℕ} {ι : Type*}
    (V : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    partialSpace V i x =
      fun a ↦ fderiv ℝ (fun y ↦ V y a) x (EuclideanSpace.single i 1) := by rfl

@[simp, grind =]
theorem partialSpace_apply {k : ℕ} {ι : Type*}
    (V : EuclideanSpace ℝ (Fin k) → (ι → ℝ))
    (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) (a : ι) :
    partialSpace V i x a =
      fderiv ℝ (fun y ↦ V y a) x (EuclideanSpace.single i 1) := by rfl

@[simp, grind =]
theorem partialSpace_zero {k : ℕ} {ι : Type*} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    partialSpace (0 : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) i x = 0 := by ext a; simp

@[simp]
theorem partialSpace_const {k : ℕ} {ι : Type*}
    (c : ι → ℝ) (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    partialSpace (fun _ ↦ c) i x = 0 := by ext a; simp

/-- Quadratic $P$-weighted volume energy functional
$\|V\|_P^2 = \int_\Omega V(x)^T P V(x) \, dx$ on $\Omega \subseteq \mathbb{R}^k$. -/
def energyNormSq {k : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (V : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) : ℝ :=
  ∫ x in Ω, V x ⬝ᵥ (P *ᵥ V x)

/-- Definitional unfolding of `PDE.energyNormSq`. -/
theorem energyNormSq_def {k : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (V : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    energyNormSq P Ω V = ∫ x in Ω, V x ⬝ᵥ (P *ᵥ V x) := by rfl

@[simp, grind =]
theorem energyNormSq_zero_left {k : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (EuclideanSpace ℝ (Fin k))) (V : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    energyNormSq (0 : Matrix ι ι ℝ) Ω V = 0 := by simp [energyNormSq_def]

@[simp, grind =]
theorem energyNormSq_zero_right {k : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (Ω : Set (EuclideanSpace ℝ (Fin k))) :
    energyNormSq P Ω 0 = 0 := by simp [energyNormSq_def]

@[simp, grind =]
theorem energyNormSq_empty {k : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (V : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    energyNormSq P ∅ V = 0 := by simp [energyNormSq_def]

@[simp, grind =]
theorem energyNormSq_smul {k : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (c : ℝ) (V : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    energyNormSq P Ω (c • V) = c ^ 2 * energyNormSq P Ω V := by
  rw [energyNormSq_def, energyNormSq_def, ← integral_const_mul]
  congr 1 with x
  simp only [Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- When $P$ is positive semidefinite, `PDE.energyNormSq P Ω V` is nonnegative for every domain
$\Omega$ and vector field $V$. -/
theorem energyNormSq_nonneg {k : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (V : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    0 ≤ energyNormSq P Ω V := by
  rw [energyNormSq_def]
  exact integral_nonneg fun x ↦ by simpa using hP.dotProduct_mulVec_nonneg (V x)

/-- When $\Omega$ is open, $P$ is positive definite, $V$ is continuous on $\Omega$, the energy
density $x \mapsto V(x)^T P V(x)$ is integrable on $\Omega$, and $V$ does not vanish identically
on $\Omega$, `PDE.energyNormSq P Ω V` is strictly positive. -/
theorem energyNormSq_pos_of_exists_mem {k : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} {Ω : Set (EuclideanSpace ℝ (Fin k))}
    {V : EuclideanSpace ℝ (Fin k) → (ι → ℝ)}
    (hΩ : IsOpen Ω) (hP : P.PosDef) (hV : ContinuousOn V Ω)
    (hint : IntegrableOn (fun x ↦ V x ⬝ᵥ (P *ᵥ V x)) Ω) (hx : ∃ x ∈ Ω, V x ≠ 0) :
    0 < energyNormSq P Ω V := by
  obtain ⟨x₀, hx₀Ω, hx₀ne⟩ := hx
  let q : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ V x ⬝ᵥ (P *ᵥ V x)
  have hq_cont : ContinuousOn q Ω := by
    change ContinuousOn (fun x ↦ ∑ a : ι, V x a * ∑ b : ι, P a b * V x b) Ω
    exact continuousOn_finsetSum _ fun a _ ↦
      ((continuous_apply a).comp_continuousOn hV).mul
        (continuousOn_finsetSum _ fun b _ ↦
          continuousOn_const.mul ((continuous_apply b).comp_continuousOn hV))
  have hq_pos : 0 < q x₀ := by simpa [q] using hP.dotProduct_mulVec_pos hx₀ne
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x ↦ by
    simpa [q] using hP.posSemidef.dotProduct_mulVec_nonneg (V x)
  rw [energyNormSq_def,
    setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hq_nonneg) hint]
  obtain ⟨U, hUopen, hx₀U, hUsub⟩ :=
    mem_nhdsWithin.mp ((hq_cont x₀ hx₀Ω).eventually (Ioi_mem_nhds hq_pos))
  have hsub : U ∩ Ω ⊆ Function.support q ∩ Ω := fun y hy ↦ ⟨ne_of_gt (hUsub hy), hy.2⟩
  exact ((hUopen.inter hΩ).measure_pos volume ⟨x₀, hx₀U, hx₀Ω⟩).trans_le (measure_mono hsub)

/-- On an open bounded domain $\Omega$, if $P$ is positive definite and $V$ is continuous on
$\overline{\Omega}$ and nonzero at some point of $\Omega$, then `PDE.energyNormSq P Ω V` is
strictly positive without any separate integrability hypothesis. -/
theorem energyNormSq_pos_of_continuousOn_closure {k : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} {Ω : Set (EuclideanSpace ℝ (Fin k))}
    {V : EuclideanSpace ℝ (Fin k) → (ι → ℝ)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hP : P.PosDef)
    (hV : ContinuousOn V (closure Ω)) (hx : ∃ x ∈ Ω, V x ≠ 0) :
    0 < energyNormSq P Ω V := by
  have hKc : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hq_cont : ContinuousOn (fun x ↦ V x ⬝ᵥ (P *ᵥ V x)) (closure Ω) := by
    change ContinuousOn (fun x ↦ ∑ a : ι, V x a * ∑ b : ι, P a b * V x b) (closure Ω)
    exact continuousOn_finsetSum _ fun a _ ↦
      ((continuous_apply a).comp_continuousOn hV).mul
        (continuousOn_finsetSum _ fun b _ ↦
          continuousOn_const.mul ((continuous_apply b).comp_continuousOn hV))
  exact energyNormSq_pos_of_exists_mem hΩ hP (hV.mono subset_closure)
    ((hq_cont.integrableOn_compact hKc).mono_set subset_closure) hx

/-- Normal inviscid flux matrix $\sum_{i=1}^k n_i A_i$ associated with a direction vector
$n \in \mathbb{R}^k$ and coordinate flux matrices $A_i$. -/
def normalFluxMatrix {k : ℕ} {ι : Type*}
    (n : EuclideanSpace ℝ (Fin k)) (A : Fin k → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ i : Fin k, n i • A i

/-- Definitional unfolding of `PDE.normalFluxMatrix`. -/
theorem normalFluxMatrix_def {k : ℕ} {ι : Type*}
    (n : EuclideanSpace ℝ (Fin k)) (A : Fin k → Matrix ι ι ℝ) :
    normalFluxMatrix n A = ∑ i : Fin k, n i • A i := by rfl

@[simp, grind =]
theorem normalFluxMatrix_apply {k : ℕ} {ι : Type*}
    (n : EuclideanSpace ℝ (Fin k)) (A : Fin k → Matrix ι ι ℝ) (a b : ι) :
    normalFluxMatrix n A a b = ∑ i : Fin k, n i * A i a b := by
  simp [normalFluxMatrix_def, Matrix.sum_apply]

@[simp, grind =]
theorem normalFluxMatrix_zero_left {k : ℕ} {ι : Type*} (A : Fin k → Matrix ι ι ℝ) :
    normalFluxMatrix (0 : EuclideanSpace ℝ (Fin k)) A = 0 := by simp [normalFluxMatrix_def]

@[simp, grind =]
theorem normalFluxMatrix_zero_right {k : ℕ} {ι : Type*} (n : EuclideanSpace ℝ (Fin k)) :
    normalFluxMatrix n (0 : Fin k → Matrix ι ι ℝ) = 0 := by simp [normalFluxMatrix_def]

@[simp, grind =]
theorem normalFluxMatrix_transpose {k : ℕ} {ι : Type*}
    (n : EuclideanSpace ℝ (Fin k)) (A : Fin k → Matrix ι ι ℝ) :
    (normalFluxMatrix n A)ᵀ = normalFluxMatrix n (fun i ↦ (A i)ᵀ) := by
  ext a b; simp [normalFluxMatrix_apply]

/-- Matrix-vector product expansion of `PDE.normalFluxMatrix`. -/
theorem normalFluxMatrix_mulVec {k : ℕ} {ι : Type*} [Fintype ι]
    (n : EuclideanSpace ℝ (Fin k)) (A : Fin k → Matrix ι ι ℝ) (u : ι → ℝ) :
    normalFluxMatrix n A *ᵥ u = ∑ i : Fin k, n i • (A i *ᵥ u) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, normalFluxMatrix_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact Finset.sum_comm

/-- Normal viscous flux vector $\sum_{i=1}^k n_i d_i$ associated with a direction vector
$n \in \mathbb{R}^k$ and coordinate viscous fluxes $d_i$. -/
def normalViscousFlux {k : ℕ} {ι : Type*}
    (n : EuclideanSpace ℝ (Fin k)) (d : Fin k → (ι → ℝ)) : ι → ℝ :=
  ∑ i : Fin k, n i • d i

/-- Definitional unfolding of `PDE.normalViscousFlux`. -/
theorem normalViscousFlux_def {k : ℕ} {ι : Type*}
    (n : EuclideanSpace ℝ (Fin k)) (d : Fin k → (ι → ℝ)) :
    normalViscousFlux n d = ∑ i : Fin k, n i • d i := by rfl

@[simp, grind =]
theorem normalViscousFlux_apply {k : ℕ} {ι : Type*}
    (n : EuclideanSpace ℝ (Fin k)) (d : Fin k → (ι → ℝ)) (a : ι) :
    normalViscousFlux n d a = ∑ i : Fin k, n i * d i a := by simp [normalViscousFlux_def]

@[simp, grind =]
theorem normalViscousFlux_zero_left {k : ℕ} {ι : Type*} (d : Fin k → (ι → ℝ)) :
    normalViscousFlux (0 : EuclideanSpace ℝ (Fin k)) d = 0 := by simp [normalViscousFlux_def]

@[simp, grind =]
theorem normalViscousFlux_zero_right {k : ℕ} {ι : Type*} (n : EuclideanSpace ℝ (Fin k)) :
    normalViscousFlux n (0 : Fin k → (ι → ℝ)) = 0 := by simp [normalViscousFlux_def]

/-- Pointwise interior residual $P U_t + \sum_i (A_i(U) U)_{x_i} + \sum_i A_i(U)^T U_{x_i} + C(U) U$
$- \varepsilon \sum_i (D_i)_{x_i}$ of the skew-symmetric nonlinear viscous IBVP. -/
def ibvpResidual {k : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (A : Fin k → (ι → ℝ) → Matrix ι ι ℝ) (C : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) : ι → ℝ :=
  P *ᵥ partialTime U x t +
    ∑ i : Fin k, partialSpace (fun y ↦ A i (U (y, t)) *ᵥ U (y, t)) i x +
    ∑ i : Fin k, (A i (U (x, t)))ᵀ *ᵥ partialSpace (fun y ↦ U (y, t)) i x +
    C (U (x, t)) *ᵥ U (x, t) -
    ε • ∑ i : Fin k, partialSpace (fun y ↦ D i (y, t)) i x

/-- Definitional unfolding of `PDE.ibvpResidual`. -/
theorem ibvpResidual_def {k : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (A : Fin k → (ι → ℝ) → Matrix ι ι ℝ) (C : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    ibvpResidual P A C ε D U x t =
      P *ᵥ partialTime U x t +
        ∑ i : Fin k, partialSpace (fun y ↦ A i (U (y, t)) *ᵥ U (y, t)) i x +
        ∑ i : Fin k, (A i (U (x, t)))ᵀ *ᵥ partialSpace (fun y ↦ U (y, t)) i x +
        C (U (x, t)) *ᵥ U (x, t) -
        ε • ∑ i : Fin k, partialSpace (fun y ↦ D i (y, t)) i x := by rfl

@[simp, grind =]
theorem ibvpResidual_apply {k : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (A : Fin k → (ι → ℝ) → Matrix ι ι ℝ) (C : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) (a : ι) :
    ibvpResidual P A C ε D U x t a =
      (P *ᵥ partialTime U x t) a +
        ∑ i : Fin k, partialSpace (fun y ↦ A i (U (y, t)) *ᵥ U (y, t)) i x a +
        ∑ i : Fin k, ((A i (U (x, t)))ᵀ *ᵥ partialSpace (fun y ↦ U (y, t)) i x) a +
        (C (U (x, t)) *ᵥ U (x, t)) a -
        ε * ∑ i : Fin k, partialSpace (fun y ↦ D i (y, t)) i x a := by
  simp [ibvpResidual_def]

/-- Vanishing of `PDE.ibvpResidual` is equivalent to the balance of temporal-hyperbolic terms
against the viscous divergence $\varepsilon \sum_i (D_i)_{x_i}$. -/
theorem ibvpResidual_eq_zero_iff {k : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (A : Fin k → (ι → ℝ) → Matrix ι ι ℝ) (C : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    ibvpResidual P A C ε D U x t = 0 ↔
      P *ᵥ partialTime U x t +
        ∑ i : Fin k, partialSpace (fun y ↦ A i (U (y, t)) *ᵥ U (y, t)) i x +
        ∑ i : Fin k, (A i (U (x, t)))ᵀ *ᵥ partialSpace (fun y ↦ U (y, t)) i x +
        C (U (x, t)) *ᵥ U (x, t) =
        ε • ∑ i : Fin k, partialSpace (fun y ↦ D i (y, t)) i x :=
  sub_eq_zero

/-- Pointwise boundary residual $B(U(x, t)) U(x, t) - G(x, t)$ for a nonlinear boundary operator
$B$ and external boundary data $G$. -/
def boundaryResidual {k : ℕ} {ι κ : Type*} [Fintype ι]
    (B : (ι → ℝ) → Matrix κ ι ℝ) (G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ))
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) : κ → ℝ :=
  B (U (x, t)) *ᵥ U (x, t) - G (x, t)

/-- Definitional unfolding of `PDE.boundaryResidual`. -/
theorem boundaryResidual_def {k : ℕ} {ι κ : Type*} [Fintype ι]
    (B : (ι → ℝ) → Matrix κ ι ℝ) (G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ))
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    boundaryResidual B G U x t = B (U (x, t)) *ᵥ U (x, t) - G (x, t) := by rfl

@[simp, grind =]
theorem boundaryResidual_apply {k : ℕ} {ι κ : Type*} [Fintype ι]
    (B : (ι → ℝ) → Matrix κ ι ℝ) (G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ))
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) (b : κ) :
    boundaryResidual B G U x t b = (B (U (x, t)) *ᵥ U (x, t)) b - G (x, t) b := by rfl

@[simp, grind =]
theorem boundaryResidual_eq_zero_iff {k : ℕ} {ι κ : Type*} [Fintype ι]
    (B : (ι → ℝ) → Matrix κ ι ℝ) (G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ))
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    boundaryResidual B G U x t = 0 ↔ B (U (x, t)) *ᵥ U (x, t) = G (x, t) :=
  sub_eq_zero

/-- Reduced-boundary surface pairing
$\int_{\partial^*\Omega} \varphi(y)^T \psi(y) \, d\mu_{\mathrm{HE}}^{k-1}(y)$ representing the
continuous boundary lifting functional on $\Omega \subseteq \mathbb{R}^k$. -/
def boundaryLiftFunctional {k : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (EuclideanSpace ℝ (Fin k))) (ψ φ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) : ℝ :=
  ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
    φ y ⬝ᵥ ψ y ∂μHE[k - 1]

/-- Definitional unfolding of `PDE.boundaryLiftFunctional`. -/
theorem boundaryLiftFunctional_def {k : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (EuclideanSpace ℝ (Fin k))) (ψ φ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    boundaryLiftFunctional Ω ψ φ =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        φ y ⬝ᵥ ψ y ∂μHE[k - 1] := by rfl

@[simp, grind =]
theorem boundaryLiftFunctional_zero_left {k : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (EuclideanSpace ℝ (Fin k))) (φ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    boundaryLiftFunctional Ω 0 φ = 0 := by simp [boundaryLiftFunctional_def]

@[simp, grind =]
theorem boundaryLiftFunctional_zero_right {k : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (EuclideanSpace ℝ (Fin k))) (ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    boundaryLiftFunctional Ω ψ 0 = 0 := by simp [boundaryLiftFunctional_def]

@[simp, grind =]
theorem boundaryLiftFunctional_smul_left {k : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (EuclideanSpace ℝ (Fin k))) (c : ℝ)
    (ψ φ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    boundaryLiftFunctional Ω (c • ψ) φ = c * boundaryLiftFunctional Ω ψ φ := by
  simp [boundaryLiftFunctional_def, dotProduct_smul, integral_const_mul]

@[simp, grind =]
theorem boundaryLiftFunctional_smul_right {k : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (EuclideanSpace ℝ (Fin k))) (c : ℝ)
    (ψ φ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    boundaryLiftFunctional Ω ψ (c • φ) = c * boundaryLiftFunctional Ω ψ φ := by
  simp [boundaryLiftFunctional_def, smul_dotProduct, integral_const_mul]

/-- Spatially constant volume lifting vector field
$x \mapsto |\Omega|^{-1} \int_{\partial^*\Omega} \psi(y) \, d\mu_{\mathrm{HE}}^{k-1}(y)$
realizing the surface integral against every constant test vector on $\Omega$. -/
def constBoundaryLift {k : ℕ} {ι : Type*}
    (Ω : Set (EuclideanSpace ℝ (Fin k))) (ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    EuclideanSpace ℝ (Fin k) → (ι → ℝ) :=
  fun _ a ↦
    (volume.real Ω)⁻¹ *
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        ψ y a ∂μHE[k - 1]

/-- Definitional unfolding of `PDE.constBoundaryLift`. -/
theorem constBoundaryLift_def {k : ℕ} {ι : Type*}
    (Ω : Set (EuclideanSpace ℝ (Fin k))) (ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) :
    constBoundaryLift Ω ψ =
      fun _ a ↦
        (volume.real Ω)⁻¹ *
          ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
            ψ y a ∂μHE[k - 1] := by rfl

@[simp, grind =]
theorem constBoundaryLift_apply {k : ℕ} {ι : Type*}
    (Ω : Set (EuclideanSpace ℝ (Fin k))) (ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (a : ι) :
    constBoundaryLift Ω ψ x a =
      (volume.real Ω)⁻¹ *
        ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
          ψ y a ∂μHE[k - 1] := by rfl

@[simp, grind =]
theorem constBoundaryLift_zero {k : ℕ} {ι : Type*} (Ω : Set (EuclideanSpace ℝ (Fin k))) :
    constBoundaryLift Ω (0 : EuclideanSpace ℝ (Fin k) → (ι → ℝ)) = 0 := by ext x a; simp

end Definitions

/-! ### 2. Coordinate Euclidean Gauss–Green Identity and Reduced-Boundary Integrability -/

section GaussGreenAndLifting

private lemma reducedBoundary_measure_lt_top {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    μHE[k - 1] (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω) < ⊤ := by
  have hper := hΩ.hasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary
  rw [finrank_euclideanSpace_fin] at hper
  rw [← hper]
  exact hΩ.perimeter_lt_top

private lemma integrableOn_reducedBoundary_of_continuous {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : Continuous f) :
    IntegrableOn f
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω) μHE[k - 1] := by
  have hb : Bornology.IsBounded Ω := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hKc : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hf.continuousOn
  refine Measure.integrableOn_of_bounded (reducedBoundary_measure_lt_top hΩ).ne
    hf.aestronglyMeasurable (M := M) ?_
  filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability] with y hy
  exact hM y (frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hy))

private lemma integrableOn_reducedBoundary_outerNormal_mul {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (i : Fin k) {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : Continuous f) :
    IntegrableOn
      (fun y ↦ TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y i * f y)
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω) μHE[k - 1] := by
  let E := EuclideanSpace ℝ (Fin k)
  let rb := TauCeti.reducedBoundary volume (⊤ : Opens E) Ω
  have hcongr : EqOn
      (fun y ↦ TauCeti.outerNormal volume (⊤ : Opens E) Ω y i * f y)
      (fun y ↦ TauCeti.outerNormalBorel volume (⊤ : Opens E) Ω y i * f y) rb :=
    fun y hy ↦ by dsimp only; rw [TauCeti.outerNormalBorel_of_mem hy]
  rw [integrableOn_congr_fun hcongr TauCeti.measurableSet_reducedBoundary_measurability]
  have hmeas : Measurable (fun y : E ↦
      TauCeti.outerNormalBorel volume (⊤ : Opens E) Ω y i * f y) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      TauCeti.measurable_outerNormalBorel).mul hf.measurable
  refine (integrableOn_reducedBoundary_of_continuous hΩ hf.norm).mono'
    (hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability] with y hy
  rw [TauCeti.outerNormalBorel_of_mem hy, norm_mul]
  have hcoord : ‖TauCeti.outerNormal volume (⊤ : Opens E) Ω y i‖ ≤
      ‖TauCeti.outerNormal volume (⊤ : Opens E) Ω y‖ :=
    PiLp.norm_apply_le (TauCeti.outerNormal volume (⊤ : Opens E) Ω y) i
  rw [TauCeti.norm_outerNormal hy] at hcoord
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoord (norm_nonneg (f y))

/-- **Coordinate Euclidean Gauss–Green divergence identity on bounded Lipschitz domains.**
For every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^k$ and every family of globally
$C^1$ coordinate functions $\varphi_i : \mathbb{R}^k \to \mathbb{R}$ (with no compact-support
assumption), the volume integral of $\sum_{i=1}^k \partial_{x_i}\varphi_i$ over $\Omega$ equals the
surface integral of $\sum_{i=1}^k n_i \varphi_i$ over the reduced boundary of $\Omega$ with respect
to $\mu_{\mathrm{HE}}^{k-1}$. -/
theorem integral_sum_fderiv_single_eq_reducedBoundary {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {φ : Fin k → EuclideanSpace ℝ (Fin k) → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i)) :
    ∫ x in Ω, ∑ i : Fin k, fderiv ℝ (φ i) x (EuclideanSpace.single i 1) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        ∑ i : Fin k,
          TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y i * φ i y
        ∂μHE[k - 1] := by
  let E := EuclideanSpace ℝ (Fin k)
  let rb := TauCeti.reducedBoundary volume (⊤ : Opens E) Ω
  let ν := TauCeti.outerNormal volume (⊤ : Opens E) Ω
  let e := (EuclideanSpace.equiv (Fin k) ℝ).symm
  let Φ : E → E := fun x ↦ e (fun i ↦ φ i x)
  have hΦ : ContDiff ℝ 1 Φ := e.contDiff.comp (contDiff_pi.mpr hφ)
  have hb : Bornology.IsBounded Ω := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hKc : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨χ, hχ, _, hχ1, hχc, _⟩ := hKc.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let Φ' : E → E := fun x ↦ χ x • Φ x
  have hΦ' : ContDiff ℝ 1 Φ' := (hχ.of_le (by simp)).smul hΦ
  have h_eq_on : ∀ x ∈ closure Ω, Φ' =ᶠ[𝓝 x] Φ := fun x hx ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ1 hx)] with y hy
    simp [Φ', show χ y = 1 from interior_subset hy]
  have hGG :=
    hΩ.hasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal
      hΦ' hχc.smul_right (subset_univ _)
  rw [finrank_euclideanSpace_fin] at hGG
  have htr : ∀ x : E, LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) =
      ∑ i : Fin k, fderiv ℝ (φ i) x (EuclideanSpace.single i 1) := by
    intro x
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin k) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : HasFDerivAt (φ i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Φ x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (hΦ.differentiable one_ne_zero x).hasFDerivAt
    rw [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
      EuclideanSpace.inner_single_left, map_one, one_mul, hcomp.fderiv]
    rfl
  have hLHS : ∫ x in Ω, ∑ i : Fin k, fderiv ℝ (φ i) x (EuclideanSpace.single i 1) =
      ∫ x in Ω, LinearMap.trace ℝ E (fderiv ℝ Φ' x : E →ₗ[ℝ] E) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      rw [(h_eq_on x (subset_closure hx)).fderiv_eq, htr x]
  have hRHS : ∫ y in rb, ⟪Φ' y, ν y⟫_ℝ ∂μHE[k - 1] =
      ∫ y in rb, ∑ i : Fin k, ν y i * φ i y ∂μHE[k - 1] :=
    setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun y hy ↦ by
      have hy_cl : y ∈ closure Ω :=
        frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hy)
      rw [(h_eq_on y hy_cl).eq_of_nhds, PiLp.inner_apply]
      rfl
  rw [hLHS, hGG, hRHS]

/-- On a nonempty bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^k$, for every continuous
boundary field $\psi : \mathbb{R}^k \to (\iota \to \mathbb{R})$ and every constant vector
$c : \iota \to \mathbb{R}$, the volume pairing of `PDE.constBoundaryLift Ω ψ` against $c$ equals
`PDE.boundaryLiftFunctional Ω ψ (fun _ ↦ c)`. -/
theorem setIntegral_dotProduct_constBoundaryLift {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (hne : Ω.Nonempty) {ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} (hψ : Continuous ψ)
    (c : ι → ℝ) :
    ∫ x in Ω, c ⬝ᵥ constBoundaryLift Ω ψ x =
      boundaryLiftFunctional Ω ψ (fun _ ↦ c) := by
  let rb := TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω
  have hb : Bornology.IsBounded Ω := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hvol_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hΩ.isOpen.measure_pos volume hne).ne' hb.measure_lt_top.ne
  let v : ι → ℝ := fun a ↦ (volume.real Ω)⁻¹ * ∫ y in rb, ψ y a ∂μHE[k - 1]
  have hconst : (fun x : EuclideanSpace ℝ (Fin k) ↦ c ⬝ᵥ constBoundaryLift Ω ψ x) =
      fun _ ↦ c ⬝ᵥ v := rfl
  rw [hconst, setIntegral_const, smul_eq_mul, boundaryLiftFunctional_def]
  have hcancel : volume.real Ω * (c ⬝ᵥ v) =
      ∑ a : ι, ∫ y in rb, c a * ψ y a ∂μHE[k - 1] := by
    calc volume.real Ω * (c ⬝ᵥ v)
        = volume.real Ω *
            ((volume.real Ω)⁻¹ * ∑ a : ι, c a * ∫ y in rb, ψ y a ∂μHE[k - 1]) := by
          congr 1
          simp only [dotProduct, v, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a : ι, c a * ∫ y in rb, ψ y a ∂μHE[k - 1] :=
          mul_inv_cancel_left₀ hvol_pos.ne' _
      _ = ∑ a : ι, ∫ y in rb, c a * ψ y a ∂μHE[k - 1] :=
          Finset.sum_congr rfl fun a _ ↦ (integral_const_mul (c a) _).symm
  have hint : ∀ a ∈ (Finset.univ : Finset ι),
      IntegrableOn (fun y ↦ c a * ψ y a) rb μHE[k - 1] := fun a _ ↦
    (integrableOn_reducedBoundary_of_continuous hΩ ((continuous_apply a).comp hψ)).const_mul (c a)
  rw [hcancel, ← integral_finsetSum Finset.univ hint]
  rfl

/-- Concrete two-dimensional non-vacuity witness on the planar open unit ball
$\mathrm{ball}(0, 1) \subset \mathbb{R}^2$: `PDE.constBoundaryLift` reproduces the surface lifting
functional for every continuous $\psi$ and constant vector $c$. -/
theorem setIntegral_constBoundaryLift_ball_fin_two {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℝ (Fin 2) → (ι → ℝ)} (hψ : Continuous ψ) (c : ι → ℝ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        c ⬝ᵥ constBoundaryLift (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ψ x =
      boundaryLiftFunctional (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ψ (fun _ ↦ c) :=
  setIntegral_dotProduct_constBoundaryLift MeasureTheory.isBoundedLipschitzDomain_ball_fin_two
    (nonempty_ball.mpr zero_lt_one) hψ c

end GaussGreenAndLifting

/-! ### 3. Parametric Differentiation of Quadratic $P$-Energies -/

section ParametricEnergy

private lemma contDiff_coord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] {f : X → (ι → ℝ)} (hf : ContDiff ℝ 1 f) (a : ι) :
    ContDiff ℝ 1 (fun x ↦ f x a) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) a).contDiff.comp hf

private lemma continuous_partialTime {k : ℕ} {ι : Type*} [Fintype ι]
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} (hU : ContDiff ℝ 1 U) :
    Continuous (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ partialTime U p.1 p.2) := by
  refine continuous_pi fun a ↦ ?_
  have hUa := contDiff_coord hU a
  have heq : (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ partialTime U p.1 p.2 a) =
      fun p ↦ fderiv ℝ (fun q ↦ U q a) p (0, 1) := by
    ext ⟨x, s⟩
    have hcurve : HasDerivAt (fun s' : ℝ ↦ (x, s')) (0, 1) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    exact ((hUa.differentiable one_ne_zero (x, s)).hasFDerivAt.comp_hasDerivAt s hcurve).deriv
  rw [heq]
  exact (hUa.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasDerivAt_quadratic_time {k : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} (hU : ContDiff ℝ 1 U)
    (x : EuclideanSpace ℝ (Fin k)) (s : ℝ) :
    HasDerivAt (fun s' ↦ U (x, s') ⬝ᵥ (P *ᵥ U (x, s')))
      (2 * (U (x, s) ⬝ᵥ (P *ᵥ partialTime U x s))) s := by
  have hdiff : ∀ a : ι, HasDerivAt (fun s' ↦ U (x, s') a) (partialTime U x s a) s := fun a ↦ by
    have hUa := contDiff_coord hU a
    have hcurve : HasDerivAt (fun s' : ℝ ↦ (x, s')) (0, 1) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    exact ((hUa.differentiable one_ne_zero (x, s)).comp s hcurve.differentiableAt).hasDerivAt
  have hsum : HasDerivAt
      (fun s' ↦ ∑ a : ι, ∑ b : ι, U (x, s') a * (P a b * U (x, s') b))
      (∑ a : ι, ∑ b : ι,
        (partialTime U x s a * (P a b * U (x, s) b) +
          U (x, s) a * (P a b * partialTime U x s b))) s :=
    HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      (hdiff a).mul ((hdiff b).const_mul (P a b))
  have hfun : (fun s' ↦ U (x, s') ⬝ᵥ (P *ᵥ U (x, s'))) =
      fun s' ↦ ∑ a : ι, ∑ b : ι, U (x, s') a * (P a b * U (x, s') b) := by
    ext s'; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hval : (∑ a : ι, ∑ b : ι,
        (partialTime U x s a * (P a b * U (x, s) b) +
          U (x, s) a * (P a b * partialTime U x s b))) =
      2 * (U (x, s) ⬝ᵥ (P *ᵥ partialTime U x s)) := by
    simp only [Finset.sum_add_distrib]
    have hswap : (∑ a : ι, ∑ b : ι, partialTime U x s a * (P a b * U (x, s) b)) =
        ∑ a : ι, ∑ b : ι, U (x, s) a * (P a b * partialTime U x s b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hP.apply b a]; ring
    rw [hswap, ← two_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rwa [← hfun, hval] at hsum

/-- **Leibniz differentiation of `PDE.energyNormSq` along a $C^1$ spacetime field.**
For every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^k$, symmetric matrix $P$, and
globally $C^1$ state field $U : \mathbb{R}^k \times \mathbb{R} \to (\iota \to \mathbb{R})$,
$s \mapsto \|U(\cdot, s)\|_P^2$ has time derivative $2 \int_\Omega U(x, t)^T P U_t(x, t) \, dx$ at
every $t \in \mathbb{R}$. -/
theorem hasDerivAt_energyNormSq {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} (hU : ContDiff ℝ 1 U) (t : ℝ) :
    HasDerivAt (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s)))
      (2 * ∫ x in Ω, U (x, t) ⬝ᵥ (P *ᵥ partialTime U x t)) t := by
  let E := EuclideanSpace ℝ (Fin k)
  let F : ℝ → E → ℝ := fun s x ↦ U (x, s) ⬝ᵥ (P *ᵥ U (x, s))
  let F' : ℝ → E → ℝ := fun s x ↦ 2 * (U (x, s) ⬝ᵥ (P *ᵥ partialTime U x s))
  have hb : Bornology.IsBounded Ω := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hKc : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hK : IsCompact (closure Ω ×ˢ closedBall t 1) := hKc.prod (isCompact_closedBall t 1)
  have hF_cont : ∀ s : ℝ, Continuous (F s) := fun s ↦ by
    change Continuous (fun x : E ↦ ∑ a : ι, U (x, s) a * ∑ b : ι, P a b * U (x, s) b)
    have hUs : Continuous (fun x : E ↦ U (x, s)) :=
      hU.continuous.comp (continuous_id.prodMk continuous_const)
    exact continuous_finsetSum _ fun a _ ↦
      ((continuous_apply a).comp hUs).mul
        (continuous_finsetSum _ fun b _ ↦ continuous_const.mul ((continuous_apply b).comp hUs))
  have hF'_joint : Continuous (fun p : E × ℝ ↦ F' p.2 p.1) := by
    change Continuous (fun p : E × ℝ ↦
      2 * ∑ a : ι, U p a * ∑ b : ι, P a b * partialTime U p.1 p.2 b)
    have hUt := continuous_partialTime hU
    exact continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      ((continuous_apply a).comp hU.continuous).mul
        (continuous_finsetSum _ fun b _ ↦ continuous_const.mul ((continuous_apply b).comp hUt)))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_joint.continuousOn
  have hF_int : Integrable (F t) (volume.restrict Ω) :=
    ((hF_cont t).continuousOn.integrableOn_compact hKc).mono_set subset_closure
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict Ω) :=
    (hF'_joint.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ closedBall t 1, ‖F' s x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx s hs
    exact hM (x, s) ⟨subset_closure hx, hs⟩
  have hM_int : Integrable (fun _ : E ↦ M) (volume.restrict Ω) :=
    integrableOn_const (hs := hb.measure_lt_top.ne)
  have h_diff : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ closedBall t 1, HasDerivAt (F · x) (F' s x) s :=
    Eventually.of_forall fun x s _ ↦ hasDerivAt_quadratic_time hP hU x s
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    hF_int hF'_meas h_bound hM_int h_diff).2
  simpa only [energyNormSq_def, F, F', integral_const_mul] using hmain

/-- **Leibniz differentiation of $\frac{1}{2}\|U(\cdot, s)\|_P^2$.**
For every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^k$, symmetric matrix $P$, and
globally $C^1$ state field $U$, $s \mapsto \frac{1}{2}\|U(\cdot, s)\|_P^2$ has derivative
$\int_\Omega U(x, t)^T P U_t(x, t) \, dx$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_half_energyNormSq {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} (hU : ContDiff ℝ 1 U) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * energyNormSq P Ω (fun x ↦ U (x, s)))
      (∫ x in Ω, U (x, t) ⬝ᵥ (P *ᵥ partialTime U x t)) t := by
  have h := (hasDerivAt_energyNormSq hΩ hP hU t).const_mul (1 / 2 : ℝ)
  simpa only [← mul_assoc, one_div_mul_cancel (two_ne_zero' ℝ), one_mul] using h

/-- **Time-derivative formula for $\frac{1}{2} \frac{d}{dt}\|U(\cdot, t)\|_P^2$.**
For every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^k$, symmetric matrix $P$, and
globally $C^1$ state field $U$, one half of the time derivative of $s \mapsto \|U(\cdot, s)\|_P^2$
at $t$ equals $\int_\Omega U(x, t)^T P U_t(x, t) \, dx$. -/
theorem deriv_half_energyNormSq {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} (hU : ContDiff ℝ 1 U) (t : ℝ) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t =
      ∫ x in Ω, U (x, t) ⬝ᵥ (P *ᵥ partialTime U x t) := by
  rw [(hasDerivAt_energyNormSq hΩ hP hU t).deriv]; ring

end ParametricEnergy

/-! ### 4. Skew-Symmetric Algebra and Continuous Energy-Rate Identities -/

section EnergyRates

/-- For every matrix $M \in \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$ and vectors
$u, v : \iota \to \mathbb{R}$, the transpose pairing difference $v^T M u - u^T M^T v$ vanishes. -/
theorem dotProduct_mulVec_sub_transpose_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    v ⬝ᵥ (M *ᵥ u) - u ⬝ᵥ (Mᵀ *ᵥ v) = 0 := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm, sub_self]

/-- For every skew-symmetric matrix $M \in \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$ satisfying
$M + M^T = 0$, the quadratic form $u^T M u$ vanishes identically. -/
theorem dotProduct_mulVec_eq_zero_of_add_transpose_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M + Mᵀ = 0) (u : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ u) = 0 := by
  have h1 := dotProduct_mulVec_sub_transpose_mulVec M u u
  have h2 : u ⬝ᵥ (M *ᵥ u) + u ⬝ᵥ (Mᵀ *ᵥ u) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hM, Matrix.zero_mulVec, dotProduct_zero]
  linarith

private def matrixEntryCLM {ι : Type*} [Fintype ι] (a b : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M a b‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_norm M)

private lemma contDiff_partialSpace_coord {k : ℕ} {ι : Type*}
    {V : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} (hV : ∀ a, ContDiff ℝ 1 (fun y ↦ V y a))
    (i : Fin k) (a : ι) :
    Continuous (fun x ↦ partialSpace V i x a) :=
  ((hV a).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma fderiv_dotProduct_single {k : ℕ} {ι : Type*} [Fintype ι]
    {V W : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {x : EuclideanSpace ℝ (Fin k)}
    (hV : ∀ a, DifferentiableAt ℝ (fun y ↦ V y a) x)
    (hW : ∀ a, DifferentiableAt ℝ (fun y ↦ W y a) x) (i : Fin k) :
    fderiv ℝ (fun y ↦ V y ⬝ᵥ W y) x (EuclideanSpace.single i 1) =
      partialSpace V i x ⬝ᵥ W x + V x ⬝ᵥ partialSpace W i x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ a : ι, V y a * W y a)
      (∑ a : ι, (V x a • fderiv ℝ (fun y ↦ W y a) x + W x a • fderiv ℝ (fun y ↦ V y a) x)) x :=
    HasFDerivAt.fun_sum fun a _ ↦ (hV a).hasFDerivAt.mul (hW a).hasFDerivAt
  have heq : (fun y ↦ V y ⬝ᵥ W y) = fun y ↦ ∑ a : ι, V y a * W y a := rfl
  rw [heq, hsum.fderiv]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib, dotProduct,
    partialSpace_apply]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma setIntegral_five_terms {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    (ε : ℝ) {f₁ f₂ f₃ f₄ f₅ : E → ℝ}
    (h₁ : IntegrableOn f₁ Ω μ) (h₂ : IntegrableOn f₂ Ω μ) (h₃ : IntegrableOn f₃ Ω μ)
    (h₄ : IntegrableOn f₄ Ω μ) (h₅ : IntegrableOn f₅ Ω μ) :
    ∫ x in Ω, (f₁ x + f₂ x - ε * f₃ x + ε * f₄ x - f₅ x) ∂μ =
      (∫ x in Ω, f₁ x ∂μ) + (∫ x in Ω, f₂ x ∂μ) - ε * (∫ x in Ω, f₃ x ∂μ) +
        ε * (∫ x in Ω, f₄ x ∂μ) - (∫ x in Ω, f₅ x ∂μ) := by
  have h12 : IntegrableOn (fun x ↦ f₁ x + f₂ x) Ω μ := h₁.add h₂
  have h3' : IntegrableOn (fun x ↦ ε * f₃ x) Ω μ := h₃.const_mul ε
  have h123 : IntegrableOn (fun x ↦ f₁ x + f₂ x - ε * f₃ x) Ω μ := h12.sub h3'
  have h4' : IntegrableOn (fun x ↦ ε * f₄ x) Ω μ := h₄.const_mul ε
  have h1234 : IntegrableOn (fun x ↦ f₁ x + f₂ x - ε * f₃ x + ε * f₄ x) Ω μ := h123.add h4'
  rw [integral_sub h1234 h₅, integral_add h123 h4', integral_sub h12 h3', integral_add h₁ h₂,
    integral_const_mul, integral_const_mul]

private lemma rearrange_energy_balance {t1 divA divD diss rhs ε : ℝ} :
    t1 + divA - ε * divD + ε * diss - rhs = t1 + ε * diss + (divA - ε * divD) - rhs := by ring

private lemma le_neg_of_add_add_eq_zero {a b c : ℝ} (h : a + b + c = 0) (hb : 0 ≤ b) :
    a ≤ -c := by linarith

private lemma add_comb_eq_zero {a b c d : ℝ} (h : -d = a + b + c) :
    a + b + (c + d) = 0 := by linarith

/-- **Volume pairing identity for `PDE.ibvpResidual`.**
On a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^k$ with symmetric $P$, $C^1$ inviscid
flux matrices $A_i$, continuous $C$, $C^1$ viscous fluxes $D_i$, and $C^1$ state field $U$,
integrating $U(x, t)^T \mathrm{ibvpResidual}(x, t)$ over $\Omega$ decomposes into the energy-rate,
viscous dissipation, and reduced-boundary flux terms minus the skew-symmetric volume remainder. -/
theorem integral_dotProduct_ibvpResidual {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} (ε : ℝ)
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C)
    (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U) (t : ℝ) :
    ∫ x in Ω, U (x, t) ⬝ᵥ ibvpResidual P A C ε D U x t =
      (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t +
        ε * (∫ x in Ω, ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t)) +
        (∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
          (U (y, t) ⬝ᵥ
            (normalFluxMatrix
              (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
              (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
            ε * (U (y, t) ⬝ᵥ
              normalViscousFlux
                (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
                (fun i ↦ D i (y, t)))) ∂μHE[k - 1]) -
        ∫ x in Ω,
          ((∑ i : Fin k,
              (partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ (A i (U (x, t)) *ᵥ U (x, t)) -
                U (x, t) ⬝ᵥ ((A i (U (x, t)))ᵀ *ᵥ partialSpace (fun y ↦ U (y, t)) i x))) -
            U (x, t) ⬝ᵥ (C (U (x, t)) *ᵥ U (x, t))) := by
  let E := EuclideanSpace ℝ (Fin k)
  let rb := TauCeti.reducedBoundary volume (⊤ : Opens E) Ω
  let ν := TauCeti.outerNormal volume (⊤ : Opens E) Ω
  have hb : Bornology.IsBounded Ω := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hKc : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  let intOf : ∀ {f : E → ℝ}, Continuous f → IntegrableOn f Ω volume := fun hf ↦
    (hf.continuousOn.integrableOn_compact hKc).mono_set subset_closure
  let V : E → (ι → ℝ) := fun y ↦ U (y, t)
  let W : Fin k → E → (ι → ℝ) := fun i y ↦ A i (V y) *ᵥ V y
  let Z : Fin k → E → (ι → ℝ) := fun i y ↦ D i (y, t)
  have hslice : ContDiff ℝ 1 (fun y : E ↦ (y, t)) := contDiff_id.prodMk contDiff_const
  have hV_cd : ContDiff ℝ 1 V := hU.comp hslice
  have hVa_cd : ∀ a : ι, ContDiff ℝ 1 (fun y ↦ V y a) := fun a ↦ contDiff_coord hV_cd a
  have hWa_cd : ∀ i a, ContDiff ℝ 1 (fun y ↦ W i y a) := fun i a ↦ by
    change ContDiff ℝ 1 (fun y ↦ ∑ b : ι, (matrixEntryCLM a b (A i (V y))) * V y b)
    exact ContDiff.sum fun b _ ↦
      ((matrixEntryCLM a b).contDiff.comp ((hA i).comp hV_cd)).mul (hVa_cd b)
  have hZa_cd : ∀ i a, ContDiff ℝ 1 (fun y ↦ Z i y a) := fun i a ↦
    contDiff_coord ((hD i).comp hslice) a
  let φA : Fin k → E → ℝ := fun i y ↦ V y ⬝ᵥ W i y
  let φD : Fin k → E → ℝ := fun i y ↦ V y ⬝ᵥ Z i y
  have hφA_cd : ∀ i, ContDiff ℝ 1 (φA i) := fun i ↦
    ContDiff.sum fun a _ ↦ (hVa_cd a).mul (hWa_cd i a)
  have hφD_cd : ∀ i, ContDiff ℝ 1 (φD i) := fun i ↦
    ContDiff.sum fun a _ ↦ (hVa_cd a).mul (hZa_cd i a)
  have hprodA : ∀ i x, V x ⬝ᵥ partialSpace (W i) i x =
      fderiv ℝ (φA i) x (EuclideanSpace.single i 1) - partialSpace V i x ⬝ᵥ W i x := fun i x ↦
    eq_sub_of_add_eq' (fderiv_dotProduct_single
      (fun a ↦ (hVa_cd a).differentiable one_ne_zero x)
      (fun a ↦ (hWa_cd i a).differentiable one_ne_zero x) i).symm
  have hprodD : ∀ i x, V x ⬝ᵥ partialSpace (Z i) i x =
      fderiv ℝ (φD i) x (EuclideanSpace.single i 1) - partialSpace V i x ⬝ᵥ Z i x := fun i x ↦
    eq_sub_of_add_eq' (fderiv_dotProduct_single
      (fun a ↦ (hVa_cd a).differentiable one_ne_zero x)
      (fun a ↦ (hZa_cd i a).differentiable one_ne_zero x) i).symm
  let t1 : E → ℝ := fun x ↦ V x ⬝ᵥ (P *ᵥ partialTime U x t)
  let divA : E → ℝ := fun x ↦ ∑ i : Fin k, fderiv ℝ (φA i) x (EuclideanSpace.single i 1)
  let divD : E → ℝ := fun x ↦ ∑ i : Fin k, fderiv ℝ (φD i) x (EuclideanSpace.single i 1)
  let diss : E → ℝ := fun x ↦ ∑ i : Fin k, partialSpace V i x ⬝ᵥ Z i x
  let rhs : E → ℝ := fun x ↦
    (∑ i : Fin k, (partialSpace V i x ⬝ᵥ W i x - V x ⬝ᵥ ((A i (V x))ᵀ *ᵥ partialSpace V i x))) -
      V x ⬝ᵥ (C (V x) *ᵥ V x)
  have hpt : ∀ x : E, U (x, t) ⬝ᵥ ibvpResidual P A C ε D U x t =
      t1 x + divA x - ε * divD x + ε * diss x - rhs x := by
    intro x
    change V x ⬝ᵥ ibvpResidual P A C ε D U x t = _
    simp only [ibvpResidual_def, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_sum]
    have hsumA : (∑ i : Fin k, V x ⬝ᵥ partialSpace (W i) i x) =
        divA x - ∑ i : Fin k, partialSpace V i x ⬝ᵥ W i x := by
      simp only [hprodA, Finset.sum_sub_distrib, divA]
    have hsumD : (∑ i : Fin k, V x ⬝ᵥ partialSpace (Z i) i x) = divD x - diss x := by
      simp only [hprodD, Finset.sum_sub_distrib, divD, diss]
    change t1 x + (∑ i : Fin k, V x ⬝ᵥ partialSpace (W i) i x) +
        (∑ i : Fin k, V x ⬝ᵥ ((A i (V x))ᵀ *ᵥ partialSpace V i x)) +
        V x ⬝ᵥ (C (V x) *ᵥ V x) -
        ε * (∑ i : Fin k, V x ⬝ᵥ partialSpace (Z i) i x) = _
    rw [hsumA, hsumD]; dsimp only [rhs]; rw [Finset.sum_sub_distrib]; ring
  have ht1_cont : Continuous t1 := by
    change Continuous (fun x : E ↦ ∑ a : ι, V x a * ∑ b : ι, P a b * partialTime U x t b)
    have hUt : Continuous (fun x : E ↦ partialTime U x t) :=
      (continuous_partialTime hU).comp hslice.continuous
    exact continuous_finsetSum _ fun a _ ↦
      (hVa_cd a).continuous.mul (continuous_finsetSum _ fun b _ ↦
        continuous_const.mul ((continuous_apply b).comp hUt))
  have hdivA_cont : Continuous divA := continuous_finsetSum _ fun i _ ↦
    ((hφA_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdivD_cont : Continuous divD := continuous_finsetSum _ fun i _ ↦
    ((hφD_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiss_cont : Continuous diss := continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun a _ ↦
      (contDiff_partialSpace_coord hVa_cd i a).mul (hZa_cd i a).continuous
  have hrhs_cont : Continuous rhs := by
    refine (continuous_finsetSum _ fun i _ ↦ ?_).sub ?_
    · refine (continuous_finsetSum _ fun a _ ↦
        (contDiff_partialSpace_coord hVa_cd i a).mul (hWa_cd i a).continuous).sub ?_
      exact continuous_finsetSum _ fun a _ ↦ (hVa_cd a).continuous.mul
        (continuous_finsetSum _ fun b _ ↦
          (((continuous_apply a).comp ((continuous_apply b).comp (hA i).continuous)).comp
            hV_cd.continuous).mul (contDiff_partialSpace_coord hVa_cd i b))
    · exact continuous_finsetSum _ fun a _ ↦ (hVa_cd a).continuous.mul
        (continuous_finsetSum _ fun b _ ↦
          (((continuous_apply b).comp ((continuous_apply a).comp hC)).comp
            hV_cd.continuous).mul (hVa_cd b).continuous)
  have hsplit : ∫ x in Ω, U (x, t) ⬝ᵥ ibvpResidual P A C ε D U x t =
      (∫ x in Ω, t1 x) + (∫ x in Ω, divA x) - ε * (∫ x in Ω, divD x) +
        ε * (∫ x in Ω, diss x) - (∫ x in Ω, rhs x) := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ hpt x]
    exact setIntegral_five_terms ε (intOf ht1_cont) (intOf hdivA_cont) (intOf hdivD_cont)
      (intOf hdiss_cont) (intOf hrhs_cont)
  have hbdyA_eq : (fun y : E ↦ ∑ i : Fin k, ν y i * φA i y) =
      fun y ↦ V y ⬝ᵥ (normalFluxMatrix (ν y) (fun i ↦ A i (V y)) *ᵥ V y) := by
    ext y; rw [normalFluxMatrix_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [φA, W, dotProduct_smul, smul_eq_mul]
  have hbdyD_eq : (fun y : E ↦ ∑ i : Fin k, ν y i * φD i y) =
      fun y ↦ V y ⬝ᵥ normalViscousFlux (ν y) (fun i ↦ Z i y) := by
    ext y; rw [normalViscousFlux_def, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [φD, dotProduct_smul, smul_eq_mul]
  have hint_bdyA : IntegrableOn
      (fun y : E ↦ V y ⬝ᵥ (normalFluxMatrix (ν y) (fun i ↦ A i (V y)) *ᵥ V y)) rb μHE[k - 1] := by
    rw [← hbdyA_eq]
    exact integrable_finsetSum _ fun i _ ↦
      integrableOn_reducedBoundary_outerNormal_mul hΩ i (hφA_cd i).continuous
  have hint_bdyD : IntegrableOn
      (fun y : E ↦ V y ⬝ᵥ normalViscousFlux (ν y) (fun i ↦ Z i y)) rb μHE[k - 1] := by
    rw [← hbdyD_eq]
    exact integrable_finsetSum _ fun i _ ↦
      integrableOn_reducedBoundary_outerNormal_mul hΩ i (hφD_cd i).continuous
  have hA_bdy : ∫ x in Ω, divA x =
      ∫ y in rb, V y ⬝ᵥ (normalFluxMatrix (ν y) (fun i ↦ A i (V y)) *ᵥ V y) ∂μHE[k - 1] := by
    rw [show divA = fun x ↦ ∑ i : Fin k, fderiv ℝ (φA i) x (EuclideanSpace.single i 1) from rfl,
      integral_sum_fderiv_single_eq_reducedBoundary hΩ hφA_cd]
    exact congrArg (fun g ↦ ∫ y in rb, g y ∂μHE[k - 1]) hbdyA_eq
  have hD_bdy : ∫ x in Ω, divD x =
      ∫ y in rb, V y ⬝ᵥ normalViscousFlux (ν y) (fun i ↦ Z i y) ∂μHE[k - 1] := by
    rw [show divD = fun x ↦ ∑ i : Fin k, fderiv ℝ (φD i) x (EuclideanSpace.single i 1) from rfl,
      integral_sum_fderiv_single_eq_reducedBoundary hΩ hφD_cd]
    exact congrArg (fun g ↦ ∫ y in rb, g y ∂μHE[k - 1]) hbdyD_eq
  have ht1_eq : ∫ x in Ω, t1 x =
      (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t :=
    (deriv_half_energyNormSq hΩ hP hU t).symm
  rw [hsplit, rearrange_energy_balance, ht1_eq, hA_bdy, hD_bdy,
    ← integral_const_mul ε (fun y ↦ V y ⬝ᵥ normalViscousFlux (ν y) (fun i ↦ Z i y)),
    ← integral_sub hint_bdyA (hint_bdyD.const_mul ε)]

/-- **Continuous Gauss–Green energy-rate identity for nonlinear IBVPs.**
If $U$ satisfies `PDE.ibvpResidual P A C ε D U x t = 0` at every $x \in \Omega$, then the sum of
$\frac{1}{2}\frac{d}{dt}\|U\|_P^2$, the viscous volume dissipation, and the reduced-boundary flux
integral equals the skew-symmetric volume remainder. -/
theorem energy_rate_eq_volume_rhs {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C)
    (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t = 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t +
      ε * (∫ x in Ω, ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t)) +
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        (U (y, t) ⬝ᵥ
          (normalFluxMatrix
            (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
            (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
          ε * (U (y, t) ⬝ᵥ
            normalViscousFlux
              (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
              (fun i ↦ D i (y, t)))) ∂μHE[k - 1] =
      ∫ x in Ω,
        ((∑ i : Fin k,
            (partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ (A i (U (x, t)) *ᵥ U (x, t)) -
              U (x, t) ⬝ᵥ ((A i (U (x, t)))ᵀ *ᵥ partialSpace (fun y ↦ U (y, t)) i x))) -
          U (x, t) ⬝ᵥ (C (U (x, t)) *ᵥ U (x, t))) := by
  have hzero : ∫ x in Ω, U (x, t) ⬝ᵥ ibvpResidual P A C ε D U x t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpde x hx, dotProduct_zero]
  have hbal := integral_dotProduct_ibvpResidual ε hΩ hP hA hC hD hU t
  rw [hzero] at hbal
  exact sub_eq_zero.mp hbal.symm

/-- **Boundary-determined energy rate under skew-symmetric lower-order coupling $C + C^T = 0$.**
When `PDE.ibvpResidual P A C ε D U x t = 0` and $C(U(x, t)) + C(U(x, t))^T = 0$ on $\Omega$, all
nonlinear volume remainder terms cancel identically, so the energy rate plus viscous dissipation
and surface flux vanishes. -/
theorem energy_rate_of_add_transpose_eq_zero {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C)
    (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t = 0)
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t +
      ε * (∫ x in Ω, ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t)) +
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        (U (y, t) ⬝ᵥ
          (normalFluxMatrix
            (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
            (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
          ε * (U (y, t) ⬝ᵥ
            normalViscousFlux
              (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
              (fun i ↦ D i (y, t)))) ∂μHE[k - 1] = 0 := by
  rw [energy_rate_eq_volume_rhs hΩ hP hA hC hD hU hpde]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  simp only [dotProduct_mulVec_sub_transpose_mulVec, Finset.sum_const_zero,
    dotProduct_mulVec_eq_zero_of_add_transpose_eq_zero (hC_skew x hx), sub_zero]

/-- **Dissipative energy-rate upper bound.**
When $\varepsilon \ge 0$ and the viscous pairing $\sum_{i=1}^k U_{x_i}^T D_i$ is pointwise
nonnegative on $\Omega$, $\frac{1}{2}\frac{d}{dt}\|U\|_P^2$ is bounded above by the negated
reduced-boundary flux integral. -/
theorem half_deriv_energyNormSq_le_neg_boundary {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C)
    (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t = 0)
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0)
    (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t)) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤
      -∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        (U (y, t) ⬝ᵥ
          (normalFluxMatrix
            (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
            (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
          ε * (U (y, t) ⬝ᵥ
            normalViscousFlux
              (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
              (fun i ↦ D i (y, t)))) ∂μHE[k - 1] :=
  le_neg_of_add_add_eq_zero (energy_rate_of_add_transpose_eq_zero hΩ hP hA hC hD hU hpde hC_skew)
    (mul_nonneg hε (setIntegral_nonneg hΩ.isOpen.measurableSet hD_diss))

/-- **Weakly lifted IBVP energy-rate identity.**
If $U$ satisfies the lifted governing equation `PDE.ibvpResidual P A C ε D U x t + L x = 0` on
$\Omega$ for a lifting term $L$ whose volume pairing against $U(\cdot, t)$ equals
`PDE.boundaryLiftFunctional Ω ψ (fun x ↦ U (x, t))` for a continuous surface penalty $\psi$, and
$C(U(x, t)) + C(U(x, t))^T = 0$ on $\Omega$, then the reduced-boundary energy-rate integral is
augmented pointwise by $+ U(y, t)^T \psi(y)$. -/
theorem lifted_energy_rate_of_add_transpose_eq_zero {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {L ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C)
    (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U) (hψ : Continuous ψ)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = boundaryLiftFunctional Ω ψ (fun x ↦ U (x, t)))
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t +
      ε * (∫ x in Ω, ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t)) +
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        (U (y, t) ⬝ᵥ
          (normalFluxMatrix
            (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
            (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
          ε * (U (y, t) ⬝ᵥ
            normalViscousFlux
              (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
              (fun i ↦ D i (y, t))) +
          U (y, t) ⬝ᵥ ψ y) ∂μHE[k - 1] = 0 := by
  let E := EuclideanSpace ℝ (Fin k)
  let rb := TauCeti.reducedBoundary volume (⊤ : Opens E) Ω
  let ν := TauCeti.outerNormal volume (⊤ : Opens E) Ω
  have hres : ∫ x in Ω, U (x, t) ⬝ᵥ ibvpResidual P A C ε D U x t =
      -boundaryLiftFunctional Ω ψ (fun x ↦ U (x, t)) := by
    have hcongr : EqOn (fun x : E ↦ U (x, t) ⬝ᵥ ibvpResidual P A C ε D U x t)
        (fun x : E ↦ -(U (x, t) ⬝ᵥ L x)) Ω := fun x hx ↦ by
      have h0 : U (x, t) ⬝ᵥ ibvpResidual P A C ε D U x t + U (x, t) ⬝ᵥ L x = 0 := by
        rw [← dotProduct_add, hpde x hx, dotProduct_zero]
      exact eq_neg_of_add_eq_zero_left h0
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hcongr, integral_neg, hL]
  have hvol_zero : ∫ x in Ω,
      ((∑ i : Fin k,
          (partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ (A i (U (x, t)) *ᵥ U (x, t)) -
            U (x, t) ⬝ᵥ ((A i (U (x, t)))ᵀ *ᵥ partialSpace (fun y ↦ U (y, t)) i x))) -
        U (x, t) ⬝ᵥ (C (U (x, t)) *ᵥ U (x, t))) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp only [dotProduct_mulVec_sub_transpose_mulVec, Finset.sum_const_zero,
        dotProduct_mulVec_eq_zero_of_add_transpose_eq_zero (hC_skew x hx), sub_zero]
  have hbal := integral_dotProduct_ibvpResidual ε hΩ hP hA hC hD hU t
  rw [hres, hvol_zero, sub_zero] at hbal
  let V : E → (ι → ℝ) := fun y ↦ U (y, t)
  have hslice : ContDiff ℝ 1 (fun y : E ↦ (y, t)) := contDiff_id.prodMk contDiff_const
  have hV_cd : ContDiff ℝ 1 V := hU.comp hslice
  have hVa_cd : ∀ a : ι, ContDiff ℝ 1 (fun y ↦ V y a) := fun a ↦ contDiff_coord hV_cd a
  have hφA_cont : ∀ i, Continuous (fun y : E ↦ V y ⬝ᵥ (A i (V y) *ᵥ V y)) := fun i ↦
    continuous_finsetSum _ fun a _ ↦ (hVa_cd a).continuous.mul
      (continuous_finsetSum _ fun b _ ↦
        (((matrixEntryCLM a b).continuous.comp ((hA i).continuous.comp hV_cd.continuous))).mul
          (hVa_cd b).continuous)
  have hφD_cont : ∀ i, Continuous (fun y : E ↦ V y ⬝ᵥ D i (y, t)) := fun i ↦
    continuous_finsetSum _ fun a _ ↦ (hVa_cd a).continuous.mul
      ((continuous_apply a).comp ((hD i).continuous.comp hslice.continuous))
  have hint_bdyA : IntegrableOn
      (fun y : E ↦ V y ⬝ᵥ (normalFluxMatrix (ν y) (fun i ↦ A i (V y)) *ᵥ V y)) rb μHE[k - 1] := by
    have heq : (fun y : E ↦ V y ⬝ᵥ (normalFluxMatrix (ν y) (fun i ↦ A i (V y)) *ᵥ V y)) =
        fun y ↦ ∑ i : Fin k, ν y i * (V y ⬝ᵥ (A i (V y) *ᵥ V y)) := by
      ext y; rw [normalFluxMatrix_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [dotProduct_smul, smul_eq_mul]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦
      integrableOn_reducedBoundary_outerNormal_mul hΩ i (hφA_cont i)
  have hint_bdyD : IntegrableOn
      (fun y : E ↦ V y ⬝ᵥ normalViscousFlux (ν y) (fun i ↦ D i (y, t))) rb μHE[k - 1] := by
    have heq : (fun y : E ↦ V y ⬝ᵥ normalViscousFlux (ν y) (fun i ↦ D i (y, t))) =
        fun y ↦ ∑ i : Fin k, ν y i * (V y ⬝ᵥ D i (y, t)) := by
      ext y; rw [normalViscousFlux_def, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [dotProduct_smul, smul_eq_mul]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦
      integrableOn_reducedBoundary_outerNormal_mul hΩ i (hφD_cont i)
  have hint_bdy : IntegrableOn
      (fun y : E ↦ V y ⬝ᵥ (normalFluxMatrix (ν y) (fun i ↦ A i (V y)) *ᵥ V y) -
        ε * (V y ⬝ᵥ normalViscousFlux (ν y) (fun i ↦ D i (y, t)))) rb μHE[k - 1] :=
    hint_bdyA.sub (hint_bdyD.const_mul ε)
  have hint_lift : IntegrableOn (fun y : E ↦ V y ⬝ᵥ ψ y) rb μHE[k - 1] :=
    integrableOn_reducedBoundary_of_continuous hΩ
      (continuous_finsetSum _ fun a _ ↦
        (hVa_cd a).continuous.mul ((continuous_apply a).comp hψ))
  change (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t +
      ε * (∫ x in Ω, ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t)) +
      ∫ y in rb,
        ((V y ⬝ᵥ (normalFluxMatrix (ν y) (fun i ↦ A i (V y)) *ᵥ V y) -
            ε * (V y ⬝ᵥ normalViscousFlux (ν y) (fun i ↦ D i (y, t)))) +
          V y ⬝ᵥ ψ y) ∂μHE[k - 1] = 0
  rw [integral_add hint_bdy hint_lift, ← boundaryLiftFunctional_def]
  exact add_comb_eq_zero hbal

end EnergyRates

end PDE

end Papers.arxiv_2503_05883
