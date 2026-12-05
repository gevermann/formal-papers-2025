module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Kobaisi, Dmitry Ammosov,
   Yalchin Efendiev, Wing Tat Leung, Buzheng Shan, "Dynamic nonlinear multicontinuum
   homogenization of systems with intrinsically evolving microstructure", arXiv:2511.11874,
   https://arxiv.org/abs/2511.11874. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.Divergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Dynamic Concentration-Defined Continua, Fine-Scale Darcy–Transport, and RVE Macroscopic Variables

This module formalizes under standard Lean axioms the foundational spatial, differential, and
measure-theoretic structures of `arXiv:2511.11874`:

1. **Multicontinuum expansions and multiscale projection linearization**: spatial and temporal
   first-order multicontinuum expansions, first-order macroscopic Taylor polynomials, projected
   average and gradient basis functions $\phi_i = \Pi^{\mathrm{MS}}(\psi_i)$ and
   $\phi_i^m = \Pi^{\mathrm{MS}}(\psi_i (\cdot_m - x_{0,m}))$, exact linearity of the projected
   linearized expansion, and little-$o$ Fréchet remainder bounds.
2. **Fine-scale nonlinear coupled Darcy–transport system**: gravitational unit vector $e_1$,
   nonlinear Darcy velocity $v = -\lambda(c, x)(\nabla p - c e_1)$, classical primal Darcy flow,
   conservative and advective transport, the coupled Darcy–transport system, the divergence product
   rule $\mathrm{div}(\varphi w) = \varphi\,\mathrm{div}\,w + \langle w, \nabla \varphi \rangle$,
   solenoidal transport equivalence, a global smooth 2D traveling gravity-fingering witness, and
   discontinuous step-function negative witnesses rejecting totalized-derivative false positives.
3. **Dynamic concentration-defined continua**: continuum indicator functions $\psi_k =
   \mathbf{1}_{I_k}$, monotone threshold intervals $I_k = [c_k, c_{k+1})$ partitioning $[c_0, c_N)$,
   and dual- and triple-continuum decompositions of $[0, 1]$ with benchmark initial values.
4. **RVE macroscopic variables and piecewise-constant concentration basis**: continuum volumes,
   scaling factors $\chi_i$, macroscopic pressures $P_i$, unnormalized and normalized macroscopic
   concentrations $C_i$ and $\bar{C}_i$, piecewise-constant basis functions $\phi_i^c = \chi_i
   \psi_i(c)$, biorthogonality, range preservation $\bar{C}_i \in [a, b]$, mass additivity,
   Euclidean box volumes, and the coarse-block witness $C_0 = 27/10 > 1$ vs. $\bar{C}_0 = 1$.

## Main declarations

* `Papers.arxiv_2511_11874.multicontinuumExpansion`,
  `Papers.arxiv_2511_11874.firstOrderMacroTaylor`,
  `Papers.arxiv_2511_11874.msProjectedAvgBasis`, `Papers.arxiv_2511_11874.msProjectedGradBasis`,
  `Papers.arxiv_2511_11874.msProjection_linearized_eq`,
  `Papers.arxiv_2511_11874.msProjection_linearized_gradient_eq`.
* `Papers.arxiv_2511_11874.gravityUnitVec`, `Papers.arxiv_2511_11874.darcyVelocity`,
  `Papers.arxiv_2511_11874.IsPrimalDarcyFlowOn`,
  `Papers.arxiv_2511_11874.IsConservativeTransportOn`,
  `Papers.arxiv_2511_11874.IsAdvectiveTransportOn`,
  `Papers.arxiv_2511_11874.IsFineScaleCoupledSystemOn`,
  `Papers.arxiv_2511_11874.pointwiseDiv_smul_vec`,
  `Papers.arxiv_2511_11874.isConservativeTransportOn_iff_isAdvectiveTransportOn_of_divFree`.
* `Papers.arxiv_2511_11874.continuumIndicator`,
  `Papers.arxiv_2511_11874.thresholdContinuumIntervals`,
  `Papers.arxiv_2511_11874.dualContinuumIntervals`,
  `Papers.arxiv_2511_11874.tripleContinuumIntervals`.
* `Papers.arxiv_2511_11874.continuumVolume`, `Papers.arxiv_2511_11874.continuumScaleFactor`,
  `Papers.arxiv_2511_11874.macroscopicPressure`,
  `Papers.arxiv_2511_11874.macroscopicConcentration`,
  `Papers.arxiv_2511_11874.normalizedMacroscopicConcentration`,
  `Papers.arxiv_2511_11874.piecewiseConstConcBasis`,
  `Papers.arxiv_2511_11874.coarseBlockZero_dualContinuum_concentration_witness`.

## Source correspondence

* `paper6.tex`, lines 98–130:
  `multicontinuumExpansion`, `multicontinuumExpansionTime`, `firstOrderMacroTaylor`,
  `msProjectedAvgBasis`, `msProjectedGradBasis`, `msProjection_linearized_eq`,
  `msProjection_linearized_gradient_eq`, `isLittleO_sum_mul_sub_firstOrderMacroTaylor`.
* `paper6.tex`, lines 138–145, 474–480, and 657–663:
  `gravityUnitVec`, `darcyVelocity`, `IsPrimalDarcyFlowOn`, `IsConservativeTransportOn`,
  `IsAdvectiveTransportOn`, `IsFineScaleCoupledSystemOn`, `pointwiseDiv_smul_vec`,
  `isConservativeTransportOn_iff_isAdvectiveTransportOn_of_divFree`, and planar PDE witnesses.
* `paper6.tex`, lines 162–169, 257, 634, and 791:
  `continuumIndicator`, `thresholdContinuumIntervals`, `dualContinuumIntervals`,
  `tripleContinuumIntervals`, disjointness, partition-of-unity, and initial concentration lemmas.
* `paper6.tex`, lines 257–272, 335–344, 465, 616–636, and 720–724:
  `continuumVolume`, `continuumScaleFactor`, `macroscopicPressure`, `macroscopicConcentration`,
  `normalizedMacroscopicConcentration`, `piecewiseConstConcBasis`, `euclideanBox`, `planarRect`,
  `coarseBlockZero`, and `coarseBlockZero_dualContinuum_concentration_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function InnerProductSpace MeasureTheory Set
open scoped Asymptotics ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### Multicontinuum expansion and multiscale projection motivation -/

section MulticontinuumExpansion

variable {d N : ℕ}

/-- Spatial first-order multicontinuum expansion
$\sum_{i=1}^N \phi_i(x) U_i(x) + \sum_{i=1}^N \sum_{m=1}^d \phi_i^m(x) \partial_{x_m} U_i(x)$. -/
def multicontinuumExpansion (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φGrad : Fin N → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, φ i x * U i x + ∑ i, ∑ m, φGrad i m x * TauCeti.PDE.coordPartial (U i) m x

/-- Pointwise evaluation formula for `multicontinuumExpansion`. -/
@[simp, grind =]
theorem multicontinuumExpansion_apply (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φGrad : Fin N → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multicontinuumExpansion φ φGrad U x =
      ∑ i, φ i x * U i x + ∑ i, ∑ m, φGrad i m x * TauCeti.PDE.coordPartial (U i) m x := rfl

/-- Definitional alias for `multicontinuumExpansion_apply`. -/
alias multicontinuumExpansion_def := multicontinuumExpansion_apply

/-- Time-dependent first-order multicontinuum expansion evaluated at $(x, t)$. -/
def multicontinuumExpansionTime (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φGrad : Fin N → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  multicontinuumExpansion φ φGrad (fun i y ↦ u i y t) x

/-- Definitional relation expressing `multicontinuumExpansionTime` via `multicontinuumExpansion`. -/
theorem multicontinuumExpansionTime_def (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φGrad : Fin N → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    multicontinuumExpansionTime φ φGrad u x t =
      multicontinuumExpansion φ φGrad (fun i y ↦ u i y t) x := rfl

/-- Pointwise evaluation formula for `multicontinuumExpansionTime`. -/
@[simp, grind =]
theorem multicontinuumExpansionTime_apply (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φGrad : Fin N → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    multicontinuumExpansionTime φ φGrad u x t =
      ∑ i, φ i x * u i x t +
        ∑ i, ∑ m, φGrad i m x * TauCeti.PDE.coordPartial (fun y ↦ u i y t) m x := rfl

/-- Zeroth-order reduction of `multicontinuumExpansion` when all gradient basis functions vanish. -/
theorem multicontinuumExpansion_zero_grad (φ U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    multicontinuumExpansion φ 0 U x = ∑ i, φ i x * U i x := by simp

/-- Reduction of `multicontinuumExpansion` when each macroscopic field $U_i$ is constant. -/
theorem multicontinuumExpansion_const (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φGrad : Fin N → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multicontinuumExpansion φ φGrad (fun i _ ↦ c i) x = ∑ i, φ i x * c i := by simp

/-- First-order affine Taylor approximation $u(x_0) + \langle x - x_0, \nabla u(x_0) \rangle$ of a
macroscopic scalar field $u : \mathbb{R}^d \to \mathbb{R}$ around $x_0$. -/
def firstOrderMacroTaylor (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u x₀ + ⟪x - x₀, gradient u x₀⟫_ℝ

/-- Pointwise evaluation formula for `firstOrderMacroTaylor`. -/
@[simp, grind =]
theorem firstOrderMacroTaylor_apply (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    firstOrderMacroTaylor u x₀ x = u x₀ + ⟪x - x₀, gradient u x₀⟫_ℝ := rfl

/-- Definitional alias for `firstOrderMacroTaylor_apply`. -/
alias firstOrderMacroTaylor_def := firstOrderMacroTaylor_apply

/-- Coordinate expansion of `firstOrderMacroTaylor` via `TauCeti.PDE.coordPartial`:
$u(x_0) + \langle x - x_0, \nabla u(x_0) \rangle =
u(x_0) + \sum_{m=1}^d (x_m - x_{0,m}) \partial_{x_m} u(x_0)$. -/
theorem firstOrderMacroTaylor_eq_sum_coordPartial (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    firstOrderMacroTaylor u x₀ x =
      u x₀ + ∑ m : Fin d, (x m - x₀ m) * TauCeti.PDE.coordPartial u m x₀ := by
  rw [firstOrderMacroTaylor_def, EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  simp only [star_trivial, dotProduct, PiLp.sub_apply, TauCeti.PDE.gradient_apply_eq_coordPartial]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- First-order Taylor remainder bound $u(x) - \mathrm{firstOrderMacroTaylor}\;u\;x_0\;x =
o(x - x_0)$ when $u$ is Fréchet differentiable at $x_0$. -/
theorem isLittleO_sub_firstOrderMacroTaylor {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x₀) :
    (fun x ↦ u x - firstOrderMacroTaylor u x₀ x) =o[𝓝 x₀] (fun x ↦ x - x₀) := by
  refine (hasGradientAt_iff_isLittleO.mp hu.hasGradientAt).congr'
    (Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [firstOrderMacroTaylor_def, real_inner_comm]
  ring

/-- Multiscale-projected average basis function $\phi_i = \Pi^{\mathrm{MS}}(\psi_i)$. -/
def msProjectedAvgBasis
    (proj : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (ψ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  proj (fun x ↦ ψ i x)

/-- Definitional formula for `msProjectedAvgBasis`. -/
theorem msProjectedAvgBasis_def
    (proj : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (ψ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    msProjectedAvgBasis proj ψ i = proj (fun x ↦ ψ i x) := rfl

/-- Pointwise evaluation formula for `msProjectedAvgBasis`. -/
@[simp, grind =]
theorem msProjectedAvgBasis_apply
    (proj : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (ψ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) (y : EuclideanSpace ℝ (Fin d)) :
    msProjectedAvgBasis proj ψ i y = proj (fun x ↦ ψ i x) y := rfl

/-- Multiscale-projected gradient basis function
$\phi_i^m = \Pi^{\mathrm{MS}}(x \mapsto \psi_i(x)(x_m - x_{0,m}))$ centered at $x_0$. -/
def msProjectedGradBasis
    (proj : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (ψ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (i : Fin N) (m : Fin d) : EuclideanSpace ℝ (Fin d) → ℝ :=
  proj (fun x ↦ ψ i x * (x m - x₀ m))

/-- Definitional formula for `msProjectedGradBasis`. -/
theorem msProjectedGradBasis_def
    (proj : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (ψ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (i : Fin N) (m : Fin d) :
    msProjectedGradBasis proj ψ x₀ i m = proj (fun x ↦ ψ i x * (x m - x₀ m)) := rfl

/-- Pointwise evaluation formula for `msProjectedGradBasis`. -/
@[simp, grind =]
theorem msProjectedGradBasis_apply
    (proj : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (ψ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (i : Fin N) (m : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    msProjectedGradBasis proj ψ x₀ i m y = proj (fun x ↦ ψ i x * (x m - x₀ m)) y := rfl

/-- **Multiscale projection of a locally linearized multicontinuum field** (coordinate-partial
form). Applying a linear projection `proj` on scalar fields over $\mathbb{R}^d$ to
$\sum_i \psi_i(x)\bigl(U_i(x_0) + \sum_m (x_m - x_{0,m}) \partial_{x_m} U_i(x_0)\bigr)$ yields
$\sum_i \phi_i(y) U_i(x_0) + \sum_{i,m} \phi_i^m(y) \partial_{x_m} U_i(x_0)$. -/
theorem msProjection_linearized_eq
    (proj : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (ψ U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ y : EuclideanSpace ℝ (Fin d)) :
    proj (fun x ↦ ∑ i, ψ i x *
        (U i x₀ + ∑ m, (x m - x₀ m) * TauCeti.PDE.coordPartial (U i) m x₀)) y =
      ∑ i, msProjectedAvgBasis proj ψ i y * U i x₀ +
        ∑ i, ∑ m, msProjectedGradBasis proj ψ x₀ i m y * TauCeti.PDE.coordPartial (U i) m x₀ := by
  have hdecomp :
      (fun x ↦ ∑ i, ψ i x *
          (U i x₀ + ∑ m, (x m - x₀ m) * TauCeti.PDE.coordPartial (U i) m x₀)) =
        (∑ i : Fin N, U i x₀ • (fun x : EuclideanSpace ℝ (Fin d) ↦ ψ i x)) +
          ∑ i : Fin N, ∑ m : Fin d, TauCeti.PDE.coordPartial (U i) m x₀ •
            (fun x : EuclideanSpace ℝ (Fin d) ↦ ψ i x * (x m - x₀ m)) := by
    ext x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hdecomp, map_add, map_sum, map_sum]
  simp only [Pi.add_apply, Finset.sum_apply, map_sum, map_smul, Pi.smul_apply, smul_eq_mul,
    msProjectedAvgBasis_apply, msProjectedGradBasis_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- **First-order multicontinuum Taylor remainder bound.** If each $U_i$ is Fréchet differentiable
at $x_0$ and each $\psi_i$ is locally bounded at $x_0$, then $\sum_i \psi_i(x) U_i(x) -
\sum_i \psi_i(x)\,\mathrm{firstOrderMacroTaylor}\;(U_i)\;x_0\;x = o(x - x_0)$ as $x \to x_0$. -/
theorem isLittleO_sum_mul_sub_firstOrderMacroTaylor
    {ψ U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ i, Filter.IsBoundedUnder (· ≤ ·) (𝓝 x₀) (fun x ↦ ‖ψ i x‖))
    (hU : ∀ i, DifferentiableAt ℝ (U i) x₀) :
    (fun x ↦ ∑ i, ψ i x * U i x - ∑ i, ψ i x * firstOrderMacroTaylor (U i) x₀ x) =o[𝓝 x₀]
      (fun x ↦ x - x₀) := by
  rw [← Asymptotics.isLittleO_norm_right]
  have hterm : ∀ i : Fin N,
      (fun x ↦ ψ i x * (U i x - firstOrderMacroTaylor (U i) x₀ x)) =o[𝓝 x₀]
        (fun x ↦ ‖x - x₀‖) := fun i ↦ by
    have hO : (ψ i) =O[𝓝 x₀] (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
      Filter.IsBoundedUnder.isBigO_one (F := ℝ) (hψ i)
    simpa only [one_mul] using
      hO.mul_isLittleO (isLittleO_sub_firstOrderMacroTaylor (hU i)).norm_right
  refine (Asymptotics.IsLittleO.fun_sum (s := Finset.univ) fun i _ ↦ hterm i).congr'
    (Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _

/-- **Multiscale projection of a locally linearized multicontinuum field** (gradient form with
Fréchet differentiability remainder). When each $U_i$ is Fréchet differentiable at $x_0$, the
projection of $\sum_i \psi_i(x)\,\mathrm{firstOrderMacroTaylor}\;(U_i)\;x_0\;x$ equals both the
gradient inner-product expansion and the coordinate-partial expansion, while each Taylor remainder
$U_i(x) - \mathrm{firstOrderMacroTaylor}\;(U_i)\;x_0\;x$ is $o(x - x_0)$. -/
theorem msProjection_linearized_gradient_eq
    (proj : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (ψ U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hU : ∀ i, DifferentiableAt ℝ (U i) x₀)
    (y : EuclideanSpace ℝ (Fin d)) :
    proj (fun x ↦ ∑ i, ψ i x * firstOrderMacroTaylor (U i) x₀ x) y =
      ∑ i, msProjectedAvgBasis proj ψ i y * U i x₀ +
        ∑ i, ⟪WithLp.toLp 2 (fun m ↦ msProjectedGradBasis proj ψ x₀ i m y),
          gradient (U i) x₀⟫_ℝ ∧
    proj (fun x ↦ ∑ i, ψ i x * firstOrderMacroTaylor (U i) x₀ x) y =
      ∑ i, msProjectedAvgBasis proj ψ i y * U i x₀ +
        ∑ i, ∑ m, msProjectedGradBasis proj ψ x₀ i m y * TauCeti.PDE.coordPartial (U i) m x₀ ∧
    ∀ i, (fun x ↦ U i x - firstOrderMacroTaylor (U i) x₀ x) =o[𝓝 x₀] (fun x ↦ x - x₀) := by
  have hlin : (fun x ↦ ∑ i, ψ i x * firstOrderMacroTaylor (U i) x₀ x) =
      fun x ↦ ∑ i, ψ i x *
        (U i x₀ + ∑ m, (x m - x₀ m) * TauCeti.PDE.coordPartial (U i) m x₀) := by
    ext x; exact Finset.sum_congr rfl fun i _ ↦ by rw [firstOrderMacroTaylor_eq_sum_coordPartial]
  rw [hlin, msProjection_linearized_eq]
  refine ⟨congrArg (∑ i, msProjectedAvgBasis proj ψ i y * U i x₀ + ·) ?_, rfl,
    fun i ↦ isLittleO_sub_firstOrderMacroTaylor (hU i)⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, TauCeti.PDE.gradient_apply_eq_coordPartial]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

end MulticontinuumExpansion

/-! ### Fine-scale nonlinear coupled Darcy–transport system -/

section FineScaleDarcyTransport

private lemma inner_single_one_left {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ = v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Pi.single_apply]

/-- First standard basis vector $e_1 = (1, 0, \ldots, 0) \in \mathbb{R}^d$ representing the
gravitational direction when $d \ge 1$. -/
def gravityUnitVec (d : ℕ) [NeZero d] : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single 0 1

/-- Definitional formula for `gravityUnitVec`. -/
theorem gravityUnitVec_def (d : ℕ) [NeZero d] :
    gravityUnitVec d = EuclideanSpace.single 0 1 := rfl

/-- Coordinate evaluation of `gravityUnitVec`: $(e_1)_i = 1$ if $i = 0$ and $0$ otherwise. -/
@[simp, grind =]
theorem gravityUnitVec_apply (d : ℕ) [NeZero d] (i : Fin d) :
    gravityUnitVec d i = if i = 0 then 1 else 0 := by
  simp [gravityUnitVec_def, PiLp.single_apply]

/-- The gravitational unit vector $e_1 \in \mathbb{R}^d$ has Euclidean norm $1$. -/
@[simp, grind =]
theorem norm_gravityUnitVec (d : ℕ) [NeZero d] : ‖gravityUnitVec d‖ = 1 := by
  simp [gravityUnitVec_def]

/-- Inner product with `gravityUnitVec` on the left extracts the $0$-th coordinate. -/
@[simp, grind =]
theorem inner_gravityUnitVec_left {d : ℕ} [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    ⟪gravityUnitVec d, v⟫_ℝ = v 0 :=
  inner_single_one_left 0 v

/-- Inner product with `gravityUnitVec` on the right extracts the $0$-th coordinate. -/
@[simp, grind =]
theorem inner_gravityUnitVec_right {d : ℕ} [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, gravityUnitVec d⟫_ℝ = v 0 := by
  rw [real_inner_comm, inner_gravityUnitVec_left]

/-- Fine-scale nonlinear Darcy velocity $v(x) = -\lambda(c(x), x)\bigl(\nabla p(x) - c(x) e_1\bigr)$
driven by pressure gradient $\nabla p$, buoyancy $c e_1$, and mobility $\lambda(c, x)$. -/
def darcyVelocity {d : ℕ} [NeZero d] (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (c p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(mob (c x) x • (gradient p x - c x • gravityUnitVec d))

/-- Pointwise evaluation formula for `darcyVelocity`. -/
@[simp, grind =]
theorem darcyVelocity_apply {d : ℕ} [NeZero d] (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (c p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    darcyVelocity mob c p x =
      -(mob (c x) x • (gradient p x - c x • gravityUnitVec d)) := rfl

/-- Definitional alias for `darcyVelocity_apply`. -/
alias darcyVelocity_def := darcyVelocity_apply

/-- Coordinate formula $v_m(x) = -\lambda(c(x), x)(\partial_{x_m} p(x) - c(x)\,\delta_{m,0})$. -/
theorem darcyVelocity_apply_coord {d : ℕ} [NeZero d] (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (c p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    darcyVelocity mob c p x m =
      -mob (c x) x * (TauCeti.PDE.coordPartial p m x - if m = 0 then c x else 0) := by
  simp only [darcyVelocity_def, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    TauCeti.PDE.gradient_apply_eq_coordPartial, gravityUnitVec_apply, mul_ite, mul_one, mul_zero]
  ring

/-- Mixed constitutive law $\lambda(c(x), x)^{-1} v(x) + \nabla p(x) - c(x) e_1 = 0$ when
$\lambda(c(x), x) \neq 0$. -/
theorem inv_mob_smul_darcyVelocity_add_grad_sub {d : ℕ} [NeZero d]
    (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c p : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hmob : mob (c x) x ≠ 0) :
    (mob (c x) x)⁻¹ • darcyVelocity mob c p x + gradient p x - c x • gravityUnitVec d = 0 := by
  rw [darcyVelocity_def, smul_neg, smul_smul, inv_mul_cancel₀ hmob, one_smul]; abel

/-- Classical primal Darcy flow on $\Omega \subseteq \mathbb{R}^d$: $p$ and
$v = -\lambda(c, \cdot)(\nabla p - c e_1)$ are Fréchet differentiable on $\Omega$ and
$\mathrm{div}\,v = f$. -/
def IsPrimalDarcyFlowOn {d : ℕ} [NeZero d] (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f c p : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ (darcyVelocity mob c p) x ∧
    TauCeti.PDE.pointwiseDiv (darcyVelocity mob c p) x = f x

/-- Definitional formula for `IsPrimalDarcyFlowOn`. -/
theorem isPrimalDarcyFlowOn_def {d : ℕ} [NeZero d] (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f c p : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsPrimalDarcyFlowOn mob f c p Ω =
      (∀ x ∈ Ω, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ (darcyVelocity mob c p) x ∧
        TauCeti.PDE.pointwiseDiv (darcyVelocity mob c p) x = f x) := rfl

/-- Unfolding characterization of `IsPrimalDarcyFlowOn`. -/
@[simp, grind =]
theorem isPrimalDarcyFlowOn_iff {d : ℕ} [NeZero d]
    {mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {f c p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsPrimalDarcyFlowOn mob f c p Ω ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ (darcyVelocity mob c p) x ∧
        TauCeti.PDE.pointwiseDiv (darcyVelocity mob c p) x = f x := Iff.rfl

/-- Explicit negated-divergence equivalence
$-\mathrm{div}(\lambda(c, \cdot)(\nabla p - c e_1)) = f$ for `IsPrimalDarcyFlowOn`. -/
theorem isPrimalDarcyFlowOn_iff_neg_pointwiseDiv {d : ℕ} [NeZero d]
    {mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {f c p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsPrimalDarcyFlowOn mob f c p Ω ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ p x ∧
        DifferentiableAt ℝ
          (fun y ↦ mob (c y) y • (gradient p y - c y • gravityUnitVec d)) x ∧
        -TauCeti.PDE.pointwiseDiv
          (fun y ↦ mob (c y) y • (gradient p y - c y • gravityUnitVec d)) x = f x := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ mob (c y) y • (gradient p y - c y • gravityUnitVec d)
  have hvel : darcyVelocity mob c p = -F := rfl
  have hdiv_neg : ∀ x, TauCeti.PDE.pointwiseDiv (-F) x = -TauCeti.PDE.pointwiseDiv F x := by
    intro x
    simp only [TauCeti.PDE.pointwiseDiv_apply]
    have hf : fderiv ℝ (-F) x = -fderiv ℝ F x := fderiv_neg
    rw [hf, ContinuousLinearMap.toLinearMap_neg, map_neg]
  rw [isPrimalDarcyFlowOn_iff]
  refine forall₂_congr fun x _ ↦ and_congr_right fun _ ↦ ?_
  rw [hvel, hdiv_neg x]
  exact and_congr_left fun _ ↦ differentiableAt_neg_iff

/-- Domain monotonicity for `IsPrimalDarcyFlowOn`. -/
theorem IsPrimalDarcyFlowOn.mono {d : ℕ} [NeZero d]
    {mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {f c p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsPrimalDarcyFlowOn mob f c p Ω₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsPrimalDarcyFlowOn mob f c p Ω₁ :=
  fun x hx ↦ h x (hΩ hx)

/-- Source-free primal Darcy flow ($f = 0$) implies `TauCeti.PDE.IsClassicalDivergenceFreeOn`. -/
theorem IsPrimalDarcyFlowOn.isClassicalDivergenceFreeOn {d : ℕ} [NeZero d]
    {mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsPrimalDarcyFlowOn mob (fun _ ↦ 0) c p Ω) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (darcyVelocity mob c p) :=
  ⟨fun x hx ↦ (h x hx).2.1.differentiableWithinAt, fun x hx ↦ (h x hx).2.2⟩

/-- Classical conservative transport equation $\partial_t c + \mathrm{div}(c v) = 0$ on
$I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^d$. -/
def IsConservativeTransportOn {d : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧
    DifferentiableAt ℝ (fun y ↦ c t y • v t y) x ∧
    deriv (fun τ ↦ c τ x) t + TauCeti.PDE.pointwiseDiv (fun y ↦ c t y • v t y) x = 0

/-- Definitional formula for `IsConservativeTransportOn`. -/
theorem isConservativeTransportOn_def {d : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsConservativeTransportOn v c I Ω =
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧
        DifferentiableAt ℝ (fun y ↦ c t y • v t y) x ∧
        deriv (fun τ ↦ c τ x) t + TauCeti.PDE.pointwiseDiv (fun y ↦ c t y • v t y) x = 0) := rfl

/-- Unfolding characterization of `IsConservativeTransportOn`. -/
@[simp, grind =]
theorem isConservativeTransportOn_iff {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsConservativeTransportOn v c I Ω ↔
      ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧
        DifferentiableAt ℝ (fun y ↦ c t y • v t y) x ∧
        deriv (fun τ ↦ c τ x) t + TauCeti.PDE.pointwiseDiv (fun y ↦ c t y • v t y) x = 0 :=
  Iff.rfl

/-- Domain monotonicity for `IsConservativeTransportOn`. -/
theorem IsConservativeTransportOn.mono {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I₁ I₂ : Set ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsConservativeTransportOn v c I₂ Ω₂) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsConservativeTransportOn v c I₁ Ω₁ :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Classical advective transport equation $\partial_t c + \langle v, \nabla c \rangle = 0$ on
$I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^d$. -/
def IsAdvectiveTransportOn {d : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧ DifferentiableAt ℝ (c t) x ∧
    deriv (fun τ ↦ c τ x) t + ⟪v t x, gradient (c t) x⟫_ℝ = 0

/-- Definitional formula for `IsAdvectiveTransportOn`. -/
theorem isAdvectiveTransportOn_def {d : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsAdvectiveTransportOn v c I Ω =
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧ DifferentiableAt ℝ (c t) x ∧
        deriv (fun τ ↦ c τ x) t + ⟪v t x, gradient (c t) x⟫_ℝ = 0) := rfl

/-- Unfolding characterization of `IsAdvectiveTransportOn`. -/
@[simp, grind =]
theorem isAdvectiveTransportOn_iff {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsAdvectiveTransportOn v c I Ω ↔
      ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧ DifferentiableAt ℝ (c t) x ∧
        deriv (fun τ ↦ c τ x) t + ⟪v t x, gradient (c t) x⟫_ℝ = 0 := Iff.rfl

/-- Domain monotonicity for `IsAdvectiveTransportOn`. -/
theorem IsAdvectiveTransportOn.mono {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I₁ I₂ : Set ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsAdvectiveTransportOn v c I₂ Ω₂) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsAdvectiveTransportOn v c I₁ Ω₁ :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Fine-scale nonlinear coupled Darcy–transport system on $I \times \Omega \subseteq
\mathbb{R} \times \mathbb{R}^d$. -/
def IsFineScaleCoupledSystemOn {d : ℕ} [NeZero d]
    (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f c p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ t ∈ I, IsPrimalDarcyFlowOn mob (f t) (c t) (p t) Ω) ∧
    IsConservativeTransportOn (fun t ↦ darcyVelocity mob (c t) (p t)) c I Ω

/-- Definitional formula for `IsFineScaleCoupledSystemOn`. -/
theorem isFineScaleCoupledSystemOn_def {d : ℕ} [NeZero d]
    (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f c p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsFineScaleCoupledSystemOn mob f c p I Ω =
      ((∀ t ∈ I, IsPrimalDarcyFlowOn mob (f t) (c t) (p t) Ω) ∧
        IsConservativeTransportOn (fun t ↦ darcyVelocity mob (c t) (p t)) c I Ω) := rfl

/-- Unfolding characterization of `IsFineScaleCoupledSystemOn`. -/
@[simp, grind =]
theorem isFineScaleCoupledSystemOn_iff {d : ℕ} [NeZero d]
    {mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f c p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsFineScaleCoupledSystemOn mob f c p I Ω ↔
      (∀ t ∈ I, IsPrimalDarcyFlowOn mob (f t) (c t) (p t) Ω) ∧
        IsConservativeTransportOn (fun t ↦ darcyVelocity mob (c t) (p t)) c I Ω := Iff.rfl

/-- Domain monotonicity for `IsFineScaleCoupledSystemOn`. -/
theorem IsFineScaleCoupledSystemOn.mono {d : ℕ} [NeZero d]
    {mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f c p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I₁ I₂ : Set ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsFineScaleCoupledSystemOn mob f c p I₂ Ω₂) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsFineScaleCoupledSystemOn mob f c p I₁ Ω₁ :=
  ⟨fun t ht ↦ (h.1 t (hI ht)).mono hΩ, h.2.mono hI hΩ⟩

/-- **Divergence product rule for a scalar multiple of a vector field.** If $\varphi$ and $w$ are
Fréchet differentiable at $x$, then $\mathrm{div}(\varphi w)(x) =
\varphi(x)\,\mathrm{div}\,w(x) + \langle w(x), \nabla \varphi(x) \rangle$. -/
theorem pointwiseDiv_smul_vec {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hw : DifferentiableAt ℝ w x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ φ y • w y) x =
      φ x * TauCeti.PDE.pointwiseDiv w x + ⟪w x, gradient φ x⟫_ℝ := by
  have hsmul : DifferentiableAt ℝ (fun y ↦ φ y • w y) x := hφ.smul hw
  rw [TauCeti.PDE.pointwiseDiv_eq_sum_coordPartial (F := fun y ↦ φ y • w y) hsmul,
    TauCeti.PDE.pointwiseDiv_eq_sum_coordPartial hw]
  have hterm : ∀ i : Fin d,
      TauCeti.PDE.coordPartial (fun y ↦ (φ y • w y) i) i x =
        φ x * TauCeti.PDE.coordPartial (fun y ↦ w y i) i x +
          w x i * TauCeti.PDE.coordPartial φ i x := fun i ↦ by
    have hwi : DifferentiableAt ℝ (fun y ↦ w y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hw
    simpa [PiLp.smul_apply, smul_eq_mul] using TauCeti.PDE.coordPartial_mul hφ hwi i
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, TauCeti.PDE.gradient_apply_eq_coordPartial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Advective transport implies conservative transport under a pointwise Fréchet-differentiable
divergence-free velocity field. -/
theorem IsAdvectiveTransportOn.isConservativeTransportOn {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hv : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (v t) x)
    (hdiv : ∀ t ∈ I, TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (v t))
    (hadv : IsAdvectiveTransportOn v c I Ω) :
    IsConservativeTransportOn v c I Ω := by
  intro t ht x hx
  obtain ⟨hct, hcx, hpde⟩ := hadv t ht x hx
  have hvx := hv t ht x hx
  refine ⟨hct, hcx.smul hvx, ?_⟩
  rw [pointwiseDiv_smul_vec hcx hvx, (hdiv t ht).pointwiseDiv_eq_zero hx, mul_zero, zero_add]
  exact hpde

/-- **Equivalence of conservative and advective transport for divergence-free velocity fields.** -/
theorem isConservativeTransportOn_iff_isAdvectiveTransportOn_of_divFree {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hv : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (v t) x)
    (hc : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (c t) x)
    (hdiv : ∀ t ∈ I, TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (v t)) :
    IsConservativeTransportOn v c I Ω ↔ IsAdvectiveTransportOn v c I Ω := by
  refine ⟨fun hcons t ht x hx ↦ ?_, IsAdvectiveTransportOn.isConservativeTransportOn hv hdiv⟩
  obtain ⟨hct, _, hpde⟩ := hcons t ht x hx
  have hcx := hc t ht x hx
  have hvx := hv t ht x hx
  rw [pointwiseDiv_smul_vec hcx hvx, (hdiv t ht).pointwiseDiv_eq_zero hx, mul_zero,
    zero_add] at hpde
  exact ⟨hct, hcx, hpde⟩

/-! #### Smooth 2D coupled solution witness and discontinuous negative witnesses -/

/-- Smooth 2D traveling sinusoidal concentration profile $c(t, x) = \frac{1}{2}(1 + \sin(x_1 - t))$
taking values in $[0, 1]$ across both dual continua. -/
def planarTravelingFingerConc (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + Real.sin (x 1 - t)) / 2

/-- Pointwise evaluation formula for `planarTravelingFingerConc`. -/
@[simp, grind =]
theorem planarTravelingFingerConc_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarTravelingFingerConc t x = (1 + Real.sin (x 1 - t)) / 2 := rfl

/-- Definitional alias for `planarTravelingFingerConc_apply`. -/
alias planarTravelingFingerConc_def := planarTravelingFingerConc_apply

/-- `planarTravelingFingerConc` takes values in $[0, 1]$ everywhere on $\mathbb{R} \times
\mathbb{R}^2$. -/
theorem planarTravelingFingerConc_mem_Icc (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarTravelingFingerConc t x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [planarTravelingFingerConc_def, Set.mem_Icc]
  exact ⟨by linarith [Real.neg_one_le_sin (x 1 - t)], by linarith [Real.sin_le_one (x 1 - t)]⟩

/-- Smooth transverse affine pressure $p(t, x) = -x_1$ on $\mathbb{R}^2$. -/
def planarTransversePressure (_t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -x 1

/-- Pointwise evaluation formula for `planarTransversePressure`. -/
@[simp, grind =]
theorem planarTransversePressure_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarTransversePressure t x = -x 1 := rfl

/-- Definitional alias for `planarTransversePressure_apply`. -/
alias planarTransversePressure_def := planarTransversePressure_apply

private lemma hasGradientAt_planarTransversePressure (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (planarTransversePressure t) (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.neg.congr_fderiv ?_
  ext v; simp [toDual_apply_apply, inner_single_one_left]

private lemma hasGradientAt_planarTravelingFingerConc (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (planarTravelingFingerConc t)
      ((Real.cos (x 1 - t) / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.congr_fderiv ?_
    ext v; simp [toDual_apply_apply, inner_single_one_left]
  have hf : HasDerivAt (fun s : ℝ ↦ (1 + Real.sin (s - t)) / 2)
      (Real.cos (x 1 - t) / 2) (x 1) := by
    have hsin := (Real.hasDerivAt_sin (x 1 - t)).comp (x 1) ((hasDerivAt_id (x 1)).sub_const t)
    exact ((hsin.const_add (1 : ℝ)).div_const (2 : ℝ)).congr_deriv (by ring)
  exact HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (x := x) hf hg

private lemma darcyVelocity_planarTravelingFinger (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    darcyVelocity (fun _ _ ↦ (1 : ℝ))
      (planarTravelingFingerConc t) (planarTransversePressure t) x =
      TauCeti.PDE.planarShearVelocity (fun s ↦ (1 + Real.sin (s - t)) / 2) x +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  rw [darcyVelocity_def, (hasGradientAt_planarTransversePressure t x).gradient]
  fin_cases i <;> simp [gravityUnitVec_def]

/-- **Positive global coupled solution witness.** With $\lambda = 1$ and $f = 0$, the smooth 2D
traveling sinusoidal finger pair (`planarTravelingFingerConc`, `planarTransversePressure`) solves
`IsFineScaleCoupledSystemOn` globally on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem isFineScaleCoupledSystemOn_planarTravelingFinger :
    IsFineScaleCoupledSystemOn (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ))
      planarTravelingFingerConc planarTransversePressure Set.univ Set.univ := by
  let ψ : ℝ → ℝ → ℝ := fun t s ↦ (1 + Real.sin (s - t)) / 2
  have hψ_smooth : ∀ t, ContDiff ℝ ∞ (ψ t) := fun t ↦
    (contDiff_const.add ((Real.contDiff_sin (n := ∞)).comp
      (contDiff_id.sub contDiff_const))).div_const 2
  have hvel_eq : ∀ t, darcyVelocity (fun _ _ ↦ (1 : ℝ))
      (planarTravelingFingerConc t) (planarTransversePressure t) =
      fun x ↦ TauCeti.PDE.planarShearVelocity (ψ t) x +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    fun t ↦ funext (darcyVelocity_planarTravelingFinger t)
  have hprimal : ∀ t ∈ (Set.univ : Set ℝ), IsPrimalDarcyFlowOn (fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ (0 : ℝ)) (planarTravelingFingerConc t) (planarTransversePressure t) Set.univ := by
    intro t _ x _
    have hS_diff : DifferentiableAt ℝ (TauCeti.PDE.planarShearVelocity (ψ t)) x :=
      (TauCeti.PDE.contDiff_planarShearVelocity (hψ_smooth t)).differentiable (by simp) x
    have hv_div : TauCeti.PDE.pointwiseDiv
        (darcyVelocity (fun _ _ ↦ (1 : ℝ))
          (planarTravelingFingerConc t) (planarTransversePressure t)) x = 0 := by
      rw [hvel_eq t, TauCeti.PDE.pointwiseDiv_apply]
      have hfderiv : fderiv ℝ (fun y ↦ TauCeti.PDE.planarShearVelocity (ψ t) y +
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x =
          fderiv ℝ (TauCeti.PDE.planarShearVelocity (ψ t)) x := by
        simp [fderiv_fun_add hS_diff (differentiableAt_const _)]
      rw [hfderiv, ← TauCeti.PDE.pointwiseDiv_apply]
      exact TauCeti.PDE.pointwiseDiv_planarShearVelocity ((hψ_smooth t).differentiable (by simp) _)
    exact ⟨(hasGradientAt_planarTransversePressure t x).differentiableAt,
      by rw [hvel_eq t]; exact hS_diff.add (differentiableAt_const _), hv_div⟩
  refine ⟨hprimal, IsAdvectiveTransportOn.isConservativeTransportOn
    (fun t ht x hx ↦ (hprimal t ht x hx).2.1)
    (fun t ht ↦ (hprimal t ht).isClassicalDivergenceFreeOn) fun t _ x _ ↦ ?_⟩
  have hct : HasDerivAt (fun τ ↦ planarTravelingFingerConc τ x) (-Real.cos (x 1 - t) / 2) t := by
    have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (x 1 - τ)) (Real.cos (x 1 - t) * (-1)) t :=
      (Real.hasDerivAt_sin (x 1 - t)).comp t ((hasDerivAt_id t).const_sub (x 1))
    exact ((hsin.const_add (1 : ℝ)).div_const (2 : ℝ)).congr_deriv (by ring)
  have hcg := hasGradientAt_planarTravelingFingerConc t x
  refine ⟨hct.differentiableAt, hcg.differentiableAt, ?_⟩
  change deriv (fun τ ↦ planarTravelingFingerConc τ x) t +
    ⟪darcyVelocity (fun _ _ ↦ (1 : ℝ)) (planarTravelingFingerConc t)
      (planarTransversePressure t) x, gradient (planarTravelingFingerConc t) x⟫_ℝ = 0
  rw [hct.deriv, hcg.gradient, darcyVelocity_planarTravelingFinger,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, TauCeti.PDE.planarShearVelocity_apply_zero,
    TauCeti.PDE.planarShearVelocity_apply_one, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one]
  ring

/-- Planar Heaviside step profile $\mathbf{1}_{[0, \infty)}(x_0)$ on $\mathbb{R}^2$. -/
def planarStepProfile (x : EuclideanSpace ℝ (Fin 2)) : ℝ := if 0 ≤ x 0 then 1 else 0

/-- Definitional formula for `planarStepProfile`. -/
theorem planarStepProfile_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarStepProfile x = if 0 ≤ x 0 then 1 else 0 := rfl

private lemma not_continuousAt_planarStepProfile :
    ¬ ContinuousAt planarStepProfile (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro hcont
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ -(((1 : ℝ) / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hlim : Filter.Tendsto seq Filter.atTop (𝓝 0) := by
    simpa [seq] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).neg
  have hval := hcont.tendsto.comp hlim
  have hzero : planarStepProfile ∘ seq = fun _ : ℕ ↦ (0 : ℝ) := by
    ext n
    have hneg : seq n 0 < 0 := by
      simp only [seq, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ↓reduceIte, mul_one, Left.neg_neg_iff]
      positivity
    simp [Function.comp_apply, planarStepProfile_def, not_le.mpr hneg]
  rw [hzero] at hval
  have h0 : planarStepProfile 0 = 1 := by simp [planarStepProfile_def]
  rw [h0] at hval
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hval
  norm_num at h01

/-- Negative witness: `planarStepProfile` fails `IsAdvectiveTransportOn` on any domain containing
the origin for every velocity field $v$, ruling out totalized-gradient false positives. -/
theorem not_isAdvectiveTransportOn_planarStepProfile
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {t : ℝ} (ht : t ∈ I) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω) :
    ¬ IsAdvectiveTransportOn v (fun _ ↦ planarStepProfile) I Ω :=
  fun h ↦ not_continuousAt_planarStepProfile (h t ht 0 h0).2.1.continuousAt

/-- Negative witness: `planarStepProfile` fails `IsPrimalDarcyFlowOn` as a pressure field on any
domain containing the origin, ruling out totalized-gradient false positives. -/
theorem not_isPrimalDarcyFlowOn_planarStepProfile
    (mob : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (f c : EuclideanSpace ℝ (Fin 2) → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω) :
    ¬ IsPrimalDarcyFlowOn mob f c planarStepProfile Ω :=
  fun h ↦ not_continuousAt_planarStepProfile (h 0 h0).1.continuousAt

/-- Negative witness: `planarStepProfile` fails `IsConservativeTransportOn` under unit horizontal
drift $v = e_1$ on any domain containing the origin. -/
theorem not_isConservativeTransportOn_planarStepProfile_gravityUnitVec
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {t : ℝ} (ht : t ∈ I) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω) :
    ¬ IsConservativeTransportOn (fun _ _ ↦ gravityUnitVec 2)
        (fun _ ↦ planarStepProfile) I Ω := by
  intro h
  have hproj : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (planarStepProfile y • gravityUnitVec 2) 0) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp 0 (h t ht 0 h0).2.1
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (planarStepProfile y • gravityUnitVec 2) 0) =
      planarStepProfile := by ext y; simp [gravityUnitVec_apply]
  rw [heq] at hproj
  exact not_continuousAt_planarStepProfile hproj.continuousAt

end FineScaleDarcyTransport

/-! ### Dynamic concentration-defined continua and characteristic functions -/

section ConcentrationContinua

/-- Characteristic indicator function $\psi_k(s) = \mathbf{1}_{I_k}(s)$ of the $k$-th continuum. -/
def continuumIndicator {N : ℕ} (I : Fin N → Set ℝ) (k : Fin N) (s : ℝ) : ℝ :=
  (I k).indicator (fun _ ↦ 1) s

/-- Pointwise evaluation formula for `continuumIndicator`. -/
@[grind =]
theorem continuumIndicator_apply {N : ℕ} (I : Fin N → Set ℝ) (k : Fin N) (s : ℝ) :
    continuumIndicator I k s = (I k).indicator (fun _ ↦ 1) s := rfl

/-- Definitional alias for `continuumIndicator_apply`. -/
alias continuumIndicator_def := continuumIndicator_apply

/-- `continuumIndicator` evaluates to $1$ when $s \in I_k$. -/
theorem continuumIndicator_mem {N : ℕ} {I : Fin N → Set ℝ} {k : Fin N} {s : ℝ} (hs : s ∈ I k) :
    continuumIndicator I k s = 1 :=
  Set.indicator_of_mem hs _

/-- `continuumIndicator` evaluates to $0$ when $s \notin I_k$. -/
theorem continuumIndicator_notMem {N : ℕ} {I : Fin N → Set ℝ} {k : Fin N} {s : ℝ}
    (hs : s ∉ I k) : continuumIndicator I k s = 0 :=
  Set.indicator_of_notMem hs _

/-- `continuumIndicator` is everywhere nonnegative. -/
theorem continuumIndicator_nonneg {N : ℕ} (I : Fin N → Set ℝ) (k : Fin N) (s : ℝ) :
    0 ≤ continuumIndicator I k s := by
  by_cases hs : s ∈ I k
  · rw [continuumIndicator_mem hs]; exact zero_le_one
  · rw [continuumIndicator_notMem hs]

/-- `continuumIndicator` is everywhere bounded above by $1$. -/
theorem continuumIndicator_le_one {N : ℕ} (I : Fin N → Set ℝ) (k : Fin N) (s : ℝ) :
    continuumIndicator I k s ≤ 1 := by
  by_cases hs : s ∈ I k
  · rw [continuumIndicator_mem hs]
  · rw [continuumIndicator_notMem hs]; exact zero_le_one

/-- Idempotence of `continuumIndicator` under multiplication: $\psi_k(s) \psi_k(s) = \psi_k(s)$. -/
@[simp, grind =]
theorem continuumIndicator_mul_self {N : ℕ} (I : Fin N → Set ℝ) (k : Fin N) (s : ℝ) :
    continuumIndicator I k s * continuumIndicator I k s = continuumIndicator I k s := by
  by_cases hs : s ∈ I k <;> simp [continuumIndicator_def, hs]

/-- Orthogonality $\psi_i(s) \psi_j(s) = 0$ for $i \neq j$ under pairwise disjointness of $I$. -/
theorem continuumIndicator_mul_eq_zero_of_ne {N : ℕ} {I : Fin N → Set ℝ}
    (hdisj : Pairwise (Disjoint on I)) {i j : Fin N} (hij : i ≠ j) (s : ℝ) :
    continuumIndicator I i s * continuumIndicator I j s = 0 := by
  by_cases hsi : s ∈ I i
  · rw [continuumIndicator_notMem (Set.disjoint_left.mp (hdisj hij) hsi), mul_zero]
  · rw [continuumIndicator_notMem hsi, zero_mul]

/-- Half-open concentration-threshold intervals $I_k = [c_k, c_{k+1})$. -/
def thresholdContinuumIntervals {N : ℕ} (thresholds : Fin (N + 1) → ℝ) (k : Fin N) : Set ℝ :=
  Set.Ico (thresholds k.castSucc) (thresholds k.succ)

/-- Pointwise evaluation formula for `thresholdContinuumIntervals`. -/
@[simp, grind =]
theorem thresholdContinuumIntervals_apply {N : ℕ} (thresholds : Fin (N + 1) → ℝ) (k : Fin N) :
    thresholdContinuumIntervals thresholds k =
      Set.Ico (thresholds k.castSucc) (thresholds k.succ) := rfl

/-- Definitional alias for `thresholdContinuumIntervals_apply`. -/
alias thresholdContinuumIntervals_def := thresholdContinuumIntervals_apply

/-- Monotone concentration thresholds yield pairwise disjoint half-open continuum intervals. -/
theorem pairwise_disjoint_thresholdContinuumIntervals {N : ℕ}
    {thresholds : Fin (N + 1) → ℝ} (hmono : Monotone thresholds) :
    Pairwise (Disjoint on thresholdContinuumIntervals thresholds) := by
  intro i j hij
  change Disjoint (thresholdContinuumIntervals thresholds i)
    (thresholdContinuumIntervals thresholds j)
  rw [Set.disjoint_left]
  intro s hsi hsj
  simp only [thresholdContinuumIntervals_apply, Set.mem_Ico] at hsi hsj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hmono (Fin.succ_le_castSucc_iff.mpr hlt)]
  · linarith [hmono (Fin.succ_le_castSucc_iff.mpr hgt)]

/-- Monotone concentration thresholds partition $[c_0, c_N)$ into $\bigcup_{k=0}^{N-1} I_k$. -/
theorem iUnion_thresholdContinuumIntervals_eq_Ico {N : ℕ}
    {thresholds : Fin (N + 1) → ℝ} (hmono : Monotone thresholds) :
    (⋃ k : Fin N, thresholdContinuumIntervals thresholds k) =
      Set.Ico (thresholds 0) (thresholds (Fin.last N)) := by
  induction N with
  | zero => simp [Fin.last]
  | succ N ih =>
    have hsplit :
        (⋃ k : Fin (N + 1), thresholdContinuumIntervals thresholds k) =
          (⋃ k : Fin N, thresholdContinuumIntervals (thresholds ∘ Fin.castSucc) k) ∪
            thresholdContinuumIntervals thresholds (Fin.last N) := by
      ext s
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨k, hk⟩
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · refine Or.inl ⟨j, ?_⟩
          simp only [thresholdContinuumIntervals_def, Function.comp_apply,
            Fin.succ_castSucc] at hk ⊢
          exact hk
        · exact Or.inr hk
      · rintro (⟨j, hj⟩ | hlast)
        · refine ⟨j.castSucc, ?_⟩
          simp only [thresholdContinuumIntervals_def, Function.comp_apply,
            Fin.succ_castSucc] at hj ⊢
          exact hj
        · exact ⟨Fin.last N, hlast⟩
    have hmono' : Monotone (thresholds ∘ Fin.castSucc) :=
      hmono.comp (fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h)
    rw [hsplit, ih hmono', thresholdContinuumIntervals_apply]
    simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_last]
    exact Set.Ico_union_Ico_eq_Ico (hmono (Fin.zero_le _)) (hmono (Fin.le_last _))

/-- Partition-of-unity property for monotone threshold continuum indicators on $[c_0, c_N)$. -/
theorem sum_continuumIndicator_threshold_eq_one {N : ℕ}
    {thresholds : Fin (N + 1) → ℝ} (hmono : Monotone thresholds)
    {s : ℝ} (hs : s ∈ Set.Ico (thresholds 0) (thresholds (Fin.last N))) :
    ∑ k : Fin N, continuumIndicator (thresholdContinuumIntervals thresholds) k s = 1 := by
  rw [← iUnion_thresholdContinuumIntervals_eq_Ico hmono, Set.mem_iUnion] at hs
  obtain ⟨k₀, hk₀⟩ := hs
  rw [Finset.sum_eq_single k₀]
  · exact continuumIndicator_mem hk₀
  · intro k _ hk
    exact continuumIndicator_notMem (Set.disjoint_left.mp
      (pairwise_disjoint_thresholdContinuumIntervals hmono (Ne.symm hk)) hk₀)
  · intro hmem; exact absurd (Finset.mem_univ k₀) hmem

/-- Dual-continuum concentration intervals $I_0 = [1/2, 1]$ and $I_1 = [0, 1/2)$. -/
def dualContinuumIntervals : Fin 2 → Set ℝ
  | ⟨0, _⟩ => Set.Icc (1 / 2) 1
  | ⟨1, _⟩ => Set.Ico 0 (1 / 2)

/-- Definitional characterization of `dualContinuumIntervals`. -/
theorem dualContinuumIntervals_def (k : Fin 2) :
    dualContinuumIntervals k = if k = 0 then Set.Icc (1 / 2) 1 else Set.Ico 0 (1 / 2) := by
  fin_cases k <;> rfl

/-- First dual-continuum interval: $I_0 = [1/2, 1]$. -/
@[simp, grind =]
theorem dualContinuumIntervals_zero : dualContinuumIntervals 0 = Set.Icc (1 / 2) 1 := rfl

/-- Second dual-continuum interval: $I_1 = [0, 1/2)$. -/
@[simp, grind =]
theorem dualContinuumIntervals_one : dualContinuumIntervals 1 = Set.Ico 0 (1 / 2) := rfl

/-- The dual-continuum intervals $[1/2, 1]$ and $[0, 1/2)$ are pairwise disjoint. -/
theorem pairwise_disjoint_dualContinuumIntervals :
    Pairwise (Disjoint on dualContinuumIntervals) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    change Disjoint (dualContinuumIntervals _) (dualContinuumIntervals _)
    rw [Set.disjoint_left]
    intro s hsi hsj
    dsimp only [dualContinuumIntervals] at hsi hsj
    linarith [hsi.1, hsi.2, hsj.1, hsj.2]

/-- Partition-of-unity identity $\sum_{k=0}^1 \psi_k(s) = 1$ for $s \in [0, 1]$ in the
dual-continuum decomposition. -/
theorem sum_continuumIndicator_dual_eq_one {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k : Fin 2, continuumIndicator dualContinuumIntervals k s = 1 := by
  rw [Fin.sum_univ_two]
  by_cases hhalf : (1 / 2 : ℝ) ≤ s
  · rw [continuumIndicator_mem (show s ∈ dualContinuumIntervals 0 from ⟨hhalf, hs.2⟩),
      continuumIndicator_notMem (show s ∉ dualContinuumIntervals 1 from
        fun h ↦ not_lt_of_ge hhalf h.2), add_zero]
  · rw [continuumIndicator_notMem (show s ∉ dualContinuumIntervals 0 from fun h ↦ hhalf h.1),
      continuumIndicator_mem (show s ∈ dualContinuumIntervals 1 from ⟨hs.1, lt_of_not_ge hhalf⟩),
      zero_add]

/-- Triple-continuum concentration intervals $I_0 = [4/5, 1]$, $I_1 = [2/5, 4/5)$, and
$I_2 = [0, 2/5)$. -/
def tripleContinuumIntervals : Fin 3 → Set ℝ
  | ⟨0, _⟩ => Set.Icc (4 / 5) 1
  | ⟨1, _⟩ => Set.Ico (2 / 5) (4 / 5)
  | ⟨2, _⟩ => Set.Ico 0 (2 / 5)

/-- Definitional characterization of `tripleContinuumIntervals`. -/
theorem tripleContinuumIntervals_def (k : Fin 3) :
    tripleContinuumIntervals k =
      if k = 0 then Set.Icc (4 / 5) 1
      else if k = 1 then Set.Ico (2 / 5) (4 / 5)
      else Set.Ico 0 (2 / 5) := by
  fin_cases k <;> rfl

/-- First triple-continuum interval: $I_0 = [4/5, 1]$. -/
@[simp, grind =]
theorem tripleContinuumIntervals_zero : tripleContinuumIntervals 0 = Set.Icc (4 / 5) 1 := rfl

/-- Second triple-continuum interval: $I_1 = [2/5, 4/5)$. -/
@[simp, grind =]
theorem tripleContinuumIntervals_one : tripleContinuumIntervals 1 = Set.Ico (2 / 5) (4 / 5) := rfl

/-- Third triple-continuum interval: $I_2 = [0, 2/5)$. -/
@[simp, grind =]
theorem tripleContinuumIntervals_two : tripleContinuumIntervals 2 = Set.Ico 0 (2 / 5) := rfl

/-- The three triple-continuum concentration intervals are pairwise disjoint. -/
theorem pairwise_disjoint_tripleContinuumIntervals :
    Pairwise (Disjoint on tripleContinuumIntervals) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    change Disjoint (tripleContinuumIntervals _) (tripleContinuumIntervals _)
    rw [Set.disjoint_left]
    intro s hsi hsj
    dsimp only [tripleContinuumIntervals] at hsi hsj
    linarith [hsi.1, hsi.2, hsj.1, hsj.2]

/-- The union of the three triple-continuum intervals equals $[0, 1]$. -/
theorem iUnion_tripleContinuumIntervals :
    (⋃ k : Fin 3, tripleContinuumIntervals k) = Set.Icc (0 : ℝ) 1 := by
  ext s
  constructor
  · rw [Set.mem_iUnion, Set.mem_Icc]
    rintro ⟨k, hk⟩
    fin_cases k <;> dsimp only [tripleContinuumIntervals] at hk <;>
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  · rw [Set.mem_Icc, Set.mem_iUnion]
    rintro ⟨h0, h1⟩
    by_cases h45 : (4 / 5 : ℝ) ≤ s
    · exact ⟨0, h45, h1⟩
    · by_cases h25 : (2 / 5 : ℝ) ≤ s
      · exact ⟨1, h25, lt_of_not_ge h45⟩
      · exact ⟨2, h0, lt_of_not_ge h25⟩

/-- Partition-of-unity identity $\sum_{k=0}^2 \psi_k(s) = 1$ for $s \in [0, 1]$ in the
triple-continuum decomposition. -/
theorem sum_continuumIndicator_triple_eq_one {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k : Fin 3, continuumIndicator tripleContinuumIntervals k s = 1 := by
  rw [← iUnion_tripleContinuumIntervals, Set.mem_iUnion] at hs
  obtain ⟨k₀, hk₀⟩ := hs
  rw [Finset.sum_eq_single k₀]
  · exact continuumIndicator_mem hk₀
  · intro k _ hk
    exact continuumIndicator_notMem (Set.disjoint_left.mp
      (pairwise_disjoint_tripleContinuumIntervals (Ne.symm hk)) hk₀)
  · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Benchmark initial high-density concentration $1$ lies in $I_0 = [4/5, 1]$. -/
theorem one_mem_tripleContinuumIntervals_zero : (1 : ℝ) ∈ tripleContinuumIntervals 0 := by
  simp; norm_num

/-- Benchmark initial intermediate concentration $666/1000$ lies in $I_1 = [2/5, 4/5)$. -/
theorem initConc_mem_tripleContinuumIntervals_one :
    (666 : ℝ) / 1000 ∈ tripleContinuumIntervals 1 := by simp; norm_num

/-- Benchmark initial low-density concentration $333/1000$ lies in $I_2 = [0, 2/5)$. -/
theorem initConc_mem_tripleContinuumIntervals_two :
    (333 : ℝ) / 1000 ∈ tripleContinuumIntervals 2 := by simp; norm_num

end ConcentrationContinua

/-! ### RVEs, macroscopic variables, and piecewise-constant concentration basis -/

section MacroscopicVariables

variable {d N : ℕ}

/-- Lebesgue volume $\int_{R_\omega} \psi_i(c(x))\,dx$ of the $i$-th continuum inside $R_\omega$. -/
def continuumVolume (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) : ℝ :=
  ∫ x in R_ω, continuumIndicator I i (c x)

/-- Evaluation formula for `continuumVolume`. -/
@[grind =]
theorem continuumVolume_apply (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    continuumVolume I R_ω c i = ∫ x in R_ω, continuumIndicator I i (c x) := rfl

/-- Definitional alias for `continuumVolume_apply`. -/
alias continuumVolume_def := continuumVolume_apply

/-- Every continuum volume $\int_{R_\omega} \psi_i(c(x))\,dx$ is nonnegative. -/
theorem continuumVolume_nonneg (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    0 ≤ continuumVolume I R_ω c i :=
  MeasureTheory.integral_nonneg fun x ↦ continuumIndicator_nonneg I i (c x)

/-- Reciprocal continuum volume scaling factor $\chi_i = (\int_{R_\omega} \psi_i(c))^{-1}$. -/
def continuumScaleFactor (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) : ℝ :=
  (continuumVolume I R_ω c i)⁻¹

/-- Evaluation formula for `continuumScaleFactor`. -/
@[grind =]
theorem continuumScaleFactor_apply (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    continuumScaleFactor I R_ω c i = (continuumVolume I R_ω c i)⁻¹ := rfl

/-- Definitional alias for `continuumScaleFactor_apply`. -/
alias continuumScaleFactor_def := continuumScaleFactor_apply

/-- Cancellation identity $\chi_i \cdot \int_{R_\omega} \psi_i(c) = 1$ when volume is positive. -/
theorem continuumScaleFactor_mul_continuumVolume {I : Fin N → Set ℝ}
    {R_ω : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin N}
    (hvol : 0 < continuumVolume I R_ω c i) :
    continuumScaleFactor I R_ω c i * continuumVolume I R_ω c i = 1 :=
  inv_mul_cancel₀ hvol.ne'

/-- Macroscopic continuum-averaged pressure
$P_i = (\int_{R_\omega} p \psi_i(c)) / (\int_{R_\omega} \psi_i(c))$ on $R_\omega$. -/
def macroscopicPressure (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c p : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) : ℝ :=
  (∫ x in R_ω, p x * continuumIndicator I i (c x)) / continuumVolume I R_ω c i

/-- Evaluation formula for `macroscopicPressure`. -/
@[grind =]
theorem macroscopicPressure_apply (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c p : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    macroscopicPressure I R_ω c p i =
      (∫ x in R_ω, p x * continuumIndicator I i (c x)) / continuumVolume I R_ω c i := rfl

/-- Definitional alias for `macroscopicPressure_apply`. -/
alias macroscopicPressure_def := macroscopicPressure_apply

/-- Unnormalized macroscopic continuum concentration $C_i = \int_{R_\omega} c \psi_i(c)$. -/
def macroscopicConcentration (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) : ℝ :=
  ∫ x in R_ω, c x * continuumIndicator I i (c x)

/-- Evaluation formula for `macroscopicConcentration`. -/
@[grind =]
theorem macroscopicConcentration_apply (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    macroscopicConcentration I R_ω c i = ∫ x in R_ω, c x * continuumIndicator I i (c x) := rfl

/-- Definitional alias for `macroscopicConcentration_apply`. -/
alias macroscopicConcentration_def := macroscopicConcentration_apply

/-- Volume-normalized macroscopic continuum concentration
$\bar{C}_i = (\int_{R_\omega} c \psi_i(c)) / (\int_{R_\omega} \psi_i(c))$. -/
def normalizedMacroscopicConcentration (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) : ℝ :=
  macroscopicConcentration I R_ω c i / continuumVolume I R_ω c i

/-- Evaluation formula for `normalizedMacroscopicConcentration`. -/
@[grind =]
theorem normalizedMacroscopicConcentration_apply (I : Fin N → Set ℝ)
    (R_ω : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    normalizedMacroscopicConcentration I R_ω c i =
      macroscopicConcentration I R_ω c i / continuumVolume I R_ω c i := rfl

/-- Definitional alias for `normalizedMacroscopicConcentration_apply`. -/
alias normalizedMacroscopicConcentration_def := normalizedMacroscopicConcentration_apply

/-- Piecewise-constant concentration basis function $\phi_i^c(x) = \chi_i \psi_i(c(x))$. -/
def piecewiseConstConcBasis (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  continuumScaleFactor I R_ω c i * continuumIndicator I i (c x)

/-- Pointwise evaluation formula for `piecewiseConstConcBasis`. -/
@[grind =]
theorem piecewiseConstConcBasis_apply (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    piecewiseConstConcBasis I R_ω c i x =
      continuumScaleFactor I R_ω c i * continuumIndicator I i (c x) := rfl

/-- Definitional alias for `piecewiseConstConcBasis_apply`. -/
alias piecewiseConstConcBasis_def := piecewiseConstConcBasis_apply

/-- Diagonal absorption identity $\psi_i(c(x)) \phi_i^c(x) = \phi_i^c(x)$. -/
@[simp, grind =]
theorem continuumIndicator_mul_piecewiseConstConcBasis_self (I : Fin N → Set ℝ)
    (R_ω : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    continuumIndicator I i (c x) * piecewiseConstConcBasis I R_ω c i x =
      piecewiseConstConcBasis I R_ω c i x := by
  rw [piecewiseConstConcBasis_def, mul_left_comm, continuumIndicator_mul_self]

/-- Commuted diagonal absorption identity $\phi_i^c(x) \psi_i(c(x)) = \phi_i^c(x)$. -/
@[simp, grind =]
theorem piecewiseConstConcBasis_mul_continuumIndicator_self (I : Fin N → Set ℝ)
    (R_ω : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    piecewiseConstConcBasis I R_ω c i x * continuumIndicator I i (c x) =
      piecewiseConstConcBasis I R_ω c i x := by
  rw [mul_comm, continuumIndicator_mul_piecewiseConstConcBasis_self]

/-- Pointwise Kronecker-delta identity $\psi_k(c(x)) \phi_i^c(x) = \delta_{i,k} \phi_k^c(x)$ under
pairwise disjointness of $I$. -/
theorem continuumIndicator_mul_piecewiseConstConcBasis {I : Fin N → Set ℝ}
    (hdisj : Pairwise (Disjoint on I)) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (k i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    continuumIndicator I k (c x) * piecewiseConstConcBasis I R_ω c i x =
      if i = k then piecewiseConstConcBasis I R_ω c k x else 0 := by
  split_ifs with hik
  · subst hik; exact continuumIndicator_mul_piecewiseConstConcBasis_self I R_ω c i x
  · rw [piecewiseConstConcBasis_def, mul_left_comm,
      continuumIndicator_mul_eq_zero_of_ne hdisj (Ne.symm hik), mul_zero]

private lemma piecewiseConstConcBasis_mul_continuumIndicator {I : Fin N → Set ℝ}
    (hdisj : Pairwise (Disjoint on I)) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (i k : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    piecewiseConstConcBasis I R_ω c i x * continuumIndicator I k (c x) =
      if i = k then piecewiseConstConcBasis I R_ω c i x else 0 := by
  rw [mul_comm, continuumIndicator_mul_piecewiseConstConcBasis hdisj]
  split_ifs with hik
  · subst hik; rfl
  · rfl

/-- **Biorthogonality of `piecewiseConstConcBasis` and `continuumIndicator` on $R_\omega$.** When
$I$ is pairwise disjoint and $\int_{R_\omega} \psi_i(c) > 0$,
$\int_{R_\omega} \phi_i^c(x) \psi_j(c(x))\,dx = \delta_{i,j}$. -/
theorem integral_piecewiseConstConcBasis_mul_indicator {I : Fin N → Set ℝ}
    (hdisj : Pairwise (Disjoint on I)) {R_ω : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin N}
    (hvol : 0 < continuumVolume I R_ω c i) (j : Fin N) :
    ∫ x in R_ω, piecewiseConstConcBasis I R_ω c i x * continuumIndicator I j (c x) =
      if i = j then 1 else 0 := by
  simp_rw [piecewiseConstConcBasis_mul_continuumIndicator hdisj]
  split_ifs with hij
  · simp_rw [piecewiseConstConcBasis_def]
    rw [MeasureTheory.integral_const_mul, ← continuumVolume_def]
    exact continuumScaleFactor_mul_continuumVolume hvol
  · simp

/-- **Exact RVE coordinate recovery for piecewise-constant concentration expansions.** When $I$ is
pairwise disjoint and $\int_{R_\omega} \psi_j(c) > 0$,
$\int_{R_\omega} (\sum_i \phi_i^c(x) C_i) \psi_j(c(x))\,dx = C_j$. -/
theorem integral_sum_piecewiseConstConcBasis_mul_indicator {I : Fin N → Set ℝ}
    (hdisj : Pairwise (Disjoint on I)) {R_ω : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (C : Fin N → ℝ) {j : Fin N}
    (hvol : 0 < continuumVolume I R_ω c j) :
    (∫ x in R_ω,
        (∑ i : Fin N, piecewiseConstConcBasis I R_ω c i x * C i) *
          continuumIndicator I j (c x)) = C j := by
  have hpointwise : ∀ x : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin N, piecewiseConstConcBasis I R_ω c i x * C i) *
        continuumIndicator I j (c x) =
        (C j * continuumScaleFactor I R_ω c j) * continuumIndicator I j (c x) := fun x ↦ by
    rw [Finset.sum_mul, Finset.sum_eq_single j]
    · rw [mul_right_comm, piecewiseConstConcBasis_mul_continuumIndicator_self,
        piecewiseConstConcBasis_def]
      ring
    · intro i _ hij
      rw [mul_right_comm, piecewiseConstConcBasis_mul_continuumIndicator hdisj]
      simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hpointwise]
  rw [MeasureTheory.integral_const_mul, ← continuumVolume_def, mul_assoc,
    continuumScaleFactor_mul_continuumVolume hvol, mul_one]

/-- **Constant-pressure preservation.** If $p \equiv p_0$ on a measurable $R_\omega$ and continuum
$i$ has positive volume in $R_\omega$, then $P_i = p_0$. -/
theorem macroscopicPressure_const {I : Fin N → Set ℝ}
    {R_ω : Set (EuclideanSpace ℝ (Fin d))} (hR : MeasurableSet R_ω)
    {c p : EuclideanSpace ℝ (Fin d) → ℝ} {p₀ : ℝ}
    (hp : ∀ x ∈ R_ω, p x = p₀) {i : Fin N}
    (hvol : 0 < continuumVolume I R_ω c i) :
    macroscopicPressure I R_ω c p i = p₀ := by
  rw [macroscopicPressure_def]
  have hcongr : (∫ x in R_ω, p x * continuumIndicator I i (c x)) =
      ∫ x in R_ω, p₀ * continuumIndicator I i (c x) :=
    MeasureTheory.setIntegral_congr_fun hR fun x hx ↦ by rw [hp x hx]
  rw [hcongr, MeasureTheory.integral_const_mul, ← continuumVolume_def,
    mul_div_assoc, div_self hvol.ne', mul_one]

/-- Scaling relation $\bar{C}_i = \chi_i C_i$ between normalized and unnormalized concentrations. -/
theorem normalizedMacroscopicConcentration_eq_scale_mul (I : Fin N → Set ℝ)
    (R_ω : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    normalizedMacroscopicConcentration I R_ω c i =
      continuumScaleFactor I R_ω c i * macroscopicConcentration I R_ω c i := by
  rw [normalizedMacroscopicConcentration_def, continuumScaleFactor_def, div_eq_inv_mul]

/-- **Normalized macroscopic concentration range bound.** If $I_i \subseteq [a, b]$, $c \psi_i(c)$
and $\psi_i(c)$ are integrable on $R_\omega$, and $\int_{R_\omega} \psi_i(c) > 0$, then
$\bar{C}_i \in [a, b]$. -/
theorem normalizedMacroscopicConcentration_mem_Icc {I : Fin N → Set ℝ}
    {R_ω : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {i : Fin N} {a b : ℝ} (hsub : I i ⊆ Set.Icc a b)
    (hc_int : IntegrableOn (fun x ↦ c x * continuumIndicator I i (c x)) R_ω)
    (hind_int : IntegrableOn (fun x ↦ continuumIndicator I i (c x)) R_ω)
    (hvol : 0 < continuumVolume I R_ω c i) :
    normalizedMacroscopicConcentration I R_ω c i ∈ Set.Icc a b := by
  have hlower_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      a * continuumIndicator I i (c x) ≤ c x * continuumIndicator I i (c x) := fun x ↦ by
    by_cases hx : c x ∈ I i
    · rw [continuumIndicator_mem hx, mul_one, mul_one]; exact (hsub hx).1
    · rw [continuumIndicator_notMem hx, mul_zero, mul_zero]
  have hupper_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      c x * continuumIndicator I i (c x) ≤ b * continuumIndicator I i (c x) := fun x ↦ by
    by_cases hx : c x ∈ I i
    · rw [continuumIndicator_mem hx, mul_one, mul_one]; exact (hsub hx).2
    · rw [continuumIndicator_notMem hx, mul_zero, mul_zero]
  have hlo : a * continuumVolume I R_ω c i ≤ macroscopicConcentration I R_ω c i := by
    have hm := MeasureTheory.integral_mono (hind_int.const_mul a) hc_int hlower_pt
    rwa [MeasureTheory.integral_const_mul, ← continuumVolume_def, ← macroscopicConcentration_def]
      at hm
  have hhi : macroscopicConcentration I R_ω c i ≤ b * continuumVolume I R_ω c i := by
    have hm := MeasureTheory.integral_mono hc_int (hind_int.const_mul b) hupper_pt
    rwa [MeasureTheory.integral_const_mul, ← continuumVolume_def, ← macroscopicConcentration_def]
      at hm
  rw [normalizedMacroscopicConcentration_def, Set.mem_Icc, le_div_iff₀ hvol, div_le_iff₀ hvol]
  exact ⟨hlo, hhi⟩

/-- **Macroscopic mass additivity across continua.** When $\sum_i \psi_i(c(x)) = 1$ on a measurable
$R_\omega$ and each $c \psi_i(c)$ is integrable on $R_\omega$, $\sum_i C_i = \int_{R_\omega} c$. -/
theorem sum_macroscopicConcentration_eq_setIntegral
    {I : Fin N → Set ℝ} {R_ω : Set (EuclideanSpace ℝ (Fin d))} (hR : MeasurableSet R_ω)
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpart : ∀ x ∈ R_ω, ∑ i : Fin N, continuumIndicator I i (c x) = 1)
    (hint : ∀ i : Fin N, IntegrableOn (fun x ↦ c x * continuumIndicator I i (c x)) R_ω) :
    ∑ i : Fin N, macroscopicConcentration I R_ω c i = ∫ x in R_ω, c x := by
  simp_rw [macroscopicConcentration_def]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine MeasureTheory.setIntegral_congr_fun hR fun x hx ↦ ?_
  rw [← Finset.mul_sum, hpart x hx, mul_one]

/-! ### Euclidean rectangular boxes and the coarse-block concentration scaling witness -/

/-- Axis-aligned closed rectangular box $\{x \in \mathbb{R}^d \mid \forall i,\,x_i \in [a_i, b_i]\}$
in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanBox (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

/-- Definitional formula for `euclideanBox`. -/
theorem euclideanBox_def (a b : Fin d → ℝ) :
    euclideanBox a b = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} := rfl

/-- Membership characterization for `euclideanBox`. -/
@[simp, grind =]
theorem mem_euclideanBox_iff {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanBox a b ↔ ∀ i, x i ∈ Set.Icc (a i) (b i) := Iff.rfl

/-- Every `euclideanBox` is Borel measurable. -/
theorem measurableSet_euclideanBox (a b : Fin d → ℝ) : MeasurableSet (euclideanBox a b) := by
  have heq : euclideanBox a b = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc a b := by
    ext x; simp [euclideanBox_def, Set.mem_Icc, Pi.le_def, forall_and]
  rw [heq]
  exact isClosed_Icc.measurableSet.preimage (WithLp.measurable_ofLp 2 (Fin d → ℝ))

/-- Transfer of Lebesgue set integrals from `EuclideanSpace ℝ (Fin d)` to `Fin d → ℝ` along
`WithLp.ofLp`. -/
theorem setIntegral_preimage_ofLp (s : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) :
    (∫ x in (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' s, g (WithLp.ofLp x)) = ∫ y in s, g y := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  simpa [MeasurableEquiv.coe_toLp_symm] using hmp.setIntegral_preimage_emb hemb g s

/-- Exact `ℝ≥0∞`-valued Lebesgue volume of `euclideanBox a b`. -/
theorem volume_euclideanBox (a b : Fin d → ℝ) :
    volume (euclideanBox a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  have heq : euclideanBox a b = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc a b := by
    ext x; simp [euclideanBox_def, Set.mem_Icc, Pi.le_def, forall_and]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    isClosed_Icc.measurableSet.nullMeasurableSet, Real.volume_Icc_pi]

/-- Exact real-valued Lebesgue volume $\prod_{i=1}^d (b_i - a_i)$ of `euclideanBox a b` when
$a \le b$. -/
theorem volume_real_euclideanBox {a b : Fin d → ℝ} (hab : a ≤ b) :
    volume.real (euclideanBox a b) = ∏ i : Fin d, (b i - a i) := by
  simp [Measure.real, volume_euclideanBox, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hab _))]

/-- Axis-aligned closed planar rectangle $[a_0, b_0] \times [a_1, b_1]$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarRect (a₀ b₀ a₁ b₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁}

/-- Definitional formula for `planarRect`. -/
theorem planarRect_def (a₀ b₀ a₁ b₁ : ℝ) :
    planarRect a₀ b₀ a₁ b₁ = {x | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁} := rfl

/-- Membership characterization for `planarRect`. -/
@[simp, grind =]
theorem mem_planarRect_iff {a₀ b₀ a₁ b₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarRect a₀ b₀ a₁ b₁ ↔ x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁ := Iff.rfl

/-- `planarRect a₀ b₀ a₁ b₁` coincides with `euclideanBox ![a₀, a₁] ![b₀, b₁]`. -/
theorem planarRect_eq_euclideanBox (a₀ b₀ a₁ b₁ : ℝ) :
    planarRect a₀ b₀ a₁ b₁ = euclideanBox ![a₀, a₁] ![b₀, b₁] := by
  ext x; simp [planarRect_def, euclideanBox_def, Fin.forall_fin_two]

/-- Every closed planar rectangle is Borel measurable. -/
theorem measurableSet_planarRect (a₀ b₀ a₁ b₁ : ℝ) : MeasurableSet (planarRect a₀ b₀ a₁ b₁) := by
  rw [planarRect_eq_euclideanBox]; exact measurableSet_euclideanBox _ _

/-- Exact real-valued Lebesgue area $(b_0 - a_0)(b_1 - a_1)$ of $[a_0, b_0] \times [a_1, b_1]$ when
$a_0 \le b_0$ and $a_1 \le b_1$. -/
theorem volume_real_planarRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    volume.real (planarRect a₀ b₀ a₁ b₁) = (b₀ - a₀) * (b₁ - a₁) := by
  rw [planarRect_eq_euclideanBox, volume_real_euclideanBox]
  · rw [Fin.prod_univ_two]; simp
  · intro i; fin_cases i <;> simpa

/-- Set integral of a constant scalar $r \in \mathbb{R}$ over $[a_0, b_0] \times [a_1, b_1]$ when
$a_0 \le b_0$ and $a_1 \le b_1$. -/
theorem setIntegral_const_planarRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (r : ℝ) :
    (∫ _x in planarRect a₀ b₀ a₁ b₁, r) = (b₀ - a₀) * (b₁ - a₁) * r := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_planarRect h₀ h₁]

/-- First rectangular coarse block $R_0 = [0, 9/10] \times [0, 3] \subseteq \mathbb{R}^2$ of the
$10 \times 1$ partition of $[0, 9] \times [0, 3]$. -/
def coarseBlockZero : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 (9 / 10) ∧ x 1 ∈ Set.Icc 0 3}

/-- Definitional formula for `coarseBlockZero`. -/
theorem coarseBlockZero_def :
    coarseBlockZero = {x | x 0 ∈ Set.Icc 0 (9 / 10) ∧ x 1 ∈ Set.Icc 0 3} := rfl

/-- `coarseBlockZero` has Lebesgue area $27 / 10 = 2.7$. -/
theorem volume_real_coarseBlockZero : volume.real coarseBlockZero = 27 / 10 := by
  change volume.real (planarRect 0 (9 / 10) 0 3) = 27 / 10
  rw [volume_real_planarRect (by norm_num) (by norm_num)]; norm_num

/-- **Unnormalized vs. normalized coarse-block concentration witness.** On the coarse block
$R_0 = [0, 9/10] \times [0, 3]$ with unit concentration $c \equiv 1$ and `dualContinuumIntervals`,
continuum $0$ has volume $27/10$, unnormalized macroscopic concentration $C_0 = 27/10 > 1$, and
volume-normalized macroscopic concentration $\bar{C}_0 = 1 \le 1$. -/
theorem coarseBlockZero_dualContinuum_concentration_witness :
    continuumVolume dualContinuumIntervals
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 (9 / 10) ∧ x 1 ∈ Set.Icc 0 3}
      (fun _ ↦ (1 : ℝ)) 0 = 27 / 10 ∧
    macroscopicConcentration dualContinuumIntervals
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 (9 / 10) ∧ x 1 ∈ Set.Icc 0 3}
      (fun _ ↦ (1 : ℝ)) 0 = 27 / 10 ∧
    (1 : ℝ) < macroscopicConcentration dualContinuumIntervals
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 (9 / 10) ∧ x 1 ∈ Set.Icc 0 3}
      (fun _ ↦ (1 : ℝ)) 0 ∧
    normalizedMacroscopicConcentration dualContinuumIntervals
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 (9 / 10) ∧ x 1 ∈ Set.Icc 0 3}
      (fun _ ↦ (1 : ℝ)) 0 = 1 ∧
    normalizedMacroscopicConcentration dualContinuumIntervals
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 (9 / 10) ∧ x 1 ∈ Set.Icc 0 3}
      (fun _ ↦ (1 : ℝ)) 0 ≤ 1 := by
  have hind : continuumIndicator dualContinuumIntervals 0 (1 : ℝ) = 1 :=
    continuumIndicator_mem (by simp; norm_num)
  have hvol : continuumVolume dualContinuumIntervals (planarRect 0 (9 / 10) 0 3)
      (fun _ ↦ (1 : ℝ)) 0 = 27 / 10 := by
    rw [continuumVolume_def]; simp_rw [hind]
    rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have hconc : macroscopicConcentration dualContinuumIntervals (planarRect 0 (9 / 10) 0 3)
      (fun _ ↦ (1 : ℝ)) 0 = 27 / 10 := by
    rw [macroscopicConcentration_def]; simp_rw [hind, one_mul]
    rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have hnorm : normalizedMacroscopicConcentration dualContinuumIntervals
      (planarRect 0 (9 / 10) 0 3) (fun _ ↦ (1 : ℝ)) 0 = 1 := by
    rw [normalizedMacroscopicConcentration_def, hconc, hvol]; norm_num
  change continuumVolume dualContinuumIntervals (planarRect 0 (9 / 10) 0 3) (fun _ ↦ 1) 0 =
      27 / 10 ∧
    macroscopicConcentration dualContinuumIntervals (planarRect 0 (9 / 10) 0 3) (fun _ ↦ 1) 0 =
      27 / 10 ∧
    1 < macroscopicConcentration dualContinuumIntervals (planarRect 0 (9 / 10) 0 3)
      (fun _ ↦ 1) 0 ∧
    normalizedMacroscopicConcentration dualContinuumIntervals (planarRect 0 (9 / 10) 0 3)
      (fun _ ↦ 1) 0 = 1 ∧
    normalizedMacroscopicConcentration dualContinuumIntervals (planarRect 0 (9 / 10) 0 3)
      (fun _ ↦ 1) 0 ≤ 1
  refine ⟨hvol, hconc, ?_, hnorm, ?_⟩ <;> linarith

end MacroscopicVariables

end Papers.arxiv_2511_11874

end
