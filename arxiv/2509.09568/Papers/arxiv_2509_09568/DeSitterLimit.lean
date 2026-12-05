module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Geometry.Hyperbolic.DeSitter
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_09568.LimitsAndGeometry
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Commutative de Sitter Limit, Beltrami Geometry, and Geodesic Dynamics

Formalization of the commutative limit (`β → 0`) and projective de Sitter geodesic dynamics from
Section 3 of `arXiv:2509.09568v1` under standard Lean axioms:

1. **Ambient de Sitter action**: `deSitterAmbientLagrangian`, vanishing on
   `deSitterHyperboloid5 (1 / α)`, and `deSitterAmbientAction`.
2. **Beltrami coordinates & inverses (`\label{e9}`, `β = 0`)**: `deSitterBeltramiXCon`,
   `deSitterBeltramiX`, `deSitterBeltramiP`, `*_eq_uDep*_zero`, upper-sheet ratios
   `deSitterBeltrami*_eq_fifth_*`, two-sided inverses `deSitterBeltramiInv*`, and 5D reconstruction
   `deSitterReconstructAmbientY` bridged to `TauCeti.Hyperboloid.deSitterSpace`.
3. **Reduced action & algebra**:
   `deSitter_kinetic_change_of_variables`, `deSitterReducedLagrangian`,
   `deSitterAmbientLagrangian_eq_deSitterReducedLagrangian`, `isDeSitterBrackets_deSitterBeltrami`,
   `deSitterPhaseBracket`, and `isActionStationary_deSitterReducedLagrangian_iff`.
4. **Free particle & geodesics**: `deSitterFreeHam`, `deSitterPhaseBracket_coord*_deSitterFreeHam`,
   `deSitterBeltramiChristoffel`, `deSitter_freeFall_geodesic_ode`,
   `deSitter_freeFall_ambient_geodesic`, `deSitter_freeFall_ambient_invariants`, and smooth
   radial witness `deSitterRadialGeodesic` (`isActionStationary_deSitterRadialGeodesic`).

## Formalization Notes

None in the commutative de Sitter limit (Eq. retains the `α^2` prefactor).
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators ContDiff InnerProductSpace Interval

/-! ### 1. Ambient de Sitter Action -/

/-- Ambient 5D phase-space de Sitter Lagrangian
`ξ̄_A ẏ^A - H(ȳ, ξ̄) + λ (ȳ_A ȳ^A - α⁻²)`. -/
noncomputable def deSitterAmbientLagrangian (α : ℝ) (H : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (yAmb ydAmb ξAmb : Fin 5 → ℝ) (lam : ℝ) : ℝ :=
  (∑ A : Fin 5, ξAmb A * ydAmb A) - H yAmb ξAmb +
    lam * ((∑ A, ∑ B, minkowskiMetric5 A B * yAmb A * yAmb B) - α⁻¹ ^ 2)

theorem deSitterAmbientLagrangian_def (α : ℝ) (H : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (yAmb ydAmb ξAmb : Fin 5 → ℝ) (lam : ℝ) :
    deSitterAmbientLagrangian α H yAmb ydAmb ξAmb lam =
      (∑ A : Fin 5, ξAmb A * ydAmb A) - H yAmb ξAmb +
        lam * ((∑ A, ∑ B, minkowskiMetric5 A B * yAmb A * yAmb B) - α⁻¹ ^ 2) := by
  rw [deSitterAmbientLagrangian]

/-- On `deSitterHyperboloid5 (1 / α)`, the constraint term in `deSitterAmbientLagrangian`
vanishes. -/
theorem deSitterAmbientLagrangian_of_mem_deSitterHyperboloid5 {α : ℝ}
    (H : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) {yAmb : Fin 5 → ℝ}
    (hy : yAmb ∈ deSitterHyperboloid5 (1 / α)) (ydAmb ξAmb : Fin 5 → ℝ) (lam : ℝ) :
    deSitterAmbientLagrangian α H yAmb ydAmb ξAmb lam =
      (∑ A : Fin 5, ξAmb A * ydAmb A) - H yAmb ξAmb := by
  rw [deSitterHyperboloid5_def, Set.mem_ofPred_eq, one_div] at hy
  rw [deSitterAmbientLagrangian_def, hy, sub_self, mul_zero, add_zero]

/-- Integrated ambient 5D de Sitter action functional on `[a, b]`. -/
noncomputable def deSitterAmbientAction (α : ℝ) (H : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (yAmb ξAmb : ℝ → Fin 5 → ℝ) (lam : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ τ in a..b, deSitterAmbientLagrangian α H (yAmb τ) (deriv yAmb τ) (ξAmb τ) (lam τ)

theorem deSitterAmbientAction_def (α : ℝ) (H : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (yAmb ξAmb : ℝ → Fin 5 → ℝ) (lam : ℝ → ℝ) (a b : ℝ) :
    deSitterAmbientAction α H yAmb ξAmb lam a b =
      ∫ τ in a..b, deSitterAmbientLagrangian α H (yAmb τ) (deriv yAmb τ) (ξAmb τ) (lam τ) := by
  rw [deSitterAmbientAction]

/-! ### 2. Beltrami Coordinates, Sheet Ratios, Two-Sided Inverses, and 5D Reconstruction -/

section DeSitterBeltrami

variable {ι : Type*} [Fintype ι]

/-- Beltrami contravariant physical position `x^μ = ȳ^μ / √(1 - α^2 ȳ^2)`. -/
noncomputable def deSitterBeltramiXCon (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι)
    (w : PhaseSpace ι) : ℝ :=
  coordY μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)

theorem deSitterBeltramiXCon_def (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) :
    deSitterBeltramiXCon η α μ =
      fun w ↦ coordY μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) :=
  funext fun _ ↦ by rw [deSitterBeltramiXCon]

@[simp, grind =] theorem deSitterBeltramiXCon_apply (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι)
    (w : PhaseSpace ι) : deSitterBeltramiXCon η α μ w =
      coordY μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) := by rw [deSitterBeltramiXCon_def]

/-- Beltrami covariant physical position `x_μ = ȳ_μ / √(1 - α^2 ȳ^2)`. -/
noncomputable def deSitterBeltramiX (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι)
    (w : PhaseSpace ι) : ℝ :=
  coordYCov η μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)

theorem deSitterBeltramiX_def (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) :
    deSitterBeltramiX η α μ =
      fun w ↦ coordYCov η μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) :=
  funext fun _ ↦ by rw [deSitterBeltramiX]

@[simp, grind =] theorem deSitterBeltramiX_apply (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι)
    (w : PhaseSpace ι) : deSitterBeltramiX η α μ w =
      coordYCov η μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) := by
  rw [deSitterBeltramiX_def]

/-- Beltrami covariant physical momentum `p_μ = ξ̄_μ √(1 - α^2 ȳ^2)`. -/
noncomputable def deSitterBeltramiP (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι)
    (w : PhaseSpace ι) : ℝ :=
  coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)

theorem deSitterBeltramiP_def (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) :
    deSitterBeltramiP η α μ =
      fun w ↦ coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) :=
  funext fun _ ↦ by rw [deSitterBeltramiP]

@[simp, grind =] theorem deSitterBeltramiP_apply (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι)
    (w : PhaseSpace ι) : deSitterBeltramiP η α μ w =
      coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) := by rw [deSitterBeltramiP_def]

/-- Coincidence of `deSitterBeltramiX` with `uDepX` at `β = 0`. -/
theorem deSitterBeltramiX_eq_uDepX_zero (η : Matrix ι ι ℝ) (α : ℝ) :
    deSitterBeltramiX η α = uDepX η α 0 := by ext μ w; simp

/-- Coincidence of `deSitterBeltramiXCon` with `uDepXCon` at `β = 0`. -/
theorem deSitterBeltramiXCon_eq_uDepXCon_zero (η : Matrix ι ι ℝ) (α : ℝ) :
    deSitterBeltramiXCon η α = uDepXCon η α 0 := by ext μ w; simp

/-- Coincidence of `deSitterBeltramiP` with `uDepP`. -/
theorem deSitterBeltramiP_eq_uDepP (η : Matrix ι ι ℝ) (α : ℝ) :
    deSitterBeltramiP η α = uDepP η α := by ext μ w; simp

/-- Inverse Beltrami contravariant position map `ȳ^μ = x^μ / √(1 + α^2 x^2)`. -/
noncomputable def deSitterBeltramiInvYCon (η : Matrix ι ι ℝ) (α : ℝ)
    (xCon : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ xCon μ / Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon)

theorem deSitterBeltramiInvYCon_def (η : Matrix ι ι ℝ) (α : ℝ) (xCon : EuclideanSpace ℝ ι) :
    deSitterBeltramiInvYCon η α xCon =
      WithLp.toLp 2 fun μ ↦ xCon μ / Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon) := by
  rw [deSitterBeltramiInvYCon]

@[simp, grind =] theorem deSitterBeltramiInvYCon_apply (η : Matrix ι ι ℝ) (α : ℝ)
    (xCon : EuclideanSpace ℝ ι) (μ : ι) : deSitterBeltramiInvYCon η α xCon μ =
      xCon μ / Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon) := by rw [deSitterBeltramiInvYCon_def]

/-- Inverse Beltrami covariant position map `ȳ_μ = x_μ / √(1 + α^2 x^2)`. -/
noncomputable def deSitterBeltramiInvYCov (η : Matrix ι ι ℝ) (α : ℝ)
    (xCov : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ xCov μ / Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCov)

theorem deSitterBeltramiInvYCov_def (η : Matrix ι ι ℝ) (α : ℝ) (xCov : EuclideanSpace ℝ ι) :
    deSitterBeltramiInvYCov η α xCov =
      WithLp.toLp 2 fun μ ↦ xCov μ / Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCov) := by
  rw [deSitterBeltramiInvYCov]

@[simp, grind =] theorem deSitterBeltramiInvYCov_apply (η : Matrix ι ι ℝ) (α : ℝ)
    (xCov : EuclideanSpace ℝ ι) (μ : ι) : deSitterBeltramiInvYCov η α xCov μ =
      xCov μ / Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCov) := by rw [deSitterBeltramiInvYCov_def]

/-- Reconstructed fifth ambient position component `ȳ^4 = 1 / (α √(1 + α^2 x^2))`. -/
noncomputable def deSitterBeltramiInvYLast (η : Matrix ι ι ℝ) (α : ℝ)
    (xCon : EuclideanSpace ℝ ι) : ℝ :=
  1 / (α * Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon))

theorem deSitterBeltramiInvYLast_def (η : Matrix ι ι ℝ) (α : ℝ) (xCon : EuclideanSpace ℝ ι) :
    deSitterBeltramiInvYLast η α xCon =
      1 / (α * Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon)) := by rw [deSitterBeltramiInvYLast]

/-- Relation `α ȳ^4 = 1 / √(1 + α^2 x^2)` for `deSitterBeltramiInvYLast`. -/
theorem mul_deSitterBeltramiInvYLast (η : Matrix ι ι ℝ) {α : ℝ} (hα : α ≠ 0)
    (xCon : EuclideanSpace ℝ ι) : α * deSitterBeltramiInvYLast η α xCon =
      1 / Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon) := by
  rw [deSitterBeltramiInvYLast_def]; field_simp

/-- Inverse Beltrami covariant momentum map `ξ̄_μ = p_μ √(1 + α^2 x^2)`. -/
noncomputable def deSitterBeltramiInvXi (η : Matrix ι ι ℝ) (α : ℝ)
    (xCon pCov : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ pCov μ * Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon)

theorem deSitterBeltramiInvXi_def (η : Matrix ι ι ℝ) (α : ℝ)
    (xCon pCov : EuclideanSpace ℝ ι) : deSitterBeltramiInvXi η α xCon pCov =
      WithLp.toLp 2 fun μ ↦ pCov μ * Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon) := by
  rw [deSitterBeltramiInvXi]

@[simp, grind =] theorem deSitterBeltramiInvXi_apply (η : Matrix ι ι ℝ) (α : ℝ)
    (xCon pCov : EuclideanSpace ℝ ι) (μ : ι) : deSitterBeltramiInvXi η α xCon pCov μ =
      pCov μ * Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon) := by rw [deSitterBeltramiInvXi_def]

private theorem minkowskiNormSq_smul_dS (η : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    minkowskiNormSq η (c • v) = c ^ 2 * minkowskiNormSq η v := by
  simp only [minkowskiNormSq_def, minkowskiInner_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coincidence of `deSitterBeltramiInvYCov` with `uDepInvY` at `β = 0` when `α ≠ 0`. -/
theorem deSitterBeltramiInvYCov_eq_uDepInvY_zero (η : Matrix ι ι ℝ) {α : ℝ} (hα : α ≠ 0)
    (xCov pCov : EuclideanSpace ℝ ι) :
    deSitterBeltramiInvYCov η α xCov = uDepInvY η α 0 xCov pCov := by
  ext μ; simp only [deSitterBeltramiInvYCov_apply, uDepInvY_apply, zero_smul, zero_add,
    minkowskiNormSq_smul_dS, zero_mul, add_zero]; field_simp

/-- Coincidence of `deSitterBeltramiInvXi` with `uDepInvXi` at `β = 0` under `IsMinkowskiMetric`. -/
theorem deSitterBeltramiInvXi_eq_uDepInvXi_zero [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) (α : ℝ) (xCon pCov : EuclideanSpace ℝ ι) :
    deSitterBeltramiInvXi η α xCon pCov = uDepInvXi η α 0 (lowerVec η xCon) pCov := by
  ext μ; simp only [deSitterBeltramiInvXi_apply, uDepInvXi_apply, zero_smul, zero_add,
    minkowskiNormSq_smul_dS, minkowskiNormSq_lowerVec hη]

private theorem sqrt_one_add_beltramiXCon (η : Matrix ι ι ℝ) (α : ℝ) {w : PhaseSpace ι}
    (hw : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    Real.sqrt (1 + α ^ 2 * minkowskiNormSq η (WithLp.toLp 2 fun μ ↦ deSitterBeltramiXCon η α μ w)) =
      1 / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) := by
  set s := Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)
  have hs : 0 < s := Real.sqrt_pos.mpr hw
  have hs2 : s ^ 2 = 1 - α ^ 2 * minkowskiNormSq η w.1 := Real.sq_sqrt hw.le
  have hx_eq : (WithLp.toLp 2 fun μ ↦ deSitterBeltramiXCon η α μ w) = s⁻¹ • w.1 := by
    ext μ; simp [s, coordY_apply, div_eq_inv_mul]
  have h1x : 1 + α ^ 2 * minkowskiNormSq η (WithLp.toLp 2 fun μ ↦ deSitterBeltramiXCon η α μ w) =
      1 / s ^ 2 := by rw [hx_eq, minkowskiNormSq_smul_dS]; field_simp; linarith
  rw [h1x, one_div, Real.sqrt_inv, Real.sqrt_sq hs.le, one_div]

/-- Left-inverse recovery of `ȳ^μ` from Beltrami positions on `0 < 1 - α^2 ȳ^2`. -/
theorem deSitterBeltrami_leftInv_yCon (η : Matrix ι ι ℝ) (α : ℝ) {w : PhaseSpace ι}
    (hw : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    deSitterBeltramiInvYCon η α (WithLp.toLp 2 fun μ ↦ deSitterBeltramiXCon η α μ w) = w.1 := by
  have hs : Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  ext μ; rw [deSitterBeltramiInvYCon_apply, sqrt_one_add_beltramiXCon η α hw]
  simp only [deSitterBeltramiXCon_apply, coordY_apply]
  change (w.1 μ / _) / (1 / _) = w.1 μ; field_simp

/-- Left-inverse recovery of `ξ̄_μ` from Beltrami coordinates on `0 < 1 - α^2 ȳ^2`. -/
theorem deSitterBeltrami_leftInv_xi (η : Matrix ι ι ℝ) (α : ℝ) {w : PhaseSpace ι}
    (hw : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    deSitterBeltramiInvXi η α (WithLp.toLp 2 fun μ ↦ deSitterBeltramiXCon η α μ w)
      (WithLp.toLp 2 fun μ ↦ deSitterBeltramiP η α μ w) = w.2 := by
  have hs : Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  ext μ; rw [deSitterBeltramiInvXi_apply, sqrt_one_add_beltramiXCon η α hw]
  simp only [deSitterBeltramiP_apply, coordXi_apply]
  change (w.2 μ * _) * (1 / _) = w.2 μ; field_simp

private theorem one_sub_beltramiInvYCon (η : Matrix ι ι ℝ) (α : ℝ) {xCon : EuclideanSpace ℝ ι}
    (hx : 0 < 1 + α ^ 2 * minkowskiNormSq η xCon) :
    1 - α ^ 2 * minkowskiNormSq η (deSitterBeltramiInvYCon η α xCon) =
      1 / Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon) ^ 2 := by
  set S := Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon)
  have hS : 0 < S := Real.sqrt_pos.mpr hx
  have hS2 : S ^ 2 = 1 + α ^ 2 * minkowskiNormSq η xCon := Real.sq_sqrt hx.le
  have hy_eq : deSitterBeltramiInvYCon η α xCon = S⁻¹ • xCon := by
    ext μ; simp [S, div_eq_inv_mul]
  rw [hy_eq, minkowskiNormSq_smul_dS]; field_simp; linarith

/-- Right-inverse domain positivity: `0 < 1 + α^2 x^2` implies `0 < 1 - α^2 ȳ^2`. -/
theorem deSitterBeltramiInvYCon_domain (η : Matrix ι ι ℝ) (α : ℝ) {xCon : EuclideanSpace ℝ ι}
    (hx : 0 < 1 + α ^ 2 * minkowskiNormSq η xCon) :
    0 < 1 - α ^ 2 * minkowskiNormSq η (deSitterBeltramiInvYCon η α xCon) := by
  have hS : 0 < Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon) := Real.sqrt_pos.mpr hx
  rw [one_sub_beltramiInvYCon η α hx]; positivity

/-- Right-inverse recovery of Beltrami position `x^μ` on `0 < 1 + α^2 x^2`. -/
theorem deSitterBeltrami_rightInv_xCon (η : Matrix ι ι ℝ) (α : ℝ)
    {xCon : EuclideanSpace ℝ ι} (pCov : EuclideanSpace ℝ ι)
    (hx : 0 < 1 + α ^ 2 * minkowskiNormSq η xCon) (μ : ι) : deSitterBeltramiXCon η α μ
      (deSitterBeltramiInvYCon η α xCon, deSitterBeltramiInvXi η α xCon pCov) = xCon μ := by
  set S := Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon)
  have hS : 0 < S := Real.sqrt_pos.mpr hx
  rw [deSitterBeltramiXCon_apply, coordY_apply, one_sub_beltramiInvYCon η α hx, one_div,
    Real.sqrt_inv, Real.sqrt_sq hS.le, deSitterBeltramiInvYCon_apply]
  change (xCon μ / S) / S⁻¹ = xCon μ; field_simp

/-- Right-inverse recovery of Beltrami momentum `p_μ` on `0 < 1 + α^2 x^2`. -/
theorem deSitterBeltrami_rightInv_p (η : Matrix ι ι ℝ) (α : ℝ)
    {xCon : EuclideanSpace ℝ ι} (pCov : EuclideanSpace ℝ ι)
    (hx : 0 < 1 + α ^ 2 * minkowskiNormSq η xCon) (μ : ι) : deSitterBeltramiP η α μ
      (deSitterBeltramiInvYCon η α xCon, deSitterBeltramiInvXi η α xCon pCov) = pCov μ := by
  set S := Real.sqrt (1 + α ^ 2 * minkowskiNormSq η xCon)
  have hS : 0 < S := Real.sqrt_pos.mpr hx
  rw [deSitterBeltramiP_apply, coordXi_apply, one_sub_beltramiInvYCon η α hx, one_div,
    Real.sqrt_inv, Real.sqrt_sq hS.le, deSitterBeltramiInvXi_apply]
  change (pCov μ * S) * S⁻¹ = pCov μ; field_simp

end DeSitterBeltrami

private theorem upper_sheet_y_fifth_eq {α : ℝ} (hα : α ≠ 0) {yAmb : Fin 5 → ℝ}
    (hy : yAmb ∈ deSitterHyperboloid5 (1 / α)) (hpos : 0 ≤ α * yAmb 4) : α * yAmb 4 =
      Real.sqrt (1 - α ^ 2 * minkowskiNormSq minkowskiMetric4 (slice4Ambient5 yAmb)) := by
  rcases (mem_deSitterHyperboloid5_inv_iff_fifth_coord hα yAmb).mp hy with ⟨_, h1 | h2⟩
  · exact h1
  · have h0 : Real.sqrt (1 - α ^ 2 * minkowskiNormSq minkowskiMetric4 (slice4Ambient5 yAmb)) = 0 :=
      le_antisymm (by linarith) (Real.sqrt_nonneg _)
    rw [h0] at h2 ⊢; linarith

/-- On the upper sheet `0 ≤ α * yAmb 4`, `deSitterBeltramiXCon` equals `ȳ^μ / (α ȳ_4)`. -/
theorem deSitterBeltramiXCon_eq_fifth_div {α : ℝ} (hα : α ≠ 0) {yAmb : Fin 5 → ℝ}
    (hy : yAmb ∈ deSitterHyperboloid5 (1 / α)) (hpos : 0 ≤ α * yAmb 4)
    (ξAmb : Fin 5 → ℝ) (μ : Fin 4) :
    deSitterBeltramiXCon minkowskiMetric4 α μ (slice4Ambient5 yAmb, slice4Ambient5 ξAmb) =
      yAmb μ.castSucc / (α * yAmb 4) := by
  rw [deSitterBeltramiXCon_apply, coordY_apply, slice4Ambient5_apply,
    upper_sheet_y_fifth_eq hα hy hpos]

/-- On the upper sheet `0 ≤ α * yAmb 4`, `deSitterBeltramiP` equals `ξ̄_μ (α ȳ_4)`. -/
theorem deSitterBeltramiP_eq_fifth_mul {α : ℝ} (hα : α ≠ 0) {yAmb : Fin 5 → ℝ}
    (hy : yAmb ∈ deSitterHyperboloid5 (1 / α)) (hpos : 0 ≤ α * yAmb 4)
    (ξAmb : Fin 5 → ℝ) (μ : Fin 4) :
    deSitterBeltramiP minkowskiMetric4 α μ (slice4Ambient5 yAmb, slice4Ambient5 ξAmb) =
      ξAmb μ.castSucc * (α * yAmb 4) := by
  rw [deSitterBeltramiP_apply, coordXi_apply, slice4Ambient5_apply,
    upper_sheet_y_fifth_eq hα hy hpos]

/-- Reconstructed 5D ambient position `(x^μ / √(1 + α^2 x^2), 1 / (α √(1 + α^2 x^2)))`. -/
noncomputable def deSitterReconstructAmbientY (α : ℝ)
    (xCon : EuclideanSpace ℝ (Fin 4)) : Fin 5 → ℝ :=
  embedAmbient5 (deSitterBeltramiInvYCon minkowskiMetric4 α xCon)
    (deSitterBeltramiInvYLast minkowskiMetric4 α xCon)

theorem deSitterReconstructAmbientY_def (α : ℝ) (xCon : EuclideanSpace ℝ (Fin 4)) :
    deSitterReconstructAmbientY α xCon =
      embedAmbient5 (deSitterBeltramiInvYCon minkowskiMetric4 α xCon)
        (deSitterBeltramiInvYLast minkowskiMetric4 α xCon) := by
  rw [deSitterReconstructAmbientY]

/-- For `α ≠ 0` and `0 < 1 + α^2 x^2`, `deSitterReconstructAmbientY α xCon` lies on
`deSitterHyperboloid5 (1 / α)`. -/
theorem deSitterReconstructAmbientY_mem_deSitterHyperboloid5 {α : ℝ} (hα : α ≠ 0)
    {xCon : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 xCon) :
    deSitterReconstructAmbientY α xCon ∈ deSitterHyperboloid5 (1 / α) := by
  rw [mem_deSitterHyperboloid5_iff_slice4, deSitterReconstructAmbientY_def,
    slice4Ambient5_embedAmbient5, embedAmbient5_four, deSitterBeltramiInvYLast_def]
  have h1 := one_sub_beltramiInvYCon minkowskiMetric4 α hx
  set S := Real.sqrt (1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 xCon)
  have hS : 0 < S := Real.sqrt_pos.mpr hx
  change minkowskiNormSq _ _ + (1 / (α * S)) ^ 2 = (1 / α) ^ 2
  have hmul : α ^ 2 *
      (minkowskiNormSq minkowskiMetric4 (deSitterBeltramiInvYCon minkowskiMetric4 α xCon) +
        (1 / (α * S)) ^ 2) = α ^ 2 * (1 / α) ^ 2 := by field_simp at h1 ⊢; linarith
  exact mul_left_cancel₀ (sq_pos_of_ne_zero hα).ne' hmul

/-- For `α ≠ 0` and `0 < 1 + α^2 x^2`, the rescaled reconstructed 5D position lies in
`TauCeti.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin 4))`. -/
theorem deSitterReconstructAmbientY_mem_deSitterSpace {α : ℝ} (hα : α ≠ 0)
    {xCon : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 xCon) :
    splitAmbient5 (α • deSitterReconstructAmbientY α xCon) ∈
      TauCeti.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin 4)) :=
  (mem_deSitterHyperboloid5_inv_iff_mem_deSitterSpace hα _).mp
    (deSitterReconstructAmbientY_mem_deSitterHyperboloid5 hα hx)

/-! ### 3. Reduced de Sitter Action, Algebra, and Variational Equivalence -/

section DeSitterReducedAction

variable {ι : Type*} [Fintype ι]

/-- Reduced de Sitter phase-space Lagrangian
`L((x, p), (ẋ, ṗ)) = p_μ ẋ^μ - α^2 (x · p) (x_μ ẋ^μ) / (1 + α^2 x^2) - H(x, p)`. -/
noncomputable def deSitterReducedLagrangian (η : Matrix ι ι ℝ) (α : ℝ)
    (H : PhaseSpace ι → ℝ) (qv : PhaseSpace ι × PhaseSpace ι) : ℝ :=
  ⟪qv.1.2, qv.2.1⟫_ℝ -
    α ^ 2 * ⟪qv.1.1, qv.1.2⟫_ℝ * minkowskiInner η qv.1.1 qv.2.1 /
      (1 + α ^ 2 * minkowskiNormSq η qv.1.1) - H qv.1

theorem deSitterReducedLagrangian_def (η : Matrix ι ι ℝ) (α : ℝ) (H : PhaseSpace ι → ℝ) :
    deSitterReducedLagrangian η α H = fun qv ↦ ⟪qv.1.2, qv.2.1⟫_ℝ -
      α ^ 2 * ⟪qv.1.1, qv.1.2⟫_ℝ * minkowskiInner η qv.1.1 qv.2.1 /
        (1 + α ^ 2 * minkowskiNormSq η qv.1.1) - H qv.1 :=
  funext fun _ ↦ by rw [deSitterReducedLagrangian]

@[simp, grind =] theorem deSitterReducedLagrangian_apply (η : Matrix ι ι ℝ) (α : ℝ)
    (H : PhaseSpace ι → ℝ) (q v : PhaseSpace ι) : deSitterReducedLagrangian η α H (q, v) =
      ⟪q.2, v.1⟫_ℝ - α ^ 2 * ⟪q.1, q.2⟫_ℝ * minkowskiInner η q.1 v.1 /
        (1 + α ^ 2 * minkowskiNormSq η q.1) - H q := by rw [deSitterReducedLagrangian_def]

omit [Fintype ι] in
private theorem hasDerivAt_euc_apply [Finite ι] {v : ℝ → EuclideanSpace ℝ ι} {τ : ℝ}
    (hv : DifferentiableAt ℝ v τ) (μ : ι) : HasDerivAt (fun t ↦ v t μ) (deriv v τ μ) τ := by
  have := Fintype.ofFinite ι
  exact (EuclideanSpace.proj μ : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ
    hv.hasDerivAt

private theorem hasDerivAt_minkNormSq [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) {v : ℝ → EuclideanSpace ℝ ι} {τ : ℝ}
    (hv : DifferentiableAt ℝ v τ) :
    HasDerivAt (fun t ↦ minkowskiNormSq η (v t))
      (2 * minkowskiInner η (v τ) (deriv v τ)) τ := by
  have hsum : (fun t ↦ minkowskiNormSq η (v t)) = fun t ↦ ∑ μ, ∑ ν, η μ ν * (v t μ * v t ν) := by
    ext t; simp only [minkowskiNormSq_def, minkowskiInner_def]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  refine (HasDerivAt.fun_sum fun μ _ ↦ HasDerivAt.fun_sum fun ν _ ↦
    ((hasDerivAt_euc_apply hv μ).fun_mul (hasDerivAt_euc_apply hv ν)).const_mul
      (η μ ν)).congr_deriv ?_
  have hswap : (∑ μ, ∑ ν, η μ ν * deriv v τ μ * v τ ν) =
      ∑ ν, ∑ μ, η ν μ * v τ ν * deriv v τ μ := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ by
      rw [hη.apply_symm μ ν]; ring
  have hsplit : (∑ μ, ∑ ν, η μ ν * (deriv v τ μ * v τ ν + v τ μ * deriv v τ ν)) =
      (∑ μ, ∑ ν, η μ ν * deriv v τ μ * v τ ν) + ∑ μ, ∑ ν, η μ ν * v τ μ * deriv v τ ν := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hswap, ← minkowskiInner_def]; ring

private theorem hasDerivAt_sqrt_one_add [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) (α : ℝ) {xCon : ℝ → EuclideanSpace ℝ ι} {τ : ℝ}
    (hx : DifferentiableAt ℝ xCon τ) (hdom : 0 < 1 + α ^ 2 * minkowskiNormSq η (xCon τ)) :
    HasDerivAt (fun t ↦ Real.sqrt (1 + α ^ 2 * minkowskiNormSq η (xCon t)))
      (α ^ 2 * minkowskiInner η (xCon τ) (deriv xCon τ) /
        Real.sqrt (1 + α ^ 2 * minkowskiNormSq η (xCon τ))) τ := by
  set S := Real.sqrt (1 + α ^ 2 * minkowskiNormSq η (xCon τ))
  have hS : 0 < S := Real.sqrt_pos.mpr hdom
  refine ((((hasDerivAt_minkNormSq hη hx).const_mul (α ^ 2)).const_add 1).sqrt
    hdom.ne').congr_deriv ?_
  change (α ^ 2 * (2 * minkowskiInner η (xCon τ) (deriv xCon τ))) / (2 * S) = _
  field_simp

/-- Exact kinetic time-derivative identity along a differentiable curve `x(t)` on
`0 < 1 + α^2 x^2`:
`∑ μ, ξ̄_μ(τ) (d/dτ ȳ^μ)(τ) = p_μ ẋ^μ - α^2 (x · p) (x_μ ẋ^μ) / (1 + α^2 x^2)`. -/
theorem deSitter_kinetic_change_of_variables [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) (α : ℝ) {xCon : ℝ → EuclideanSpace ℝ ι}
    (pCov : ℝ → EuclideanSpace ℝ ι) {τ : ℝ} (hx : DifferentiableAt ℝ xCon τ)
    (hdom : 0 < 1 + α ^ 2 * minkowskiNormSq η (xCon τ)) :
    (∑ μ, deSitterBeltramiInvXi η α (xCon τ) (pCov τ) μ *
        deriv (fun t ↦ deSitterBeltramiInvYCon η α (xCon t) μ) τ) =
      ⟪pCov τ, deriv xCon τ⟫_ℝ -
        α ^ 2 * ⟪xCon τ, pCov τ⟫_ℝ * minkowskiInner η (xCon τ) (deriv xCon τ) /
          (1 + α ^ 2 * minkowskiNormSq η (xCon τ)) := by
  set S : ℝ → ℝ := fun t ↦ Real.sqrt (1 + α ^ 2 * minkowskiNormSq η (xCon t))
  have hS_pos : 0 < S τ := Real.sqrt_pos.mpr hdom
  have hS_sq : S τ ^ 2 = 1 + α ^ 2 * minkowskiNormSq η (xCon τ) := Real.sq_sqrt hdom.le
  have hy_deriv : ∀ μ, deriv (fun t ↦ deSitterBeltramiInvYCon η α (xCon t) μ) τ =
      (deriv xCon τ μ * S τ -
        xCon τ μ * (α ^ 2 * minkowskiInner η (xCon τ) (deriv xCon τ) / S τ)) / S τ ^ 2 :=
    fun μ ↦ by
      rw [show (fun t ↦ deSitterBeltramiInvYCon η α (xCon t) μ) = fun t ↦ xCon t μ / S t from
        funext fun t ↦ deSitterBeltramiInvYCon_apply η α _ μ]
      exact ((hasDerivAt_euc_apply hx μ).fun_div
        (hasDerivAt_sqrt_one_add hη α hx hdom) hS_pos.ne').deriv
  simp_rw [hy_deriv, deSitterBeltramiInvXi_apply]
  change (∑ μ, (pCov τ μ * S τ) * ((deriv xCon τ μ * S τ -
      xCon τ μ * (α ^ 2 * minkowskiInner η (xCon τ) (deriv xCon τ) / S τ)) / S τ ^ 2)) = _
  have hterm : ∀ μ, (pCov τ μ * S τ) * ((deriv xCon τ μ * S τ -
        xCon τ μ * (α ^ 2 * minkowskiInner η (xCon τ) (deriv xCon τ) / S τ)) / S τ ^ 2) =
      pCov τ μ * deriv xCon τ μ - xCon τ μ * pCov τ μ *
        (α ^ 2 * minkowskiInner η (xCon τ) (deriv xCon τ) / S τ ^ 2) := fun _ ↦ by
    change (_ * S τ) * ((_ * S τ - _ * (_ / S τ)) / S τ ^ 2) = _; field_simp
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hS_sq]
  rw [real_inner_comm (deriv xCon τ) (pCov τ), real_inner_comm (pCov τ) (xCon τ),
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]; ring

end DeSitterReducedAction

/-- Along the 5D hyperboloid lift `yAmb τ = deSitterReconstructAmbientY α (xCon τ)` in the
momentum gauge `ξ̄_4 = 0`, `deSitterAmbientLagrangian` reduces to `deSitterReducedLagrangian`. -/
theorem deSitterAmbientLagrangian_eq_deSitterReducedLagrangian {α : ℝ} (hα : α ≠ 0)
    (H5 : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (H4 : PhaseSpace (Fin 4) → ℝ)
    {xCon : ℝ → EuclideanSpace ℝ (Fin 4)} (pCov : ℝ → EuclideanSpace ℝ (Fin 4)) {τ : ℝ}
    (hx : DifferentiableAt ℝ xCon τ)
    (hdom : 0 < 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (xCon τ)) (lam : ℝ)
    (hH : H5 (deSitterReconstructAmbientY α (xCon τ))
        (embedAmbient5 (deSitterBeltramiInvXi minkowskiMetric4 α (xCon τ) (pCov τ)) 0) =
        H4 (xCon τ, pCov τ)) :
    let yAmb : ℝ → Fin 5 → ℝ := fun t ↦ deSitterReconstructAmbientY α (xCon t)
    deSitterAmbientLagrangian α H5 (yAmb τ) (deriv yAmb τ)
      (embedAmbient5 (deSitterBeltramiInvXi minkowskiMetric4 α (xCon τ) (pCov τ)) 0) lam =
      deSitterReducedLagrangian minkowskiMetric4 α H4
        ((xCon τ, pCov τ), (deriv xCon τ, deriv pCov τ)) := by
  intro yAmb
  rw [deSitterAmbientLagrangian_of_mem_deSitterHyperboloid5 H5
    (deSitterReconstructAmbientY_mem_deSitterHyperboloid5 hα hdom) _ _ lam, hH]
  set S : ℝ → ℝ := fun t ↦ Real.sqrt (1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (xCon t))
  have hS_pos : 0 < S τ := Real.sqrt_pos.mpr hdom
  have hS_diff : DifferentiableAt ℝ S τ :=
    (hasDerivAt_sqrt_one_add isMinkowskiMetric_minkowskiMetric4 α hx hdom).differentiableAt
  have hy_diff : ∀ A : Fin 5, DifferentiableAt ℝ (fun t ↦ yAmb t A) τ := Fin.lastCases
    (by
      rw [show (fun t ↦ yAmb t (Fin.last 4)) = fun t ↦ 1 / (α * S t) from funext fun _ ↦ (by
        dsimp only [yAmb]; rw [deSitterReconstructAmbientY_def, show (Fin.last 4 : Fin 5) = 4
          from rfl, embedAmbient5_four, deSitterBeltramiInvYLast_def])]
      exact (differentiableAt_const _).div (hS_diff.const_mul α) (mul_ne_zero hα hS_pos.ne'))
    (fun μ ↦ by
      rw [show (fun t ↦ yAmb t μ.castSucc) = fun t ↦ xCon t μ / S t from funext fun _ ↦ (by
        dsimp only [yAmb]; rw [deSitterReconstructAmbientY_def, embedAmbient5_castSucc,
          deSitterBeltramiInvYCon_apply])]
      exact (hasDerivAt_euc_apply hx μ).differentiableAt.div hS_diff hS_pos.ne')
  rw [(hasDerivAt_pi.mpr fun A ↦ (hy_diff A).hasDerivAt).deriv, Fin.sum_univ_castSucc,
    show (Fin.last 4 : Fin 5) = 4 from rfl, embedAmbient5_four, zero_mul, add_zero]
  simp only [embedAmbient5_castSucc]
  have hcast : ∀ μ : Fin 4, (fun t ↦ yAmb t μ.castSucc) =
      fun t ↦ deSitterBeltramiInvYCon minkowskiMetric4 α (xCon t) μ := fun μ ↦ funext fun _ ↦ by
    dsimp only [yAmb]; rw [deSitterReconstructAmbientY_def, embedAmbient5_castSucc]
  simp_rw [hcast]
  rw [deSitter_kinetic_change_of_variables isMinkowskiMetric_minkowskiMetric4 α pCov hx hdom,
    deSitterReducedLagrangian_apply]

section DeSitterDynamics

variable {ι : Type*} [Fintype ι]

private theorem contDiff_invZ_dS : ContDiff ℝ ⊤ (invZ (ι := ι)) := by
  rw [invZ_def]; exact ContDiff.sum fun ρ _ ↦ (contDiff_coordY ρ).mul (contDiff_coordXi ρ)

private theorem contDiff_coordYCov_dS (η : Matrix ι ι ℝ) (μ : ι) :
    ContDiff ℝ ⊤ (coordYCov η μ) := by
  rw [show coordYCov η μ = fun q ↦ ∑ ρ, η μ ρ * coordY ρ q from funext (coordYCov_eq_sum η μ)]
  exact ContDiff.sum fun ρ _ ↦ contDiff_const.mul (contDiff_coordY ρ)

private theorem contDiff_invU_dS (η : Matrix ι ι ℝ) : ContDiff ℝ ⊤ (invU η) := by
  rw [invU_def]
  exact contDiff_const.mul (ContDiff.sum fun ρ _ ↦
    (contDiff_coordYCov_dS η ρ).mul (contDiff_coordY ρ))

private theorem contDiff_invV_dS (η : Matrix ι ι ℝ) : ContDiff ℝ ⊤ (invV η) := by
  rw [invV_def]; refine contDiff_const.mul (ContDiff.sum fun ρ _ ↦ ?_)
  rw [show coordXiCon η ρ = fun q ↦ ∑ σ, η ρ σ * coordXi σ q from funext (coordXiCon_eq_sum η ρ)]
  exact (contDiff_coordXi ρ).mul (ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_coordXi σ))

omit [Fintype ι] in
private theorem differentiableAt_div_dS [Finite ι] {F G : PhaseSpace ι → ℝ} {q : PhaseSpace ι}
    (hF : DifferentiableAt ℝ F q) (hG : DifferentiableAt ℝ G q) (hq : G q ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ F w / G w) q := by
  have := Fintype.ofFinite ι
  simpa only [div_eq_mul_inv] using hF.fun_mul (hG.fun_inv hq)

private theorem diff_dS_den (η : Matrix ι ι ℝ) (α : ℝ) (q : PhaseSpace ι) :
    DifferentiableAt ℝ (fun w ↦ 1 + 2 * α ^ 2 * invU η w) q :=
  (differentiableAt_const _).fun_add
    ((differentiableAt_const _).fun_mul (differentiableAt_invU η q))

private theorem diff_dS_num (η : Matrix ι ι ℝ) (α : ℝ) (ρ : ι) (q : PhaseSpace ι) :
    DifferentiableAt ℝ (fun w ↦ α ^ 2 * invZ w * coordYCov η ρ w) q :=
  ((differentiableAt_const _).fun_mul (differentiableAt_invZ q)).fun_mul
    (differentiableAt_coordYCov η ρ q)

private theorem diff_dS_invV (η : Matrix ι ι ℝ) (q : PhaseSpace ι) :
    DifferentiableAt ℝ (fun w ↦ 2 * invV η w) q :=
  (differentiableAt_const _).fun_mul (differentiableAt_invV η q)

private theorem diff_dS_invZ2 (α : ℝ) (q : PhaseSpace ι) :
    DifferentiableAt ℝ (fun w ↦ α ^ 2 * (invZ w * invZ w)) q :=
  (differentiableAt_const _).fun_mul ((differentiableAt_invZ q).fun_mul (differentiableAt_invZ q))

private theorem dS_den_eq (η : Matrix ι ι ℝ) (α : ℝ) (q : PhaseSpace ι) :
    1 + 2 * α ^ 2 * invU η q = 1 + α ^ 2 * minkowskiNormSq η q.1 := by
  rw [invU_eq_minkowskiNormSq]; ring

private noncomputable def deSitterFormA (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι)
    (q : PhaseSpace ι) : ℝ :=
  q.2 μ - α ^ 2 * ⟪q.1, q.2⟫_ℝ * lowerVec η q.1 μ / (1 + α ^ 2 * minkowskiNormSq η q.1)

private theorem deSitterFormA_eq_inv (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) :
    deSitterFormA η α μ = fun q ↦
      coordXi μ q - α ^ 2 * invZ q * coordYCov η μ q / (1 + 2 * α ^ 2 * invU η q) := by
  ext q
  simp only [deSitterFormA, coordXi_apply, invZ_eq_inner, coordYCov_apply, invU_eq_minkowskiNormSq]
  ring_nf

private theorem contDiffAt_deSitterFormA (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) {q : PhaseSpace ι}
    (hdom : 1 + α ^ 2 * minkowskiNormSq η q.1 ≠ 0) :
    ContDiffAt ℝ 2 (deSitterFormA η α μ) q := by
  rw [deSitterFormA_eq_inv]
  have hnum : ContDiff ℝ ⊤ (fun w : PhaseSpace ι ↦ α ^ 2 * invZ w * coordYCov η μ w) :=
    (contDiff_const.mul contDiff_invZ_dS).mul (contDiff_coordYCov_dS η μ)
  have hden : ContDiff ℝ ⊤ (fun w : PhaseSpace ι ↦ 1 + 2 * α ^ 2 * invU η w) :=
    contDiff_const.add (contDiff_const.mul (contDiff_invU_dS η))
  have hden_ne : 1 + 2 * α ^ 2 * invU η q ≠ 0 := by
    rw [invU_eq_minkowskiNormSq]; convert hdom using 1; ring
  exact ((contDiff_coordXi μ).contDiffAt.sub
    (hnum.contDiffAt.div hden.contDiffAt hden_ne)).of_le le_top

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- The Beltrami physical coordinates `(deSitterBeltramiX η α, deSitterBeltramiP η α)` satisfy
the projective de Sitter Poisson algebra on `0 < 1 - α^2 ȳ^2`. -/
theorem isDeSitterBrackets_deSitterBeltrami (hη : IsMinkowskiMetric η) (α : ℝ)
    {w : PhaseSpace ι} (hw : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    IsDeSitterBrackets η α (deSitterBeltramiX η α) (deSitterBeltramiP η α) w := by
  let f : PhaseSpace ι → ℝ := fun w' ↦ 1 - 2 * α ^ 2 * invU η w'
  let a : PhaseSpace ι → ℝ := fun w' ↦ 1 / Real.sqrt (f w')
  let z0 : PhaseSpace ι → ℝ := fun _ ↦ 0
  let d : PhaseSpace ι → ℝ := fun w' ↦ Real.sqrt (f w')
  have hf_pos : 0 < f w := by
    have hfw : f w = 1 - α ^ 2 * minkowskiNormSq η w.1 := by
      simp only [f, invU_eq_minkowskiNormSq]; ring
    exact hfw ▸ hw
  set s := d w; have hs_pos : 0 < s := Real.sqrt_pos.mpr hf_pos
  have hf_inv : HasInvariantPartials η f w (-2 * α ^ 2) 0 0 := by
    have h1 := (hasInvariantPartials_const η 1 w).sub
      ((hasInvariantPartials_invU hη w).const_mul (2 * α ^ 2))
    exact ⟨h1.diff, fun μ ↦ by rw [h1.partialY_eq]; ring, fun μ ↦ by rw [h1.partialXi_eq]; ring⟩
  have hd : HasInvariantPartials η d w (-(α ^ 2) / s) 0 0 := by
    have h1 := hf_inv.sqrt hf_pos.ne'
    refine ⟨h1.diff, fun μ ↦ ?_, fun μ ↦ by rw [h1.partialXi_eq]; simp⟩
    have hd0 : (-2 * α ^ 2) / (2 * d w) = -(α ^ 2) / s := by change _ / (2 * s) = _; field_simp
    rw [h1.partialY_eq]; simp only [zero_div]; rw [hd0]
  have hz0 : HasInvariantPartials η z0 w 0 0 0 := hasInvariantPartials_const η 0 w
  have ha : HasInvariantPartials η a w (α ^ 2 / s ^ 3) 0 0 := by
    have h1 := (hasInvariantPartials_const η 1 w).div hd hs_pos.ne'
    refine ⟨h1.diff, fun μ ↦ ?_, fun μ ↦ by rw [h1.partialXi_eq]; simp⟩
    have ha0 : (0 * d w - 1 * (-(α ^ 2) / s)) / d w ^ 2 = α ^ 2 / s ^ 3 := by
      change (0 * s - 1 * (-(α ^ 2) / s)) / s ^ 2 = α ^ 2 / s ^ 3; field_simp; ring
    rw [h1.partialY_eq, ha0]; simp only [zero_mul, mul_zero, sub_self, zero_div]
  have hx_eq : deSitterBeltramiX η α = ansatzX η a z0 := by
    ext μ w'; simp only [deSitterBeltramiX_apply, ansatzX_apply, a, z0, f,
      invU_eq_minkowskiNormSq, zero_mul, add_zero, div_eq_inv_mul]; ring_nf
  have hp_eq : deSitterBeltramiP η α = ansatzP η z0 d := by
    ext μ w'; simp only [deSitterBeltramiP_apply, ansatzP_apply, d, z0, f,
      invU_eq_minkowskiNormSq, zero_mul, zero_add]; ring_nf
  have hcoeff : AreAnsatzCoefficients η α 0 a z0 z0 d w (α ^ 2 / s ^ 3) 0 0 0 0 0 0 0 0
      (-(α ^ 2) / s) 0 0 := by
    refine ⟨ha, hz0, hz0, hd, by simp [z0], ?_, ?_⟩
    · change 2 * invU η w * (0 * 0 - 0 * (-(α ^ 2) / s)) + 2 * invV η w * (0 * 0 - 0 * 0) +
        invZ w * (0 * 0 - 0 * (-(α ^ 2) / s)) + (z0 w * 0 + s * 0) - z0 w * 0 -
        s * (-(α ^ 2) / s) = α ^ 2
      simp only [z0]; field_simp; ring
    · change (1 / s) * s - 0 * 0 = 1; field_simp; ring
  rw [hx_eq, hp_eq]
  refine ⟨fun μ ν ↦ by rw [hcoeff.canonicalBracket_ansatzX_ansatzX hη μ ν]; ring,
    fun μ ν ↦ hcoeff.canonicalBracket_ansatzP_ansatzP hη μ ν, fun μ ν ↦ ?_⟩
  rw [canonicalBracket_ansatzX_ansatzP hη ha hz0 hz0 hd μ ν, ha.canonicalBracket_eq hη hd,
    ha.canonicalBracket_eq hη hz0, canonicalBracket_self z0 w, hz0.canonicalBracket_eq hη hd]
  simp only [ansatzX_apply, z0, a, d]
  have hfs : Real.sqrt (f w) = s := rfl
  rw [hfs]; field_simp; ring

/-- Intrinsic de Sitter Poisson bracket on physical phase space `(x^μ, p_μ) : PhaseSpace ι`:
`{F, G}_{dS} = ∑_{μ,ν} [(δ^μ_ν + α^2 x^μ x_ν) (∂F/∂x^μ ∂G/∂p_ν - ∂F/∂p_ν ∂G/∂x^μ) +
  α^2 (x_μ p_ν - x_ν p_μ) ∂F/∂p_μ ∂G/∂p_ν]`. -/
noncomputable def deSitterPhaseBracket (η : Matrix ι ι ℝ) (α : ℝ)
    (F G : PhaseSpace ι → ℝ) (q : PhaseSpace ι) : ℝ :=
  ∑ μ, ∑ ν,
    (((if μ = ν then 1 else 0) + α ^ 2 * q.1 μ * lowerVec η q.1 ν) *
        (partialY μ F q * partialXi ν G q - partialXi ν F q * partialY μ G q) +
      α ^ 2 * (lowerVec η q.1 μ * q.2 ν - lowerVec η q.1 ν * q.2 μ) *
        partialXi μ F q * partialXi ν G q)

theorem deSitterPhaseBracket_def (η : Matrix ι ι ℝ) (α : ℝ)
    (F G : PhaseSpace ι → ℝ) (q : PhaseSpace ι) : deSitterPhaseBracket η α F G q = ∑ μ, ∑ ν,
      (((if μ = ν then 1 else 0) + α ^ 2 * q.1 μ * lowerVec η q.1 ν) *
          (partialY μ F q * partialXi ν G q - partialXi ν F q * partialY μ G q) +
        α ^ 2 * (lowerVec η q.1 μ * q.2 ν - lowerVec η q.1 ν * q.2 μ) *
          partialXi μ F q * partialXi ν G q) := by
  rw [deSitterPhaseBracket]

/-- Evaluation of `{x^μ, H}_{dS}` in `deSitterPhaseBracket`. -/
theorem deSitterPhaseBracket_coordY_left (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι)
    (H : PhaseSpace ι → ℝ) (q : PhaseSpace ι) :
    deSitterPhaseBracket η α (coordY μ) H q =
      partialXi μ H q + α ^ 2 * q.1 μ * ∑ ν, lowerVec η q.1 ν * partialXi ν H q := by
  rw [deSitterPhaseBracket_def]; simp only [partialY_coordY, partialXi_coordY, zero_mul, sub_zero]
  have h1 : ∀ α_i ν,
      ((if α_i = ν then 1 else 0) + α ^ 2 * q.1 α_i * lowerVec η q.1 ν) *
          ((if μ = α_i then 1 else 0) * partialXi ν H q) +
        α ^ 2 * (lowerVec η q.1 α_i * q.2 ν - lowerVec η q.1 ν * q.2 α_i) * 0 *
          partialXi ν H q =
      if α_i = μ then
        ((if μ = ν then 1 else 0) + α ^ 2 * q.1 μ * lowerVec η q.1 ν) * partialXi ν H q
      else 0 := fun α_i ν ↦ by
    simp only [eq_comm (a := μ) (b := α_i)]; by_cases hα : α_i = μ <;> simp [hα]
  simp_rw [h1]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation of `{p_μ, H}_{dS}` in `deSitterPhaseBracket`. -/
theorem deSitterPhaseBracket_coordXi_left (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι)
    (H : PhaseSpace ι → ℝ) (q : PhaseSpace ι) :
    deSitterPhaseBracket η α (coordXi μ) H q =
      -partialY μ H q - α ^ 2 * lowerVec η q.1 μ * (∑ ν, q.1 ν * partialY ν H q) +
        α ^ 2 * ∑ ν, (lowerVec η q.1 μ * q.2 ν - lowerVec η q.1 ν * q.2 μ) * partialXi ν H q := by
  rw [deSitterPhaseBracket_def]
  simp only [partialY_coordXi, partialXi_coordXi, zero_mul, zero_sub, Finset.sum_add_distrib]
  have h1 : ∀ ρ ν,
      ((if ρ = ν then 1 else 0) + α ^ 2 * q.1 ρ * lowerVec η q.1 ν) *
          -((if μ = ν then 1 else 0) * partialY ρ H q) =
      if ν = μ then -((if ρ = μ then 1 else 0) + α ^ 2 * q.1 ρ * lowerVec η q.1 μ) *
        partialY ρ H q else 0 := fun ρ ν ↦ by
    rcases eq_or_ne ν μ with rfl | hν
    · simp; ring
    · simp [hν, hν.symm]
  have h2 : ∀ ρ ν, α ^ 2 * (lowerVec η q.1 ρ * q.2 ν - lowerVec η q.1 ν * q.2 ρ) *
      (if μ = ρ then 1 else 0) * partialXi ν H q = if ρ = μ then α ^ 2 *
        (lowerVec η q.1 μ * q.2 ν - lowerVec η q.1 ν * q.2 μ) * partialXi ν H q else 0 :=
    fun ρ ν ↦ by
      rcases eq_or_ne ρ μ with rfl | hρ
      · simp
      · simp [hρ, hρ.symm]
  simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.mul_sum]
  congr 1
  · rw [neg_add, sub_eq_add_neg, add_right_inj, neg_inj]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem deSitterReduced_eq_poincareCartan (hη : IsMinkowskiMetric η) (α : ℝ)
    (H : PhaseSpace ι → ℝ) :
    deSitterReducedLagrangian η α H =
      poincareCartanLagrangian (deSitterFormA η α) (fun _ _ ↦ 0) H := by
  ext ⟨q, v⟩; rw [deSitterReducedLagrangian_apply, poincareCartanLagrangian_apply]
  simp only [deSitterFormA, zero_mul, Finset.sum_const_zero, add_zero]
  have h1 : (∑ μ, q.2 μ * v.1 μ) = ⟪q.2, v.1⟫_ℝ := by
    rw [real_inner_comm, PiLp.inner_apply]; simp [RCLike.inner_apply]
  have hm : minkowskiInner η q.1 v.1 = ∑ μ, lowerVec η q.1 μ * v.1 μ := by
    rw [← inner_lowerVec_left hη q.1 v.1, real_inner_comm, PiLp.inner_apply]
    simp [RCLike.inner_apply]
  have h2 : (∑ μ, (q.2 μ - α ^ 2 * ⟪q.1, q.2⟫_ℝ * lowerVec η q.1 μ /
        (1 + α ^ 2 * minkowskiNormSq η q.1)) * v.1 μ) =
      ⟪q.2, v.1⟫_ℝ - α ^ 2 * ⟪q.1, q.2⟫_ℝ * minkowskiInner η q.1 v.1 /
        (1 + α ^ 2 * minkowskiNormSq η q.1) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, h1, hm, Finset.mul_sum, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2]

private theorem partialXi_deSitterFormA (η : Matrix ι ι ℝ) (α : ℝ) (ν ρ : ι)
    {q : PhaseSpace ι} (hdom : 1 + α ^ 2 * minkowskiNormSq η q.1 ≠ 0) :
    partialXi ν (deSitterFormA η α ρ) q = (if ν = ρ then 1 else 0) -
      α ^ 2 * q.1 ν * lowerVec η q.1 ρ / (1 + α ^ 2 * minkowskiNormSq η q.1) := by
  have hD_eq := dS_den_eq η α q
  have hd_num := diff_dS_num η α ρ q; have hd_den := diff_dS_den η α q
  rw [deSitterFormA_eq_inv,
    partialXi_sub ν (differentiableAt_coordXi ρ q)
      (differentiableAt_div_dS hd_num hd_den (hD_eq ▸ hdom)),
    partialXi_div ν hd_num hd_den (hD_eq ▸ hdom),
    partialXi_mul ν ((differentiableAt_const _).fun_mul (differentiableAt_invZ q))
      (differentiableAt_coordYCov η ρ q),
    partialXi_const_mul ν (α ^ 2) (differentiableAt_invZ q),
    partialXi_add ν (differentiableAt_const _) ((differentiableAt_const _).fun_mul
      (differentiableAt_invU η q)),
    partialXi_const_mul ν (2 * α ^ 2) (differentiableAt_invU η q)]
  simp only [partialXi_coordXi, partialXi_coordYCov, partialXi_invZ, partialXi_const,
    partialXi_invU, coordY_apply, coordYCov_apply, hD_eq, mul_zero, zero_add, add_zero, sub_zero,
    eq_comm (a := ρ) (b := ν)]
  field_simp

private theorem partialY_deSitterFormA (hη : IsMinkowskiMetric η) (α : ℝ) (α_i γ_i : ι)
    {q : PhaseSpace ι} (hdom : 1 + α ^ 2 * minkowskiNormSq η q.1 ≠ 0) :
    partialY α_i (deSitterFormA η α γ_i) q =
      -((α ^ 2 * (q.2 α_i * lowerVec η q.1 γ_i + invZ q * η γ_i α_i) *
          (1 + α ^ 2 * minkowskiNormSq η q.1) -
        α ^ 2 * invZ q * lowerVec η q.1 γ_i * (2 * α ^ 2 * lowerVec η q.1 α_i)) /
        (1 + α ^ 2 * minkowskiNormSq η q.1) ^ 2) := by
  have hD_eq := dS_den_eq η α q
  have hd_num := diff_dS_num η α γ_i q; have hd_den := diff_dS_den η α q
  rw [deSitterFormA_eq_inv,
    partialY_sub α_i (differentiableAt_coordXi γ_i q)
      (differentiableAt_div_dS hd_num hd_den (hD_eq ▸ hdom)),
    partialY_div α_i hd_num hd_den (hD_eq ▸ hdom),
    partialY_mul α_i ((differentiableAt_const _).fun_mul (differentiableAt_invZ q))
      (differentiableAt_coordYCov η γ_i q),
    partialY_const_mul α_i (α ^ 2) (differentiableAt_invZ q),
    partialY_add α_i (differentiableAt_const _) ((differentiableAt_const _).fun_mul
      (differentiableAt_invU η q)),
    partialY_const_mul α_i (2 * α ^ 2) (differentiableAt_invU η q)]
  simp only [partialY_coordXi, partialY_coordYCov, partialY_invZ, partialY_const,
    partialY_invU hη, coordXi_apply, coordYCov_apply, hD_eq, zero_add, zero_sub]
  ring

private theorem partialY_deSitterFormA_sub (hη : IsMinkowskiMetric η) (α : ℝ) (ν ρ : ι)
    {q : PhaseSpace ι} (hdom : 1 + α ^ 2 * minkowskiNormSq η q.1 ≠ 0) :
    partialY ν (deSitterFormA η α ρ) q - partialY ρ (deSitterFormA η α ν) q =
      α ^ 2 * (lowerVec η q.1 ν * q.2 ρ - lowerVec η q.1 ρ * q.2 ν) /
        (1 + α ^ 2 * minkowskiNormSq η q.1) := by
  rw [partialY_deSitterFormA hη α ν ρ hdom, partialY_deSitterFormA hη α ρ ν hdom, hη.apply_symm ρ ν]
  field_simp; ring

private theorem sherman_morrison_dS_iff {a b u v : ι → ℝ} {α D : ℝ}
    (hD_eq : D = 1 + α ^ 2 * ∑ ρ, a ρ * b ρ) (hD : D ≠ 0) :
    (∀ ν, (∑ ρ, ((if ν = ρ then 1 else 0) - α ^ 2 * a ν * b ρ / D) * u ρ) = v ν) ↔
      ∀ μ, u μ = v μ + α ^ 2 * a μ * ∑ ν, b ν * v ν := by
  have hlhs : ∀ ν, (∑ ρ, ((if ν = ρ then 1 else 0) - α ^ 2 * a ν * b ρ / D) * u ρ) =
      u ν - α ^ 2 * a ν * (∑ ρ, b ρ * u ρ) / D := fun ν ↦ by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hlhs]
  set Su := ∑ ρ, b ρ * u ρ; set Sv := ∑ ν, b ν * v ν; set Sab := ∑ ρ, a ρ * b ρ
  constructor
  · intro h
    have hu : ∀ ν, u ν = v ν + α ^ 2 * a ν * Su / D := fun ν ↦ by linarith [h ν]
    have hSu : Su = Sv + α ^ 2 * Sab * (Su / D) := by
      change (∑ ν, b ν * u ν) = Sv + α ^ 2 * (∑ ν, a ν * b ν) * (Su / D)
      simp only [hu, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : Su = Su / D + α ^ 2 * Sab * (Su / D) := by
      calc Su = D * (Su / D) := (mul_div_cancel₀ Su hD).symm
        _ = (1 + α ^ 2 * Sab) * (Su / D) := by rw [hD_eq]
        _ = Su / D + α ^ 2 * Sab * (Su / D) := by ring
    have hSuD : Su / D = Sv := by linarith
    intro μ; have hμ := hu μ; rw [mul_div_assoc, hSuD] at hμ; exact hμ
  · intro h
    have hSu : Su = D * Sv := by
      change (∑ μ, b μ * u μ) = _; simp_rw [h, mul_add, Finset.sum_add_distrib, hD_eq]
      have h2 : (∑ x, b x * (α ^ 2 * a x * Sv)) = α ^ 2 * Sab * Sv := by
        simp only [Sab, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h2]; ring
    intro ν; rw [hSu, h ν]; field_simp; ring

/-- Equivalence between `TauCeti.IsActionStationary` for `deSitterReducedLagrangian η α H` and
the de Sitter Hamiltonian equations `(ẋ^μ, ṗ_μ) = ({x^μ, H}_{dS}, {p_μ, H}_{dS})` on
`0 < 1 + α^2 x^2`. -/
theorem isActionStationary_deSitterReducedLagrangian_iff (hη : IsMinkowskiMetric η) (α : ℝ)
    {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞) {H : PhaseSpace ι → ℝ}
    {γ : ℝ → PhaseSpace ι} {a b : ℝ} (hγ : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ n γ t)
    (hH : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 H (γ t))
    (hdom : ∀ t ∈ Set.uIcc a b, 0 < 1 + α ^ 2 * minkowskiNormSq η (γ t).1) :
    TauCeti.IsActionStationary n (fun _ ↦ deSitterReducedLagrangian η α H) γ a b ↔
      ∀ t ∈ Set.uIoo a b,
        (∀ μ, (deriv γ t).1 μ = deSitterPhaseBracket η α (coordY μ) H (γ t)) ∧
        (∀ μ, (deriv γ t).2 μ = deSitterPhaseBracket η α (coordXi μ) H (γ t)) := by
  rw [deSitterReduced_eq_poincareCartan hη α H, isActionStationary_poincareCartan_iff hn hn' hγ
    (fun t ht μ ↦ contDiffAt_deSitterFormA η α μ (hdom t ht).ne')
    (fun _ _ _ ↦ contDiffAt_const) hH]
  refine forall₂_congr fun t ht ↦ ?_
  set q := γ t; set v := deriv γ t; set D := 1 + α ^ 2 * minkowskiNormSq η q.1
  have hD_ne : D ≠ 0 := (hdom t (Set.uIoo_subset_uIcc_self ht)).ne'
  have hX2 : minkowskiNormSq η q.1 = ∑ ρ, q.1 ρ * lowerVec η q.1 ρ := by
    rw [minkowskiNormSq_def, ← inner_lowerVec_right η q.1 q.1, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hD1 : D = 1 + α ^ 2 * ∑ ρ, q.1 ρ * lowerVec η q.1 ρ := by rw [← hX2]
  have hD2 : D = 1 + α ^ 2 * ∑ ρ, lowerVec η q.1 ρ * q.1 ρ := by
    rw [hD1]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hel1 :
      (∀ ν, (∑ ρ, (partialXi ν (deSitterFormA η α ρ) q - partialY ρ (fun _ ↦ 0) q) * v.1 ρ) +
          (∑ ρ, (partialXi ν (fun _ ↦ 0) q - partialXi ρ (fun _ ↦ 0) q) * v.2 ρ) =
          partialXi ν H q) ↔
        ∀ μ, v.1 μ = deSitterPhaseBracket η α (coordY μ) H q := by
    have hsimp : ∀ ν, ((∑ ρ, (partialXi ν (deSitterFormA η α ρ) q -
            partialY ρ (fun _ ↦ 0) q) * v.1 ρ) +
          (∑ ρ, (partialXi ν (fun _ ↦ 0) q - partialXi ρ (fun _ ↦ 0) q) * v.2 ρ) =
          partialXi ν H q) ↔
        (∑ ρ, ((if ν = ρ then 1 else 0) - α ^ 2 * q.1 ν * lowerVec η q.1 ρ / D) * v.1 ρ) =
          partialXi ν H q := fun ν ↦ by
      simp only [partialY_const, partialXi_const, sub_zero, zero_mul, Finset.sum_const_zero,
        add_zero, partialXi_deSitterFormA η α ν _ hD_ne]; rfl
    simp_rw [hsimp]; rw [sherman_morrison_dS_iff hD1 hD_ne]
    exact forall_congr' fun μ ↦ by rw [deSitterPhaseBracket_coordY_left]
  have hel2 : (∀ μ, v.1 μ = deSitterPhaseBracket η α (coordY μ) H q) →
      ((∀ ν, (∑ ρ, (partialY ν (deSitterFormA η α ρ) q -
            partialY ρ (deSitterFormA η α ν) q) * v.1 ρ) +
          (∑ ρ, (partialY ν (fun _ ↦ 0) q - partialXi ρ (deSitterFormA η α ν) q) * v.2 ρ) =
          partialY ν H q) ↔
        ∀ μ, v.2 μ = deSitterPhaseBracket η α (coordXi μ) H q) := by
    intro hx_eq
    set Sp := ∑ σ, lowerVec η q.1 σ * partialXi σ H q
    set Sq := ∑ σ, q.2 σ * partialXi σ H q
    set Z := ∑ σ, q.1 σ * q.2 σ
    let C : ι → ℝ := fun ν ↦
      ∑ ρ, (α ^ 2 * (lowerVec η q.1 ν * q.2 ρ - lowerVec η q.1 ρ * q.2 ν) / D) * v.1 ρ
    have hsimp : ∀ ν, ((∑ ρ, (partialY ν (deSitterFormA η α ρ) q -
            partialY ρ (deSitterFormA η α ν) q) * v.1 ρ) +
          (∑ ρ, (partialY ν (fun _ ↦ 0) q - partialXi ρ (deSitterFormA η α ν) q) * v.2 ρ) =
          partialY ν H q) ↔
        (∑ ρ, ((if ν = ρ then 1 else 0) - α ^ 2 * lowerVec η q.1 ν * q.1 ρ / D) * v.2 ρ) =
          -partialY ν H q + C ν := fun ν ↦ by
      simp only [partialY_const, zero_sub, partialY_deSitterFormA_sub hη α ν _ hD_ne,
        partialXi_deSitterFormA η α _ ν hD_ne]
      have h1 : (∑ ρ, -((if ρ = ν then 1 else 0) - α ^ 2 * q.1 ρ * lowerVec η q.1 ν / D) *
            v.2 ρ) =
          -(∑ ρ, ((if ν = ρ then 1 else 0) - α ^ 2 * lowerVec η q.1 ν * q.1 ρ / D) * v.2 ρ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ρ _ ↦ by simp only [eq_comm (a := ρ) (b := ν)]; ring
      rw [h1]; change C ν + _ = partialY ν H q ↔ _; constructor <;> intro h <;> linarith
    simp_rw [hsimp]; rw [sherman_morrison_dS_iff hD2 hD_ne]
    have hC : ∀ ν, D * C ν =
        α ^ 2 * (lowerVec η q.1 ν * Sq - q.2 ν * Sp +
          α ^ 2 * (lowerVec η q.1 ν * Z - minkowskiNormSq η q.1 * q.2 ν) * Sp) := fun ν ↦ by
      have hx_sub : ∀ ρ, v.1 ρ = partialXi ρ H q + α ^ 2 * q.1 ρ * Sp := fun ρ ↦ by
        rw [hx_eq ρ, deSitterPhaseBracket_coordY_left]
      have hDC : D * C ν = α ^ 2 * ∑ ρ, (lowerVec η q.1 ν * q.2 ρ - lowerVec η q.1 ρ * q.2 ν) *
            (partialXi ρ H q + α ^ 2 * q.1 ρ * Sp) := by
        simp only [C, hx_sub, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
      have hexp : ∀ ρ, (lowerVec η q.1 ν * q.2 ρ - lowerVec η q.1 ρ * q.2 ν) *
            (partialXi ρ H q + α ^ 2 * q.1 ρ * Sp) =
          (lowerVec η q.1 ν * (q.2 ρ * partialXi ρ H q) -
              q.2 ν * (lowerVec η q.1 ρ * partialXi ρ H q)) +
            α ^ 2 * Sp * (lowerVec η q.1 ν * (q.1 ρ * q.2 ρ) -
              q.2 ν * (q.1 ρ * lowerVec η q.1 ρ)) := fun _ ↦ by ring
      rw [hDC]; simp_rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← hX2]; change α ^ 2 * ((lowerVec η q.1 ν * Sq - q.2 ν * Sp) +
        α ^ 2 * Sp * (lowerVec η q.1 ν * Z - q.2 ν * minkowskiNormSq η q.1)) = _; ring
    have hsumC : D * (∑ ν, q.1 ν * C ν) = α ^ 2 * (minkowskiNormSq η q.1 * Sq - Z * Sp) := by
      rw [Finset.mul_sum, show (∑ ν, D * (q.1 ν * C ν)) = ∑ ν, q.1 ν * (D * C ν) from
        Finset.sum_congr rfl fun _ _ ↦ by ring]
      have h2 : ∀ ν, q.1 ν * (α ^ 2 * (lowerVec η q.1 ν * Sq - q.2 ν * Sp +
            α ^ 2 * (lowerVec η q.1 ν * Z - minkowskiNormSq η q.1 * q.2 ν) * Sp)) =
          α ^ 2 * (Sq * (q.1 ν * lowerVec η q.1 ν) - Sp * (q.1 ν * q.2 ν) +
            α ^ 2 * Sp * (Z * (q.1 ν * lowerVec η q.1 ν) -
              minkowskiNormSq η q.1 * (q.1 ν * q.2 ν))) := fun _ ↦ by ring
      simp_rw [hC, h2]; simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← hX2]; change α ^ 2 * (Sq * minkowskiNormSq η q.1 - Sp * Z +
        α ^ 2 * Sp * (Z * minkowskiNormSq η q.1 - minkowskiNormSq η q.1 * Z)) = _; ring
    have hcomb : ∀ μ, C μ + α ^ 2 * lowerVec η q.1 μ * ∑ ν, q.1 ν * C ν =
        α ^ 2 * (lowerVec η q.1 μ * Sq - q.2 μ * Sp) := fun μ ↦ by
      apply mul_left_cancel₀ hD_ne
      have hL : D * (C μ + α ^ 2 * lowerVec η q.1 μ * ∑ ν, q.1 ν * C ν) =
          D * C μ + α ^ 2 * lowerVec η q.1 μ * (D * ∑ ν, q.1 ν * C ν) := by ring
      rw [hL, hC μ, hsumC]; dsimp only [D]; ring
    refine forall_congr' fun μ ↦ iff_of_eq (congr_arg (v.2 μ = ·) ?_)
    rw [deSitterPhaseBracket_coordXi_left]
    have hneg_sum : (∑ ν, q.1 ν * (-partialY ν H q + C ν)) =
        -(∑ ν, q.1 ν * partialY ν H q) + ∑ ν, q.1 ν * C ν := by
      simp only [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
    have htail : (∑ ν, (lowerVec η q.1 μ * q.2 ν - lowerVec η q.1 ν * q.2 μ) * partialXi ν H q) =
        lowerVec η q.1 μ * Sq - q.2 μ * Sp := by
      simp only [Sq, Sp, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg_sum, htail, ← hcomb μ]; ring
  exact (and_congr_right' hel1).trans ((and_congr_left hel2).trans and_comm)

end DeSitterDynamics

/-! ### 4. De Sitter Free Particle, Beltrami Geodesic ODE, and 5D Ambient Geodesics -/

section DeSitterFreeFall

variable {ι : Type*} [Fintype ι]

/-- De Sitter free-particle Hamiltonian
`H_{dS}(x, p) = (1 / 2) ((1 + α^2 x^2) p^2 - α^2 (x · p)^2)` on `PhaseSpace ι`. -/
noncomputable def deSitterFreeHam (η : Matrix ι ι ℝ) (α : ℝ) (q : PhaseSpace ι) : ℝ :=
  (1 / 2 : ℝ) * ((1 + α ^ 2 * minkowskiNormSq η q.1) * minkowskiNormSq η q.2 -
    α ^ 2 * ⟪q.1, q.2⟫_ℝ ^ 2)

theorem deSitterFreeHam_def (η : Matrix ι ι ℝ) (α : ℝ) : deSitterFreeHam η α = fun q ↦
      (1 / 2 : ℝ) * ((1 + α ^ 2 * minkowskiNormSq η q.1) * minkowskiNormSq η q.2 -
        α ^ 2 * ⟪q.1, q.2⟫_ℝ ^ 2) := funext fun _ ↦ by rw [deSitterFreeHam]

@[simp, grind =] theorem deSitterFreeHam_apply (η : Matrix ι ι ℝ) (α : ℝ) (q : PhaseSpace ι) :
    deSitterFreeHam η α q = (1 / 2 : ℝ) * ((1 + α ^ 2 * minkowskiNormSq η q.1) *
      minkowskiNormSq η q.2 - α ^ 2 * ⟪q.1, q.2⟫_ℝ ^ 2) := by rw [deSitterFreeHam_def]

private theorem deSitterFreeHam_eq_inv (η : Matrix ι ι ℝ) (α : ℝ) :
    deSitterFreeHam η α = fun q ↦ (1 / 2 : ℝ) *
      ((1 + 2 * α ^ 2 * invU η q) * (2 * invV η q) - α ^ 2 * (invZ q * invZ q)) := by
  ext q; rw [deSitterFreeHam_apply, invU_eq_minkowskiNormSq, invV_eq_minkowskiNormSq, invZ_eq_inner]
  ring

/-- Smoothness of `deSitterFreeHam η α` on `PhaseSpace ι`. -/
@[fun_prop] theorem contDiff_deSitterFreeHam (η : Matrix ι ι ℝ) (α : ℝ) :
    ContDiff ℝ ⊤ (deSitterFreeHam η α) := by
  rw [deSitterFreeHam_eq_inv]
  exact contDiff_const.mul (((contDiff_const.add (contDiff_const.mul (contDiff_invU_dS η))).mul
    (contDiff_const.mul (contDiff_invV_dS η))).sub
      (contDiff_const.mul (contDiff_invZ_dS.mul contDiff_invZ_dS)))

private theorem sum_lowerVec_mul_self (η : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    (∑ ν, lowerVec η u ν * u ν) = minkowskiNormSq η u := by
  rw [minkowskiNormSq_def, ← inner_lowerVec_right η u u, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

private theorem sum_self_mul_lowerVec (η : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    (∑ ν, u ν * lowerVec η u ν) = minkowskiNormSq η u := by
  rw [← sum_lowerVec_mul_self η u]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem sum_snd_mul_raiseVec (η : Matrix ι ι ℝ) (q : PhaseSpace ι) :
    (∑ ν, q.2 ν * raiseVec η q.2 ν) = minkowskiNormSq η q.2 := by
  rw [minkowskiNormSq_def, ← inner_raiseVec_right η q.2 q.2, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

private theorem sum_self_mul_snd (q : PhaseSpace ι) : (∑ ν, q.1 ν * q.2 ν) = ⟪q.1, q.2⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

private theorem sum_snd_mul_self (q : PhaseSpace ι) : (∑ ν, q.2 ν * q.1 ν) = ⟪q.1, q.2⟫_ℝ := by
  rw [← sum_self_mul_snd q]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

private theorem sum_lowerVec_mul_raiseVec (hη : IsMinkowskiMetric η) (u v : EuclideanSpace ℝ ι) :
    (∑ ν, lowerVec η u ν * raiseVec η v ν) = ⟪u, v⟫_ℝ := by
  rw [← inner_lowerVec_raiseVec hη u v, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Position partial derivative `∂H_{dS}/∂x^μ = α^2 p^2 x_μ - α^2 (x · p) p_μ`. -/
@[simp] theorem partialY_deSitterFreeHam (hη : IsMinkowskiMetric η) (α : ℝ) (μ : ι)
    (q : PhaseSpace ι) : partialY μ (deSitterFreeHam η α) q =
      α ^ 2 * minkowskiNormSq η q.2 * lowerVec η q.1 μ - α ^ 2 * ⟪q.1, q.2⟫_ℝ * q.2 μ := by
  have h1 := diff_dS_den η α q; have h2 := diff_dS_invV η q; have hz2 := diff_dS_invZ2 α q
  rw [deSitterFreeHam_eq_inv, partialY_const_mul μ (1 / 2 : ℝ) ((h1.fun_mul h2).fun_sub hz2),
    partialY_sub μ (h1.fun_mul h2) hz2, partialY_mul μ h1 h2,
    partialY_add μ (differentiableAt_const _) ((differentiableAt_const _).fun_mul
      (differentiableAt_invU η q)), partialY_const_mul μ (2 * α ^ 2) (differentiableAt_invU η q),
    partialY_const_mul μ 2 (differentiableAt_invV η q),
    partialY_const_mul μ (α ^ 2) ((differentiableAt_invZ q).fun_mul (differentiableAt_invZ q)),
    partialY_mul μ (differentiableAt_invZ q) (differentiableAt_invZ q)]
  simp only [partialY_const, partialY_invU hη, partialY_invV, partialY_invZ, coordYCov_apply,
    coordXi_apply, invV_eq_minkowskiNormSq, invZ_eq_inner]; ring

/-- Momentum partial derivative `∂H_{dS}/∂p_μ = (1 + α^2 x^2) p^μ - α^2 (x · p) x^μ`. -/
@[simp] theorem partialXi_deSitterFreeHam (hη : IsMinkowskiMetric η) (α : ℝ) (μ : ι)
    (q : PhaseSpace ι) : partialXi μ (deSitterFreeHam η α) q =
      (1 + α ^ 2 * minkowskiNormSq η q.1) * raiseVec η q.2 μ - α ^ 2 * ⟪q.1, q.2⟫_ℝ * q.1 μ := by
  have h1 := diff_dS_den η α q; have h2 := diff_dS_invV η q; have hz2 := diff_dS_invZ2 α q
  rw [deSitterFreeHam_eq_inv, partialXi_const_mul μ (1 / 2 : ℝ) ((h1.fun_mul h2).fun_sub hz2),
    partialXi_sub μ (h1.fun_mul h2) hz2, partialXi_mul μ h1 h2,
    partialXi_add μ (differentiableAt_const _) ((differentiableAt_const _).fun_mul
      (differentiableAt_invU η q)), partialXi_const_mul μ (2 * α ^ 2) (differentiableAt_invU η q),
    partialXi_const_mul μ 2 (differentiableAt_invV η q),
    partialXi_const_mul μ (α ^ 2) ((differentiableAt_invZ q).fun_mul (differentiableAt_invZ q)),
    partialXi_mul μ (differentiableAt_invZ q) (differentiableAt_invZ q)]
  simp only [partialXi_const, partialXi_invU, partialXi_invV hη, partialXi_invZ, coordXiCon_apply,
    coordY_apply, invU_eq_minkowskiNormSq, invZ_eq_inner]; ring

/-- Free-fall position bracket `{x^μ, H_{dS}}_{dS} = (1 + α^2 x^2) p^μ`. -/
theorem deSitterPhaseBracket_coordY_deSitterFreeHam (hη : IsMinkowskiMetric η) (α : ℝ) (μ : ι)
    (q : PhaseSpace ι) : deSitterPhaseBracket η α (coordY μ) (deSitterFreeHam η α) q =
      (1 + α ^ 2 * minkowskiNormSq η q.1) * raiseVec η q.2 μ := by
  rw [deSitterPhaseBracket_coordY_left]
  have hexp : ∀ ν, lowerVec η q.1 ν * partialXi ν (deSitterFreeHam η α) q =
      (1 + α ^ 2 * minkowskiNormSq η q.1) * (lowerVec η q.1 ν * raiseVec η q.2 ν) -
        α ^ 2 * ⟪q.1, q.2⟫_ℝ * (lowerVec η q.1 ν * q.1 ν) := fun ν ↦ by
    rw [partialXi_deSitterFreeHam hη]; ring
  simp_rw [hexp]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_lowerVec_mul_raiseVec hη,
    sum_lowerVec_mul_self, partialXi_deSitterFreeHam hη]; ring

/-- Free-fall momentum bracket `{p_μ, H_{dS}}_{dS} = 0`. -/
theorem deSitterPhaseBracket_coordXi_deSitterFreeHam (hη : IsMinkowskiMetric η) (α : ℝ) (μ : ι)
    (q : PhaseSpace ι) : deSitterPhaseBracket η α (coordXi μ) (deSitterFreeHam η α) q = 0 := by
  rw [deSitterPhaseBracket_coordXi_left]
  have hexp1 : ∀ ν, q.1 ν * partialY ν (deSitterFreeHam η α) q =
      α ^ 2 * minkowskiNormSq η q.2 * (q.1 ν * lowerVec η q.1 ν) -
        α ^ 2 * ⟪q.1, q.2⟫_ℝ * (q.1 ν * q.2 ν) := fun ν ↦ by
    rw [partialY_deSitterFreeHam hη]; ring
  have hexp2 : ∀ ν, (lowerVec η q.1 μ * q.2 ν - lowerVec η q.1 ν * q.2 μ) *
        partialXi ν (deSitterFreeHam η α) q = (1 + α ^ 2 * minkowskiNormSq η q.1) *
        (lowerVec η q.1 μ * (q.2 ν * raiseVec η q.2 ν) -
          q.2 μ * (lowerVec η q.1 ν * raiseVec η q.2 ν)) -
      α ^ 2 * ⟪q.1, q.2⟫_ℝ *
        (lowerVec η q.1 μ * (q.2 ν * q.1 ν) - q.2 μ * (lowerVec η q.1 ν * q.1 ν)) := fun ν ↦ by
    rw [partialXi_deSitterFreeHam hη]; ring
  simp_rw [hexp1, hexp2]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_self_mul_lowerVec, sum_self_mul_snd,
    sum_snd_mul_raiseVec, sum_lowerVec_mul_raiseVec hη, sum_snd_mul_self, sum_lowerVec_mul_self,
    partialY_deSitterFreeHam hη]; ring

/-- Beltrami Christoffel symbol
`Γ^μ_{νρ}(x) = -(α^2 / (1 + α^2 x^2)) (δ^μ_ν x_ρ + δ^μ_ρ x_ν)` of de Sitter space. -/
noncomputable def deSitterBeltramiChristoffel (η : Matrix ι ι ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ ι) (ν ρ μ : ι) : ℝ :=
  -(α ^ 2 / (1 + α ^ 2 * minkowskiNormSq η x)) *
    ((if μ = ν then 1 else 0) * lowerVec η x ρ + (if μ = ρ then 1 else 0) * lowerVec η x ν)

theorem deSitterBeltramiChristoffel_def (η : Matrix ι ι ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ ι) (ν ρ μ : ι) : deSitterBeltramiChristoffel η α x ν ρ μ =
      -(α ^ 2 / (1 + α ^ 2 * minkowskiNormSq η x)) *
        ((if μ = ν then 1 else 0) * lowerVec η x ρ +
          (if μ = ρ then 1 else 0) * lowerVec η x ν) := by
  rw [deSitterBeltramiChristoffel]

@[simp, grind =] theorem deSitterBeltramiChristoffel_apply (η : Matrix ι ι ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ ι) (ν ρ μ : ι) : deSitterBeltramiChristoffel η α x ν ρ μ =
      -(α ^ 2 / (1 + α ^ 2 * minkowskiNormSq η x)) *
        ((if μ = ν then 1 else 0) * lowerVec η x ρ +
          (if μ = ρ then 1 else 0) * lowerVec η x ν) := by
  rw [deSitterBeltramiChristoffel_def]

private theorem eq_const_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hfd : ∀ t ∈ Set.Ioo a b, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc a b, f t = f a := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hat
      (hfc.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ (hfd s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).differentiableAt.differentiableWithinAt)
    rw [(hfd c ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩).deriv] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hat.ne')]

private theorem deSitter_freeFall_p_const_and_xdot (hη : IsMinkowskiMetric η) (α : ℝ)
    {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞) {γ : ℝ → PhaseSpace ι} {a b : ℝ}
    (hdom : ∀ t ∈ Set.uIcc a b, 0 < 1 + α ^ 2 * minkowskiNormSq η (γ t).1)
    (hstat : TauCeti.IsActionStationary n
      (fun _ ↦ deSitterReducedLagrangian η α (deSitterFreeHam η α)) γ a b) :
    (∀ t ∈ Set.uIcc a b, (γ t).2 = (γ a).2) ∧
    (∀ τ ∈ Set.uIoo a b, deriv (fun t ↦ (γ t).1) τ =
      (1 + α ^ 2 * minkowskiNormSq η (γ τ).1) • raiseVec η (γ a).2) := by
  have hγ := hstat.contDiffAt
  have hstat' := (isActionStationary_deSitterReducedLagrangian_iff hη α hn hn' hγ
    (fun _ _ ↦ (contDiff_deSitterFreeHam η α).contDiffAt.of_le le_top) hdom).mp hstat
  have hγ_cont : ContinuousOn γ (Set.Icc (min a b) (max a b)) := fun t ht ↦
    (hγ t ht).continuousAt.continuousWithinAt
  have hγ_diff : ∀ t ∈ Set.uIoo a b, DifferentiableAt ℝ γ t := fun t ht ↦
    ((hγ t (Set.uIoo_subset_uIcc_self ht)).of_le
      (le_trans (by norm_num : (1 : WithTop ℕ∞) ≤ 2) hn)).differentiableAt one_ne_zero
  let proj2 : ι → PhaseSpace ι →L[ℝ] ℝ := fun μ ↦ (EuclideanSpace.proj μ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
  have hp_min : ∀ t ∈ Set.uIcc a b, (γ t).2 = (γ (min a b)).2 := fun t ht ↦ by
    ext μ; exact eq_const_of_deriv_zero ((proj2 μ).continuous.comp_continuousOn hγ_cont)
      (fun s hs ↦ ((proj2 μ).hasFDerivAt.comp_hasDerivAt s (hγ_diff s hs).hasDerivAt).congr_deriv
        (by
          change (deriv γ s).2 μ = 0
          rw [(hstat' s hs).2 μ, deSitterPhaseBracket_coordXi_deSitterFreeHam hη])) t ht
  have hp_const : ∀ t ∈ Set.uIcc a b, (γ t).2 = (γ a).2 := fun t ht ↦ by
    rw [hp_min t ht, hp_min a Set.left_mem_uIcc]
  refine ⟨hp_const, fun τ hτ ↦ ?_⟩
  have hfst : HasDerivAt (fun t ↦ (γ t).1) (deriv γ τ).1 τ :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι)).hasFDerivAt.comp_hasDerivAt τ (hγ_diff τ hτ).hasDerivAt
  ext μ; rw [hfst.deriv, (hstat' τ hτ).1 μ, deSitterPhaseBracket_coordY_deSitterFreeHam hη,
    hp_const τ (Set.uIoo_subset_uIcc_self hτ), PiLp.smul_apply, smul_eq_mul]

/-- Every `C^2` stationary trajectory `γ = (x, p)` of `deSitterFreeHam` on `0 < 1 + α^2 x^2`
has constant momentum `p`, satisfies the reparametrization ODE
`deriv (deriv x) τ μ = (2 α^2 (x · ẋ) / (1 + α^2 x^2)) * deriv x τ μ`, and satisfies the
Beltrami Christoffel geodesic equation. -/
theorem deSitter_freeFall_geodesic_ode (hη : IsMinkowskiMetric η) (α : ℝ)
    {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞) {γ : ℝ → PhaseSpace ι} {a b : ℝ}
    (hdom : ∀ t ∈ Set.uIcc a b, 0 < 1 + α ^ 2 * minkowskiNormSq η (γ t).1)
    (hstat : TauCeti.IsActionStationary n
      (fun _ ↦ deSitterReducedLagrangian η α (deSitterFreeHam η α)) γ a b) :
    (∀ t ∈ Set.uIcc a b, (γ t).2 = (γ a).2) ∧
    (∀ τ ∈ Set.uIoo a b, ∀ μ, deriv (deriv fun t ↦ (γ t).1) τ μ =
      (2 * α ^ 2 * minkowskiInner η (γ τ).1 (deriv (fun t ↦ (γ t).1) τ) /
        (1 + α ^ 2 * minkowskiNormSq η (γ τ).1)) * deriv (fun t ↦ (γ t).1) τ μ) ∧
    (∀ τ ∈ Set.uIoo a b, ∀ μ, deriv (deriv fun t ↦ (γ t).1) τ μ +
      ∑ ν, ∑ ρ, deSitterBeltramiChristoffel η α (γ τ).1 ν ρ μ *
        deriv (fun t ↦ (γ t).1) τ ν * deriv (fun t ↦ (γ t).1) τ ρ = 0) := by
  obtain ⟨hp_const, hxdot⟩ := deSitter_freeFall_p_const_and_xdot hη α hn hn' hdom hstat
  have hx_diff : ∀ t ∈ Set.uIoo a b, DifferentiableAt ℝ (fun s ↦ (γ s).1) t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).differentiableAt.comp t
      (((hstat.contDiffAt t (Set.uIoo_subset_uIcc_self ht)).of_le
        (le_trans (by norm_num : (1 : WithTop ℕ∞) ≤ 2) hn)).differentiableAt one_ne_zero)
  set x : ℝ → EuclideanSpace ℝ ι := fun t ↦ (γ t).1; set p₀ : EuclideanSpace ℝ ι := (γ a).2
  let F : ℝ → EuclideanSpace ℝ ι := fun t ↦ (1 + α ^ 2 * minkowskiNormSq η (x t)) • raiseVec η p₀
  have hdd : ∀ τ ∈ Set.uIoo a b, ∀ μ, deriv (deriv x) τ μ =
      (2 * α ^ 2 * minkowskiInner η (x τ) (deriv x τ) /
        (1 + α ^ 2 * minkowskiNormSq η (x τ))) * deriv x τ μ := fun τ hτ μ ↦ by
    have hev : deriv x =ᶠ[nhds τ] F :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs ↦ hxdot s hs
    have hF : HasDerivAt F
        ((2 * α ^ 2 * minkowskiInner η (x τ) (deriv x τ)) • raiseVec η p₀) τ :=
      ((((hasDerivAt_minkNormSq hη (hx_diff τ hτ)).const_mul (α ^ 2)).const_add 1).congr_deriv
        (by ring)).smul_const (raiseVec η p₀)
    have hdd_eq : deriv (deriv x) τ =
        (2 * α ^ 2 * minkowskiInner η (x τ) (deriv x τ)) • raiseVec η p₀ :=
      (hF.congr_of_eventuallyEq hev).deriv
    have hdx_μ : deriv x τ μ = (1 + α ^ 2 * minkowskiNormSq η (x τ)) * raiseVec η p₀ μ := by
      rw [hxdot τ hτ, PiLp.smul_apply, smul_eq_mul]
    have hdom_ne : 1 + α ^ 2 * minkowskiNormSq η (x τ) ≠ 0 :=
      (hdom τ (Set.uIoo_subset_uIcc_self hτ)).ne'
    rw [hdd_eq, PiLp.smul_apply, smul_eq_mul, hdx_μ]; field_simp
  refine ⟨hp_const, hdd, fun τ hτ μ ↦ ?_⟩
  change deriv (deriv x) τ μ + ∑ ν, ∑ ρ, deSitterBeltramiChristoffel η α (x τ) ν ρ μ *
    deriv x τ ν * deriv x τ ρ = 0
  rw [hdd τ hτ μ]
  have hm_xd : (∑ σ, lowerVec η (x τ) σ * deriv x τ σ) = minkowskiInner η (x τ) (deriv x τ) := by
    rw [← inner_lowerVec_left hη (x τ) (deriv x τ), real_inner_comm, PiLp.inner_apply]
    simp [RCLike.inner_apply]
  have hexp : ∀ ν ρ, deSitterBeltramiChristoffel η α (x τ) ν ρ μ * deriv x τ ν * deriv x τ ρ =
      -(α ^ 2 / (1 + α ^ 2 * minkowskiNormSq η (x τ))) * deriv x τ μ *
        ((if ν = μ then lowerVec η (x τ) ρ * deriv x τ ρ else 0) +
          (if ρ = μ then lowerVec η (x τ) ν * deriv x τ ν else 0)) := fun ν ρ ↦ by
    rw [deSitterBeltramiChristoffel_apply]
    by_cases h1 : ν = μ <;> by_cases h2 : ρ = μ
    · simp [h1, h2]; ring
    · simp [h1, h2, Ne.symm h2]; ring
    · simp [h1, Ne.symm h1, h2]; ring
    · simp [h1, Ne.symm h1, h2, Ne.symm h2]
  have hs1 : (∑ ν, ∑ ρ, if ν = μ then lowerVec η (x τ) ρ * deriv x τ ρ else 0) =
      minkowskiInner η (x τ) (deriv x τ) := by
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hm_xd]
  have hs2 : (∑ ν, ∑ ρ, if ρ = μ then lowerVec η (x τ) ν * deriv x τ ν else 0) =
      minkowskiInner η (x τ) (deriv x τ) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hm_xd]
  simp only [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, hs1, hs2]; ring

end DeSitterFreeFall

section AmbientGeodesic

private lemma freeFall_lift_derivs {α : ℝ} (hα : α ≠ 0) {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {γ : ℝ → PhaseSpace (Fin 4)} {a b : ℝ}
    (hdom : ∀ t ∈ Set.uIcc a b, 0 < 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (γ t).1)
    (hstat : TauCeti.IsActionStationary n
      (fun _ ↦ deSitterReducedLagrangian minkowskiMetric4 α (deSitterFreeHam minkowskiMetric4 α))
      γ a b) :
    let x : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (γ t).1
    let p₀ : EuclideanSpace ℝ (Fin 4) := (γ a).2
    let S : ℝ → ℝ := fun t ↦ Real.sqrt (1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (x t))
    let Z : ℝ → ℝ := fun t ↦ ⟪x t, p₀⟫_ℝ
    let yAmb : ℝ → Fin 5 → ℝ := fun t ↦ deSitterReconstructAmbientY α (x t)
    (∀ t ∈ Set.uIoo a b, HasDerivAt S (α ^ 2 * S t * Z t) t) ∧
    (∀ t ∈ Set.uIoo a b, HasDerivAt Z (S t ^ 2 * minkowskiNormSq minkowskiMetric4 p₀) t) ∧
    (∀ t ∈ Set.uIoo a b, HasDerivAt yAmb (Fin.snoc (fun μ : Fin 4 ↦
      S t * raiseVec minkowskiMetric4 p₀ μ - α ^ 2 * (Z t / S t) * x t μ)
      (-α * (Z t / S t))) t) := by
  intro x p₀ S Z yAmb
  obtain ⟨_, hxdot⟩ :=
    deSitter_freeFall_p_const_and_xdot isMinkowskiMetric_minkowskiMetric4 α hn hn' hdom hstat
  have hx_diff : ∀ t ∈ Set.uIoo a b, DifferentiableAt ℝ x t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4))).differentiableAt.comp t
      (((hstat.contDiffAt t (Set.uIoo_subset_uIcc_self ht)).of_le
        (le_trans (by norm_num : (1 : WithTop ℕ∞) ≤ 2) hn)).differentiableAt one_ne_zero)
  have hS_pos : ∀ t ∈ Set.uIcc a b, 0 < S t := fun t ht ↦ Real.sqrt_pos.mpr (hdom t ht)
  have hS_sq : ∀ t ∈ Set.uIcc a b, S t ^ 2 = 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (x t) :=
    fun t ht ↦ Real.sq_sqrt (hdom t ht).le
  have hS_deriv : ∀ t ∈ Set.uIoo a b, HasDerivAt S (α ^ 2 * S t * Z t) t := fun t ht ↦ by
    have hS_ne : S t ≠ 0 := (hS_pos t (Set.uIoo_subset_uIcc_self ht)).ne'
    have hinner : minkowskiInner minkowskiMetric4 (x t) (deriv x t) = S t ^ 2 * Z t := by
      rw [hxdot t ht, ← hS_sq t (Set.uIoo_subset_uIcc_self ht),
        ← inner_lowerVec_left isMinkowskiMetric_minkowskiMetric4, real_inner_smul_right,
        inner_lowerVec_raiseVec isMinkowskiMetric_minkowskiMetric4]
    refine (hasDerivAt_sqrt_one_add isMinkowskiMetric_minkowskiMetric4 α (hx_diff t ht)
      (hdom t (Set.uIoo_subset_uIcc_self ht))).congr_deriv ?_
    change α ^ 2 * minkowskiInner minkowskiMetric4 (x t) (deriv x t) / S t = _
    rw [hinner]; field_simp
  have hZ_deriv : ∀ t ∈ Set.uIoo a b,
      HasDerivAt Z (S t ^ 2 * minkowskiNormSq minkowskiMetric4 p₀) t := fun t ht ↦ by
    have h1 : HasDerivAt Z ⟪deriv x t, p₀⟫_ℝ t := by
      have heq : Z = fun s ↦ ∑ μ : Fin 4, x s μ * p₀ μ := funext fun s ↦ by
        rw [show Z s = ⟪x s, p₀⟫_ℝ from rfl, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
      rw [heq]
      refine (HasDerivAt.fun_sum fun μ _ ↦
        (hasDerivAt_euc_apply (hx_diff t ht) μ).mul_const (p₀ μ)).congr_deriv ?_
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
    refine h1.congr_deriv ?_
    rw [hxdot t ht, ← hS_sq t (Set.uIoo_subset_uIcc_self ht), real_inner_smul_left,
      real_inner_comm, inner_raiseVec_right, ← minkowskiNormSq_def]
  refine ⟨hS_deriv, hZ_deriv, fun t ht ↦ ?_⟩
  have hS_ne : S t ≠ 0 := (hS_pos t (Set.uIoo_subset_uIcc_self ht)).ne'
  rw [hasDerivAt_pi]; refine Fin.lastCases ?_ fun μ ↦ ?_
  · rw [show (fun s ↦ yAmb s (Fin.last 4)) = fun s ↦ 1 / (α * S s) from funext fun _ ↦ (by
        dsimp only [yAmb]; rw [deSitterReconstructAmbientY_def, show (Fin.last 4 : Fin 5) = 4
          from rfl, embedAmbient5_four, deSitterBeltramiInvYLast_def]), Fin.snoc_last]
    refine ((hasDerivAt_const t (1 : ℝ)).div ((hS_deriv t ht).const_mul α)
      (mul_ne_zero hα hS_ne)).congr_deriv ?_; field_simp; ring
  · rw [show (fun s ↦ yAmb s μ.castSucc) = fun s ↦ x s μ / S s from funext fun _ ↦ (by
        dsimp only [yAmb]; rw [deSitterReconstructAmbientY_def, embedAmbient5_castSucc,
          deSitterBeltramiInvYCon_apply]), Fin.snoc_castSucc]
    refine ((hasDerivAt_euc_apply (hx_diff t ht) μ).fun_div (hS_deriv t ht) hS_ne).congr_deriv ?_
    have hdx_μ : deriv x t μ = S t ^ 2 * raiseVec minkowskiMetric4 p₀ μ := by
      rw [hxdot t ht, ← hS_sq t (Set.uIoo_subset_uIcc_self ht), PiLp.smul_apply, smul_eq_mul]
    rw [hdx_μ]; field_simp

/-- Along a `C^2` stationary trajectory of `deSitterFreeHam`, the lifted 5D ambient curve
`yAmb τ := deSitterReconstructAmbientY α (x τ)` lies on `deSitterHyperboloid5 (1 / α)` and
satisfies the exact ambient geodesic equation
`deriv (deriv yAmb) τ A = -α^2 * (2 * deSitterFreeHam minkowskiMetric4 α (γ τ)) * yAmb τ A`. -/
theorem deSitter_freeFall_ambient_geodesic {α : ℝ} (hα : α ≠ 0)
    {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞) {γ : ℝ → PhaseSpace (Fin 4)} {a b : ℝ}
    (hdom : ∀ t ∈ Set.uIcc a b, 0 < 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (γ t).1)
    (hstat : TauCeti.IsActionStationary n
      (fun _ ↦ deSitterReducedLagrangian minkowskiMetric4 α (deSitterFreeHam minkowskiMetric4 α))
      γ a b) :
    let yAmb : ℝ → Fin 5 → ℝ := fun t ↦ deSitterReconstructAmbientY α (γ t).1
    (∀ τ ∈ Set.uIcc a b, yAmb τ ∈ deSitterHyperboloid5 (1 / α)) ∧
    (∀ τ ∈ Set.uIoo a b, ∀ A : Fin 5, deriv (deriv yAmb) τ A =
      -α ^ 2 * (2 * deSitterFreeHam minkowskiMetric4 α (γ τ)) * yAmb τ A) := by
  intro yAmb
  obtain ⟨hp_const, hxdot⟩ :=
    deSitter_freeFall_p_const_and_xdot isMinkowskiMetric_minkowskiMetric4 α hn hn' hdom hstat
  obtain ⟨hS_deriv, hZ_deriv, hy_deriv⟩ := freeFall_lift_derivs hα hn hn' hdom hstat
  set x : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (γ t).1
  set p₀ : EuclideanSpace ℝ (Fin 4) := (γ a).2
  set S : ℝ → ℝ := fun t ↦ Real.sqrt (1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (x t))
  set Z : ℝ → ℝ := fun t ↦ ⟪x t, p₀⟫_ℝ
  have hx_diff : ∀ t ∈ Set.uIoo a b, DifferentiableAt ℝ x t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4))).differentiableAt.comp t
      (((hstat.contDiffAt t (Set.uIoo_subset_uIcc_self ht)).of_le
        (le_trans (by norm_num : (1 : WithTop ℕ∞) ≤ 2) hn)).differentiableAt one_ne_zero)
  let V : ℝ → Fin 5 → ℝ := fun t ↦ Fin.snoc (fun μ : Fin 4 ↦
    S t * raiseVec minkowskiMetric4 p₀ μ - α ^ 2 * (Z t / S t) * x t μ) (-α * (Z t / S t))
  refine ⟨fun τ hτ ↦ deSitterReconstructAmbientY_mem_deSitterHyperboloid5 hα (hdom τ hτ),
    fun τ hτ A ↦ ?_⟩
  have hS_pos : 0 < S τ := Real.sqrt_pos.mpr (hdom τ (Set.uIoo_subset_uIcc_self hτ))
  have hS_ne : S τ ≠ 0 := hS_pos.ne'
  have hS_sq : S τ ^ 2 = 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (x τ) :=
    Real.sq_sqrt (hdom τ (Set.uIoo_subset_uIcc_self hτ)).le
  have h2H : 2 * deSitterFreeHam minkowskiMetric4 α (γ τ) =
      S τ ^ 2 * minkowskiNormSq minkowskiMetric4 p₀ - α ^ 2 * Z τ ^ 2 := by
    rw [deSitterFreeHam_apply, hS_sq, hp_const τ (Set.uIoo_subset_uIcc_self hτ)]; ring
  have hZS_deriv : HasDerivAt (fun t ↦ Z t / S t)
      (2 * deSitterFreeHam minkowskiMetric4 α (γ τ) / S τ) τ := by
    refine ((hZ_deriv τ hτ).fun_div (hS_deriv τ hτ) hS_ne).congr_deriv ?_
    rw [h2H]; field_simp
  have hV_deriv : HasDerivAt V (fun B ↦ -α ^ 2 * (2 * deSitterFreeHam minkowskiMetric4 α (γ τ)) *
      yAmb τ B) τ := by
    rw [hasDerivAt_pi]; refine Fin.lastCases ?_ fun μ ↦ ?_
    · rw [show (fun t ↦ V t (Fin.last 4)) = fun t ↦ -α * (Z t / S t) from
          funext fun _ ↦ (by dsimp only [V]; exact Fin.snoc_last _ _),
        show yAmb τ (Fin.last 4) = 1 / (α * S τ) from (by
          dsimp only [yAmb]; rw [deSitterReconstructAmbientY_def, show (Fin.last 4 : Fin 5) = 4
            from rfl, embedAmbient5_four, deSitterBeltramiInvYLast_def])]
      refine (hZS_deriv.const_mul (-α)).congr_deriv ?_; field_simp
    · rw [show (fun t ↦ V t μ.castSucc) = fun t ↦
            S t * raiseVec minkowskiMetric4 p₀ μ - α ^ 2 * (Z t / S t) * x t μ from
          funext fun _ ↦ (by dsimp only [V]; exact Fin.snoc_castSucc _ _ _),
        show yAmb τ μ.castSucc = x τ μ / S τ from (by
          dsimp only [yAmb]; rw [deSitterReconstructAmbientY_def, embedAmbient5_castSucc,
            deSitterBeltramiInvYCon_apply])]
      have hterm2 : HasDerivAt (fun t ↦ α ^ 2 * (Z t / S t) * x t μ)
          (α ^ 2 * (2 * deSitterFreeHam minkowskiMetric4 α (γ τ) / S τ) * x τ μ +
            α ^ 2 * (Z τ / S τ) * deriv x τ μ) τ :=
        ((hZS_deriv.const_mul (α ^ 2)).mul (hasDerivAt_euc_apply (hx_diff τ hτ) μ)).congr_deriv
          (by ring)
      refine (((hS_deriv τ hτ).mul_const _).fun_sub hterm2).congr_deriv ?_
      have hdx_μ : deriv x τ μ = S τ ^ 2 * raiseVec minkowskiMetric4 p₀ μ := by
        rw [hxdot τ hτ, ← hS_sq, PiLp.smul_apply, smul_eq_mul]
      rw [hdx_μ]; field_simp; ring
  have hev : deriv yAmb =ᶠ[nhds τ] V :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs ↦ (hy_deriv s hs).deriv
  exact congr_fun (hV_deriv.congr_of_eventuallyEq hev).deriv A

private theorem minkInner_sub_smul (c₁ c₂ d₁ d₂ : ℝ)
    (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 4)) :
    minkowskiInner minkowskiMetric4 (c₁ • u₁ - c₂ • u₂) (d₁ • v₁ - d₂ • v₂) =
      c₁ * d₁ * minkowskiInner minkowskiMetric4 u₁ v₁ -
      c₁ * d₂ * minkowskiInner minkowskiMetric4 u₁ v₂ -
      c₂ * d₁ * minkowskiInner minkowskiMetric4 u₂ v₁ +
      c₂ * d₂ * minkowskiInner minkowskiMetric4 u₂ v₂ := by
  simp only [minkowskiInner_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hterm : ∀ μ ν, minkowskiMetric4 μ ν * (c₁ * u₁ μ - c₂ * u₂ μ) * (d₁ * v₁ ν - d₂ * v₂ ν) =
      c₁ * d₁ * (minkowskiMetric4 μ ν * u₁ μ * v₁ ν) -
        c₁ * d₂ * (minkowskiMetric4 μ ν * u₁ μ * v₂ ν) -
        c₂ * d₁ * (minkowskiMetric4 μ ν * u₂ μ * v₁ ν) +
        c₂ * d₂ * (minkowskiMetric4 μ ν * u₂ μ * v₂ ν) := fun _ _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Along a `C^2` stationary trajectory of `deSitterFreeHam`, the lifted ambient velocity
`deriv yAmb τ` is 5D Minkowski-orthogonal to `yAmb τ` and has squared 5D Minkowski norm
`2 * deSitterFreeHam minkowskiMetric4 α (γ τ)`. -/
theorem deSitter_freeFall_ambient_invariants {α : ℝ} (hα : α ≠ 0)
    {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞) {γ : ℝ → PhaseSpace (Fin 4)} {a b : ℝ}
    (hdom : ∀ t ∈ Set.uIcc a b, 0 < 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (γ t).1)
    (hstat : TauCeti.IsActionStationary n
      (fun _ ↦ deSitterReducedLagrangian minkowskiMetric4 α (deSitterFreeHam minkowskiMetric4 α))
      γ a b) :
    let yAmb : ℝ → Fin 5 → ℝ := fun t ↦ deSitterReconstructAmbientY α (γ t).1
    ∀ τ ∈ Set.uIoo a b,
      (∑ A : Fin 5, ∑ B : Fin 5, minkowskiMetric5 A B * yAmb τ A * deriv yAmb τ B = 0) ∧
      (∑ A : Fin 5, ∑ B : Fin 5, minkowskiMetric5 A B * deriv yAmb τ A * deriv yAmb τ B =
        2 * deSitterFreeHam minkowskiMetric4 α (γ τ)) := by
  intro yAmb τ hτ
  obtain ⟨hp_const, _⟩ :=
    deSitter_freeFall_p_const_and_xdot isMinkowskiMetric_minkowskiMetric4 α hn hn' hdom hstat
  obtain ⟨_, _, hy_deriv⟩ := freeFall_lift_derivs hα hn hn' hdom hstat
  set x : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (γ t).1
  set p₀ : EuclideanSpace ℝ (Fin 4) := (γ a).2
  set S : ℝ → ℝ := fun t ↦ Real.sqrt (1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (x t))
  set Z : ℝ → ℝ := fun t ↦ ⟪x t, p₀⟫_ℝ
  have hS_pos : 0 < S τ := Real.sqrt_pos.mpr (hdom τ (Set.uIoo_subset_uIcc_self hτ))
  have hS_ne : S τ ≠ 0 := hS_pos.ne'
  have hS_sq : S τ ^ 2 = 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (x τ) :=
    Real.sq_sqrt (hdom τ (Set.uIoo_subset_uIcc_self hτ)).le
  have hy_eq : deriv yAmb τ = Fin.snoc (fun μ : Fin 4 ↦
      S τ * raiseVec minkowskiMetric4 p₀ μ - α ^ 2 * (Z τ / S τ) * x τ μ) (-α * (Z τ / S τ)) :=
    (hy_deriv τ hτ).deriv
  have h4_x : slice4Ambient5 (yAmb τ) = (S τ)⁻¹ • x τ - (0 : ℝ) • x τ := by
    ext μ; dsimp only [yAmb, x, S]; rw [slice4Ambient5_apply, deSitterReconstructAmbientY_def,
      embedAmbient5_castSucc, deSitterBeltramiInvYCon_apply]; simp [div_eq_inv_mul]
  have h4_v : slice4Ambient5 (deriv yAmb τ) =
      S τ • raiseVec minkowskiMetric4 p₀ - (α ^ 2 * (Z τ / S τ)) • x τ := by
    ext μ; rw [slice4Ambient5_apply, hy_eq, Fin.snoc_castSucc]; simp [smul_eq_mul]
  have hlast_y : yAmb τ 4 = 1 / (α * S τ) := by
    dsimp only [yAmb]; rw [deSitterReconstructAmbientY_def, embedAmbient5_four,
      deSitterBeltramiInvYLast_def]
  have hlast_v : deriv yAmb τ 4 = -α * (Z τ / S τ) := by rw [hy_eq]; exact Fin.snoc_last _ _
  have hm_xp : minkowskiInner minkowskiMetric4 (x τ) (raiseVec minkowskiMetric4 p₀) = Z τ := by
    rw [← inner_lowerVec_left isMinkowskiMetric_minkowskiMetric4,
      inner_lowerVec_raiseVec isMinkowskiMetric_minkowskiMetric4]
  have hx2_norm : minkowskiNormSq minkowskiMetric4 (x τ) = (S τ ^ 2 - 1) / α ^ 2 := by
    rw [hS_sq]; field_simp; ring
  rw [sum_minkowskiMetric5_eq_slice4, sum_minkowskiMetric5_eq_slice4, h4_x, h4_v, hlast_y, hlast_v,
    minkInner_sub_smul, minkInner_sub_smul, minkowskiInner_comm isMinkowskiMetric_minkowskiMetric4
      (raiseVec minkowskiMetric4 p₀) (x τ), hm_xp]
  simp_rw [← minkowskiNormSq_def]
  rw [minkowskiNormSq_raiseVec isMinkowskiMetric_minkowskiMetric4, hx2_norm, deSitterFreeHam_apply,
    hp_const τ (Set.uIoo_subset_uIcc_self hτ), show (γ τ).1 = x τ from rfl, hx2_norm]
  refine ⟨by field_simp; ring, by field_simp; ring⟩

/-- Smooth radial de Sitter Beltrami geodesic witness
`γ(t) = ((tan(c α t) / α) e₁, c e₁)`. -/
noncomputable def deSitterRadialGeodesic (α c : ℝ) (t : ℝ) : PhaseSpace (Fin 4) :=
  ((Real.tan (c * α * t) / α) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ),
    EuclideanSpace.single (1 : Fin 4) c)

theorem deSitterRadialGeodesic_def (α c : ℝ) : deSitterRadialGeodesic α c = fun t ↦
      ((Real.tan (c * α * t) / α) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 4) c) :=
  funext fun _ ↦ by rw [deSitterRadialGeodesic]

/-- Whenever `cos(c α t) ≠ 0` on `[a, b]` and `α ≠ 0`, `deSitterRadialGeodesic α c` satisfies the
domain positivity `0 < 1 + α^2 x^2` and is a `C^∞` stationary trajectory of
`deSitterReducedLagrangian minkowskiMetric4 α (deSitterFreeHam minkowskiMetric4 α)`, witnessing
joint non-vacuity of `deSitter_freeFall_geodesic_ode` and `deSitter_freeFall_ambient_geodesic`. -/
theorem isActionStationary_deSitterRadialGeodesic {α c a b : ℝ} (hα : α ≠ 0)
    (hcos : ∀ t ∈ Set.uIcc a b, Real.cos (c * α * t) ≠ 0) :
    (∀ t ∈ Set.uIcc a b,
      0 < 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (deSitterRadialGeodesic α c t).1) ∧
    TauCeti.IsActionStationary ∞
      (fun _ ↦ deSitterReducedLagrangian minkowskiMetric4 α (deSitterFreeHam minkowskiMetric4 α))
      (deSitterRadialGeodesic α c) a b := by
  have hsmul_norm : ∀ r : ℝ, minkowskiNormSq minkowskiMetric4
      (r • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = r ^ 2 := fun r ↦ by
    simp only [minkowskiNormSq_def, minkowskiInner_def, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Fin.sum_univ_four, minkowskiMetric4_apply]; norm_num; ring
  have hdom : ∀ t ∈ Set.uIcc a b,
      0 < 1 + α ^ 2 * minkowskiNormSq minkowskiMetric4 (deSitterRadialGeodesic α c t).1 :=
    fun t _ ↦ by rw [deSitterRadialGeodesic_def, hsmul_norm]; positivity
  refine ⟨hdom, ?_⟩
  have hγ_smooth : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ ∞ (deSitterRadialGeodesic α c) t :=
    fun t ht ↦ by
      rw [deSitterRadialGeodesic_def]
      have htan : ContDiffAt ℝ ∞ (fun s ↦ Real.tan (c * α * s) / α) t := by
        rw [show (fun s ↦ Real.tan (c * α * s) / α) =
            fun s ↦ (Real.sin (c * α * s) / Real.cos (c * α * s)) / α from
          funext fun _ ↦ (by rw [Real.tan_eq_sin_div_cos])]
        have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ c * α * s) := contDiff_const.mul contDiff_id
        exact ((Real.contDiff_sin.comp hlin).contDiffAt.div
          ((Real.contDiff_cos.comp hlin).contDiffAt) (hcos t ht)).div_const α
      exact (htan.smul contDiffAt_const).prodMk contDiffAt_const
  rw [isActionStationary_deSitterReducedLagrangian_iff isMinkowskiMetric_minkowskiMetric4 α
    (by norm_num : (2 : WithTop ℕ∞) ≤ ∞) le_rfl hγ_smooth
    (fun _ _ ↦ (contDiff_deSitterFreeHam minkowskiMetric4 α).contDiffAt.of_le le_top) hdom]
  intro t ht
  have ht_cc := Set.uIoo_subset_uIcc_self ht
  have hlin : HasDerivAt (fun s : ℝ ↦ c * α * s) (c * α) t :=
    ((hasDerivAt_id t).const_mul (c * α)).congr_deriv (mul_one _)
  have htan_d : HasDerivAt (fun s ↦ Real.tan (c * α * s) / α)
      (c * (1 + Real.tan (c * α * t) ^ 2)) t := by
    rw [show (fun s ↦ Real.tan (c * α * s) / α) =
        fun s ↦ (Real.sin (c * α * s) / Real.cos (c * α * s)) / α from
      funext fun _ ↦ (by rw [Real.tan_eq_sin_div_cos])]
    refine ((hlin.sin.fun_div hlin.cos (hcos t ht_cc)).div_const α).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos t ht_cc]; ring
  have hγ_d : HasDerivAt (deSitterRadialGeodesic α c)
      ((c * (1 + Real.tan (c * α * t) ^ 2)) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ), 0) t := by
    rw [deSitterRadialGeodesic_def]; exact (htan_d.smul_const _).prodMk (hasDerivAt_const t _)
  rw [hγ_d.deriv]; refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [deSitterPhaseBracket_coordY_deSitterFreeHam isMinkowskiMetric_minkowskiMetric4]
    simp only [deSitterRadialGeodesic_def, PiLp.smul_apply, smul_eq_mul, hsmul_norm]
    have hr_p : raiseVec minkowskiMetric4 (EuclideanSpace.single (1 : Fin 4) c) μ =
        c * EuclideanSpace.single (1 : Fin 4) (1 : ℝ) μ := by
      rw [raiseVec_apply]; fin_cases μ <;> simp [PiLp.single_apply, minkowskiMetric4_apply]
    rw [hr_p]; field_simp
  · rw [deSitterPhaseBracket_coordXi_deSitterFreeHam isMinkowskiMetric_minkowskiMetric4]; rfl

end AmbientGeodesic

end Papers.arxiv_2509_09568
end
